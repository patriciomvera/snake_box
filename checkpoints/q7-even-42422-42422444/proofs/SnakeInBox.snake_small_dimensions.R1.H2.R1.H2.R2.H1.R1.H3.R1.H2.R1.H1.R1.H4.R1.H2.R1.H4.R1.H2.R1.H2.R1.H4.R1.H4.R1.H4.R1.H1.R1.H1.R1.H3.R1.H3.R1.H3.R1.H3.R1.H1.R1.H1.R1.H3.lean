import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 114362497499206) (lf 57349)) (node (lf 106113677893777) (lf 1026904284635693080) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 100060658876470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062978719843958954) (lf 8855491124144743727206) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9740205143287027277830) (lf 1008892087498440732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368229) (lf 963856087936090140) (lf 1368229) (lf 1368229)) (node (lf 7449747535) (lf 1116998268757737530) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 3422724115) (lf 9328754760) (lf 3422724115) (lf 3422724115)) (node (lf 1369155862660481040) (lf 810742496564248620) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16577716439) (lf 1080969471202066496) (lf 16577716439) (lf 16577716439)) (node (lf 3293449) (lf 6051252713483388846100) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 702645108646051864) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 9150638997438796218412) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772459235) (lf 1117015860944044108) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 90170691190816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 8486529178191163850776) (lf 2886000675) (lf 2886000675)) (node (lf 125357547602052) (lf 8633941017687197483062) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076833871) (lf 1103503963624030216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000833945388945089052676) (lf 94563637493767) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 85767544700956) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 8456339514) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 81373255860236) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029715) (lf 123154631229516) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686353) (lf 94563100737580) (lf 16174686353) (lf 16174686353)) (node (lf 16644833432) (lf 1080969472141819968) (lf 16644833432) (lf 16644833432)) (node (lf 3227925) (lf 7231916391796985692180) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 8412490000317058220056) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 98961684119604) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789637) (lf 136347898544204) (lf 15369789637) (lf 15369789637)) (node (lf 3473729) (lf 8781559994178788212768) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8855211860285916020764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 1116992771199696950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 16443064362) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1026919677798285319) (lf 1695889) (lf 1695889)) (node (lf 130304007577771) (lf 1008892084881096732) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353681) (lf 1053967664244621370) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941693) (lf 6051252709085342334988) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190661) (lf 123151745449995) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 864785694911365164) (lf 12282388627) (lf 12282388627)) (node (lf 1567305452520833052) (lf 131948912214088) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3211553) (lf 7010456384819777716246) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 819738698957897752) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 98961684234292) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 125352782102612) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 114360350015526) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 810733698323546123) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 819740897981153308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246211) (lf 1026920779055136822) (lf 15772246211) (lf 15772246211)) (node (lf 974899) (lf 1103496271203270726) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 5637619723) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 1053947873035092032) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 107761535320076) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279848181766) (lf 1117015861950873696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098981675319459988) (lf 1026915279752036396) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321425) (lf 123151745450060) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 7453340372176197894166) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 864774696976515096) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620096835744) (lf 1026919677798547508) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 136355549855972) (lf 8634103170363527299168) (lf 136355549855972) (lf 136355549855972)) (node (lf 3195229) (lf 108863462883376) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 548869) (lf 3441003) (lf 130855440597066) (lf 548869)) (node (lf 123708011454617) (lf 83571340050456) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505150531) (lf 1026920777309962294) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906726061) (lf 1117019159881777254) (lf 15906726061) (lf 15906726061))) (node (node (lf 684626317392527492) (lf 1053928084040663068) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620745) (lf 1080949679992553500) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 123151745351738) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 104462731952136) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570256915) (lf 9328820296) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 9150395803058917769260) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577650839) (lf 8486511185782886891584) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 10805780631) (lf 702645110390882328) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814563866) (lf 1116987274044571692) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 1080989262411497548) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 93469226123296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8855473066865280729112) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 100060658991158) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503584177088541540430) (lf 1103478675795738646) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 6346382602072256233604) (lf 1053936877918584843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 1035913683047874588) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 126450682986554) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 5903633720499123699724) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 126450682920971) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 1035922479140782124) (lf 3691421747) (lf 3691421747)) (node (lf 14161633435) (lf 123151745384520) (lf 14161633435) (lf 14161633435)) (node (lf 3227927) (lf 111060607123476) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 774702707247513624) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 1116991671687921716) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074083391570215076) (lf 1117010363385823316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 96768029491236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 100064618266635) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 810733698726395932) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1026920777310175286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 1103512762401538096) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695879) (lf 100064886947894) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1080949679992766492) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 1080990361923141690) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640382) (lf 7010483400919983849484) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810733705035423890) (lf 125353654517844) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 169328347856932) (lf 94566456295468) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418639) (lf 1035951066443415624) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 7453205264187376533526) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 7896026202248525037592) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 98964502806580) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 126452293746772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 7305793449980110340134) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 85765799510023) (lf 188423) (lf 188423)) (node (lf 1324114368157466630) (lf 819740899725983772) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388921869) (lf 1053942376819408950) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 81372987424776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 131950724382778) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8855473069064303984668) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1008911876090331200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 130851279847436) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 1117018061242564708) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 1116987273641623596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025113761) (lf 131948912214092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 6125039693076896153626) (lf 3391789) (lf 3391789))) (node (node (lf 35736342732825) (lf 8855301930079440338968) (lf 35736342732825) (lf 35736342732825)) (node (lf 5570601027) (lf 1116991671688134708) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 1035951068054077536) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3318163) (lf 107764890763326) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 7305793463174249873470) (lf 548875)) (node (lf 1008911880453062808) (lf 1053925882802634776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55531042054213) (lf 1116992771199549494) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080994218402152620) (lf 1117024657439916144) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 614411) (lf 85770362912779) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 864776895999770652) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448519) (lf 8456306746) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 114358336749576) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 128649974579207) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 819749695013699628) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 8634103152771341254720) (lf 16711950551) (lf 16711950551)) (node (lf 3162383) (lf 90169885884436) (lf 3162383) (lf 3162383))) (node (node (lf 10268876937) (lf 8855139800492854706200) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 819754093328646196) (lf 12953559213) (lf 12953559213)) (node (lf 8634112179769926238370) (lf 1080990361923141708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 108862389141536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 100064014434358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994831) (lf 1103496267982045206) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907278172292) (lf 98960878764039) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131661) (lf 1008892084881031196) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 8456405050) (lf 62128917192777) (lf 62128917192777)) (node (lf 3080313) (lf 8781325796003048243212) (lf 3080313) (lf 3080313))) (node (node (lf 83417800140907063963435012) (lf 131950455947340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 94566456180780) (lf 3959873587) (lf 3959873587)) (node (lf 14094516378) (lf 131948912148552) (lf 14094516378) (lf 14094516378)) (node (lf 3408153) (lf 7305793440084505690132) (lf 3408153) (lf 3408153))) (node (node (lf 1946329101) (lf 810731500911099928) (lf 1946329101) (lf 1946329101)) (node (lf 11732696719070832541726) (lf 864790090139303988) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 61029808136231) (lf 1053965465221333076) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 114360215797796) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 810731505138958360) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 810733700471226396) (lf 11611185285) (lf 11611185285)) (node (lf 1477220814650114056) (lf 1116992771199762486) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194289) (lf 16443326538) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 8412679153700431380508) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1117021358502264890) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 8781370831999322030092) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 131948912214027) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 1026915279751970860) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101321423) (lf 1053968763756265544) (lf 15101321423) (lf 15101321423)) (node (lf 3309861) (lf 96767089967126) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 864774695634288664) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1026919677798481972) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711999717) (lf 1117024657037197396) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 107763548586026) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 8486322014807327686684) (lf 12282290339) (lf 12282290339)) (node (lf 5436448837) (lf 105558217064506) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 82472499068936) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 105558753935367) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1053928083168247836) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 1080969471202000960) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198214) (lf 1080992562758418538) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 8855446056262632734764) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345375905) (lf 1026938369496236108) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 7305631313796454940698) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 1008889885857742872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1026919679543509044) (lf 13624713411) (lf 13624713411)) (node (lf 130307900334283) (lf 1080987064327864416) (lf 130307900334283) (lf 130307900334283)) (node (lf 3391845) (lf 122058542137406) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8412679151501408124952) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 864791189650931766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929871) (lf 1103489669972656136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 94561892663303) (lf 1663115) (lf 1663115)) (node (lf 10994736873683535806474) (lf 8855301932278463594524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14966972619) (lf 126450682921018) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 7305766411889671651336) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 8456306699) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8855256905078282829868) (lf 132504104607917) (lf 132504104607917)) (node (lf 16644833494) (lf 9150620994035402981440) (lf 16644833494) (lf 16644833494)) (node (lf 3293455) (lf 7674593213570546450452) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 6715389545532692463640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 819754096684089396) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 1117021358502264908) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 130852622024736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 774704902915325980) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1026920777310109750) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855513644349823500462) (lf 16443015204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9961593097067841011718) (lf 98961684070407) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1351106279510458380) (lf 1080949679992700956) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901283135817486237712) (lf 1080987063388209210) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190675) (lf 8456339467) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 794653) (lf 123151745450056) (lf 794653) (lf 794653)) (node (lf 3277083) (lf 8191246162823429537812) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 8486313005409049673752) (lf 103914386186389) (lf 103914386186389)) (node (lf 12886466734) (lf 8855301945472603127860) (lf 12886466734) (lf 12886466734)) (node (lf 16040911075) (lf 1035953265466703956) (lf 16040911075) (lf 16040911075)) (node (lf 3457353) (lf 104464745218086) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8486313007608072929308) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 963870384271835190) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 1103489673596534846) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731785) (lf 105557411708935) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 8486511165991677591580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761491) (lf 136347898544186) (lf 1761491) (lf 1761491)) (node (lf 17248821441) (lf 93467883945996) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 1008923973604081750) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574692) (lf 1116987273641558060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843297) (lf 128651317035080) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 111060741341206) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 1026904284635545624) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151792) (lf 1116991671688069172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2040039) (lf 8855464093750886432854) (lf 2040039) (lf 2040039)) (node (lf 3359063) (lf 7231979454286396899370) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 85767544340487) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 864776894657544220) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1026926274868150330) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7010483398720960593928) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 105561572507659) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 810742494819418156) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038163) (lf 1008911876090396736) (lf 14967038163) (lf 14967038163)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 136348771008632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161174) (lf 9150611975841031946284) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181475939) (lf 1026943867054456908) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 111061009776666) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972785569808) (lf 1080947480969412632) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161600707) (lf 1080962875072053300) (lf 14161600707) (lf 14161600707)) (node (lf 131407411765419) (lf 8855491123045232099428) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539301) (lf 114362363281476) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 122059079008326) (lf 90117)) (node (lf 123705863938193) (lf 1035911484024651800) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 100061195747382) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 9150639029324633423974) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731907717) (lf 1008892087766876188) (lf 9731907717) (lf 9731907717)) (node (lf 11879637129) (lf 1008892084880883740) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 105561572507706) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 5570207763) (lf 5637734407) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333661712) (lf 8412526040109193527340) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14967038103) (lf 1116998268757901376) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 6272613642368306118676) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1053936879261270060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 123153758814284) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 91270202834976) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8634103130781108699160) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 8855301946572114755638) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324303) (lf 16442818572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 94563637493771) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 963856087936204828) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 117653516222522) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 125351037075463) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 94563637608492) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967005387) (lf 1116998269160849472) (lf 14967005387) (lf 14967005387)) (node (lf 3277077) (lf 104463537258516) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236565) (lf 8633850929201975492632) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 1026919677798334516) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 1026938369496236116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 8781587015776552484896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 9150359765465805717532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 100064014467126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856716849) (lf 16443113520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 1116991672963498036) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 1026906483659014172) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430990) (lf 1080989262411497530) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753864851644) (lf 6125039685380314759180) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 99516339626117) (lf 123154631229524) (lf 99516339626117) (lf 99516339626117)) (node (lf 819754100241744018) (lf 94563100852268) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826911) (lf 136347495596104) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321))) (node (node (lf 103914386137229) (lf 7084369463003828371480) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 1008905279020531764) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 1053968763756265556) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 122056931524646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 810733704162213916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 8855473083357955145782) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811091) (lf 1103503968053215306) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 9328820282) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8634103132980131954716) (lf 12819243183) (lf 12819243183)) (node (lf 5704933445) (lf 105561572573248) (lf 5704933445) (lf 5704933445)) (node (lf 3219847) (lf 108861046964236) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 123154363039840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1035922479140995116) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 125351037141068) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 7674701301061115166742) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 8265006119719660945432) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1035926877187506228) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 1026943868799320160) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 114361021104176) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548871) (lf 3457387) (lf 122059750096976) (lf 548871)) (node (lf 123708011454609) (lf 963853888913047576) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 1035927976698921014) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177957) (lf 9150666053121420951658) (lf 16175177957) (lf 16175177957))) (node (node (lf 106507) (lf 1080949679992307723) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 1116978477548388380) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 126450682888250) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 107761266884616) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 117653516124167) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 810742499382820908) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 8855446067257749012544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 10268893321) (lf 7895909108658213191704) (lf 10268893321) (lf 10268893321)) (node (lf 1414162721943142426) (lf 819754092120686644) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 1117018059967332428) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 96767761055776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1035911485635477528) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 100061195862070) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192090855) (lf 16442900502) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702640716170477700) (lf 1080958477897957420) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 1080949679992668188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750395977) (lf 128649974677562) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 6124994649384040972300) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801155093) (lf 128649974611979) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 1053936877918699564) (lf 3959857203) (lf 3959857203)) (node (lf 14899888330) (lf 125351037075528) (lf 14899888330) (lf 14899888330)) (node (lf 3277079) (lf 114359142055956) (lf 3277079) (lf 3277079))) (node (node (lf 1946378261) (lf 6715425574329711493144) (lf 1946378261) (lf 1946378261)) (node (lf 69823216705591) (lf 98964502691892) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 117656200593492) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 104464611000356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 117656804573195) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 7084360458003596869660) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 1035927976699134006) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723467824) (lf 16443228222) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 1116978477548601372) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 1117019159478976570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563509310) (lf 7305631306099873546252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810731505810817156) (lf 126450682986507) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856916) (lf 94563637755948) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418591) (lf 123153758814280) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195173) (lf 7674566193072293806102) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 8412535036313332006936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 98961684267060) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 1080992560946430036) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 7674728331454972461094) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 85765799510027) (lf 319495) (lf 319495)) (node (lf 1324114369164140550) (lf 7896026204447548293148) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5167996997) (lf 1080963974583681078) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 136348770959418) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1035913684658733084) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1026926274868248640) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7231979437793722482700) (lf 3318163) (lf 3318163))) (node (node (lf 819738705199775878) (lf 1053968765970890854) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512780695877238806) (lf 94566456393772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821457) (lf 136347495596108) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 6272613645666841002010) (lf 3440941) (lf 3440941))) (node (node (lf 35736342700049) (lf 864774699795087384) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033746499) (lf 98964502904884) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 8855491120846208843872) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342687) (lf 108864402407486) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 7674728344649111994430) (lf 286739)) (node (lf 1008911880453062800) (lf 1080947480969510936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042086981) (lf 100064014319670) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 1103464381204840456) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 85771236130844) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 5637767226) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 122054918258696) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 136348502523976) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 819749695282135084) (lf 11879686289) (lf 11879686289)) (node (lf 15101255833) (lf 8855464081656258527296) (lf 15101255833) (lf 15101255833)) (node (lf 3211535) (lf 7010501419716539875348) (lf 3211535) (lf 3211535))) (node (node (lf 10805780617) (lf 9150287705672744402968) (lf 10805780617) (lf 10805780617)) (node (lf 12953559197) (lf 819754093865517108) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1117019159478976588) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 111061412429856) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 774704901707366428) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 100061195894838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 1103478676466827296) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 139275) (lf 98961147199495) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 1026906483658948636) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 1035945568885194810) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 5903651734897633214476) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 136347495530503) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 864785691287486508) (lf 3691405347) (lf 3691405347)) (node (lf 122059885199514) (lf 136347495530568) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162395) (lf 7674728321559367811092) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 810731501447970840) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 8265006135112823734324) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 1080987063388209236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260743) (lf 7231979450987862016036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 83571944030232) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 7896017197248293535772) (lf 15369347237) (lf 15369347237)) (node (lf 1477224663142137864) (lf 100064014532662) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177937) (lf 16443375696) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731789) (lf 1053942377691824182) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8486466129995403804700) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 128651317035066) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 90169349013516) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830433718291) (lf 136347495596043) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995733) (lf 1035922479140929580) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025162959) (lf 1080990361923141704) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 104463671476246) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 83567984459800) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1035926877187440692) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 131949851967572) (lf 1892581) (lf 1892581)) (node (lf 3342675) (lf 108863060230186) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1368199) (lf 85771235688476) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 8633895967397272535068) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 105558753935418) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7674521149379438624776) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 105562445086784) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1080949680932519964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672278) (lf 1116998268757835840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 7231799298206673846292) (lf 3482023) (lf 3482023))) (node (node (lf 963870385950048390) (lf 1117021359777448042) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 1008900882987483180) (lf 135802505322647) (lf 135802505322647)) (node (lf 1153045214564843680) (lf 1035945568885194828) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260721) (lf 7674566195271317061658) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820312) (lf 1026904284635660312) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14161584323) (lf 8855473082258443518004) (lf 14161584323) (lf 14161584323)) (node (lf 130307900137643) (lf 8634112179761805312100) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424613) (lf 130854635290686) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 8486466127796380549144) (lf 2885984291) (lf 2885984291)) (node (lf 15302435010) (lf 7896071254737473241142) (lf 15302435010) (lf 15302435010)) (node (lf 69826572574823) (lf 1103490769484300296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 94562832187399) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 9150449837458353291292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714443) (lf 128649974612026) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7674701293364533772296) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 5637767175) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 819749698637578284) (lf 132503030833297) (lf 132503030833297)) (node (lf 15034138776) (lf 1035933475868033088) (lf 15034138776) (lf 15034138776)) (node (lf 3326223) (lf 6494019607249497178132) (lf 3326223) (lf 3326223))) (node (node (lf 10404098780955983101962) (lf 774702703892070424) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864795044384964764) (lf 864790088797077556) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603336999258325028) (lf 128651317035084) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 7231979448788838760480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 55528357404677) (lf 774704903452196892) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023044291) (lf 1035927976699068470) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080995317913600174) (lf 1103489671851704356) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187979) (lf 98961684070411) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 1116978477548535836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 1117015860944044090) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105533) (lf 84671790792716) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626131) (lf 117653516222475) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 8486367059599694495788) (lf 12148170915) (lf 12148170915)) (node (lf 696397) (lf 125351037141064) (lf 696397) (lf 696397)) (node (lf 3293467) (lf 5903651740395191353366) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186381) (lf 8855247886883911794712) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550638) (lf 9150449850652492824628) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007367) (lf 1053967664244621396) (lf 15504007367) (lf 15504007367)) (node (lf 3490121) (lf 107763280150566) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 1026904284635267079) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893198019) (lf 8855446061760190873654) (lf 13893198019) (lf 13893198019)) (node (lf 141303419117745) (lf 1103490773510832196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473609) (lf 5100748807) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8855446047466539712540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 105558217130048) (lf 14430134467) (lf 14430134467)) (node (lf 1157561459784024256) (lf 7674611223571009454092) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319574676) (lf 94566456328236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338081) (lf 131949851967560) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 114359276273686) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 1053925882802421784) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151776) (lf 98964502839348) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974501) (lf 1026938371241181270) (lf 1974501) (lf 1974501)) (node (lf 3408215) (lf 8781505956480817807402) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 85767544340491) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 85766739279900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1035933474257109050) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7674566185375712411656) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 5100863495) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 7084360466799689891884) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 1026926274868314176) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 6272586620770541846548) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 6346382606463792283672) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 1026915281496997932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806339) (lf 1035951066443415628) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 114359544709146) (lf 3424565) (lf 3424565))) (node (node (lf 88521223381137) (lf 83571340017688) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 1116991672091082804) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690250) (lf 1053967665586847844) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3359079) (lf 122058944790596) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 130855172161606) (lf 155653)) (node (lf 123708011454621) (lf 1080947480969445400) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692867) (lf 963870381587251254) (lf 46734143692867) (lf 46734143692867)) (node (lf 16175177963) (lf 1053968765098475622) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268778629) (lf 1026906486276390940) (lf 10268778629) (lf 10268778629)) (node (lf 1450151) (lf 1026906483658801180) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 5100863546) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 7674593206973476683784) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 9060384840) (lf 1812127763) (lf 1812127763)) (node (lf 1369155863667154960) (lf 8486313016404165951532) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16577650887) (lf 105561572671552) (lf 16577650887) (lf 16577650887)) (node (lf 3178765) (lf 87970862596116) (lf 3178765) (lf 3178765))) (node (node (lf 10268893333) (lf 702645109585575960) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629418) (lf 9150666019036560490540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 1035953265466703948) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7010510433512864399392) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8855464059666025971736) (lf 12013838499) (lf 12013838499)) (node (lf 15302434948) (lf 9150449851752004452406) (lf 15302434948) (lf 15302434948)) (node (lf 13503521126143666995278) (lf 16442884116) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 95118293082253) (lf 94567328809004) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 1008892084880998428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434573) (lf 123151745450042) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 125353386082380) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 963864884029112364) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967005339) (lf 5637767240) (lf 14967005339) (lf 14967005339)) (node (lf 3162391) (lf 107762072190996) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 8855211858086892765208) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 1035926877187293236) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 1035945568885194836) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 774704906270769180) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575865442438) (lf 963870381587464246) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 202317723713616) (lf 1103489672657010736) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695883) (lf 864791188308672519) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1035913683047972892) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751184) (lf 125352782102586) (lf 123159329751184) (lf 123159329751184)) (node (lf 69826438225983) (lf 6272613637970259607564) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6641530511650192507012) (lf 125351037140999) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 94563637723180) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 8456405064) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 87970996813846) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 819738700165857304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 1026919677798449204) (lf 175926223028256) (lf 175926223028256)) (node (lf 15503777959) (lf 1080990361923141716) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 130853024677926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 819740897712504839) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 819740898920677404) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1035927978309894198) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1103503968455868496) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 123154631229498) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8855464061865049227292) (lf 16040468655) (lf 16040468655)) (node (lf 5704933397) (lf 105558754033728) (lf 5704933397) (lf 5704933397)) (node (lf 3227907) (lf 111060070252556) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 1080989262411497483) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 1053936877918912556) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321377) (lf 126450682986572) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 8191246163922941165590) (lf 3260715) (lf 3260715))) (node (node (lf 35736342749209) (lf 8412580072309605793816) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 1053941275965423668) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 8634112177562782056544) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 130853695766576) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 130855843250256) (lf 155659)) (node (lf 864779649611399312) (lf 1026904284635758616) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 46734412161093) (lf 1053942375476838454) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 1080992561886003306) (lf 16175177901) (lf 16175177901))) (node (node (lf 221195) (lf 1080949681804935196) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 864776895194464284) (lf 1351817) (lf 1351817)) (node (lf 7449862223) (lf 131948912115770) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 108860778528776) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 123154362794056) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 819749694074175532) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 1008911878103760960) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 6272631656766815633428) (lf 3293453) (lf 3293453))) (node (node (lf 88520954912905) (lf 8412417942723020161048) (lf 88520954912905) (lf 88520954912905)) (node (lf 11584834533905444192282) (lf 7084369478396991160372) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772442819) (lf 125352782102604) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 104464342564896) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1080947481909264408) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1035927976699035702) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090831) (lf 1103489670912180246) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 1116987274916986924) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 85770363273244) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 131948912214074) (lf 62127843418185) (lf 62127843418185)) (node (lf 25233924214) (lf 7010438364923710062604) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801187861) (lf 128652189450316) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1080958476085575724) (lf 3557187619) (lf 3557187619)) (node (lf 14899888282) (lf 126450682921032) (lf 14899888282) (lf 14899888282)) (node (lf 3293463) (lf 122055723565076) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 810731499703140376) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672799) (lf 864790089333997620) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029808365639) (lf 1026943867054456916) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162439) (lf 107763145932836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 810733699665920028) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 1053942375477051446) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194349) (lf 16443277380) (lf 16175194349) (lf 16175194349))) (node (node (lf 927837190414745734) (lf 1008906381418037302) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 103915728511117) (lf 85770363371548) (lf 103915728511117) (lf 103915728511117)) (node (lf 131956429430928) (lf 126452293746746) (lf 131956429430928) (lf 131956429430928)) (node (lf 1720444884026638398) (lf 7453205258689818394636) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 810733704834072708) (lf 128649974677515) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 963864884029259820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913153249393488019486) (lf 1117018059967332424) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 91269531746326) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413179532) (lf 8855256894083166552088) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 963869282075770932) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 1117021358502264916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 7674737338654227218470) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 85771235573788) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 8264961085922410414108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1116992771602710582) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 105557948629003) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 8855491083462813499420) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1035933474257207360) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 7674728317161321299980) (lf 3326211) (lf 3326211))) (node (node (lf 963853893275631750) (lf 1080990361923141639) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841255) (lf 8412679162496524402732) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101206689) (lf 8456405068) (lf 15101206689) (lf 15101206689)) (node (lf 3178801) (lf 87971265249306) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293657) (lf 83567984574488) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570650179) (lf 8412679166894570913844) (lf 5570650179) (lf 5570650179)) (node (lf 1630361895557480490) (lf 1053965466563592288) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3514795) (lf 111063425695806) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 7674737351848366751806) (lf 548883)) (node (lf 1008911880453030032) (lf 1116976278525345816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530505150469) (lf 864791188845625398) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856929895) (lf 1103478674856214536) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 819749693805658119) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8412580074508629049372) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 123151745384506) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 130851011411976) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 8456306695) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 819749695819005996) (lf 16174686381) (lf 16174686381)) (node (lf 16711868569) (lf 1026926276613275712) (lf 16711868569) (lf 16711868569)) (node (lf 3244303) (lf 7674584206371291693076) (lf 3244303) (lf 3244303))) (node (node (lf 720660063086346376) (lf 702645113209454616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 8412535051706494795828) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542276) (lf 126452293746764) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277119) (lf 114359947362336) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 7084324429206577840156) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768226848774) (lf 963870381587398710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317913796814) (lf 16442982432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 253969) (lf 98961147199499) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1035913683047907356) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 117656200593466) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105593) (lf 6051225687487578062860) (lf 2105593) (lf 2105593))) (node (node (lf 83418980840616371454885892) (lf 136347495530507) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691405331) (lf 864785691555921964) (lf 3691405331) (lf 3691405331)) (node (lf 794709) (lf 8456339528) (lf 794709) (lf 794709)) (node (lf 3195163) (lf 8191237155624174780436) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 7896017195049270280216) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550638) (lf 8412580087702768582708) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 1117015860944044116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 93469628776486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 83567984181259) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 8264952078723155656732) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 8412679167994082541622) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 16443490398) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1080963973643681799) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 8855401011470265925660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1117024657037197370) (lf 5839151123) (lf 5839151123)) (node (lf 17248952545) (lf 91268860657676) (lf 17248952545) (lf 17248952545))) (node (node (lf 47830836387863) (lf 136348770959444) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 1053936877918847020) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038159) (lf 126452293746760) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 107762206408726) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 83568521330712) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1053941275965358132) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712081639) (lf 136347898544212) (lf 16712081639) (lf 16712081639)) (node (lf 3391829) (lf 114360618450986) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 85767007469579) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 8855256896282189807644) (lf 12282355879) (lf 12282355879)) (node (lf 5436448781) (lf 963875879145439290) (lf 5436448781) (lf 5436448781)) (node (lf 2023635) (lf 84671522357256) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1008911878707740736) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 1116978477951549468) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 105561572606016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 128652189614186) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 8634103141776224976940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1859683) (lf 1080981565829988428) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 91269800181786) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 1035911484024619032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1035926878798266420) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962059) (lf 8855473108646722584676) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457381) (lf 108864805060676) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 8855401009271242670104) (lf 3422855203) (lf 3422855203)) (node (lf 13222035588) (lf 8412580088802280210486) (lf 13222035588) (lf 13222035588)) (node (lf 69826572574799) (lf 1103492968507588616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 94567328710700) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 864776898818342940) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 131948912148538) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 6051198665889813790732) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 5637767179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 864785690750566444) (lf 12953460881) (lf 12953460881)) (node (lf 16644751512) (lf 8855491103254022799424) (lf 16644751512) (lf 16644751512)) (node (lf 3178773) (lf 93468420816916) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 774702704428941336) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 98960878813236) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 1117024657037197388) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408193) (lf 7305766425083811184672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 7895981168451274506268) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 1053942375476985910) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317645164718) (lf 1103490771363348516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 98965375320116) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 85770363306012) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 123153758814266) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657349) (lf 117657073008724) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 8633941012189639344172) (lf 12148170899) (lf 12148170899)) (node (lf 696349) (lf 126450682986568) (lf 696349) (lf 696349)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 9150395792063801491480) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819284142) (lf 864790092957876276) (lf 12819284142) (lf 12819284142)) (node (lf 16577847527) (lf 1080989262411497556) (lf 16577847527) (lf 16577847527)) (node (lf 3162443) (lf 108862791794726) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9150395794262824747036) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509461699) (lf 8634103147273783115830) (lf 129206509461699) (lf 129206509461699)) (node (lf 9445818464107209818288) (lf 1103496271069052996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957257) (lf 5100748811) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 9150593952646429409308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 105558754000960) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 96766418878476) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 1035951068658057312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 963864884029325356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 136347898544200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 122055857782806) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 83571339903000) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 963869282075836468) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2040037) (lf 1035945570495938646) (lf 2040037) (lf 2040037)) (node (lf 3490135) (lf 104465416306736) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 85771235786780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 85767007715356) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 1053947873035026490) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 90169080578056) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 9060319304) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 810742495758942252) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134423) (lf 1035933474257272896) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 84672327663636) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 6641530511643681980440) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220062870) (lf 8634112148975479734316) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7181492323) (lf 1053965465221333068) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 130852219371546) (lf 3473717) (lf 3473717))) (node (node (lf 106113677893785) (lf 83568521478168) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161633475) (lf 864791188308705334) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458690218) (lf 1080989263351119972) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408231) (lf 130855037943876) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 114362765934666) (lf 286725)) (node (lf 106113677861009) (lf 1116976278525280280) (lf 106113677861009) (lf 106113677861009)) (node (lf 55530236715075) (lf 1008906378532044854) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726117) (lf 9150666050922397696102) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268844169) (lf 1035913685531148316) (lf 10268844169) (lf 10268844169)) (node (lf 1368201) (lf 1053928081825677340) (lf 1368201) (lf 1368201)) (node (lf 7449731147) (lf 5637734458) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 96766150443016) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 5637734411) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 8855247897879028072492) (lf 11879702701) (lf 11879702701)) (node (lf 14430036119) (lf 963875881829974080) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 702645109854011416) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629402) (lf 1080958477025542188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 1053967664244621388) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 7674593220167616217120) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1026904286380720152) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 864791192469504054) (lf 1630279) (lf 1630279)) (node (lf 13503584177088541573198) (lf 1103489670777962516) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 95118293049477) (lf 1008900883859898412) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053937981860438154) (lf 1026906483658915868) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843434569) (lf 125351037141050) (lf 62127843434569) (lf 62127843434569)) (node (lf 1117028512710705334) (lf 5682272791614206427148) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29139004497941) (lf 125351037075467) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 1026915279751823404) (lf 1466419) (lf 1466419)) (node (lf 14966939803) (lf 117653516157000) (lf 14966939803) (lf 14966939803)) (node (lf 3211543) (lf 108861583835156) (lf 3211543) (lf 3211543))) (node (node (lf 2214830107) (lf 9150359763266782461976) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956087) (lf 1080962874132086836) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 1080981565829988436) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 93469494558756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 83571943604235) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 6715425576528734748700) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1008906378532257846) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713584) (lf 1103496269726875696) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433735) (lf 864791188308672523) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 1053928081825890332) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422773392) (lf 1053968763756265530) (lf 131955422773392) (lf 131955422773392)) (node (lf 1720444884563640414) (lf 87970325725196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 702645114753925252) (lf 125351037141003) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 29140480991253) (lf 1035922479140896812) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701855) (lf 1035945568885194824) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 7010483406417541988374) (lf 3326241) (lf 3326241))) (node (node (lf 846764701413228692) (lf 819738700702728216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 1035926877187407924) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127008828350631) (lf 1117019159478976596) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 7231979452087373643814) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 819740903416971292) (lf 73735) (lf 73735)) (node (lf 1324087979878400006) (lf 819740899189112860) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5436448843) (lf 8855491097756464660534) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 76974940848136) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 131948912001031) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1026906485403975708) (lf 11745452199) (lf 11745452199)) (node (lf 5704818709) (lf 963875879145537600) (lf 5704818709) (lf 5704818709)) (node (lf 3260675) (lf 114358605185036) (lf 3260675) (lf 3260675))) (node (node (lf 118209782161559) (lf 1080989264223535204) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 1080958476085788716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490641) (lf 128649974677580) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 6051252716781923729434) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293663) (lf 8633941001194523066392) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 1080962874132299828) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 8855473106447699329120) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 7231979457584931782704) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 130856782774366) (lf 286731)) (node (lf 1008894837687255184) (lf 1035911484024717336) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55530505183301) (lf 1080963973643714614) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 1117021358905032810) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 864776895462899740) (lf 1450121) (lf 1450121)) (node (lf 14027448523) (lf 136347495497786) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 111059801817096) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 125353386082376) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 7084369473998944649260) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 8486529200181396406336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 6493992585651732906004) (lf 3326221) (lf 3326221))) (node (node (lf 10805780629) (lf 8486204919017992585240) (lf 10805780629) (lf 10805780629)) (node (lf 12953559221) (lf 819754093060210740) (lf 12953559221) (lf 12953559221)) (node (lf 15772442787) (lf 1053968763756265548) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 107762877497376) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 6641602571436743295004) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 1053942375476953142) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090799) (lf 1103490770423824406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907479523466) (lf 94566456066055) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 85767544733724) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 136347495596090) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 7305586270103599759372) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801122309) (lf 131948912148487) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1116987273641410604) (lf 3557187603) (lf 3557187603)) (node (lf 14899822746) (lf 128649974612040) (lf 14899822746) (lf 14899822746)) (node (lf 3326231) (lf 130851816718356) (lf 3326231) (lf 3326231))) (node (node (lf 2214830101) (lf 810731500642664472) (lf 2214830101) (lf 2214830101)) (node (lf 11732417495893935570974) (lf 864790089602433076) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808365607) (lf 1035951066443415636) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 108862657576996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 702645114081869848) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 810733699934355484) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142154308) (lf 1080963973643927606) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194321) (lf 16443293766) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 1026920777309929479) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1080992560946430010) (lf 1728595) (lf 1728595)) (node (lf 17249018097) (lf 7674566187574735667212) (lf 17249018097) (lf 17249018097))) (node (node (lf 810733705035423876) (lf 128652189450324) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 169328347742228) (lf 1008900880974053420) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321431) (lf 125352782102600) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 93468555034646) (lf 3260709) (lf 3260709))) (node (node (lf 2214846491) (lf 819738703521300504) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1008905279020564532) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128805) (lf 128651317035092) (lf 16175128805) (lf 16175128805)) (node (lf 3293521) (lf 96768432144426) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122439) (lf 864776894657298439) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 8412535038512355262492) (lf 11745419427) (lf 11745419427)) (node (lf 5167996941) (lf 105557948629050) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 105558217064459) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 9150638988642703196188) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1053947873035124800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 1080992560946429963) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821409) (lf 1008923970718318668) (lf 17248821409) (lf 17248821409)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569))) (node (node (lf 87045020344130017658339344) (lf 83568521445400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 8855464075059188760628) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245347) (lf 9150666047623862812768) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375461) (lf 114361960628286) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 8781587035567761784900) (lf 548899)) (node (lf 1335331) (lf 83571340115992) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 864791189114060854) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826572574827) (lf 16442785800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 819749699509993516) (lf 1400971) (lf 1400971)) (node (lf 10994520700901422022666) (lf 8633941003393546321948) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893198023) (lf 125351037075514) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7231979435594699227144) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 9060728904) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8633895976193365557292) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950489) (lf 8634112159970596012096) (lf 16711950489) (lf 16711950489)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8855256909476329340980) (lf 12685058205) (lf 12685058205)) (node (lf 195719848542244) (lf 1080992560946430028) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309887) (lf 122056528871456) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 774704902646890524) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 1008906378532192310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796782) (lf 1103489671583268896) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 98965375254580) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 1053928081825824796) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 1026943867054456890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105589) (lf 6125012663782550487052) (lf 2105589) (lf 2105589))) (node (node (lf 86321931657363) (lf 136348770959436) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840787) (lf 864785692092792876) (lf 3959840787) (lf 3959840787)) (node (lf 794701) (lf 117653516222536) (lf 794701) (lf 794701)) (node (lf 3244315) (lf 7674737328758622568468) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 8412526029114077249560) (lf 86322065875085) (lf 86322065875085)) (node (lf 12886466742) (lf 8486367063997741006900) (lf 12886466742) (lf 12886466742)) (node (lf 13208400238163494748198) (lf 123153758814292) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342663) (lf 96768163708966) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 83572212531224) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 8412526031313100505116) (lf 15369412773) (lf 15369412773)) (node (lf 12175202411205714526218) (lf 8855401025763917086774) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17248952529) (lf 16443621486) (lf 17248952529) (lf 17248952529))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 8412724189696705167388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12470386349580669698066) (lf 131949851967546) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 17248952513) (lf 7453232280287582666764) (lf 17248952513) (lf 17248952513))) (node (node (lf 47832447000599) (lf 8456405003) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 1080958476085723180) (lf 103915996881045) (lf 103915996881045)) (node (lf 123160269340878) (lf 1080992560946430024) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227943) (lf 108861718052886) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 963853888912834584) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 1080962874132234292) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1974503) (lf 1008923972731666518) (lf 1974503) (lf 1974503)) (node (lf 3490133) (lf 130853293113386) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 85771235721244) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 819740902544556060) (lf 15503581351) (lf 15503581351)) (node (lf 12248998395249496195084) (lf 1008911876090232890) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 87970057289736) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1035933474257108999) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 6715425585324827770924) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248573974) (lf 963875879145603136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 1117024658312331376) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161190) (lf 8855464070661142249516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6913040483) (lf 1117010363385823308) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 108861986488346) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 1053925882802536472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 9150639001836842729524) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962027) (lf 1035953267077333092) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506533) (lf 111063828348996) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 963853891597418520) (lf 6644080675) (lf 6644080675)) (node (lf 125357547602052) (lf 8486367065097252634678) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324327) (lf 1103496267042521096) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 94563100622859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 85767007830044) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 136347495530554) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 9328820300) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 94562832302124) (lf 16174817457) (lf 16174817457)) (node (lf 136354475983000) (lf 1053947874377547840) (lf 136354475983000) (lf 136354475983000)) (node (lf 3195157) (lf 96766955749396) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 7895981166252251250712) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244535) (lf 98961147248692) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676963) (lf 131949851967564) (lf 15906676963) (lf 15906676963)) (node (lf 3440961) (lf 8781505950983259668512) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8412490002516081475612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963883583311200390) (lf 1080963973643862070) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1076488969238724782) (lf 16443031590) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433745) (lf 1008905281637974068) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 963856087936303132) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 1035953265466703930) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007229) (lf 7305604284502109274124) (lf 2007229) (lf 2007229))) (node (node (lf 99516339658901) (lf 123154362794068) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 630813) (lf 128649974677576) (lf 630813) (lf 630813)) (node (lf 3178785) (lf 84672461881366) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 810731504266543128) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 98961147363380) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1117018059967332436) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 111061815083046) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 810733698323546119) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 810733703289798684) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 8855464076158700388406) (lf 15772278987) (lf 15772278987)) (node (lf 974947) (lf 1103512763743715396) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 5637619719) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 1008892086894460956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1008911876090298432) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 104463000387596) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546404981246148614) (lf 1080987064931844192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 1008900880974118956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223393) (lf 117653516222540) (lf 6510223393) (lf 6510223393)) (node (lf 3162411) (lf 130851950936086) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 864774696171208728) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231053472) (lf 1008905279020630068) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2040049) (lf 1080981566769725526) (lf 2040049) (lf 2040049)) (node (lf 3178845) (lf 107763951239216) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143286557491204) (lf 963856091493089308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 85767544586268) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1080969471201902650) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 91268592222216) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 5100863499) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 810742496027377708) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14967038151) (lf 1053947873035190336) (lf 14967038151) (lf 14967038151)) (node (lf 3260681) (lf 7010456383720266088468) (lf 3260681) (lf 3260681))) (node (node (lf 1261025489527685128) (lf 6715317487938654404632) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 8855491092258906521644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1080987063388209228) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 7231979445490303877146) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938201) (lf 1008889885857775640) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 100060390441014) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458493610) (lf 1117018060370149476) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424615) (lf 111063962566726) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p36538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e2898088a3430ab48cfc04f01ca43aa8adc06b22b5467607b84930199466e88580a2a3330c2c066430d861a0332391c80f0e45465e22591958c8612e28c9c3c103dd46463d686f88ddf019c04886ef22f943c687880b8a31f1ebc3dfc8370f7d463607980cca1e702e4879815ca3170dc41de51898c8642ca8c3cc9b1942187c64c5185889a12da8c1c3c115191cb61b2872ca30300ec051517d88f6019c1f5917ca2ff019c8bec44b086545ee3e384b8a2f315b4262471181721c4441a86f900f945de033817b02b91c6e38d80b8a2c715748b151758dfa1f2a8b9c711017142ee85d8268903f20e440f8668a2e30fbc20e516b80ce45aa3b8c6fd0ee145be2ac84c4a2db0364040c067010145ae01f8078a1ff019c87350d187820c12396c0670e5a1fa43ad82670026001c868472d80ce1c0439690fea1e343c41354795901e1e528b4c2e30779456e08281d7011e0e0c1b2819922b61ca439b50db803202e486d86e08ecf1fa43b3516780e2140c0b6516583b202348b247a9904e1ea23dbc7990f6d45961d781990f2e1fa439d510ba21602e2389c713017143761c180b921ba066281dc0b9207612da8b1c0b9097a40ee81d8710a2c344bc0f7515f80ce034404f807b22bb1bf4384515b820a056a14bc383052d456617183b8a2af023c14b515587460f0a8a9c83f0f1720e43c55151901e1d928a7c7d10f321c3a8a6c7670fd21c3288cc09301d20b2488c514b905a1e7a375c6eb0fa145263f486e8905b20bc41647198e3202e23eac8390fa9451e0bb834aa28b0cac1a5479b87861e263cd8788a28709f41bb5141a1320d2289fc6930a8a1b2a89ec32b069144ee3449120a2730cc41d58386907720f441d909e8e3f1c7c41b86fa8def0cac1c386f70f1144de24a80cca20f0394883513581da0832899c2990172436c3b0475f906a1d7a898c8270ead44be3a186fd904e1bf288ec06b223944b60bd81eea25701a405c90f302c544a641e8788a24f0abc881512585d20ee2891c34922434264356511f8ec243e4180418d80a2063288ec03d00f11c1e41b8706a16742cc18040ad812602b288dd0250fdd431633490c50fdd446602c80a8a207023c035822122060a6488bc755222b20dc3b050f1a1e21d5a889c20507c144460498059015b03ac056510f80d6440a886c1cf034a02e4050910b8e2220d4382510981aa0ad418051078126013c05450ed8c2e2baa3a9c04f00a2072a377c7b70dd702e4377871a8dbf1d4c3ad86df0dd61be43da90ec8e2b1c5405c50eda1da01f23d8c8270f6144163ad87e90f69440e1108268a2030ab405650ff80f200140ad50fd813e0bfc87dc70721f320dc3b750f78132123c06650f5a1e602e2877d0ef01711ca64138728a1e71ca4878c8270e2943be38b905d02b51dd63758774a1db002421950eb812602b2392c8350e491b8e03486e2a1d301a401f80d902f6439e03c90b1817242c437c50e5901e1ce2832d06505fd438e04980aaa1c3075c0ad50df906a1d4a39ac8370e691eb641a87aca1bb1cd486dc8370e25436617190d7879e0ee286ac73f03e1434e1de82e307c11b8e08280b90e261b8c39a819a8eb3042c0b5472b8e56203c3ac50d182b601e4867c725106a1be2866c1ef0262432e3a090c9906e1c7a863c04f208d431641e881ca173025c85c50c38dd61d6a860c2050ae542fe41f88079072201a85ec0e103dd42ee3ad80b90dd61c6285cc2e9054d42de1108266a16b0bfc859c0b90eda42c641a8710a15f0a2c1f050ad817e0ef240cc8430c8e1bce3798818a157150c2b950a984ae41a2814c68920511e1e17883b88deb1bd43c35085a10a1e22853d08d214b1bdc41d50a382ce0dea850c68b0d55427e34486caa0ff41fc3c4509d8656426e357834b213320ac3bcc8390ef1425634290948de320b4378879f07851f663ec86f78dee20a435750978d2e10b4278509586720d6a849c3b90196155a848c6890d5d423e82a80368f371bdc3cd508d8d2a1b2a845c3c506d242263cd8781907a1e023bdc77b078a1bc43cf50879076421641e8776a1070ca41a5508182ae0da25b7cb6f0a6e2d42410c8210cd141fe41e8828a0fb1bc43c28368a0f720f43ec5079a0ea19fa191c82f0ef50c3e191830f019941de32686c2a0eb00c40198590a0e71a6c0ab84f2a0e30ba4151506f85fa07ac1e447a7883200643d388350db913363638645107620f440944c389860304266506d8d2a0e9c1b3506b803e00cc20e42c384460b0c15150698d0a0e3c1ac50678302042c0a250658ea620d43b6506387221b0a830c07508821a8421f418d80de03b40c68088a0bf1ecc82ec80f0e55416e22090598b76170c33f5057818a032401b5055844a089c33f505380ea125c21f504780de03d4823505181da061c106504f89420332826c47b0975412e0768187041d4126076806f208f064c0445045831e1482821c1812083042c0a3503f8ad2124c265503d81e60c9281dc8350f8d40e6172863c8ae315c436145678ace1b0a81bc491099540d603780f10111093612f824d006d40ce1c986c2a06308a4151502f8d5a165c816c82b0fe320e43f8502b8cfa19d413c837aa0531ab436490279052409641e883aa0471a3c35750218d5e19841a4501f85f2192a80ec331073e0e1280dc22905ce09ea80cc2f9056d) (ReplayFast.packedGroup 6 0x49fe11182a4a4fb02440479276a4f720b4404527986220f6293bc5790bd949d617483bca4e7024424387eca4e3024c07380cca4df0fbc21f526d81d649ae02d90e2a4d31c1c3d75267886649968c8807ca4c7161c2fd526187821c643ab83aea4bf035423680470145497602084490866496e8c8807aa4b3155492bc4d90a554956089819ea4a7412c0c3924b02d9494606080bf23a2161c31d5203813e480c0f8524f8232067a926c1dd06ca056a925c4d90a9e14aa924c50302e5491e08681b3033d491606b804708e6028a8fdc60723f5490e0cf811b0a55447e157821b223d490602d90eaa377163c8dd523f8b2219fa91ec3fb07f219fa86ec08f21b948ee0a39239872e0d6291bc36501fa42dc395815aa46b443420e523387aa0f4c361523189221102917c2cf21d548b619c8358a45711fc3f6522980ae43aa913c03b089a11cc03d9225a2ba0282844d0890785488e1478e8ea443006c87150d58e4a435290fd0c3216d196e03880cc8cab196c32a86c2a43b15dc2cd521b81a200ec03c52198196131290bc38303b2066290ac3990c1a0b728cec2e323391d3610d82990e9a0902909c147029e043c1ac52118c7a18ec907c5870c0148361f28430a41718b40665209821605ca3efc6f30fbd481e0b68033087d48160f880a124071c1c3a05201a21a10828ffc4a123a147f61b9836f0cfd413e178904ea3f7160430051f9813e04c48fbc7210e1147d63028600a3e744bc0f851f18b4e46028f7c49d087d475e8eb8130a3db02848f5c53703e147a61958384a3cf11cc050517180be45c28f2c491087d478e1a487790f3a0f0a8f0c15d20ba1b9a8eed1db23b9477e24884c4a3bb039c26351db8cae194c36151d9817e0ee2168c2d305a21b0a8ebc7250e3947563f690d4a2f71fb48bd51d38276091c01b4405880a04ca8e8c2f10c79189e3f38626a39f140c0b851cd82661c8c373450b8a16208a8e5d05504c1472637e807ca38f127c8e2c3ef0881470e1f48594a383032c1da42d98c120b5a16ac2d90d820b5288fd11f053146fe3e384b6a34b016407382d123370704054519781ce43aa3eec031022a0d6c13046698fba19a28c2c6fd00f146061f78420a2ff015c05851778c120b6a8b9c0f5041d433e8678078a2bf1e8c1e2510d87ea0fcc33f510583b61fb2880c079219e438287ec7810eed1d363a687629073035402282b5107143c607a84c4a1d303540228219056a099c3aa90df0e0e1db404f82ff03420efc82840ab80ae02aa85dc16d06fb1a941bb437586ea19dc1be5065a2020c0282dc26b220a10ca41ec06b20c91b8e0ed86e29073022c87e48378116469241ac08b233520be03590ba904f01ac87846f78d1e1bda412c0d32219208e03a905a9043038c8cb46ef89061bba36fc06d0dbd20760e890e8852f023c14b481b81ba4612408c08b22bd203e0e89176901b11f48bf480b8116460203ec06700f901e6033807880ff019c03f407b80ce01ea0ccc08d0331099e03582668147022c0514299811e0a620cdc08d033510ce0368432813f022c04f445981221162218c06d086110de0368436886b01b421a426d80d609b2135c06b04d5058e034816282bb01a40ae415f80d2057a0b0c06902c1056e034815a88af024422b40a18116028214dc08f0535201641788208fff20bc3ff4785905e1e123f9c82f0fe51f1641c87c48ed320e43b446e5904e1b923a6c8270e991c8641387208fdb20d48b946dd906a1b723dec83510191e9641a87bc8f471e943d147918f4a1e423bfc7a50efd1f763f687dc8faf1fb43eb47bb8fda1eea400c81b10151fee40d88008f73206c3dc47f590361fd23e9c83d0fa51fae41e88048f3320f43fd44d78f32135a3f4c7990fd51f463cc87d08f571e643d547e78fd220423a8c7e90ea11f8640787e68e8b203c3a246ed906e1bb2370c8370dc11d2e41b874a8cd3209433447df904619a23e9c81d0cd115063ef85408ddb1f842a044d78fa6135a00cc6ed00311ba637480188dcf1b9c00c46e58dca0062370c6e100311b7636e8018a2c303640339160a16f01ac85b50e1820a01a48705071812e41c2161c097058540de0789036a07f03d481f40b1812602c21aec68506b90d7e342835e88c70264231427b80e609ea155c09705550a8e04b82a2854b025c15242a7812e0a9a818c09720610aa604b82a8888301d4220417180e205c20b9c07102e502a604980a8815f024c057416f80e205ba0b6c07102d916a634185a886b71a141ad43618d0a0d821acc68506b1067e04a819e888701d4221444580ea111221fc075087d414e1fb9052a37b0154824501b80e6406a055c1bd015545868b080788eb301c40c08758a377163401b51b9821605ae038816aa36f015c871511d81b644728dac39105ad43e6038818702d51d8687c8760a367013c07290e28157024c07380aaa363169c20f5101812644028d7c56d099546b62b2820ea2a3155c3cbc4d90a611ce68a887388f2703d426347578fd21e5a1d8c3b107bf1d5c413879287af0f7c35d83d68f871e643e151ab8e0a1cce41a8732a0cb42dc14a9064a293022c06a82b5008a027a3adc01922921d6a044c06f011146a60b2811ca34f015481a51a5856a035485a518981c64622134c06b04d1434606f90d0a34701bc8d147178ada083a05cc7170171)) (q (ReplayFast.packedGroup 6 0x462a9a8c0f3079e1594109534f81fe06a40cd534d808a086c15986e50ec60a629a5c0d50e2945361c182b126960664002801322994d2e39d90e50ece1c2c14b8007013d4d2603481df0e314d1e26d92b387fe19fa0c0c18102d94a0e94186b0a55706e40a75229995a14ec64e520f893617d41ff8462a0c71fac3bb49b7936e418c4c6812b1585418e093812d141926de4db8a5702522f827a7c82b0fe21652776c6a50cfd3b6e36c90629d4f10444acc5790b29255626c852b256a143a4a7c40f0b29250e36081c92452071a49ec5792566179a472c6150afa179a471c3a70789235e04c8097241d22961ec889785ea191a444cffd1d2a112480248839cfe3eec2248fbc90ff3ed47df85e51f8921f63f9881690e715e42cb87f9a5561fe2433c867013921b604980970c1e097416e48678126025c188824f05a9215e1278360813b027442b88e5124221b429e88e290af14d447144238c3e3d7a04ec8671106248404e842310ba14f445244238a222484998842310fe215c4448295012e145c42781571e9d215e288887f013200bc00e809723f6221428b887d109e21cc210815708223d52211c897124200ac00e8517028e4cc40618099012a14bc1de85651d4d0276441892110ce215c456888f0132025c49b809d11ae0a544b991fb12d224dc0618093005e00744aa8423077a25e420983ab1dd5235e04980971db1234e15a8ed891074cac44189590a6a24f2466c4ad0c8922f604c80950a5d220e44184eb0726024c04a81c903fa146a453c64f0995225e061802d0bb209ea441c883114e14d44524883818a02ec04c8093005e007404b84c5083a220c43e8943123e242404e84ab1db63bb414a840f129d220e29a853d1105219e466885711ae225c49088670da6031406180990056007404b8095249614bc29883bd0cf2145c7cd814711a60f6c360860090ef08241f0485790ae22f443b93470a7e247a9a3c857117a14f443b5073a04a1b2243bc87d0a7621da45ec921128614ec45e48578a72215a464c2392279215e4648099012a4d1c993853510ae408c995852f0a6220a449e8543099e41ec839494f929e47ec4a453478a6a21f2993c093012a4c9a9a2c6010c06181431e53438c261b229a0cf051dfa0694750533f90561de48a24ebd8256426a753c9751d7a0e0c753533d8b2e4cee3fa877ca6730e44049809706323bea99bc329024e0d2a999c093012a072a490c3930126025449048cd919a232629a88c89e07121c314c6290fce1c62777c32322793a7678081a51d393b161d590289d4f024c04a8ea71d793a7e41587792279234e4ba829501860ef44698ebc92eb025c4ba8e9f034a06a47814e9f92ea024c04b8e9f03463b12490c205039122f64908535123d214677788bd10a204b442b48bd8252049c45e4eef909e218c095887c9d6f1a6c8404ea79d6e0d947778f3b035a3a9a2dcc5b90cfd3be61ca93329d6f024c04a8f691df206b475b4f6b8de6191277dc60d05b53ae6400878e92eb024c04b80951d723dac0d68efa91a7234c1d58974a66b15e42cb5333849e0b7275ec093012a3a8e7518ebca66300ac99581729e0f1a3c9984ea39d463c1c0d48ec8a0fb41f44204ebd9d7a3dba997d32f06d14cc61b486af265f1bd4419529d8d0a4a72996c2210db94cae04c80950f2d4ca601d807b22ba202a993c39303fa0722992c093012a07fc0e452c3812602540e44805900a210277fc39125853af677f81ad1d793a8e0d181a51d454c8e116822f0cfd4c860478718a63f02b41cc90e29f3715942ab4f7f9f3606947bf531d812212143f6531b83c21c5298cc14106c14c5e2f182a4a62b1a4436453139e5611347925311893e1112987c659261b124426342bd85c20af4985c22305454c267c88fe11fd64c1e17183cf076940864169020a60b014c044483b907620a2981c579205d4c062ce902da05a1ab2492c5790b35243e48788fd08222492487c413081a243a97fc64725fb1bcc41852fba506408a92dd25b08614be62ec8440a5ef00ec97ac46901414536158914ca5e701740a552f18e0a027a8a6c09f229a455a2e4c5c904f54bbe17183b4a5db461438452eba2ba027a974c09705d20332973c0db00f143ce03490f2a5cb018401b52e38b121a8c33f476185fe1d848ab52e184360abc14c52dfa1f60c0296ec64306094b6e28392d9822605ca96bc4ff25ab127422252b5892e4ad287ac1d121ea0582969c339072e0d6a968c2cf259f03a487552cd86461e7a7edc2950c2e3f6a853c3ab214d4b2e2509038a59315dc2cb52c78b6a4b163cc87ee8fbf1f7c32352c386220f82960c13f06b54afe1278358a57b1b4c36152bb89b214b20a7c10d033d05260a7801f02914ae630b86c8a56f181436152b587ee1102959c59525631fcc40444258d9e1b0a20dc41b00461092957c05b255b0fc420e52ab8efe0d22954c67b0b510e261d183888573022c04782b8a54f059c952c6a50a1d4a8e3528378a5431b54361529f86520e9c1b4529d871e1b0a94dc33906b94a661c7835aa52f1e341919144a52b1a940b38378a527150c29645eb8c2e17aa948c5810bf54a3e10283daa51b1b5c18f83e0a5171b5c36152898b0a160c01b52878122023c2f552858d5e4a0e8a583c49297080c06642b985f20ae2494c9290a76252a940c32b0715) (q (ReplayFast.packedGroup 6 0x20c435846578a9a1fa4397439b889611249d480c9017a01d4038939b1eaa0e6c262817b0ada3e3a1cdc39b089611249d48161019202f403a807127363d54263884b0cb23f7a1cdc44b08924ea40b080c9017a01d427586570736144c262939a8caf122406480bd00e201947138f331de64dbc263865703be15b432c8f151e123c84752817b01163ce21cdc44b08924ea47fc895f019202f41cd46eb8dd612ea9d5c21904cd4e960da90e2a73f0a5480e53838c3616ca890c61b074e4c52832c6770a1d212e244806503be13bc4258f3981b61fb487986f9000a01e279bc221105d3cd611c834f1e334cec2ce472d83ba1cb241dc83b21211dbe3a5876e9e2b02f400d931f015a3bd630686c29ce702f400d90649cd71a3c49fd12121052136014801b0d0610820b0c16100de213449f895d8ac23a4a49fc84d127e2574223806f12c700a400d841d1d15257e012801b0d0a052a4aec84d00de3a424adc4eb0a3922fe03788be927f01bc42688bf80ea3a32426c161117e2132498c653098d22fe224844d080601d445f8561200522fe03a939a909b0584426856100ea00a400d841d27123fe2440cf9508963e42426d3a91ff50e6e73993ac84873fe42b08ffa82c3090c0b0890d12c20e6c426895d0d161aac41587790faa24c42248521127e13a429e866711020d2c09f88be926305844868961109a257434586ab105240941cd807300de39fc2d886c712c521361cd8161121a25844268243019202f403a807300e201bc0328029003624c44ad93a11ce214648228521084213ac3508e7702ea173c2d084cb12be173474884b50c2611f487a902912c5256e1cd8931019202f40378e8b088e4e7c74849318052006c9d5844b019202f403a85d709964e6a1cdd3a900ea01bc74693891261090e121807507363cdc9d48e6a873701d41218f390ac2058412184a3019202f426585db0bae256c4ae890d12c21a2c35588310f72113c208893e84874e94121936f08963caa121d3a50892389c225816100e601c4014801b1e6a158477a8f191e6615942b18f0b01b207449b291b12706108478a86c30b2600fc10c916b0df61bfc3a58745048609040f881f7068a0ab40d083bf07354eb68ed84c6a757174c2104f359e6a4ea6014801b08394e9e35587d310514e960378e68a7471ecc3d8905d0e2a00340ae41618ab205829d0c07300de39fa0b0c0c9017a0584262806f10a63a42412c08d10494e7e2eb84caa73b1de41a74e278052006c34184211c4d3da60e88f68a73300ec873416190a6032405e8161098a3caa0b0c161031e4e620b0c90d02c205d42904f719eaa05ec7c7416182c23dc29cdd00126a311247fc416190a601cc0388029004a006c01384eb126211249b78e5320163f047ad8f951ff2140427c80d903a210848d885930b423ec40b0867ea36300a400d91b0a0cb070c0544931819202f403a84c52001214e486807500e601c40378029004a006c01384b31262393c7468fbd1eae400c9c488531e4e148428c9045084205d4275850109f23e442c985a10b4e074433f8faf02c300fc8b582190df21bec392874b02c2090c1b183450685214e03a893100de3a3480180711eae01cc7de84ab096612c4486811f02f203f49cd86f90df61c0439287070eea49347f5939d1dc64194429819526a206d47bb81d702ba13ac28c4853926201bc03a8e8d00e23d5c0bc8852a0cb01d405e801b20ca3f829cec06f00ea3a3401e80270142202c0d081ad055a3e4483893511fa60ac47f0539b80de01d4746803d00e23d5c0bc8078a44302f491051f7835a47da7b8c90d0a313afe75f8f7103523b2a75fc1ad03463afa28fc90d0a3d4e664868520a72f15e47a786b0a72b1a2436350f586ca43d29c7c219105d24c6258938f095624c29c9c3a3213d4e3e223844b00de4e3c745539187d6115a9c7c0290036176c210538b8ef20d229b0c5770b294cfe99f86b0a4cf08e42ce51f7814247dc099490f8c0a118a486c90f121a01d403780290036499c74693612711499e03780290036112c223938a802f4e247464007802e001c93350978afa425a9c6c39106320f829c5d3611d15214e25588529e6301bc7454e6d889a05e47aa4e6b80ea39ac225844d1e6139ae03a806f1cda111c735537780e201bc9bb5389889611347fa53878df21eb42185385a4d202829c1c0290036169421053818c1e1b0a8f1c32923c549761f2925ca6ff1fe4964537d8ee20c029bdc6910c3613329bbc72b26ee39a4038806f26f305dc738537780e21cac0378e769ce7009400d8147072e052a395c72b02f605f4778472b9e0a05e47a2416384da1cac0b14e6f9ce605dc737537582f23d6a9b9c17b1f2d4dc610a8393041d4dbe064936d817a13129b5c0bd042a083c1c980c923b6132a9b4c3c326cf1e8c422536582f605f477a471f8e3e01e29b1c60f04ba4aa69548358921b241429a890c921f032405e80290036177c265890f26c31774210490f80de3a4403a90011ff2112448285dd121d425e34b8669212d229e06480bd114d4d7e37f87b3089610c4004807a8dbf1b7c134508b83ae0764845535d8a0e062c0b651ab81ae076c0d491e723564d3a9adc21904d14d6625b91c9a3921f2a9abc04f01ca02223d4c47b08ca115c20c87a90f814d5624f8440a6a7161c301518b85da) (ReplayFast.packedGroup 6 0xe7441d517b81c645ea212c68108494e3636a8572a7070c5c16f52bd8d024af2958d281210a44f22f6d2b10bd94dde30a8dc8a6eb10b42d9536f8c2e03229b6c31105bd355e4988d56a6d7185c81445eb8bd6185c9b1c80110861b22813d02720454d7e4169090a6b3082428e534d8c364c529a5c31910b14c8693d90a0a63f10449804aa784a60b7a482c01b12090b9e2168aa6845308a417382aaa637185c7625153875644e48a986c8a62f2fcc30f8bf8a61f0bac31d530981ba4d62975c08b2699429e34a90a6a407034c90151d384aa474a86ec1d921b91f7608587dc818f034c06352e78d224e0a96ec0dd26bd1ea61f387a8a58f022c9a552c181c64b72955c06b263548de0ee92369043120441046ef81ba1bba037c09300dd3a960228ea4a3cf035c8f3529181ee4c3a917c2e32319489e06b9226902300ec408485388f6214a799c0431e65477636b938ca363044c9ae519b872e4b022e4c2ef0b9145e61d3908ca14b03ac98f503181d648ba405c0d110153f4630392909f170ba4161486d872a21b27b2c13f25a53d3e17390309e7301641304f318bae1102003c5b1000d3c86046808f25013c2617580cc9de7127427f926e9daf0bd41ee4e27916a14ec45d4a3f81ce466a4b1d27b0d5d258633e837a8dbf126c17585f90c71001e00386de92bf1a5c34686931c1125764988d550c2a3562498c61b0c2e3542424c03b109101be03780e5209d23d60c59356919701440858183028d22fe51c8a3f082628ea2c5c58b006d032634480c8914f0fbc8f248598dae1972429c3e708ca115a426c5bf26a9212606892eb00f1211e1ca93628f7b0e6436a8ef48c6f00f497346358c6a032c31b451f8c361b2442087850ffe0d9c33285b4886f15dc964861b258d0f1e02a80888487083c76d820c82c31a2c2bb8f4f0d59056e337866b0a1d032685286c6818f010c49840bd8eaa099a03ac1af03e101ce0e880df21e501968ab87672641009604580911dad006e0b0811f004a4ddc037801b00e20194738844b1c4e4dd2032c161004a05e49d4806f1c2e058408f802526ee05d400d8f31088e3a442b6936a804b01bc01280651d22006c223896280cb01bc038802500e639fc00d8161023e4ea474583e5018e1cbc82e87b702b6065473b884700ca15844af8e9280cb01bc0388e7103a2006c06480bd00ea019426588a70cb22224743848b01be02e20adc01b00de3a2c1f280711ce201cc73f80c900ea15b44538889091616c421b84eb09de3e6c74940c7819202f48bc806f004a05840388e7101fa047c0ca8e7703a20574275851f00de01c40128e710036058408f819510b213bc4ae4025804a036406d80d10036112c22480c71fc63f7c76e884d1f15031e06480bd018e196426340c780ea006c22593a9273500960b0803d00f24ea4012402984c20a42013c1df09de0572012c6f90e4a006c225844902c201c47fc8f5501fa00942b682431f1e13bc4074025803611240398fbb08963fe438087750df21ef486f80c9018e02f403a806f004e132c45386410cb222247ef848b0b620c048878625055a4c5c7e8401b819202f403a88bf004a006c9c491792001006e0b0807100ea3d5c45f8179004a00f4713900101ba3bcc45f816100e201d47ab817901fa0094713900101ba006c2b2900303be11fc424839d03c61c940ad8363261201d4039806f00ca009c17a87ed011e022c7e98ee305220b14838401b917e058403880751eae05e407e83c72006077c429815d09d600a400d84210bba1462429c8bf00ea058401280711eae05e4713900101ba417437f916b23623eba424c07100ea3d5c0398fbd00ca0dd47f58365109243ba1e3c075004a01c47ab8e27200201cc7de8543121a214c4b08f09078e0e741b2837511950f1e03a8fe103c63fac1e788f5078e452c3584f0980e601bc17a91b10521213642680c9017a006c98f91dc9d7f0be41e4402580ea3e4401288bf01b2058401e807500e23afc7908f091ead3c862ac8f389d7f3d94790402582c20684012819f034201d405e801b21c63afa784c1d11e111f6634687d909e148860e880d91e1146ae0dd819e9ecb46ac0e8807100ea07547b2856126dd46ae06480bd098a22fc0b0817d01b200f48d591f7a30a1d0a8d5c559117e05840be80d900ea00940f881a12356067c75f51f38ad61b0a8d5c1a124413ce62ae88529e6706b406980a09e2b1c8439b4e73809646aa498c1ad24090e6e02180d323ed058606480bd02c213141cd93a900ea01bc7468e8b088e3a420b0c16107364ea403a806f1d1a3a2c73b84470ada3a420b0c93107364ea40b0807500de075470b8e691d1a3a2c244844707ca3a444af8f331cce3c5473981c3072a4eba799c0650116034c38d495f80de01d474680711ce213bc24480c9018e1edc21b85ab0b62257c74a4f158ad61b0c35c80c9017a3c54263495f8c9e18f2498d3a10737257c020839b02c201d403889311e663ce42ac856d0ad647cc06c81d51e4e3d5c72786c326da4ebc1ca92ab1ce63c247bb81a51dc54ebe012801b02994db603880751eae03640d08f08a3e701d47c84f3981924db4799c95f089a0e6c790c07520013c260bd91f300f124c64af844d2752032405e807512624e6a779c6f900f13a9615a80a29c4f15b49b7495f87364ea403a8ff49097)))) (q (q (ReplayFast.packedGroup 6 0xe9c602510182f24402a88c3a3070927761cf89dcaa1f31cc1d58c18aa1b0e9c1d18c10aa171e1442055098d3e53f2a83c10f022219faa82c0c1042953f61a08376a10b44f41d19084980f0cac1948c069d3f3a7c84846518b021824300849b0732094c16b865129f9540e1d1934caa03138429654ff8d163772a7ec39905ae174c81c54fb8c123b6a56ec23915b953e630b94f7874e40a2a7ac7f112b1536601594d89e333c641a454f38af2253aa78c6890d1a377aa77c6890d1e31aaa76d2d9038d53ae0759240a9d30b8414843bb817e0eeaa73c3ef088553962bc85e6a9c751c43554ed7a6d652341ce8ed6a9c30c8461954df84724efe9df866510955376a648358a9b70e9c1e1534789b64d1c2004c478826311a5f2c0bf21d52f565ea853b17c9536600e814b26654dd630a93748977453c25d54d78a763672a6ac28106f5534e17c9368a6cf4d9c36454d1a2be4f3a623c4111a6530de623853b186d459607f9164a99f1b5c18783e0a99b14d429b8c32a82f1a8433f858b8b12162a425c84b0b2d249636b94168ff31fe449254cb85f2407c2af83c8a993091c12a8036a04f409c8bc54c78a6a14dc6b654c5887a1732851c6a52145530e26d92e2a96b52d46d654c18a6a526aa5fd14f096d52f63d2870490971fd442554bb84aa0d7a9d3c68f274d52e624384569baf1a5434d8dd6a96f104c2088d30a96b14ec6bc5073a0e6204aa0ac3a70c2e50526f4c0b90fc215326f3cde71bd237c2a59c32902560d2aa58c5351b9d526611c94988fef065c0e347bb8f761fdaa57d11b266952b62088d6ca95708cc1ac54a98f3a3afa9b1d363294f15e42f454a58652528e11c8872a943524c1e1549fa59a0d2aa4ec0210062052aa4dc5371ac55266194937ea92f184436154958182155aa49c6f30f41524626d824ca91f136c33f548d8c2e515aa45c617279d351e3488d46a86b0be43234db7a86a36daa44c53b1afd37a630a8de8a90f186c3234db582560d3a4ffc12b13fd2f7e29a853717952f3e5ef853b179d36066c085350a6e35aa6c0cdb50a763602a42c49908c5520e29b8d66a8b3185ca2c548186520da28cbc6130a864e520e5c1c7232e072aa3fc6170c8951f60108035083934e669285371a7151ee17c86f0a8f31a5436454778afa187c2f4451f8d2a147aa3ac3290d1e0d9aa39c4990aad51c6344868f0d163192a37c16d06e951b62c282490b51518e24c9462a8d715f430a85e8a58702ec10a92c2a8d31614118546785f20f0aa32c2e10549432e09990cb03e1518e1f88462a8c31a2484d545f8c2e4e52a2ec28b0b51503e351940ea6d34da4364545b906212b47b5545985f2515e97f9090a8ab186c3225453893e10faa28d3cf074e4da2266c4b10d22186c2a284cca71708e4344938aa3c70be411c91e2a13342641a7538ba12240bc41586652715513e11c930124ce19843fc544d82d6143a89fc3a7227d512e02f841ea67b1a243458d948d5f15f43574adda67a0d3a55dd44b157614dc56e544b8a7e14e46c0544981be4e3aa23c3a720464f64414855b204a4232a22d4450a6e14e45594a93a88e33a429f8a92a88f14dc29c8a8ea88b35e429f8ad69b0751146c1853f15bd511629b85391579378e6f185371b19510ea218a55979e14fc52a54438a6e14e45274a5797a214fc52b50bf8c3e501485f9314a69718349a546f18de21ab2a20c3a723c550fe8168958a6434c84a02543da80a42fca1b4a958a7a2a52a1dc413082234baa1cc12b275150de30f86910d8d4e9e19493a6a86b14ec6c149bf825226faa19c53f169529465e5853f14a150c629d8abaa85f14ec5ac542d8a762adaa15c53d147150a629d8b50a84f14ec29e8a4ea84b151436354238a762f42a10c53b17a5507629d8bda8d5f10b4a0e86aea83f1e64414541d90621fec2d9541b8aee1a2c81754198afa187c9ba5417863e0f62a0ad369279d504e351837a8aff15fc4aa5411825626128a0c23906434504811430d86420c32a07c27906ed503629f8d62a81714ec55940b180b202c2a04c239280f0ca41a452b387fa4acaa02c57d0c3e179a558cab128062abc29b8ac0a80714e429f8d60956314ec29a853d1561500602c90e2a7ff2b2c29f8d6aa7fb339429f8a90a7f7123485953f9862a0b5a9fbc2f505ad4fd601190e28ef70e9c3bd53f381d6438a9f8c68d1a0d4fbe1ff8590a7db118c9f5c48f093619729f4c48f08c54f9e1fb849708c54f9630f9314a2bf457c42253e384a60b5a8a0c329228123e61e086c511f14f868a2834b065230229b6c39126d94ea69d486aea133426435853dfa6be1e329eec39125791fce40487f312b14f6e1cf92fa9227006c48953d9874e4bea9ebc0330046052a1a6c12b06520d329eac6810da21b0a9e9c4db006d4f4618a82dea79f1a541d386c8a79b15f434593a6a10b42148f453cb8746424483f91e88faf1f5c3fb53c9a27645124b1c68b12c623929e3d3b9278b4d7c42053c38c3640a29e0c0f509954efe8a086b08ef71dec84153bd90561ac29ddc807102a1912553c311154d4ee6348861b0d8d4ece9d98dcaa76f3cbc3218f2aa76b4c4c73453b38c36370a6a9c6170c3e354a6f3c6170c3e379a9d8c6170c3e37129d7c12d025626525f9c6170c3e2fca9d4d39d10554e8626e867e8bdb15e42f68ea6a737) (ReplayFast.packedGroup 6 0x40b4753564b87560cc41c256438c2e17a2b1bc761294d3db625096369d77590c7b68ebaac9314fc7525647821a0444296462b8c56498ab22c1c5214a071ab21c1ad1d755906342867eaa2719d4a89563f9a3631ec1d58c1e800f122c003563d81a201f2b1dc1d301c21c6ab1cc2eb0555571624884448f3740741cf879a9d773b1c0d18eba9edb06a47b64969ab8a192a461c969115a08e4461563785e218eab1ac1f50ee71d143b956338076027ab18c10502b958be082819aac5b0e4c0e4562ba6460a8a8fbd1f703f158a69919070ac4f1dc417f4f4183a63d02b12c0f7098d588e1f584830865588601d807aac3f045c0b9561d88aa14aab0ac01f2c29586e1988386960f2c1c8a28b2cac330dc41eb56178b4657fa3b0c21b055e1d82b0ac033083d584e01a80330686443285ac08f055e42d2b08c3990c124f52b07c11302d95836028814aac1703b410a55cf8c0e573a1b5c06900d60daab04c64510a65392b03d357052146d630691b4ac0b1ca437284d32aa5580e085816ea6fb036c9be807cac0307f41c9928c897311ec25c55ff80c20982afed507029557ee0958b4aabf314d45a54805aa4600dc09c835a87ff19e4296853107fe5212365c8050d95560e34295828fc715340cd87350fc557de30d8ec4914b186c964911b0fe20e7440a88a4abeb12b4207887d8c8a21f42ca55b3a05256cca2b55f3ab664ae2af8c617287e53942328644ab670e74ad9462da7d618b42fd55ef873a098c1bb55ed8ff6210aaf5c38f245957a61c795e784ae48b2af2c4610a55578e0f095dea2374d3488d92c8abc307f41eb55df81c611fc85a55b78af21fd440095b70b2d4eee9dd85e6abbb0184aab50fd8d2a43f283ec69520fa4232aedd2330419465607191948e23019c38855d9807a03fc0d180d92b17066cac5807aabaf120c1f58430abab03fc0e7819a87a30a9c151822f0bf50f361e883cd0d85574e07895d18ac23462987c5f9261d573e2c085fcab97572c3ce537381b601f2279c0fd09aa13ca7aecf5d26e63a4aae6c5f908c5572e3c595c986560e1aae3c5b1019144be06c81ef225e01eaae2d2fd0d59570e7de95c189de3f0aadfc67b0ce60deaadec32b0fa556ee73f85b11d1956e6198839f06cd56dea53823305260b5aadad0e305bd56ce17a83d88eb708643ad93aa954f0e4455344378d2210da96ec47d25b956c60bb95b0aa2b0e5ca8a50c18db24302a01c53d28053a9606a8ea48303042c0c050f580d643d2781c0911e0543be03490eea117073c845526183a64982371c08d0dc54e8e03493a2ab630744aa9525b889a010403d480f82f64b74225905d101e0054002925a862f548c8cd4309862e0c2406655af80be41ac0a355ad80a2022295fc395257d56ae07884c6987b313429d8c3ca99f0c3ca6786c10cb956a602f841cab4f0cf41ad55a58656049c84d4a7394e614fc61e55a385ca4632a4fd49f2a91568616f82dd06120aaa9c1c0a52705567e05f80c10c7556761d19368ab37025404c8530ab3305a41bd5597890a4e42a94d15b2a51454604a809922a222f2acac16506f5564e1c982052519453606a914cab230e8c5ce558f8cf619cc1bc558d84e208c2ac5c7350df556261c98205039927061d189c0ab0f49640664d399a7214d429d8d289b6b1de46da558587720de2a8ec1fb2a394bce0e681c9021a4bcaa9fc05f0295348e9959543006d31b66368d22a9ff136c200548f8d4a523a8d4c1372351257e4af94fe84bf097ca9f54c7872e07340e4813b298d560e19c92e2ab0314ec5f5557f852a0ada9bcc54f25751cae3958e7726f239a2831d0630bd155f6591957b8a762c82abccba10a762e7aabbc2af078555d65d895738a762ebaab8c2af23d14e8635093a0a98f025401b4fcfa3b208527d3c6bb0399234e7e788d31f4d36dea638db6aaaf0264aab556f872e04fc0fd81ccaadb0e9c1d18b0caad70e8c1c35569a2b63bb2ab3c4930aad559629a853719c954060ce9500aac70b841534eed89b23bb2ab0c2e105ca17f2aafc2e10545557614a83849f573f7476f82b51f55479e02391e6aab7088c1545559822605aaaabc3f1006d555606582a2aaa703f40ae555186320b7aaa7c2e9055555365fb8b08aa9705b41bd46518b021942a48c6832a8e1a0ca949490aa7f0e5ca9f5473a8e614c28b2c38322c918fe178863eaa5b54b45c4529f8d2a4a7a636ccd9073e31b2aa4c3a30789551e19c8eecaa8b11847e850bba1760dd2440c8811ced550e270819d2a86521429855438a5614b4231819d20ad43f6a0390fd253d4cbe344932f2121550614a9084aa7f0934a91953eaa1b1a8c8ad867e984b5434612553f82760d6aa9ec3a317fd54ee1cf8cd2aa7300f403d553799060a5468f5535a4920652a99cd03074632baa98c37b2a5f045c33f4bf797520a545fb552d9c1e0a5466c552baa36402aa94c6a52741549e300862f0545549609d8036aa470cec19e8036a2b70cfc8ad55218a1213f433f46518ca217f28adc341006d346624984c499973df47eb8fc51fe6456c7af4c818d8e1b343488ccb07463462612cc8107563092a8fd12506ed343667a85371a1954760c492e906e9546e80686c51fdd137635284dd068219faa8cccb1227a2faaa8bc16706e9545609f8360aa2719f41bb52a78a424a9c28c4c058746)) (q (ReplayFast.packedGroup 6 0x4e1abb4c1c900ae071abb3c27121455d9614a946aa7a704449e9400f801e0dd2a8bc2750766545a75cc5e91d720e12bb1c60927b95d860a78796a7e7015c9f9575fa47a110abaec6d5256d306e6028c1aaeb73a1c7f1844d1fbd5d660c896bca7a3183412893d0aeaf0e7c0f492faa10f501c84393cea41718bc905575588261652ba9c38f06c15d461c795eb00ba4252ba7c33902820d7294ac33925295d361498384a50707a4941574b8732071aba4c33921455286a508646ae8f0e54127922ca2870e3c19c95eb22860f62ba2c0330046051252dd745025204ac52d57459592049c5f357438132126406657418d721b041ec573f9eb63cac0bc8e90ae7b19d433e8378a51f1b641c9928eae770c641ec57398726067ab9bc5870b021782b9ac08b056242cab99c60d098d21f62bb887cae631854322572f8c1e16a2b96c6132b9d5cae06f90b28e73592c89c82990e72066ab94c3ab0662055c9975727a2720eac0cb9293a52620eab92c2952c95225e304966505ae184c44b54eda9da0652b91c67b0ce60ddab90c47f03c21fb2945c17502921caa4eec3932515274606f8714938327044ee83a707562742b27c1ad2c9d0f761c983dc801311fc06b846903361cf487287c30e16115c00480a0a4570384915571f871e4252b8ec05b2aad5c6e31a863d09361802b8cc041089a5b7ab8bc5bf26215c56283816ca393010422691c8ae27112cb6f571182ea05aaa67c6d7299d5c3e067807cae1b16042d4570b8b7e471442686390bc20fec30385a8ae1303d43278495235d5c1e1f7884cae0b06240b657038c120b7a98ec1d5263944de07b9136ae03156425b56ffa0ba1bfc03f56fd86ca099a2e5c507240d171e2e385cb0cfd458e0ea9162adf7120438a56f98b7e4b5a89bc2e5226d4e8e9d18430adef008c04456f58fa212dab79c44724195bc61fb884caddf4c8c155512b81ba1c42136c7d10e5d058e079865a802711ec1f38458801f0a0c1eb400d83ba01a41b2800d0e2a44ac898801304d90036006800f02c545ee321917aaa5f0454a97516388fe458ab76c64306015bae0d0819eadd3074c3f656e7811e1c52b72c4950ac2155ab71c18922cd4b9688692e4adc3007c82456df81ba01f2b6ec2af0601469e0c591a69e6f023c79b56db8b0e0ffab6cd2972b9158d61e081d32c695b5e16494eaadab159428745b98b7a16e2b69c399014a0732b4dc359212a01740a353418c1a0c54b4d4ebb9d764d02b68ccfb0746329ab1fd63f199a0e7c63256cf98c234541cf8cc4ad9b5b3460e83ab18f15b361d383a31811302eb1f83a70746302aab6c50509f619fa4f5c9eb161e2c741d58b4093d755b458d839f166127764e089dd13d527064e089ce98db309463656cba0463182896c0d92259265e4df8a1692f725ec4cb8a3b025628ba4cbc12702522c024bdc99d12f604b44cb4f719ee23a2a8e4c0dd239212e288fc0df223d5b2650096c782562f423a7c7230e9d4ca60689328ad8b015c0a645e588ca12e42f287c90f7e1162b61c05f029912e623284b8ad8315b429053afa1e64e8c52cc0150861263e4c78ac5025629624e0c9c1138526fe9d789bf14bd451e8a383c4ad7f454406656bd81e256b2a9ec3a72a79341e6298cb1073e341265accb518b20e7c68356bb968a14f451b4d279a6e14ec69356b98a7630a2b5bcd452d6b14ec69a4d4b9a9614dc69a4d478d26351a482d29d0726052247ec01b120a14ec47e56b38a7a14fc6b256b1827e4cca8fac099012e47d24bac2f90f3522ae0498095038a22344558974a0ff408c83f901c9df3024c04b8ef8954f183c55352158126025c90a56af9e563c4478f8f1d2d5b038c3b051778126025c8bb5151818a4542b55c093012e1ae435d82dc9e1f0acc1588f0ea6a7026404b93529df7024c04b8efaad5348442ff549f9f1a05ec7a94f6782f23c8a780c32b293d3a7674e8ef69d833b047b381a91e014d1614a88d2a4f303140618099012e4d124b8c1a503e123a61c89278915722ac4b8829511d15a9e1279514884b18342124a83ad4e2a0c29a8a7ead4f14e429e8ca4ad4b067c29856a38a6e14fc54156a1812e02648fd569f85ba5a7607490e2ad370e5412782d6a6cf0e8c9b3954882470cbc091834aad330e8cae59548ad2f15442b9569588262562b49c6830cda19ac34085e12d230a142e65683ad062fa2b47c0ed260926ae4d589c7025a25fab46c6830d025a2e13c85e0ad1317342f05687a6720272529cbdd0252294ab42c0fd03be0572b41c41317b15a060d093849c8f037406d8e4682bf03f40af567f843209b2b3ec665069146468c895d6acf703ac26bc48f098d00661f484d7003143168628594acf314fc4fe567788fa12dab3ac6832ce7106c7265671a32201fa9c2c0d72bae11a49c2566f84f60a42b36c1dd2aa559ae07982dea4b7037492d566988d24c22a4dc20925192b2e341841a94bb2b2c0958a5c941714dc6b249b5a93636b24c5c9b5131604b4505566786560a541c554afa95e4ae2b32c6092cc7161c2fe5661873e40741e193f785264fdab2fc2f52b6d597627f9052acb7053c298565981b645aab2bc6a90a415956076820eaa5354a401b55a38942568a3b7c0db043600fc15782ff0ede08fab29c55d03e9594603380db0171593e1e08838a19703f40e890caac9b) (q (ReplayFast.packedGroup 6 0x156c2899379032e15641cc84eb072a26f41bf81eb0afe29544cb85c72fd115fe09481270ef62faa0f5c97d03d65fa409585c715990dfe4de855b0a260e541cc937924aa065c2ac84eb06fe25f42bf81eb94be2924430885f07465f740f2d7b3205212340f281eb1bd115fe1ca83990ab64de40cb8513137a49541bf854f0d7e15fc3eacacd0a762af22bfd09128c2171c4158667064e0ca453f8a7b0faa13a453084110d4a3bb42bf8a8492fb26544be85c713010dfe9bc819706fe295429e8a170b8e275252ac53d13650dfe1bf877b0a7a2faa3bdc1e92f6614f45d0437f83d2153c26c853d0a7e35b484897b30ef651844198c03064e1e8c35292a5078a25541ce837e937b0e64bf7855b0a260e549bc92550a9e492c1c884d90d7e29544de86a5254a2554549867f0b0e4f9a4c9c99314ba04a40938be89527156c1cc924f26f126f60a483b7184a3c8c5498993942a264c09689bc95273c8c92a8f531f1a05e40cf96e11d112a0e29a8acc8ab7360cbfa855b07220e64549455b8ab60e641ca94428ab70e642ad85391505156e26c855b0a5a150cbee83992d463252541c537197629f22adc3992fde156c55d4a5595ea14f46ea455b87320e541c881971b062a0c549855b0b8e2952bfad7ef07322aea6c1c3991b055fce29b853f15b55fc61cf961a94ef0e8c1cf8a76afdf14441cc8ab0afdb409498a57eb9fde3f743218ff2a7bf493c83c819e95e32bc429e8dce8b8f4f7cbec437f8d7e171c1bf57e9afd229fc0958980afd304b409389d49f1b3c8c7c681771ea55f9e142822905a95f9610c96492df95f8e18383132d7d569634495a4afc3406c13d82ef2b9d5f7e0d19548afbb0e8c41d57db833e4de2b67c50324aa4aeab66d6cd2d9d5f661d195c8afaf14f454257d58cee19c433e96eeafa704540b957d18756423262cc68f0d1231624b8c1cf12e15e663489798af9f07b4bd955d9839e5762a12c693284944b60e8912caca3023cb28519589024652316c6050c595f360ed819aaa8700c4aa1538387264e0a8a6c1d922994e462419390af97119400957b58cda5ed2b79c47d2de55f261b8976eac2f0644ad64227844e585ab10c0d12c4146d618c91b4ac7b00ecb1e57c7830e582a987c49b261d57560d195d492bf1aa44af55518c1a5542315c6050c5532069ca8c80aa630d04a9855a187225682a93c6052a4d46262409188a4c3037c9305543803e550a3eec01f0fb9551e342954692bf1a244af555187225542be2c4912f1d195e32b95529e1317ec300849f1e115f0e073926aa74b039c9d2508f80ba423a4b8c0d312e158c60eb9630af8301ac8735633856258cabdfc3992abd5ef61119070af77016c1f8841eaf730bac2fc927eaf6f0fdc21f937923bd4b7e06a92df013d258633a89608c5307843628628802f005c80057b58ce619ecbaf57b3aa92452e8a59090af63128c32557af873e5e9abd6c393063a08041f057aba2660e12bd4c39908495e9e1988eb6a5ff4bfc35657a5894218ea3fbc11f0fed3f5e2238fd6a5e74bcc16f57a38c361a4483957a18c3641ca0aac1ff0ae5054e0aa815321b54e063419380af3f065c9bc573bab72440c80e4fd78aee16ca486c0df121938461c886d72e75382e11c937e9c0f3f5c77482b11fc9380e7018e070c3e382a701c6170c36380a704ce091c221854707549fa93e3a22bcecf991ebe05ec74a53998116019c0689398ac931d54383964922915e6e85d816aa0b7122c2d8905aaf3315f430f85b4af2f07540e9883aaf2b561c22f80ccaf2715dc9dc95ed25cd5e4630085fb05d618f294ec6d9253941ce839864490fb186c43e5133811e44cabc7c56d21e15e360798214af13186c9a695ed0b695e1e02f906b02955d365a2853b16855c367c18f4d02f639fab4cc2912cfb0bb413d45b98c3616e2a48c339292158d630d9456a96f081c3c752518c0e5c3283bc39d2e993db6198881e9ed708e43f887792cfa165a6f7c5750cbe4d0c2fe455b8746424441d88330ab637ba65dc3a3197620ea6f7c7a32a9132ee2a1855b2576065cb4c49178a06583a486d63521a10e361c686b7121a5e243c383930f1d0e36178838d0779244e6c4853b1b792066a5b8d41081e35a21c6c90d2f121e1c1c984a1071a155c36c878f863a0f822dcc8190d990e363c38393071a1b5c83b438d85e25e1c3c38393039a04342a785270a4a2434bc48197012a0e7425086130a8647fc7b692510b7e16e4aa38327067e244c09e8515032200dc2008917052641c418480f9094637bc65d80c91ed61e3c1c64f6b996214d465e4cbb8f1e0e34657853519751e3e7b5878e9bdf5e346e885351bdd5e360648df10a6a374a48bd1fb0835244eb0684c3063a03e2486c787121a0e743098912921b0e4c340890d0bb25e32489c01b122640a448b578d894247fcbae863e901f11f4407578b83a207c2bc4c2f1209e0254bc3d62d077157660be95d89523049c0958a909e330cac78c55db81e6576abc2c6d3071e0f6a891c68b22455e0e02f93d708415e0604d82b111a55dfe91e843eaefb00840188146aef702fc1065779978a5dde5df841317815dd60a1813b0b1526e602f9200931f263cbba8129025a26e2bbaca0f024e2f8abb9c0e7015d5dc630b94a6aedf0bb41da576d873e0eac671576b890a115a9c3d71308fa) (ReplayFast.packedGroup 6 0x1ccc14b842b1fc50a5e0d480ff008604c438e873301aa0a5c1588fd520e2084e7f781d9269d046e038838f003602cc92a8f7b1e56046c0d181a91f2a3b9c073821302d6144c0b9411b80e20e3c059801b02d605d408d806b10de21a44328fc1073e5f247f7411b80e20e3c1ca8f2b003602cc92a8f7b01fe0d1408d835d01523b9c02182c302620a5c38e87210e6605cc2158fe305623f54111930b20e20bac7f7900d03b24b1c246848b20161434800442b857a10aa08dc071071e0e54795801b016649547bd80ff068a0d4419d8fb1009204c438e87230e661bfc08d8ee7220e3a44b2c8fe32abe10ae7ea92170c6d046e7958345003602cc92a8f7b01fe3ec402481310e421c240388395058610ac14b40719e56006c05992551ef601c41a2909506c20d6c998833d02363f8c88c82bd04fa3b9c7ea8fc1008606a4110806b0e3e0f8ca64471f81fe023437387232e2204c2161c0d301a23e5487c8e9082370d84127811a852f03fc0d491f8823742541ad833d0166046c7f7816b02ea19dc33e83611e56006c92a8f7b01fe0d1472980a92c523b9c7ea80430352035415891f882370d6c19e8361212a3cac00d80b324aa3dec07f834503b2215c0548ee7008606a40b5817502621c74399819a8167046c0598361049e02a2059c2c31fc6046c0598f5b00360e541c791a5147e441c7d8929b003e3a44b9f819f1ef60a5c1db8fee852f596437c875f01b61cb47e08f4f1faa086c15782968587046c7ad801b1e5644641b0835d25360e541c7833b220e557cb9f8fd525de3fbc91b82851f81046e00d8f2b1dce046c7d8836106ba4a6c1ca838f067a0cec0cf8f7b03520b0c7f1955f1faa0acc5188a33146a0e7c31bd2ef1fdd0b0e7958ee70166006c08d835d067a067c7bd81a90cee19f41b0838f072a3d6c1a2871f1539046e1278f2b01663d6c08d8fe3057a09f47ea8fc10586436491b8fee85870a24b9f411b9e563b9c021808b01663d6c00d834505ea035408d82231e9e4c2c83882eb1f8202fc7f7900d03ba0d941618f7b035218dc0ba871f041e0e3c36c83d88c6f03f48eb90e0858702cc7958f5b01fa006c927835b071e1c7c8778487091a277a08dcee71e5602cc00d83451faa0b0c0d48f7b033e04641ad838f0e3e18dc7ea82b11e560354384834501660b0c0d48f7b0036067c08c8033003e022c7ad806902364004548876f2dce077c8058527200e497c7fc85a38b46107a3b7c01b01660d6c1c7871f1e563d6c07e8e530ede0d8c26e90ef03ba077c7f7900b0aca424a548c4890906277e8058527200d1dbe1db89eb1fdd046e08c811b0066394c3b79243093a208a3b7d053256a4f9c2c3956c8c6f1bf43b786371d211dbe076819304191c7e0ba91352e7d0b0e15880d51e56010c7ad80fd013e1c24390813102ea5a3cb9f40b39e563d6c07e83451f2a05dc0e880b305863b9a215cfb106ba4524159833b1fc6557c7ea40b388560e3c1ca8f9500360d148838e9101523ec41ae929b067602cc05f80e905460ed47f18fd51fde0f043b740b388560e5400d80ae8153006c02c80b3015110ae7958f5b1f2a006c1a2836108563b9c02c80b3049e02a2215c1d102ee03f4161c043035a034c09887210e121d0c8f640b38036039c7ca8f2b01ca3a440be803d01d23f8c067834501663d6c92a8f7b01fe068c0e78131219a1c8c1df83c10dfe3fbc88e97c91f8102ce05f80cf01d23f8c0738f951e560394748803d02fa0b0c1c78151032a02cc4ef83c107723fba161c1d11e5603f41a2909506b6493c7bd81a3219a0efc1e083b51fdd02ce07380e51f2a3cac07e8e9102fa00f40748fe3019e030405f834505863f5404780b31ef6068c09887230dfe18da059c067033e00cc05986f900fd02ce0e887250fda56c4275842b087e400203fc03d01b205f403c401b872e0d6c19e8361044a4b4c0d08f2b068a006c7ca8abd1d2200f406c817d00f21bec864813101fa03fc7ad8f7b00e24b6492484eb2016495c96d95dd20023fe424484491521006e55e839706b60cf41b081a11e560d147488067007a1c7c7ad973f01fa04c438e87230dfe01e403f86370166034400d8fe31dce0af413e80931faa3f0457a94c88e3f4b4c38f81892ab11c7e1cb835b067a4b4cb8892d3266201c47958f7b01fe023401e8067072e0d6c19e8361044a06841a281310e3a1c7c06880db1dce3f8c02c827d057a00dc7e08fd515eb0f8c996471f9e560d1401e81a11ef603fc38f8130957b0e5c1468360953b03f406a80431ca604c438e87210e4a1c2404f82b11faa3d3cb148fc1249a3fba54dc0f709952a4e7018e08952348340209670950b4e448c795d694f3457c9a64a7784a65cba530c2332279297e2bb894e94bb0a7c2c7958c94ab5dfc2e64a4b8b1e08c24dfcea521f644224ded53d192126b6ae583c4932f351429e8aac932b452c1e24983937e265c566812717d505360198023029925f6319926290c35cf4176896090bf2e2c530812d18051dee03091f08ee70914128803683ef037c17f877303ed15fe53b857f1539171e83596c28aff0eac531455b8ab65fa44d6455b824e04a45d0437f8b7647120f5c399072a0e44bf781eb06fe156c54e8a9b14f2292c4c1832b152251822adc55b0a7a27845d88c732b4a340a2adc53d1a090dfe289855a83d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c3c091392c96065c29684cf1eda15dc2bc8bbf2282423688194749a874234699cd331a85423684693a3a7465632532c53d14c94f6e1d583310d1253dc81193db105620a441990a703aa1e2c3c087a3091a592c1b3915501be3cda846d3af2d6e424441588290f1640949ff8c2b075644e484681970a864aec2968d370cfa5ca48cd89eea7ff4244414902510561e2c29d8c29075644e484681970a864aec296867d2336147260ac61727fd18ce41f92b88c6318c431980cc937b26f460a89bd2eda31ba4dec9bd073e54f46185577aaee498abf9d3230551208e91e8822afdf0a54a5341ed83da4f6abf4d27105a9422684497aeafc715d46c14d29852a49da54fca9f0a7e14e46944a9f954a14dc54f57c994f614fc6425795860e0c4c066577581820832ba1c32b2945401e8dd86029fef401c772cee508d211947704ee59fee11cc77250079dce401c2368ff89ed308e478c4c899ed23222977c495098d337e66d853719bd35269778d4897872f0c29b8bbeae5b03bc044571d851a53b2b88d41b178d295633c867d14a950464d79410adc35df41af5199863a4662b5fc0e9015d3d1e11992c891fb23f47a34d8391fa360a65dc8fd1975380e47e8e02a11f23f4847477391fa1dcab51c8fd2fc53c2647e8f08ace323f4bca430d91fa0c32b2fc8fd2e854f4e47e93d28b1723f42c5541791fa505ab19c8fd2ee9482e47e920aa1ef23f487b55e591fa5c72972c8fd25c9577647e95dca26f23f489b550d91fa5432944c8fd2511573647e96bea33323f48cc430991fa0c2218bc8fd062d533e47e94ce900b23f440255a391fa568a691c8fd1a45547647e951cab0f23f4ac3555791fa555aab4c8fd2ad1531e47e94c684bf23f412f549191fa5242a91c8fd2a45456e47e915aa99323f4a64518d91fa4632974c8fd25d148be47e922ea4e323f4938494b91fa252a8e9c8fd23a5413e47e904ea33b23f48ce430f91fa0c3a126c8fd0499033647e80cc806f23f401b55cb900e1ff2ad2c28b0cb95636550853f1a4926be0968129135d560e20989ecaaef414c2e6552f8a76336a9d1c53d274554a61199334aa4b14f455149858a7a2612a6ec2951d71490e921852ea92723f48609137213935366a68d408a83138c7b641a786625fc41cf8f0721160f1408281a703361ccc2a04d338a7634caa30cd3b1a5714ec695545b852617f2a18c32b287e139c84d53ff8de6597c32353af990a14ec64353a38a762a7a9bac8152869353629d8d30988f350c6238d4ca6e723f465d95e5006d4cb68dd867ea5df14dc69651bb91fa46ea952c8fd29b949ee2098cdca4d323f412394c90b1a360a92fcebf292650d2926c2932e5924163608904a493182436152458366083291bc4ef0e3d485e47e81432a4947e6a2d86aaa3e3042c0b651edaa5e05b27e5c4491f95475e2be9374a39f45a494751a585160d828c7d169071e45ee36c820907b5457e36c856d07c1444e12e82dea13b1b641c991129ceb04ac84e4e739cd239d47338e8b1ce63a4a0fcc6090bf907ce0fc80b503e5453e0cb97f0a29b1854a1a514ba1be1be49b9513588fa10c24aac54f12a94476233893ca20b0e7cabb901ca1f70e6416b50f98d16185497f50e78732183c9ea50e1816a01ea866c1d503e1432623e912aa12715dc268869708224312828c2812d113dbe2fd860105d658aa174c2e92fa9323606583bc895712ac64284af191912ae25584b119393da629b8c849ecf07846f444a78c32129c322442b8856191275ac46910153a7675a8e9c9e8f02540664ec1881a2f4275acec1035a068c75a4f43834a45327a0cf411dce038c76e4f4181aa035c7f14f3d8d6e1afc1f04f3b831605c2769c2af1da53c3e9d78011274518de2ae86369c13185c6d04c598d1a3162051c47b08d212dc8a780a29c07523ca944d838cfe32ee2708cba9aff07fcba54cbb89be00da612c3fd2b052bd629f8d68957b120432184bc953b16044be979095231fc4403895908d6239253bc58114ed28fe1108298947328e40e781d71e8528e67b48f3c946b18242c7829f0bf928ce51981d703a207747b74a339466073c0ec8f4694673d0479d49dfa03617f2437c561098521967b38e8890af0e5442b476f9bce37aa396d7f3157214e46bf47238936573238fd6f324d2491238ec08d220918de23d80e1263a46fa2f8c0db00ce122c873457f9a5a35942088d848a1b0344003442b88ca179a161d0a124f651aa14bc53b1471046e08d93fe84271634230860280e3117c038419994b6264409689ba826b19e42f88530826314fc6b6411b8a7a50c2059c48122f502a67878ea080e31544297401b9e560d1400d80b324aa3dec07f8071072a0e3c08d8363253602a4773804303520664098871d0e66437c1098f8b2f9204d47ea4199a4aa3dec0d4817503323e540be828d1d21066692a8f7b20a25dec1068e912616033c0798fd51fc64534b198fef0e125f248988135a16e3f0208dc071071e0e5400d80b324aa3dec1a28f2b023600c408a835d01523b9c14b83b724aa3dec0d4804301fe3fbc0ec81990e6e4394390870b026a0b0c7ea914d1fc60a2474880d10a760282161c17524aa3dec04682bd1e9e4c2c1758fe31f82403406a806b017212348e7900a833349547bd8fef03b215fc0cc42978352010c07f81310e3a) (ReplayFast.packedGroup 6 0x624cc4a841126f225bc0cb84272272113cc488c7caf63424441490250d125b34bd8936b309d54ee5ef8d1f18a631a420893969a3f1a3c355882b1066624c3d18b832a76347a54ac6b110561fc49bc819731322a54539988930963a9ca2c4a958f1644e454a988d31271e2c3f88ea731252a5654a8ca6b1331fc45ef8af131323a9c62958998d1e1e2cc438bdf2c9a2bc2acfc6a10d521a14b2b8ab1072e466c09f95150cf60cf49998255299210ecc4c81fd039a43acacf9050b1331aa436d949698433084c4bc2f922a954ee17c83c329b654eac4acdcf19564f6c67f5893b10e53e4a16564387464daaa2ccc1928b2314aac6c68f0d5620c4379882b100e4c0c2bc936b0c2e5234b2183ab2b1957ce30b8815107e57cc3235891a9b6190ca7b588f8c2e50d254bd43f152d6236543853d1955622ec318ac727fa53e40985889962a14f45184a97952e14f467f57b1ad9a5ec2402d523100953b651189e52916289aa41c39303fa53b26d8d4831b6127fe29a853b13fd621e6e78cb11a0a4e7c5b5588597aa2edca458bf4b10714ec75e8a02900b201401892a4b0b3616462758819b96374c5b39725195925be2a7944c92cb25bc93e8964a53b42741888611253961fe29a8d0aa62f06749bc52cfa62e2f52164c2c9259d2a6653a8aed14822a649cf8a88b0cf09540a09752a85b619c6824ac7b0fe50b4563587f8a7a14fc6b34ab995722bd2c3ec391062221da571cdbb0a7a2b8ac3dc68d0d1e315ac3cc6171bed61de1948c0eac7f289c4e583a713c948de7f78feb1ea63fa476f92371fe14f461cc80a727a156d601082452b690b6e1c8860d05b646d2605cc0b2c7d61d665398738a76325a55acab52d65615e6248dbb16c24e7c67d4cbda73e32f25efd85718c12776927814f06b5182e305868313b92f3e5ef8bceb0e3310c29d8c52b0df341c29d8c4330db33d41cf8ca0b0d73064c34c53b182d54dea9b8b40a99b533461b47d5a42e095412387d4a89b1364a80944ca42f0e5c91c83610286548a1afd21706bd1f561cb92172a460d6a098c7d50a7a04c29fed3fd0a7a14ec547497f938e14f44bf5867b0ce2cda314c48d0c51619e639972519fd6196638972519dd5b8619d96e0b0c7618c619853f14d1618e29e853b14cd618630f94f6a7f30cc4a6e4c5fa7f22f025bbcdf918be2ddc66198551a25617e12b95149b5f2ce4688972518f132de6d78cb6b0bb1a243644af595ea2b22c2dd5150a41342e6f58d0b18b62dc4c2a8cb8b0b314ec61f4ab98a7a14ec55c57d78eee1e048364a95952a4f6cbeb50a78d0a466c1cb813f214e5452c2bcd151bf62dec6629855852a41fac29c8cf1891614681188330f4653dc24693d929b60754b954ebd8d1e3af2be7c40d1b113076841929f02ee4f62468d7f719f5233e29d8c3883cb30744e588d1119e3024bee97cf03c9613e9ed8cc0b09b10346c6584b989229be29e8a6e9d7b0ca475e5849831e0f6ac23c399270161168cf81ccb08703041925841aa0e051ac1fc05900ba0732007c00f032960f66ba853f15a9348e3418eed0b0a348a6b9c53b1ae560ee29e8ad4b07314ec6cf58378db240cac1accbb0a5552261ce928e9af70c4484e4a0b941635ea6d9cdb30a6a5222c19c259049200dac18c5432c3960be1d98374a227183c889582d872e4a82c15d2330ae560a65df98278a7e2932c12c4c1097e196aa48d21725a51376341858109b92bae5758dc885b7500416d424d849a160ca485823a0ea541aab8d09110661e8c415878b07463a7cab891549b0f36145a88d870c3e15f42f48295192d6086a05940da81a2b0a4c6c98d0a7a283255ac53d0a762ad2b59d6b315892bae29e8aeab03f36e429d8d84b03b34f429d8d2cb0372f4c29d8be2941714d45055819a0ea13726d7c535194d1f5e3eb859a9af735ec29d8daeb02f5da4875962cb02b0f442ff581386720de2c08d80d06f5603e02d81ccb01b0ce40b6810b06b5602e7ad817b1d21602690b81cca84f1aa428e4a51a84e2942c03d41d17d55306a608dc0acf359e44c4580589225dfac01c6a90a31264629e89909b6736cc29b8d68b003154406657ff97ce14ec5eb57fd84160c741eb57fb97e237045138e751989368e568853d1b45502e29e940aab2b0d04aca52cda27a4b348aa57f98a762802bfbc53b19d5530629d8d8ca7d3154429590c108b6117c9f454b5a98252d2bfac3a320515ec668892b91a295db6a98954aae9f0954ba757298d12427494782f5073a1aac41d88310a861bccbd890c0ad73136ca0b478f84161e3ab5acd3f0a7634baac6d6ad0c8955ae8418bd4a19705dc865553d8466421a853c33d214d54d63718d32a8eb08241eb46e3a7461b8c69c53ff89b25c9a9fcc53b177d1bde22a924a8dc71b8cac986f6a14f07fc0e687bd2222467ca9a938c9e0f0a4c306839927f11b8e9d789bd1a865adc371952f19b91b8e0d083312046429ca7b97b31e0e20ac419848d0f161e8cab586e322a9450629d89ec9a875ae461546e381be1b8a69dd48d055e5dc21eec6d9040a0f7237bc6f71a6534ae1498dee8def1bdc9d148778db221da37bd3af1a8606846958d451a7630ac6a08bc10756424437b93bf27164f24762883b1056076c11b80ff0c2e1e2c39c4d2ba75e350c69596b92d6a0eac34490910a7620ec41588290a86)) (q (ReplayFast.packedGroup 6 0x185416197310b66086c3a896f2a9e34e7c347853b2c9a2efa9cfd02310521a3c9cf54bb9ac652eca7881e51a1e1a3c3558829204a345430f96cd262953c634786ab10561de4a61c9e529662ed2a5dcd630d1e14ecb268cdaa73f0ca46344d639ac60794a5d94c3204620ac3c5939f30c2621a9cfcb63273e32a2a61c68f0d5620ac3c5942ca977358c0f294b12976530c6dc98611b81530e81188330f4620c437987fb10561e2c3f8824f072a1a3ca1f94f31aca3f5c6b4860d2cc21f72a5dcd3d30c23512a58c68f19f61aac41587f119ca53cc66e538795e661845744d638d1e1aac4158779284e4e1c5f09083136e358c29b8dad12de492c35084552ff64c846dc538789d61a3c355882b0fe24cd44ac88290f02201c3bc93870033013493e85790d1e0ca48418237274e0dac0818018a82f0c543068a70a82344846e753ff8a76326a9f3d4f318654e5e1949083310613949e649af935e5044526538798b62f02514c61718a51d4611f87510f69261e29d853d130d26ee51489bb06524f3298fc53b13614a7667e8d0118ba337294cc68530594a4e67b853b19cd315e30a88e508ce1912310cc5716e910be2be8621085e16ca538c2d705be406cb034a6b94ea29ac62e8a70a45715f4161861521f20a4c2da82f505aa098cb034fd78c2a3f5cb9850a79eca429a371c6a90dc52af60718abc98cf0384633480f81b2203a8fbc6d311d1475e0199542a39f0dbcbe94e0d89125f020a9c06902a5041e08396048bcb11ec2f2475b80d61d6a6f8c0d52e6937b606d90fe9bd7127cb854de386725a6a6efc0d923ed1f8e0ed87e29a771244bdb4d1f88964e1a68ec2f52f01342e06f96e899730754915400983b60022482c6bb1209319e0ea96528ca318243284c5d8d2e475a12fc25f242d316ea79964d1795315e8828cc0880f101c2bd859498432fc45ca8bef29f22ed25efcbd7175e2e44a7c8bda96ef017c9094b19ac0605bc19e9298953319d452a427784ee0c1c14841e58bae079454c96a7163261f45584b1983ca5d1c54c96a712c92a660f286a91532093c42b831115da0e54909909d0a412bb602b80512fce0a422e6c6a10cf61734a914ae785be0b74572c30705552a66a1381e5257e5d1c33b85d70d522594290896fa4964f9c4b74a419296071a516d091182a20c24dcc411081e27f20f2c5d303c92596c458ab891cf4434ad441e58bae079246ac41118651f76208840f19250e2ec328b34866b1a144dc94bb240107961c583351eca079455c438b866a0e2c3ee838f18411f760f28db287170cd40f28c5b30f62b9c355882b0fe21e2c5bb8a970a7a2a641cb813f2a2a07fc11981c7266a065c6338ccf2fe2347219ac6a9066a1a8c19c827906f60e2c1c795eb0fba5a6c94e852087170cd419c86a304f20ddc1bd839d03ca1a141c5980d02da5db41cb810b0aea4a6c11994f1205e344c512928315c90cd60f285ab29de3174355882b0f160cd457685350a7a2f7c94e8a40866b53bc355882b100e259441987a3105240943c58aed16ee0cd463388d518462c6462b8c0f18d64e5c9818c69272608d48aa97b3082e102c19b854903aa0bdc86d43358d5620a43c08a2d066a333c9ed8d1c866b1aac41987a3105250fc634841708160cc4199833518fe239c37294f727b2536c311979713a131a62bc943f09c61f4a516ca2d1a42377cbd78cd698bb0794a7786a918b61484355882b0f162bb429e8c0d1481316e0f28c5a95e314f457883a71ba5316ea7786ad10561e2c3548aed16ee1364a9a964d18ce3834b938cce95db62046274a4195122bb453a8a412e4a2bca5efcb711bd6316c6f8972519712bc629e928314252b9e6858535152f34046278dcb16ce615465641e583ca1a8c19c827906ee0e7454b8f6502624dac5634ae381860ee254bc1e506721a8c13c837b0d0a2b8c54b45cd8876173254bca9706721a8c13c837706f60e74342838b23da583c33c929287170ce4351827906ee45648ec83b90716030c5434a9786721a8c13c837b0d0a2a5c571c38f2bd65d44c0687dd26561364a0b4a9786721a8c13c837706f60e74342915923b20ee4061838b04662a1c8f6980d0aea0e5c4258a271a2a4a0c5734a8786721a8c13c837b0d0a05a4a6194c887174a6cad6829083cb16ac354953503ca2b8c1c5838f0ec33084c01438b95e231641c5876118b25ec4c4a8411263e14f41199515150e4f6c54b4af198b22bc41c786ab10561fc45ef8c21a31e21da5efcde3156229cc58bd5292a292bc662c8bdf1a3e314cb268c6895c70794a1344f78d8a13da539d4b11bd90796acf851303c91d865398c4d18ba5454119931e8717424441588070d124dac30b948d2d9a27aca5382fb26060be414a876083cb567c35086a92a6a16ac0f2838f07164244b94882b0fe2201c5718a733112612c69d933495c74244415878b2e521b641df8ae32b1a2bc429e93ff150d2bc6655979f22712b8ead9861715c50e2e1c58c5318d231846098b1b052a1bdc2f6438b8d1e1aac41587f10f16201c1c58b1715e230368e7909c962f3a9c6588b6b152b0a5437b927687172dec6628dfb052a0cc4bcf838a83cb13ac54a953b212220ac41987f10f46613c0f2988d181a308458b588d9d4e5166a2c8b1483cb5b340f2584faa76424441987a310621ee4415878b2f62) (q (ReplayFast.packedGroup 6 0x4ff40f6896d30be231c0f6896d12de1a3c355882b12c6273c3c5853b0715273e3c58d7f032e14ec67a913918e1258e34786ad023e258a4b7ccf70d1e176c35588310ff6174c94e496da9621a3c355882b0fe22344753952e92c720ac3bc90832ae92456c2f81ec918f559467c853b19d1231634786ab10561fc458b482d930e59e2404c3a523a91f8648a8d452c7614ecb7a431b8c1a02fc18d97d505ad07b60f68c3d03da618c0f6896303ca202441694e3105620c441488070de640943f088c5167e231cbb282f913cd231e58d89eb26d523164628c0e8fc32c3c6118c1f0fc22ff2416c80912c607940f6882c918b318c63583a327c920b615694e310621bcc4149025105a231429d8c3f180230eca818c42918b313c6258c032a06314a416c8c5118e308c3a88c269013176c0f6942712c625b44b781e5139e14ec54a8809105a428461d4a95962630e454a8c00939f2c546258c4918061ac414a882b100e529c30f8c5292df1a143de496383da258c4b78aeb139e2e645cb96431715273e35888310de62bc4a2c8b3f14e22664ab889ce967f2c34c478c1295e327346078a71189d2bae5c689c3183204ac99f8bfc94e304ac99f496f8bb625ba4b1c1ed284e07ac35888310ff6258c4b782530c1e174c53882f530b251c491589e7a91a31924b7c1ed0d6220ac3bc896f18922e544e589e382564f824b7c6b110561fc43718ea727cd25b60f694cc92c71ac441587f103d6176c4b68233266a614a3a8c617291a4daca2f95e30c8907b60f68751158d07b64b781e512c61d440f6868f0d5620a481289e30a76365c6c791211b35278e6e594111b85276e6d8853b134714d46be496f8d1e1d44355882b0ef2258c5ea908303da509c41490250f16268c9bc896f032e1a84bf88cd3199e448466349a393fe36c22a0c3e51a3d07b62ed94270ea21a3c355882b0f16278c4d181e50a8207b44ed8cc12f3e5fc24edc1e513b507b60f689db8d1e1aac41987a310561e2c3f889e70a762d546c789db1935279e5b28dc31956276e88292c883db288c6f081ed198115064d181e50ea2345c67f85db0d1e1aac41587f11a2215dc9b0854118f9268e4f1868f0ea21aac41987a310561e2c3bc8bd506520d244f389a3220a276ca598caa9347268ca598b6493cf2f544f394b319fd2916c11814693c7258ca1381eb0c1a1a3c3a886ab10661e8c415878b13c6093cb308a2fa7fe32aa4f1d42703d61a3c3a886ab10561de45ea9407046625b62eb941692c71d44489ccef0a7633fa3a8c68f12da1d440f289e30d5620c43798b3f1226258ca7c8bf915d614f48a68a44937712c45a7496395e24e1a37bc6f712c5244e4b693fc8ea325b43a88913167e278c2e9868f0d5620a481288310de620ac3bc89bb29f22fe4575853d1a1245345174b3f92da1d44a1382530ba607aca0b89648333066452d8a1292db1d44347942713c61aac41588310f16201c3798b3f176607944b68cd729f22fe429a8b7324964de422a819711ca5fc46664b73997a2dca66bc75113c62cfc5d981e512da335cc3093db1991335e66b9855170d25b612b83970d1e1aac41987a31052409441886f310561e2c307966112da53e46868d158a7632824b6c2ad19ae188e8bc94f730c24f64a6d862303aa24a44b6972a9a1b37246a28615119a35b25d9cb3f13c61d445d985d30d1e1aac414902510621bcc4158779137653e45fc8d09310a45345854d098652420ca5984e5279a28aa5fccb6b229a37224ddcbf9210631dca5984e5137531de6e998611b892ece59f868f13c61aac41987a31052409441887fb10561de43a8942704a6183c2e981eb14e20bd463b93970d1e2ecc5fcd2cf279e2fe263bc68f29b637249158dd2976748acc424b3f8d1e278c355882b0f161d44a1384eb122607945d98c770ab22cfc68a88310de61fec41588070d1e15f430a896305865cc42d985b50c8e4a1ca9b80e308f601b4ae38f6726d52cfe59f8d212e4a31fa63bc68f0d5620ac3c5942d30fe14d46868d092bee31da610cb371a0233f4bb28c729767095c1cb86a90c1e3be429092a904be0fc492549e989625cc2489c9e30ea2509c61089130ba61a3c3558829204a20c4379882b100e1de45d9924b08aa27a44728d159a36302c9b54bb39a0a2cdc68088f1176233f4a46936b28be0eb417d832906920b0cb98847f2169244e610868f0d5620ac3c58779285a14d44898bb298431a3c4f186ab10621fec3a8942704a6183c2e981eb14e20bd46108d1513d327a45dc8e7518fd3456915948d1a353086680922b19f9278e2ed8750922752cc4f147e1852a0b0a3a8c7511ac61a3c3f081e512261aac415878b184236bc68a49139226358a1c5c38b19e9248e29a8ce88fc3358c347942709d61aac415882910661de481287a31226530c29a853b297645e4a7b862327b2536cbcb80df0a9a1f844918927017152ee5f894b3144d244e34786ab10561fc475386e28ea3244c0f287512976358c610c53b1b1a61846c249138ea2408c414902510561de4a1381eb1ac653b46108912a9db175ca0b82330642508a610cc21296653b23a8d4bb284e358ca7881e5273e1a3ca1f93030a7659342bc9023106207ac15684eb0ea20c5430695b71a6a187c2bf47518ea23654a7c8d908ea3408c41886f30ff61a3cc308d9f009a) (ReplayFast.packedGroup 6 0x2602409c5d912ca36944098b5c9453312c6018b1518ba2646ae5976492db17644b28a0f133a204e2be861529b9108e4628813307623144098b19132225b453a81570bb22bcc31a842315d125b6462853d1027369c6e98a131632313c0ab85d90e5b18d49d88f5e8a8b354c6ad4207840e145c08d420795761b4c1c782072bd628a4b8f42078da60e3c10385450ba21cb44098a6d15822b3c56f8ad71bae13444b695f290272a7c2588a830c2e19144099025284a14d455f4545840e1b4c1c786850c6a15145528ad915822b3c56d8de715be15f434b84d1085a57cc40f90050d660c9cbaf45458c6a081c3698175071e1514c24978507b20d840c482bd04fa27745178a9b1995151631a82070da60e3c5558c8d145e2a2454d900f201a12c4551854515592a6e30a90ec95132a6c9e083e0945f2b54544854515e5081e2ec86d3071e18d429c8de7040e61241ec83611e5e44644ee8ee903523df2103c5390c6a081a514c18f215d081e6f38c8d088a401454f86d3071e081c1f08a2f15360644806844b1d29081e0c78193040e28a474a844b00352b169c484471d152aae369838f155661248d283d8955732342ab4a8994ea2aac56a8ae915122b2419884d1212d28be369838f145e0f8254bc44d1f1d28ee1ac835b00ba4102517c36113ba446475d4a29991a132a4f4c41109a243124f3c05f289600cc0a349cf8d3e0ce4af5838f050260424dad2d708010976423825d13472ddc1b04965871e0c4442b824f15da484a48acd571ab1244e7af8f5b0c863d42462c38f2bd65c7c19c869f1bc6042ca6a48a9a83e1ab2404c9e918ba35ba357d433147518864a597688b17289462e8a20874b4b8c2c5950c87175014c18943683db1a343574123afb25f7c8a240198246006461e4123824607b4289801930c60e2c091801930d60e942ed86210a7630fc58982f9291a61c2310c01902460e2cc3583a5188a313c58a868d05f228a497f43a58d061ef462c98710d5a20c43fd86f3074a14ec61a8c3f0ba630a462e8c3a874b30cc627896f18550e2e1c5801930a50e2e0f681230a2600641c5853b186a1a34b268c28871730cc622868d287e103c61541a784664efa091d4cd0033048c0d380190d1e07b448986ad10561e2c56381ff027e0e5c517914f038d048e00c8bd50246164c4898a2f0d1e1ab44158779280e20cc3d1878b220a0e92091c019158e069c1c5868f02461ab4415878b003207b40ff813f072e071c0cb97f11982048c34786ad10561e2c1c581ed027e069c0ff8397038e065cbf887f100320794a8a8f47198d0e2e0f6817500320e2c0918bd506421a3c35688330f4620ac3c586210d1e1ab4415878b10521e04194909b064201241b594df046e22a4595839f2fe24074adc836921160a6488187630aee041cade462387564d321d2c68f0d5a20ac3c583210652426c024874d20390e2e1c58019158d0e2e00c83a503da069c091868f0d5a20ac3bc838b1afe1e2c0cb97f119350e96091868f0d5a20ac0f681a700321de41c58d7f0d1e1ab4415878b032e5fc400c853b19550e2e08f813f2ad5069e0d38019134614ec0d3c0191b61048e48980198032069c09142b985ea4f8a0f5c40f24f5069e28981ec80332ac40d388c703da0064c2f8622803307b40d088c702ea00642ed8db329f236da0d3cab103da5a9c5e7812303d6279c2ed83210466183c5624019834e14ec29a8bcf003235e20d3cbcf074a26d2091c1a702460e2c0f28ab530c204c20d3c123072e0ae40f681ff027e071c96c81cd034e467c0ca474f872e2ac215ccab10572245409142b982460e2c0f682b91562188e46289ce85732ac40d3c1ed2d4e048e091874f12c9048e1c58123034e176c5ef82b929f2560215cc53b17cd069ec0181ed034215640918593071605d42ed8623152e53e415c81a70a762d6a15cc68f0d5a20a43c0832906d620cc3d188310de620ac3b482b91d7e50d417c901f01c2186440486f0834f06840d34a97952e14ec5ab98551939188e34786ad10561de4841832104660ca441987a31052409441886f30f160ab430783992cc2174c31194f91a1a139429d93cd1931188e63b862330712b162e98db314162b149fb82c295e314ec5a74aeb81ba01ea562ca0b21f236ca54acabf158a10b455041a7834e2c8a3a7c5db024512ae29b8c928483325464e8b210956407a0d3c3210d1e1ab441587792106012419488290f021e2cc2a839f2fe241fc1b48105043609043a7813282470e2c0f68a9515d629440ba85593042006634786ad10561de48418321009220a43c0832906d620cc3d188070f1615e4a1f927d074a529411b939f274e14fc091801909a6069c37287630f82455ca5394b924ed2bae5758af1161f508c5f04af195d61a3c356882b0fe250fc62d977895d707b454a868f0d5a20ac3bc9083023e05d40d083a503da1a3c1c586ad10561e2c5758d7f229e61d2575c68f07161ab4415878b30ea6154a149856952b279ca2189e703da05d4a2294030749279ea5a81a103da05d45e783a58d1e4c0ca1f804d0d5a20ac403927d0af220a43c087790652420c11b93a7273e0dac00c84d309aa47320acc3a502b20da24e7ccb730aa2dba4b7c61711990c6e1ca860d10ae093c18a92bf02820b7c18d90e292db15e43f8881f266a258e19394aa8717)))) (q (q (ReplayFast.packedGroup 6 0x5a9c04e801b071e1f541278311006a275a04ec1cb0bba006c540809d0036072c12f8023071e0b241eb83050caa0732164c09d0036072c12f8023071e148409f82c92a290c1609f85208397072c2ef838f00360c140e586d707c22a060fe85208397006c1c781cb06b6050c09d8359013a063c34289f90d3a4af48e984db0cfe163430849f98d0a1784b5c87d483970c1400d838f039607f409f951507ae0f847d380590cab2f941de41cb86760c1404e801b031e0e3c3ea89d706aa14845368655083619f40e583f709fe14aa0e5c0230cf619dc33e94ff0a1e149c0e549d795921482182c28b060921964328f52930b5f3c6de49659b5a10346bc42c9859207322b8c40f08222d2a182c01b031e027490b830b063a0c141fb958687b3103c2088d60860b006c91c8677071e063c04e951506c2148418e830b0cfa0c143ac80cd0aaa143a13ec7592da9006e00d95eb031e1a9419c8ab104fa53541c7887713ad09f600d8ab1031e144c35283392bd60e3c51d827d06f5006e1c78ab115da21dc36c83e10caa27e456f8685031e2a0412b824704aa006c1ad93d3130a15c41c78ab110ee1b640c783d90a220ef4646953505e2197430295af071e2ac443b814712ca00cc83080168037063c5588aed1502095412b838f0db20f84105868513f2500443b865515be190428883bf0cfa19dc1aa924f2a465b54a9a83ef0ae246b400d49f993f2093c4fc8ab10db2063c1c7809d15da21dc1f0865515e60d6c33e8677067a5b540c7851104ae532421d85e095e72ac4576809d13f201741c788770db20f8432a818f0a22095c12393d30bc22616350898495db0a2c4fccab1031e27e4540c86720d219dc33e838f06c21b641f08a810eb226164c296d493f32bb418589f895db0e3c1b08ab10db2063c1ed924726f10c161828a6c95d310447f44adf871e3bec04e49858d0a2b6c02e8355048e16ec4c24adb8b8a0a42540c38f15010c168b4978480372b6c4ae801b2eb64c4c736830495b739cc00d46558eb2569c0b5430f8caa0c3c8604a25944a10445094ad9a3e6130a187c553061d2b5e2dd956c95a716043038f0895772b4c55d8449089a4052569d0131d2e112c8084ac58b0e26169d096b9006d231695a93551fa1063e1c78985031e2314329828f14d9194eb478652831f26140c78519213a0a24a8a851c93f357ac1de4985831e261484e89f9051657aa4fcc18f181a26160c789f90da6261428d49f9831e146436c851d130b07f409f898493e327e44f684af13e12aee74c84471d352a962e0829093b3414c55d49cf88b603324b6caa51cfd245630883cc8a8b005ca9a42078a8a24520c7c38f0d0a063c103906906c219dc33d805103226102103c28d031f081c1c78685158a063a3b8d14113dd063e4b6818f040e0e3c4ec87712bd65b844d18ac924a217823b8c25708364e8c4ec8ad312da063c1c7851d0da6273c1ec8771002d2b4e569838f12da457a569c18f0a3527660c789d8955718249b6496d831e081c1c7831f06220c2c14595eb2dc2268c834836124a219ecaaf9213004625b44ec85e10a362aac567c01727452aae2b683bd2f0927662ec851c92db414ca298602831f0e3c55595eb20d20cec0c786d7063e175c4b6418f955657ac834833b071e063c4ec8ac98da617644b6418f9556063caf5918f0a31084e928955723f5063e5559753031e0c44c3390690676557caf588672a4619ec33e82070bb21774bc287710426106c200845d23a12b1636b92b69583131c24a90f7018a401a55dd3110c052aae1c7828b10ee2ac2552cfbd08963f02551c609261e5a7a54dd71b0bf9235646a8c38952f0bac1514a898bfa17fc04c91ba94db0e3c36983e08ca706341b045718ca615c48b9420794da081c541c5df0a3926161c7898507b52a06834833b12d929b6103838f0bbe526c28c4a6b81a203647634a65952e3e524dacfa51daa0acc7da4771991a1112182c0db060a1dc403c49919fc23f7c2248e86930326044c84207840e2b1a3b0c60f1369081e10386a90ec2147251ec0330046051a517d21306c128a685684c69443170cbbf49d9871e21dc28c4761840e0e3c4ec922d0ec1276612b89d9040d286e30891f293b31aa40f285e093af0ce451d49c78d460dda4dac36102821a1488982d721c602fcb7749919d0a3a042238e82930b0d6c8e7819493032604226844b1f9126067e58fcc92bb00f401d8ea08a8b25742a2496dad320f624b2c685028e0cf40889078918b0e3c146819106c1204e4da85328f1f1b643c7472d8c2e41ca00bc017158a4d4474844238432592413443358cf61002103c2070a3a176419a8423118a2c6431a895d1ebe1cb44c28a6502ae5492396c9ef1856055c69b43358846176431a85dd118a2c641c789650e5a162c19a8a1b1b450cd62ee8335132229ba19ac4d10bba055c34d8f5f0d66185430b83351bed162e2c58a1f13b227241d589d68b1713442c589910d362602396c9650bb2231458c896d0e5a271c6228dab19460eac1988812938f055c514472d8c6a1cb49bb8f5e92db285c4e389d507560cc44b64a1b9d4e1fbc3f5853d15a628f4bb28a8093b3286c4cf89c913ae15f430a93f893233a9c3f7853d0f3229aa19ac57908223d5486283270669162e2c589a1144226444ec49818af21044862853d0662) (ReplayFast.packedGroup 6 0x6c402462b8c562a042e4c24f2d4e505a24fc317006a172411f874b093e16fc31a449f87f6008c274849f00361a142ec85ef20725e4422286090a2a1a74875825f042a48f442382908e970c5c3a587610c691d2e18b83ef0e961f5e12b92508ec310ec28c474b862e17de2df85e089d302641fb87d4862f1d842ef831686375b345cb8c0b0e9213442bb87d709d10c5e3b085dd0e9608fc18d8b6f233604fc33e867b08361004999831686371d842ee841b0ec217643a5831b047d17be05f80c10c790c6e31a86850a36208c91c835b048e095409d84db24f20c6c3ea44db8c6a46ec2fb85ef0186136a411c67d0cf627723b0c01b047e14848cd867b2d4e1d2c19d876110452a8e8cf81930399277620092790fa9208e11f85212a2a617c20d8822930f1634540486d85ca0c92423c35503991d8654088048e971d8411f85df01321d2c3ea47618a32006c11f87612a2a08cc8cd8677027e5a9cc2f80990faa0fc41fe802309360edca9a88230bae211c4368abb015a43c40e6486da33e064c0c581c50a4e143a424c28d1575211eb668c6d172e1044a3893009047130ca9a828d002d1d263a48cb4900b00646c04761847e02643ea852105921d2e2ec84610c691d2660d83ab180a31d21b0cdd326ee373a18dc69d268d09762308400847f09745b78361257e19f433d823f0bb6174c307886d108e20141f8831b16de093c3078987257e0cec33b867d15ca1d8218dc8231fa108fe12e823f0a2e2ac213bce971dd63dfc424424d9ba2185c6ea423f86c24afc19d824f04ba08fc18a831b0c1a4d0416f829d0bae46ccb37423f86c2097400d83b7083654d459f89dd003225fc2f092bf067619dc33e8857049e2dbc0ba8685068a16ac126823f1f65093613b8aa3049909de0c88276847f0ab4183969d05563bac7ec8045043608fc3a4874b21be1bec887921b1f8e0a0c74b49dd803609741b0824f10ae4afc5b786091df220142f086092a6a2cfc20d83b713ba0b7c551d1b327e62b6c55d49dd8c1219ec33b867d13ba498c1fb969093bb18244c3829d08362a8c6f58400930f5a7c16b497f92fe261c6df4823af2212844ee853286c30974558851706c22ac400d86851046046a1b0c25d00362dbc3428b8d0bba095c1b08359027219f433b867b0676213c5aa4b8db0420974558801b0a2e2e3408d8b9995722cfc09893c315692e5e683950f07460e9c6014b8d8b562ac400d83b704ba145ca9a841b02364ff459f813130c64f6c3ee8fe896df095498c48138cf619f48298813088528be23084df0801279e01989a388c232ecb524987881a10446c5497f881e10446b5484fa4a2181caab8f6e90475d7400c4655abee4f6a2b5c63516dd0b768fa920b1511097612e825f01060a34517425d80360edc12e801d005602ec1068147109d09765588823257e215c33e865510ae093c909802313464afc33e8ab104ba14442ec84432746005c2b089dd0a59097642b824f1346097400d8ab10d0a0b74361860916a90b769098057076e1ae42b582dd0526279c59f949f02364ff44bf898720fe275259fd3fd30de0e9cc3149e7aa6a1474283801690472ac44f3856510460d6c33e833d162f067c296482393ce208c55885d90aca177c00d977d2ef609ec81e829104aa591c0a348239562279c92393790a3913ee27d85051045279e00d8ab113ce0d841ad8257067a2c5c28885df02de176439589c112112c5e4f3835b067a0d841238255006e2ac428e816b06b619dc33e854f24960fdc28749e7967e17744f38b3f0bbe2cfc55886d10bba1a149d19497167e2ac436885d92efa2ac458b85612c8e4dcc4ee80230a5a19f49524b8b8aee165452f84110fba30cc1cf8ce496ef18d400c8b7398da2dbe5498ff296ab006408d4b3f8a3a2ac458cc14f26f12c5e00b92d70ae52bce2248f90909f4cc404980950e562704751884e93e3032cc2149ed89860edc4de949f13da27bc4f889f30826404a576c68504be4d5c07780bf04992b7e2209355256a032cc0a4ac98a021a9a532ca651ced2a0630295270bf529b6192966e942b1114aaa89d8940f186c6f249d785462a6a4e7c4612d492426119886692030e74433d82115722ad488d81308cab491c329c5650a59142e93c8e0289b7163454490570c7910e630a9878871f51cc296430f88be4962182c9cf2b0d0b2e1ea962c831f535c6e8409d940e14ec50a401b813a006c0c7838f0f1e144c12fd305011201441b0424d85aa0b7c30496ee813b006c04e828d2bd50276558801b071e02740fe813f2d4e611204ec8670faa008c00d838f0ca6022405f831d077a0f5a00dc18f0036027412f928f07664274490971f02760ce4af5838f0d0a60dc126830f05961f543c7948f019a16342a98a1b2181097e00d809d04be3d94164c5df0a41097e04e9747013a57a404e818f0d4a0ce4ba895eb0d0a480412f802f0176031426582c9002e240429d890885931a94140850b06f5097e04e8339031e1a9400d86852bd63d943ea948f0b1a1484369914305162454536409d8036027484e928f05c6063c2898921071e1f543c7825f0066136c06690a902d6154c21c906484bf006c04e909d251e0b8c0c7851312420e3c3ea878f0066136c066816b0aa610e4860850f21ee19cc20d94fe839702640498ff712010276433809d0036)) (q (ReplayFast.packedGroup 6 0x15841a8d3df0a5909de177831b048204d41cb86bb04ee5d640c68351088109de00d8135072e0e5413982410636144459f83b704fa15b400d8135072a0edc139831b048214441cb85dd167e0bbc31a86850a2e5df451e960305521644a4f86b33082053c02b856b131a0d4c20887eb04ed0d4e4ce89d5142e3f6c50842ef863609042ee8273003604d41ca83970d820d4c1ae867b0676275c28b9561249e0bbc8838b3f076e02fc1068ea31fd23eac45f42ef85de277c148435386360904139801b026a0edc1ca83970d820d4c59f83d107f611060288517028e0444b2d43fb88820fec14797eb1571110602885ef0a2e02221e8c511167e0edc13e844109b617fc7a794e907a1136e17784950b1e5e42220c3b70a222cfc13e8441091e136c33c85610b83053c296456b934a28943f544db8bfa3d3c26380f7052111062fa84db05dd0906139801b076e11045bb8135072a1b04342841b0b0215ac1ae867d0cee0cec19e82408ad7106c2c08273063604d41ca86bb0d82006c2748fd123f65e442f7886d1e9e12542508291031a15ca274c05f2559136e987971b04de08c2220c01b026a0e5c5aa82730fae1782139c01b04e6176409a839716a90fee24795aa86a315cc0c88a3d290909ce18d85d9003604d41ca83970d821a1446b85d304e60d5c123825506a20d6c5629535167e414c1db841b1092123c263879301e214740ca92552c3e15842964273826a1b041ca858704e60d7433b833b0ba6006c18d85d90bc616ac1db839708360fec59f856b09d23f1c26d8441152e55da274c3972a6a2cfc274897e8ad7161c7a785c10bf913a636085870cee16ac289957718b2184c274898523f240a46c644e9881e1f7420888d519ca4f6c6b643fb883654d41db83fb167e3fa226dc33d2fb511067d98fd90882449cb5f8fe687f70d64b668411172d09ce00d8135072e174c59f83b708360fec1398fe888831fac8818fd884e70e5c00d83950bb2174ca9a814102720d4c2c386c111ae110413982310526608420788190fba15c420888d512ea3392220c9e7006d0fee09a85d906a614742c386850d42136433f435992fe60844dc840f0fba10441ac8ce52eae2aba1adc58712fa4c2c300435994ce31044e29283182d0cd619a83ab074e31c219acc010746305a18dc74f02690c5e22a893c84fb2aec22284430196030401a8a6c849f46ec26d8097151109062e992512fc2213c4eb80552ac20a4211fc24118e104d618b823f026a429c541801b062e144412782572a6a1a1409a975d003231b41db841b04bf25fc7f4424f847e0c5c09a90a70bbe147411f831706b219dc3b041cba5aa57142b9413f9cee2bcc7c74135847e0c5c09f87d52666047c00e9325018a02ec09a801b00320edc2e4844104be093c2ee851127aa108418d86112e662aec0e5424f98da0edc2b5413f826a0c5c342827d0bba1b44361813f10ae184209fc01b0b9204d413e85dd062e144408f823f027e0c6c26f84e9006605cc1db835b055a4afc127867708362bb41fd833489d313a422dd2d50a550cd626f802f066a115422d979505225f9c0db967b0a5a150c00b89f713ea50f44fd43fba93e06f40d985650ada204c91b435b826a09f42ee83170d0a1b44a4b431b8636258c5cb96cd18161d2484989bc84fb172409a8635003600641db8b72826b172418b823f04fa4f541ad87d5012a04d493c435b847e0fec18b827d2472095c20d8511048e4afc2e4858d142a28ba18dcb972d9a26f4208831a84fb08fc1fd835b0b9209f43b787d524f2201633c959a8edf04ec353923904aa1a14017926884fb08fc1fd835b027648e412a82470b920c5c3b787d520ae02540499279039219e4339844104f91dbe11f83fb247209541ad813b005e095c4fc463b8a9e4dca1fdc317047e0fec31d83fb047e172433d92790faa0cec18b876f2c22177450a841b08c2208a3f5cfd91f660acc775476f87f61472177c5ef10da29b4177829087f708fc33b867d07f60c5a2e4c5c9047e0c5c2ec851d0c7704fca8a81ff2e39172611f876f06b604ec91c8255048e174c95f86a1062e144400d89f9012e00bc04980bb01860314a6384210c7616fc9a980190b9118ee2889535051a09f433c90510c762b0400b476f847e0c5c35087618cfa0feeacd924b0a9e1f541fb851328990c5e11f801b062e0fea2e4c097076e25cc45688eb12f225dc6368fda862f08fc18b85c900361d842ef88048ec300d423089868b93175c2e4469d8aee16cc96285968b130d8429a876f1bce281c539449f9fe60d861b093b1276510ee6dc8dc10c3636f218bc23f062e10ec00d869d0b1217741fc8427093e36dc6d98a0b13b615f497395ed2699127eb6689bd18162e2c3f790250fd6127c6db469d804600cc017803525ae4dca21dc43b0c57176428c449f8716276a1fec6750ce6100218bc317047e127c2c485dd08360ff419a92bf0ec10cd633e83348b131784c2f8520893f17642c4849e87fb1a742ee823f07fa18ac00d8761257e093c42b96a70cee2bb426183f108b646e4b5182912fce06f400b89ec8ec31a742ee862b0c221a143a5c6b50d851a7634e862b862e16342308fd109be106c200449f8ba6127c828985a893f1a8428c4317847e006c18b83fb8faa5ac49614317847e0c5c274803507f6127c31585df0d3b) (q (ReplayFast.packedGroup 6 0x19fc1dc91ed2e790c3609a869f0672006c94d824704aa0a043ee837b2c8249541ff4139826a084c34f83390d0a142c186825506ae18ec28b813922a249a2186c1350d3e177c19c9747003648b433186c104ea16341dc837902160614186450b826a0ce4109869f0bba177c94d8233050224041bb42578d0a04d419c8eed09b24a6c12382570a1660649f796a48a1704d4995929b04aa1a9419c801b0d0a142c934827502d20ee495147dd99762b8ca8947d7826a0ce4331837b06ae28ea3c9c97f188d18ee34f8339147653522c6c27104ea275a12ec25d006d0a869b28e6e8427046c0f2c1e52e8e04d20f2c1e504ae04d410995e70d820a842d48673067248e400d866304ea0ffc1dc925506f10a860f28257026a4a6c19c92390d0a0a8409c805f246a51f433a95572d490a860f28257026a4a6c19c858c8427079409a825725361f5c02f8339247218ec09c947d0542084a31dc33904ae4a6c3eb858da47256ba24fc03f2e2508c60548f0c83cb07942eb8685026a0ce4118858d0466091c12a863b0d4a127c343ceed27de492a24fd4b51b6e1a2424f463b8b1a095412382330462257c355882b1052201c8128687303e530431d853b12921e4c6dd46878d5620ac3f893032592363c29d8dc285e70bcc32d458d826a4a6c19c923904621a142c686a50cc609c477693ef2ec11636354851d026a4a6c09c8339247208c400d81850b1a1154b52886107725cf22c6cac7156a4c840984231826a08c43ee86870a170954123833900361a14352850b06f60ddc2c6816915c65322343d427026a1724343425d99760972343c1351eca079434387dd0c26193c3548519026203248148543073a4e340c483748fbb0a041184687826a08c412a81e50c0a0a043438a890bfa19ccaca4687826a08c412a82811eca091c04b907106ea05943ee4231826a08c435283392472006c21d8663867248e4331443b84ea0ee4b6792a2861b0ee43f54231a84e1a1400d81e5026a0ce494d92392e9e04e411842a19e9e41c4aaf843b06e908c640291bb0d0e19d4b2d846108be00dc138823105420ee41ba88cb061a0a42402c80523e90b76544809723760b72409cae324f21fae0b6958e8cc70ce41bb801b2536456433147e3a23657bc21b47dd848e32ec4e794c88d0f360c138951f0461198e1bd843b91960a42200d3ef2cb5079609a8339003607947b2839724721004351827928260ddcc068ae3150d100600d813503ca4b4c19c9239048e050c200843b0cc642448508df68cc720ac4188829100e1bcc81286630d0e344c63c8b391a1e5d9468846878d0e37cc65f96431be91a1e34389671bf21e4e65d838a8d0f540c30d9435164d198e6fb8dfd198a2decbb28dfa8c77361ca60443b83ca04d419c9239048e4b4c0a1813b1eca006c27886752b364dcc2a194c1278a5304c3a86a919024e4cbfb843a89e30ce400d868524d22b8c995816d06f1100600d8233080218ec3559303105620cc3f887a3259238147008cc716fa625c68b4401848e08cc969814302760ce434284010d0e257c995926888034b4c0a1813b0672006c34286ab105620a43f8907b0b2e167496485750cc6100c93c8eed29224dcc65d84610a86100421384f11bba4a4cbee8cb28c77197c425449f8d5620ac3f893030b2e4b244b597e283cb04d419c86850c76127c351827903ca161c776976c8edf15dc2da476189425e423a7c61b286918ee09a833900361a1424f86a304f2271c0f290a30b0e19fc57191d9077218c40658a54893f006c24f462f9ba60d84bfa8cac8bff308467f45f586c250d45918b632a062daa24fc6b11052409441886f302624ff455c8ab50c36540ca1a849f1645172600d92952e9209d41dc458b924633922b5c49f09b729fc29f8c92893f14f429d8a7c888314dc1fdc53b19490f46246972a872b04143f1435db09a353a1acd42f16d10d4eb568646867b3454658433b9b8e14ec6c9431b8c761a9a13ecdbf0a76362a139cd770a7636a212fd2b5238e17ea115d7b513b105be2489624828338246cc413582de176c09a8397003609f418d8517167e54d41db841b04be0504147828d04fa021c0428135072a05bc18d851704e60d4c35386bb0d8208ac327819106ba19ec19d833d23ea0b762fd8461006d08ae342865d0c5e06441ae867d0cf60cf4b1582dc8283006c09a839704fa0c6c28b8b55026a0e5c00d83b7072a05bc13e831b0a2e2cfc360953504e6106c1a98325157615b42b0864f0cb205041ab819524aa587c29641418522406c2fe85ff0cf608ac04c835d027205049b9435384fa144c18d4325a56a2b7c01a898684fb09f40b785db083509f60b785db0bbe09f2177c9ef2b0627ca12fc01904bd09f600d813504e60e5ca9a827d076e3fa4a9a835904fb2e5cb668411181631b4b66936128e240b2139c5d702dd093e2c7824e84835584192416f82de04d41cb93a282df006c09a816f04e60e5c59f8257121105be120816f04ef177420d416f8636090428885dd04e6006c09a8395072e1a14177827706ba19f433b833d2fe6145c13e816f01da46b458b416fa20e0d7419e816f167e0edc1e883fb06a63e342c58a2287f73e342b543d1967e0edc57483538c6a127a13ec27706ba0c6c1208511026a19dc00d8397072a09cc2ee8b3f05de0edc33e868504fa) (ReplayFast.packedGroup 6 0x1604928860728fa41ac2c689d701965584bc88291010a555a186cb5319322f4cab88cec84530c34007822912be176c3568829204a04c49fe8ab9156a540c26d430d8452003c2ed895f0d5a20a481293fd02622ae455a853b0a7a540c53e42298bb608a4558823f09ba5f6a114cab1158e2ae437b8ab4842706242b9414d872607f41f040638a7639d4502400f84520c442e9800f0bb60c6c11482f5026a0c7418580631242033416b8197029a154c860848f2b0d0536947839d0bb6257c355882b10621e2c379814d04250b5e1028393302d084e2a890c10946192cc1c8dd2829b20ec814854306c2430429d84a3230e192cae48bd680c736cc4ed948d1b6d003e2e9822906222ac411f800f0d521102007cab104520a1418d8135045208fc147800f029a06144b08212801f0c6c114800f05ae08fc36c820907a60f2c1ce95632d7e0bd4341819500c649541b79469061a167c8fe8cbb013222ac2978543026216e455a430d8d060c321e9c3db0d8216a41a1c2852e45003e558800f04520f4c1a1400f847e1aa42208229026a171c11f83430796003c92a822906860f2c11f831b08020a14a8944018a62518c29643438d06169418642d7863e08a62e9822884df13e42b94229863608fc2c183930686183c16b82df04de57849ab8229052109be1d9826e86870d0c18d85db08021ac44158831100e1fec3798db313b634e45058c57101110063548343047e0c6c2c18521072657840fe81670ca20654148813d06da1002328c1911545182ea7e946e8b072ac41a1d09d047e1aa41a186c110ee110628e83ff8d4a5f6c0b48954868708fc1a186a9063616a433d86730b0619e41ff821324aa0dec143860b12aa14721a1d09d068604d42e3823f0d52110402a851d0c1708241d64441a0d651f420e955707e65a921d6c2912c3206521a1d06b2fb50c6e11f831b2d424944835947d0c0e174c2ed858106862aac05392af05ba1d849b943438c0e174c2ed85810b1a198a18dcab10c0e1a0cc1b86d924a20c6c188839105be5f0c1f0431b8c0e1a0cc1b858124a25a8411f85db0ba651f42c68656847f08fca66823f075a0c6c00c83930db208142ed985930e23b5c61e431b847e53341d6868324a25a8409a86a90fd6611c32885c1053a174c835831b2a7e2122137c2ab04ab51f4a36423f847e0eb413791d700320e649c096ab0fae5cbc341860f026a51f4ad095e50686029c12a8cbb0a561aa42e98ac884df08fc3ee826f0d520eb41cc85db0db64e02137c6a9075a08fc92896a10c1e04d434183091556174ca3e906b0d4d08fe09a87dd047e0eb42e980190c161a3c356882b10621de440386f3179e501c6d989db141643e4161826f055e04e2137d0f90586315c3a5423f8d1e09bc3ee85db0d5a20cc3d1882b0f161de42f181350b262f3c49f9407009208fc4638813203908fe41886f3088208fa137c5db0ba609bc331c6070ba61604928906b28fa275c065830b0cc50c6e1a181ff108e04f418d88e68fbb208c1d685db0732183c341830d0032194414987dd053a49449c096ab0b821a3c355882b0ef204d43549083023e174c424c56f108f0e64b69974b039a59c40ce86a7814e1a9cb0980368fbb183c34786ab10661e8c414902510561e2c09a88470ba61f74b308bbd2bee2eda423cbb920fe2e9a411c7eb075a303400c4813a20a1d323f5c5db0c0e49442c085d304de41aca3e89d701965584331ca9d0cc6555a3eecbab174a44845cd47d78c1e161494480a72b410c269c18399061e59c4184829d05ad1f5676b8bc88d0f35b4b258c928c77082c90543ad95620eb431d84b58c1e1a0c76d43ad8bb60eb2253c13514a10eb65588ab90c76156434381350d5229440989863158e4e8c3449091291a4dbc9b58617065220ac418882905ea0e741d688070de61e04a3a9287094e19141b584b512b637a23a5c2af169d09be303858120365f841378a9a8d0f18ec2e985db0c0e49442c096a128fa5f8432bc9d70cae0c2c331c055052107de1e081f68caf41aca3e89a3083918ee2ed85d3173118be6e28da7085a35022ffc4a3215517d63229435137517265a6842d1685170614f86508a17029405384f18c620b7221dc6c3039a07fc36d43fd87fa2d6a200c6831dda160c69143fd99ea36548a68d9a86f331c4590918728690d5e3588829204a20c4379882b100e17fc2fa862e861b1b64361425783be195a12ad2891b05091e85b9117147d07962c395768277415491f41398a6e57e209ac13902761a8400d8135067209e41bb8ae302721a8413c8a870cc504ee09c801b0d0a04d419c86a304f20ddc09d974f2b2a198c571824719760e9209dc139026a1a8c19c827928261a14bb6960f2db504e63428139072e04d4ba395e703ca04ec2ef86110e95079609c868503ca04ec09a8339072e579c7b2922d048e14743438d80828702ec044413b84aa04e41cb81350b924b4c91686a5028604ec278425582720e5c00d8685026a0ce4af38f6525a648b40a1813b048e204c3ea937324d2118420d92d507f9084eb2d94850b8104e609a83390036084c34f813904ae172421d87d6827304d4109869f0bba0ce43428139061a0d5c1238255148a145c8a88cbb0802360a1abc685026a084c34f833902720c342ee801b0cc609c413a8357030a56121abca3d0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3a305c5110d3e177c2ec81350b260ff455a81311572294432b823910ce10dc1ce82630c150ff628886d9213a5eb41858285130a0ff24d2c11b12c742744b191989347177c33c858d130909c619f827120aa4c8c52549878aee4decc1893ba930b1a7c340897d8cf219f4bb6497988222f2a343d87d0d0d1336208840f07b235b42668d5e92ef0c34a56486d8bde21b23a5c5930afe104c3a549738d8217f24b5ce791d923e147ce850d1f3d259e1228a5c92cb0ce491d929a92c74fa426c851c92bf09e4a09495b80ba0982343c39310ee0c2c3c780cd0a2607f494693e90aa219bc33a867909be43042c28687091e286c3018f4f2d11255619f976692931a249f8494197e62f5249fc29f11950b76304974b0c62067416e493d8822103c67249238fc6282a484c031067e09c4aa543bb87764ba2480c7790f160e2a473c0d324091d863b085fa91ab4574b1e42d7826a0b5a465d5010b0522fe86983da8d0f10fc8f2849d21810c667928f1f1e3a3cac7948f2f0d0e190c18c48bd86220532343c0e301b63a4216eca3505b90e2e8a287f72b910b5e16b8db7117a0e2c18888ab05ae211c1c9868703fa0f841eb86b9108e22ac1c9839d2052184c8488829204a20c46d98c15269a276c50592752cc91a1e84888290f0220ac3c582ad077e22fc6d994cd0a6e14d43438c9307564c6cafb908c917f42444148781204a20c4379882b0f161de43448c37180e0dac6d9908313fe25046528751075657dc846964a917b0b5c5e7438b85ae2f3ca6f813982722bc45af42d7908e0b5c18883dd30fa22ac42386a9117a153c28e42d7908e22ac45f854307160c7418582d70a4a0ff21c5c84707ba4e6c1c548bfa51e22f66468a29218122ae4559593108d22ae42396012cad21d6a6f8b2287170e2cc034861865631a2423c135108d215e96497ed0fdd213e19598769093069c1e8484787a2208e11993bf14a11abe41588330ef21e2c3d181228cc70a4c42543d18d5e04d4098866307a210ac52893fd158e424441987a310561e2c3bc8689104629f4a188aae8cc70f442158a5127fa537c32b86090262424441987a310561e2c3bc8663104714f40918c928cc7424441490250d1229f4557832b2792212427287d287a304d4528866308564ff4a6f853f0a762b1c0988a7f10f221ec34483a32f6620ec81486f103aa185c1e8466394a2208c9df82370cc60ab42f1853f0a76211a425c6132cc921269e583a31a55211e0988a7f10f221ec34493cb07465ecc3788299107640a406f9115091a0754389482388564ff2404cbb129be2cda3f5c2932a211f7629e88748faf037c865442b88562ac23a5c40f1a7919ce5008a0d081a27ca177c9b905dd10ae0319821085619ccc3e95eb0cc519ce33986af80c66082339c673085657ac03186a90cc61b641c8831111d21e3c35786f7ad160a42357c3112366022455582d50042553a331c66314a119ce031867330411a9e7608bc48ce71a9c33186728d4f0c7c36c860d267246d41c888e90f1e56d4974954f241612fc9a54673885657ac528442b80c610acc3e84a73042198ea6f86578d5e14eca15456ba5d25fa2215c063085615acc10813514a24efc11b823d30c62b1c34783290af21ab449f943f105620c44148807103e1bcc3c0927d02060fa41b586e50f82582430b81308ad7018cc10842b094e537c09a865730c61a3c356893f105620c44bd878b0de60e4444b82930ad6592c098442b88562ae232bc42b00c61aa42f045f597c2420c624442b8bae10aa182c02f06091796b508ad2885f1a5c21745638c0e158a2e3c1df1c19170636c982a820f01a408345b9872e60222cfc1352395162e070916286330f9c2f242db86320b6a2c2c9212925160e45e93728ac7032c54e455b85025f9a26dc1a10ab510ae21591b520360c7caa891b3052110ae03186e3026a60845288ab529be15c40b044018ada19721fec92127d203321e9c68f18a50e5630b842a8717537c18743798c3623321abc48d07290c6e99d9266861f2d6c29d8b6a861b104c2078d448483104c2ce423f87b22592031c5d300c508a630b8d8e83db555cc1a40638d52018c29086a900c6003c11485db03da1b6cc2383570d6220c46d985890a7634e437985f50b1507b635482290bb6003c03186db308e08fc2ed831a8147035c051406384521aa4120806303da0e648eb93812d560c3c186851c861f0e64307838a861b07fc1cc93812d56475ca3e830f2aae32ec2b1852a83db003c2ed806312be1ab4414902510621bcc3fd8241026a0d5c29d83d307fa0de418695030c36339c67781ed19b50f4e6ba8d9f1b2e34c4a0c8d90861f04f4c0740638bb60904114800f026a018c1cc860f23ae4cac92593810a2615bc187838bae5e161494480a715cd0c3ebc392af0399018e1ab853b267a1ac4414902510621bcc415880709b2144c1878c9d00c62f5a187c3fd06f20c341c5950319dd0906114830f048215bcc234241a4a208a41878203001e16042ed860704820f4c1e3823f0b1a0a42187c135047e08a492883d30d52176c28e85810c0e1374a9f840128fa275c187924b0a9e02fc26392af1f4e15ca1e9c22924a2176c11f831b0c0e16040ff85c120d6100409e95a92aae0f4a200c3990b02181c0e680a7255e10741e9cfd12f220fcc250852a8637) (ReplayFast.packedGroup 6 0x414430981312052046a0a7c34306ee082436c814d30fa0ecc20090f7010e13040ca886f029e14b433c902b140110062b98499019a021c07c917f03290dde22f919886871b64bfe88e906ee10048bd820928ea1b04185834323321704c0a8603a1ee285a2e0d137094215ca1a1c09701320d0c3004401826a10dc04b802b013205b44e74377affa1a94289840106ee170430183752e7a5b5413a84970199180e947925526f1170636c851308020ddcbfe83db07ae1b0435f830b21ee033424c85c0880304d401686d911d25a8400e8261005614449478851028a3c441e888c286ef1a9428886d911d25ff420083770cfa19c433d833f1ede181cba0955f0c0618c42f043778db223a420086a50a220ddc13c8f4f23f61782533c39d23ed215e30f885694bb26141904a59852a418c8a24a5584a6018a528c3a32f66537c814883b0de2037c0ea861b27f526e64929077236926467b5937488cf192423385e6930b08cc0314965971e08e45884143803a050a091c7a30efe1e4409149158d5a42443458d54922756445d6490d92ba01ea444c16d2ad205aa2dcc5b1091620ba2a2c06d0122120c38a42ff81be0ad48a481e905fd14364b2953e895707340e4810d2c190e0e16b8018864b04d45e742158a6a12aa09fc13f05d64c2a09fc5db027e556c30285df0446292c011806100a6017402c82a3057a3d3c05f80cb1372197442c8fa7042a3cc4a8e8544827f176c2ef82230466025c525801f00460184029805d00b25ef452885b9039a1b04bdf85d705020a8caad832505d629542ac81a10c8215844c28513070604fc4c88913111205f44868e88870719041c195350a1a42ec19389150d8a2f246aa91231ab926160d086410a3a05d444483830a1a5adc36289159fca24347cc450d9f723a247f58edf0a1a3fca444c97d027e22244c28991122a022c069890d23aa07547f84a51812e080c52882eb241649fa52ac6d52b49294636a955b0c0a15b4ad24a4b844604d413047eb8cca1fac6f74a4583c655222b1d1fb0ac64c2a51ec23924391fe611c832b0ff1159e1ce974085a70164852911105a6159a51dc44b1fd528ae06a96e68b7711ec232881a8a0b038c8d090b284d33e5406e8219026a38d428285ab0b76170c13490df0df245ac0ba8a2b0a0e47b2282d4e70a0a3e5406e813500ce4b5c95a8f971f2611fc0488a3b29ce141c7a28a2b03be42c251dcf951f1e5c64517c6f90f4a214a515c0dd00ee38d4b8c916b1f1e05d4395978300be1684afe4a298e4a1eb4277848914b2009a512c04100f6496c06c8f86943f5dfcc028a2493f7353c1868d34937302fc90c49a39e1639ec0bc8f4a931b111422180c12ded26167718e6708923b824bec06700da3a3248ac48d0916400a489cf271cd211247924839a76e3c7a388c9fb145610b450f467583ba1c42305cb710a6e2d5a2adc4950c7915463038a06886f08ac2ee851c87fb59249d543cd85020f421c1ce931f2e3f0c807900301b2001a1b6c67512f90d46018801f04c10b9e7de84891f8508ae28e869f0da61764484851b07fa08ac173954f07060e441888eff0f1e15942b6835126ae0a3416a435188361a7c34089d90bbe05241b6898506a10c669da831886db18d41b1836d0ab65d7c8718017003e00e4103819f1ebe3a547978fe51efa036c880438384561a7c34085d905ce2424aa785df0c6a146c1fe8149077e0e0c9ab828f051a0a1c4c293df079a3c7c77e8f111d42245478281a510710f364bd8a3f1c0d0e0e115869f0d02176417389d90a360ff40a483830e56182c4c643838bbe1a0448a42e785ce0a1c4dc42e78d3e08ac8fb851b0bbe17641fe868113722424154863502920efc1b1826305020a141eb97410aca15b44ec83cd27be0e0c4db819912f6260c4c78a3f086e244ca958e951efa08ec06e91008457177c28d83fd02921a7c48485d913460eccbb19071045615449ab828f050e28a44e38a9b2b7e583c75d860b136e2b4457082e71e4d15462ec851b13461a7c484976320e208ac1d983fd145e261451d8a3d2332154422f852a947f06644c1861b131d28f634f89090bbe176414889c704c22a6c00f816d2b7d28ee20d856d159d28be4d1918b13460ecc1fe814914521cac4164a2984161594066845f2485268e4dc91f70bbe176413a82851e9e0f5cba085651536268cac7960f0a590e0e7918f1d1dfa0e0cb574a25893a15ca110c221226515561cc92f2860b136418285552dde14b40da8a238ee60b524eec6a513b9286e3489788917b1b4c45e4a17893215ca1e6c3cd2e7927de2c089f724a116a614685a8934b144428989a492c71444289896287fb0ff428e4a158c0e60da1efd79928d628541ef90b6942b5d941d74a118b1a60bc4eb4a078b022a6a4ffd09125fa27fa500c58d12c127fe30d93c30c8e0e7417a95e093f3021482449f7a8fa275a4fac61b1bf527ce30484610ec2232a4f6d6330496360a4f3c6910d263692054cea101520ad478d49df89fa47f2456c093003a025c0168095118622b41308e9d1e1a3bdc0548383079e3c4a4e7d58f06ea273c30049a79486049c4d344018c0a0c7c36c97fd07ae482c20049dd868256624ecd1ed20ea05b24e7c2852e81271e35c86c107c1259e19f8966937718c4a6249b9aa1251ba433c6d9079e5a5c8cc4657ac1e)) (q (ReplayFast.packedGroup 6 0x59acb694269a572210c3799363295e0d4c39642318d062852105c0d923a907ce2d3841a82cb0f9c236976b297a02820a2c1912a7d03e630690fa815304d462f40818aee2f6cbaa8bea801f02a4118400783fa0c7418f80070102003c1458285051e29944408f811cee09a47c1400f8622003c1c98650801f0c740fe81f30416059418f831d000e02041458017028a03e420d85dd0ba6003c7e88a9283e705d40d083bf03e611e4135806701b209bc0e981ef22c21cfc00187ec84df09ac0f9849d063e0c74003808114763fba135ce8903e612741df8145094209ac07081750342074c85e873f12fa3a549398e8e84d70c7c18e80811d2107ce185831d251e573207cd00d1d2a112c8024007863a0c7c00380818926020494784c88103467449080f8800f020400381fd051e39da040c00701020a3c7468165a64e05920a7c06f07190206040800702ea068418e830b063e0efc0f982552c46053c3d987b50e8a430c13590bd03a60a3c7444255851e3a542d882851cfd053e18f830b063a02040f983eb000e05d40d083bf2c461ecc3da87452186095413590bd03a20a3c0a78e7084d73a4414182891f824d6c7d8425582ea0d8c12a90bd1d224034141905b1f8109561b181d104d60a3c73883711cfd07ce0fe81f30417413c049838c83e74b2c0fe839307b65e9435c816791ae18c20b2c49d2331053e281820a8103001c0a29222800f05140fe817503420c7418583bf00ee05940a780810dfe1d140b381ef03a6073c0f98f791fda025432d904f093a40242818fff000e082c1b88fbe83e705d40fe814f01021bfc3a283bf0342059c0f981ef039e074c37c87a521be059418882550a6e4e4212ac55900ee140c10583630aae12747f58f771c9e0dc41b985252c523ef485b8fd282cf07f40a28f9302ea07f40a780810df61c1c0d0816725ee095413784a12332024c763426f83fa3e6212ac1a102ea07f40a780810df61c1c0b392f704aa3e44763849d0126466212ac1fd000e0a147c1420ba412520a0b3c1fd1f29059603b81fd06220c740ca813d02ca036406880dd21d63b3a0b2c1fd00ee06540a2817503420c7404086fb0e0e05940b38255012a06dc8cc904f041612747c9826f25ee3e52137cecb000e0a14761425582ce05940ba80810df61c1c37c814503fa0684137838d04e20c64165825486333dcc97b8eb28597082c03381d724e509c60fe8f9284df07f403b8195027a0c4418e90ea82cf05d404086ff0e8a06841df81ef225a073c79f817501021bfc3a281a1077e44b40b286fb0e0e07f403b8195028a0c7404a81b72332413c24e8f5902ce3ac47578007050a3aaa0b3c03b014211a47ad416582ea020437f87450df61c1c03b81fd032a05140d0831d06160efc94795cd093a12840b28a33036e059c89681d31d5a3d8497b8f6282cf059c0ee8f4904ab3d2c97b8ea882cf01dc142896a82cb0c2c18e928f03fa5734250847902ea020437f87450df61c1c37c8077032a05140d083bf03de05940db816704173e84768803b25ea3e8a0b3c067273249cc7664165863a07f41c983db00ee065409e831121d60b2a0a7c0d901ba3e520a2c0990932466207cc0c5099102c601683d11b66282c4ff8db6810f021c53b85810c0e174c12f8aa700b6176c4b385dd2d4200b405895e5006e1d841f992a68163021c8358a76810f021c058860704a902c605885db0ba6181c2c08a1113ae05941d995612e0a0f5a058c6070b02176ca8b89550ba6275a043c02d0bba148202cd20d086a3ff42d88fba805b04d402c802d086e1444043831f063a466405885e1068600b409a8059086e021c18e91990162258c18f83b30c0e269450382bd0855021e1a183b301f2021c2c086070ba612d454d930b13ed021e07c813500b200b421b851106860ecc04383910f1e03342f080b18d4a0512043c13500b200b421b86a506860ecc04380cd016205162c38279137502c602c802d026a10dc07c85110bc1021e07c813500b2427401684370d4a144436c878f04161afc0a2826f04e202c40a4841b010d0516352851101e21bdc35f814509b2167a0a2c01f2fb503e609a8059213a00b421b85d707fd02c61468f3901f1021e1e8879313263c92016c05906861b6409a802d003a00ac49096a1028a021c0a782610162177c1e8888f11d62144456414f872245da058c6d906862484b50801d026a01640158145010e00b41d982610162026404b801d00560514b5080c5017600bc0a1841f098e214418c40b1818a18f40a18aa4810f024c04a8135063e0c441e590d91d762214446886310ba224c11c938b114a223c2ec888680b30d0c1d981350a2e61f41048059005a007449096a104c2021c18f96a1018a02ec04c8093005e007420f84c707a23fdc49b4087818a026404b89c7302a20149084059841261f41a183b30db201640a7814d138e60540b38573209e021c07c80b122fe0eb20b3d815092a033404384c10bde0d6c552414f80b2145c1a1814f226e46747e886872485053e433834280b308241a183b30db2016436089c70f1e180c8cc405984120d0c1d986d906ee3cf40a7836f06e60dc40b281670ae6062c24c852305220334996805901f1059e0a7816706860dcc1bb86d904123cf41b78a1f256605941b8814d0a2e0ecc1ce9825091e56ac14897373066) (q (ReplayFast.packedGroup 6 0x3ac76a80f71f6e033c06080bf0df21bec3d2870704c60c2418b8f17064a3f0c1aa91711f76193c2df884d256a18e41f18fbf0bc611b4242845886ab220c0f98fa5229206840d2906b033e3dd2192c5610c9e130a18cc1a5060d098e11781691f8a03d47c180eb1daa033c18483171e2e098c1928fbf06325be47e14325819e03ac76a80f51f0605a47e2822f06120c5c78b96f104c50c6607a8f83019e03c473f86f900ce4c7218bc6ff0e8a1bec38381ad23d63cca184c1d503a23f0c7a685032dc9098e7de86f90e4a08bc0b48fc501e239fc03380eb1daa03dc7db826309060b9c7df96e509d6140c7a69631060f149c7ba42638df21eb437e8a2b1f6a098c27596e51f8628a47a68305830a47c2131c4312bae0f8c3918fbe845f03c473f806701d63b5401d808b01ea3e0c07b8fb7017638fc0ba970d02fa085478b91f1021613ac28385031f7a0b9c7e181d504c65c3c37c86fd0f5a342c515920d08623ee47da8fbb07c6277c117805f006d098e0788e7f01ea3e0cb86817502fa3c5c8f885070216220c09a953e82d303c473f80eb1daa00ec07a8f83019e05a41838fc3060a220c131807b05bb05d4b86817d0a060b72131c3051f7a122c1838fc301e239fc03380eb1daa022c07a8f83019e1be413187ed039e3dd2182c3071f8605a47dd80f11cfe019c0758ed5007603d47c184ff060a414c7df848708da20947ba826324350c1e0b480f71f6e184c0788e7f00ce03ac76a803b011603d47c180cf091a075496387b10dfa016444190ff060b03c407a80c102ea172cb8640599cfe3e0cb1081752e1a05f478b91f109d6141c02c8fbc84c71bec38386f902d23eec0788e7f00ce03ac76a803b011603d47c180cf04c61fb40e88f4d02260bfc236822685ff5bac0504263890e089e2938fbe82d3098c7de848b01ee3edc0788e7f00ce03ac76a803b011603d47c180cf02d2089c96386fd21fe01fc0ba970d05bb47c478b422781ea3e0c07580f701e238fc0ea81d3039e07447e18fb91eea3d3496c89170a4a47f40c292552ade5b4c113829082d303d47c1816903aa07447e182758a063d320b4c2631f7a122c07b8fb701e239fc03380eb1daa00ec04580f51f06033c05d8e3f258e1c4c3f686fd0e0e1db487f807f02ea5c3410a82ff1e2e13f428481691f4a415497283552a7d098e0788e7f01d63b5401d808b01ea3e0c06788a71de6141c7e1970d091a075487f425d9cfe3f044b6844d238a3eea10acf831cfe5c340be91b91e2d04e634c83a70c364da202ec05d02721aa409a8bcf04ba0854a6f882b296a1de4128ca6100c508fe14a822a82730c9409c85dd1b0104e609c94b48457185c1c28eb90f22197c42292b883fb55fc777876a8273360402e823902721df43fa92c90bb2282a09cc21511920172058c6990c2a15e41d595f3217e1b2439687f1103e210442185950ffe1bcc7eb84e30f51017611f81391b6e2ac405897a91b665d8c4ed861700ba533434a83930da64e04a5a8579077e17648fb8311117a282c1ce8857143609a41a1823304c60a4c148935705a90176558839301621b4c9c094b52f5236ccbb191d713b61a0434f821522a201745e7832b10e608cc8fb8311117a3bfcbd683b304560c142b540b1826a0974415878b0ef208545588393179e0cac89e823313723604128825d10561de410a8bcf227a08cc1888063296a451408f91511b6e20a48128ab1072636cc13a89db0c120c245559383086e029c05881fd05b909d634492b90ace28b2128c2d704a108fe11f813904ba20ac4638d8115620e6410a8db707465ecc0f18901064909763588d8084a32954a5a423f847e04e2122c83f03c6240211fc319047d017634f8db722a22ac41cc922d067201741198922842b08541fd8c9480bb1a7c1cc8681245a425419c805d13d908fe6d98d390bb2091431a8589047e04d44ed94cd179e36dc50584c30d2a0ca42be825109b21774a5a825d130e150c258925707b20c5a128ca0b0bba52d420d84cd2bea405c2588d6113d235ba122c23f0bba176409a8ab104ea0c1c1a98251048a232a1a9c60907320b7c16c80a7127d0c1e8a8813505ea0c1c26794b51b6653345e78db714161a54194861b0aee1f7a183c52b08be5e5213ac54304bb52d46d994cd179e36dc5058695065215dc9bd93b9107e21143f8881f0f464d8427184711ac233942af88e2847f04d434f85dd047e08cc2ec94b51b662f3c6db8a0b0fc60c9c9bf423f8bb22ac411f8db71b661774a5a915112ce282c30d85770d22106c13a92e70ede109c131825d05ea0c1c18986472ce220543f89361099a34e212ec9670c121a7c1cc82df0522029c9ab9595049e097213ac61b0c120e643fd87ff1086205c9dc86470a860bd4a808583014e0b7a11fcdb3047e1774a5a423f93b61a7c3408ab1047e475c1228251046645446db8cbb04ea0c9c1d2892284eb04d44398bce847f09d46db861706a617646db85930c6a106c69c84c31ffa546c258823e86a7176469c8593083636dc505863526f65e4c2238ffc84eb164c6db9159224a0ee430b82d504ea0bc414885d908364d5c69c8a0b1ffa145426643438af24d8c3308eb8863304e4bd48ab085970be4a204289935e27bc550812717810476bba977b11fa196c08e4271a2b60df2137d721237d09ae35c8399014a) (ReplayFast.packedGroup 6 0x47fc2d5917d255e3efa18bc39d0782342c1eb88ec85d3039c7c180e91f6e039473f80f71f823ef423e806d004a033c06080bf0082497403d85ab0df21c0c37e87a50fa20ba432086431f8a47fc31c8fb90bc6074cb7397cb1f6a17e47df42e981ee3f040738f8301d23edc23e806d004a033c25c8fbf0a4e3dd404681cf13a10b767c182dd1cfd02ce00180c11c7e13fc51092d48007030471f800300fa3ef427d9717088a2a6482c407d817e030407b8fc11f8615747c192711daa03b473f803b01e63edc012807d095e4df47e084731f763edc15682b505623e947da806105d101f603e8fbf017e030407b8fc10aba3e0c9388ed5011603b473f806701e63edc23f8025062e0ab415a82b11f4a3ed4bdc927f1f8a178c32180b31042151c31387ce862f02fc06080f71f8215747c192711daa03b473f82ff804a2354405407d81ee3f042ae8f8301e63edc05f80c124e23b540768e7f08fe0fac234807d1d6a0a6638287a508ad01f607b8fc108d2009405f82ad056a0ac47d28fb524fe178c22c80a30f81000e7e1807d1f7a000c76a83171f0603b4008800b1f7d00460768e7f0076004407b8fc108fe009498480f31f6e03b473f808b00da03dc7e0847f004a033c06080bb1c7e11cc17f920f1f763ed41f884630bc60a643b191150ece1bf438993492c42058c0ed8f4d02ea01847ba811311110a66158806d05324b8410b8fa52bba028c51581db03be3dd40898f4c862f0044045806d01ee3f0423f8025019e03040ea8cb90e2a1c4c3e38059222a12dc73f846908e603bc7df8fbb1f6e015419242ff88e61c8c1f88fba842b03dc7e0847f004a033c02c87cb08ea12da02cc07703c6009407b8fc1017638fc3d886fd2c4205d4b86817d042a3c5c08591f109d61a9427e96f3226a3eec1f1805f211e1432008c06d01ee3f040128fc500223edc0798f8300b23efc234863680b33f140088fb701de03cc0368e7f1f06075404580f71f8211fc01280cf19721c5437c87b12c4205f478b84e900b10046045806d01ee3f0423f8025019e38fc3218abd0b161f2c3e487c71f061bf438387ed2e421c74076816303be3ee47ba8e7f00163d3401d96211f7e044c17f817508e605acb078fbb06e6136482a95dc800701f47de806d1f86009407b8fc101d2039c7db8f8300063efc04880111f8a190c2c540119f863efc04880e71f0607540728e7f00da03dc7e080250dde00442c542e98b4e292a0b1ce7f093e3e92008c5ab0c8217ba001c0e71f0607540748fb700da03dc7e0847f004a033c71f8003097a2af43208fc505d23ed4b7380110f62058a174c7230dbe16f4959401181d23edc03680cf018200441f287131f76445402d832482c7009407b8fc101d23edc55e8fc508fe033c25e864101ca39fc40685ab0bdd000e0738f8301ca39fc03680f71f8211fc01280cf0f961f1c3d88cb900061c7400881752e1a3dd421884eb2c1d028e37e963c80fb03dc7e08fc308fe000476a80e501d2039c7db807d1cfe019c7c180f71f8211fc01280cf0f8e000c38e81752e1a3dd4283960e8007019c3e587c70dfa32e4001807a80fb009407b8fc1019e12f455e86411f8a16fc2f7400181ee3f047e1847f004a033c060808b00023d3403481df0fda1c6c3e387e9096e11cc7dd854d09d649ba000c0f71f823f0c23f8025019e030405f80bb00023e0c07681631cfe3edc01d807d26121c0c23987d11f762af4b838fc4801739fc01d80f71f8211fc01296688003022c07b8fc11f8611fc01280bf05d213ac18b87a51972019c000800b1cfe03bc7db90531f7e11a40518459055a0ad415885e31f4a49fc7da4317804a03dc7e080cf01821f1c25b847324de3eea174cfc303aa022c07b8fc108fe033c6f480250a0e242a12ec0691e9908be18c8fbe804b0df407b8fc101820ba4b8397170b7e141c27f825d256a3d347e180ef01ca03b4772802500d23edc76a8f83045e32e438242e986fa03dc7e080cf018202ec71f8fc509020e347e183a51f7647141f7926f06fe16ac56b85c309d6141c7a6806903be0c5c73f82e91f6e03a40798ed51f065c34045855d075a3c5c02f95070b9a5b0c0d0820a875b06b486a95b085d301a47e18fc501ee3f0406780bf01760bd432182e91daa016c073915b1f060ef41eb8fb911f218a2174c0f71f823f143218fc303be01a424080cf01164d2431487e71f7218942f182e91be23ed218bc0f71f82120406780ef01ca3edc76a808b22160c5a1d2c38d1f8603dc7e08481019e113473f80ef01ca03b47db8ed51f06190c239822f0aba12ea1c6c0f71f8212041be80cf01823bccb2e84ff1f763efc21f844d0122119401980231cfe412407780e526ba3e0c7db8ed51e9a08bc03481d122150df607b8fc1019e25b47de80ef01ca03b4036847d088e3edc76a8f831f76022c18b87050e0e1c4c65c81cf03a23f0c1aacf751e9a062c48b416981de3edc03680f71f8211f40728ed5062e1c143d2875f00aa0d540b493911f7d05a60768f8301ca3b541be8168870b062c7a6437d808a022c07b8fc1104a32e41bbcf7506b7149c7e1435581ee3f0406084691f7e0c961f8872308c6107c7da85e30b4e4b847d2431780aa08bc184c46904c74ab47df422f9d4a05a61468fa481ef03ac0788ed51cfe08bc90d822f02d23f1407880f51f06)))) (q (q (ReplayFast.packedGroup 6 0x75407b8fc10aba078c02c8ed50006033c05d81f118ce05d41e08fb701de39fcb86811502da141c10a8fbc817700147e181d501ee3f042ae808b08fe033c39f80010fda01b47de405981ee3f040028fc308fe000c01280cf01ca03a40738e7f1f6e3e0c033855d00b202cc7dc83c118ce0c5c39f40b3822a07548e7836f09d605ac2a681750fd21d1c0f8405981ee3f040028fc301ce3e0c2ae80e5019e3d34b86978b0e861bf40b440058006009407b8fc1000a07ec7c1811900b23eec0b98e7f0402289402086f90df61ccc38380b31eea02ec8f3912f03de3b5205dc1a51daa07ec7c180b31eea068c78b80570006043c02c8fbb02e60804174802501ee39fc51286f90f4a053c7e080bb10a63efc1fb95232d8902ce02c8fbb004a03dc0fd8173040239fc51286f90f4a3f0429380b2834b01647dd802501ee07ec0b982011cfe289437c87a51f063f0418c80b282e7053c0fd8f830006039476a817300b23eec07b8fc101ca3b540a78003000a07ec7c1811923ce1c1439981a5239e493c7a6962f1ee90696077814f03f60094112414f80b23eec0fd8f83004a03dc7e081a1034a03bc0728fb71daa11cc8f3870f0fa246547e2814f1f720f5c1e08cda834b06947ba81a100b23eec001800503f63e0c08c802501ee3f0473f8201144a010491386f9225e3b5439981ef81d23edc1e08fb9239e066c0828f4c834b068402c8fbb000600140fd8f83023219dc33e802501ee3f0406780bf1c7e069473f820100ce289491386fd1daa0294b1585271f6a3efc23d96e6834b068402c8fbb000600140fd8f83023219ec33b802501ee3f040678e3f01de03947db8ed5008e11cc8f381e70e161c3438787450eea1f448ca8fc5029e3ee41e081f503de0c0c0ba84a923da097441a4059800600140fd8f83023203dc7e080cf00b239fc07780e51f6e3b540458ef31f7a01b423e81a5028a3c5c02181e7013f442c04f42259f6e3e0c7dc83d72305069600181a102e706949278f74828f0fc47df411983a607447dc91cf1e9901660fd8f8302e63d340e880770402019c00180f71f82033c7798fbd08fa01640a386fd2dce3ed41168225012202347df8f7502325792112c07703f63e0c7798fbd00b203a47db806702e63d340e880f71f8211f410081470dfa27420b9c0770402019c0fd8f83000a000c01280f71f82033c8e7811502e63ee419f82251e2e00f4779807b1f7a1be423e805901d257947db8fbf0122342a112c003000a04540c2816c840307ec00280030cf619dc71f817523da5c320fdc00503f605d42b2851a83f707ec7dd80bb018202fc8c68fb724e23b540768e7f000619dc33e802501ee3f0471f96210df21d7c10084691f7e0fc429394851eea178c0f3881103523c5c087805f006e423c1168fa525c23ed2100c0252c421bec3838003017e4ca475282ad040107ee05f80c124e23b540768e7f017646347db800303f60ab415a820185623e947da8225054507ee07b8fc108e60bfa0f3c0030cee19f405f8e3f055a0ac40f340b390a63efa002c1fb000a13fc7de400581663eec0728ed5008e03dc7e0847309d65bcc3d787bf0e0e00120fdc4eb01663eec07b8fc11cfe13fc7de80410a8102ce07b8fc1016611f47798fbc83cf58ac7da41699cfe051e012916c816713ac00180f71f8205a427f85031f7a3d340a381e71cfe02cc96e8f8320ba1594b188f75249e07ec1008fce83cf051c7de8025019e03b47c181d11e1d051e001814701da08bc7c1414782ea000c05f8e7f05ba05e478b810f00be051c0a5820106720ed20b4cfb903ce3e0c0b48ed501da39fc01d808b004a033c28186751e99079e7dc84eb0006009406781d303ce39fc27f85031f7a3d34787822f82ee3c5c0a2c135021e05120f3c0f701663f020b4c0f71f8203940738e7f1f0602ce27f83251f7900160728ed501da08bc7c14003800602cc7de81e71daa0df40b48fbb01ee3f04239847d00da00941848f750a4e3efc54284eb00090c2602380f71f8211cc07688251f0505a61be81e71daa03dc7e0805506120df40778fb703ce3b5407b8fc101663ef4012837f1f4a3a9438787d1232a05a47e2437f86fa079c76a80b31f7a000c71f837f000b03b47c180f71f8211f401280cf292a156425b87c90e6a1efc383822f27223ccc0028fbf1e2e149c18c819123e23dd451c819a86ff015428084f9221a168c33f437d83ce3b540598fbd1cfe0df407b8fc108fa0094067837f2c790e3627596f286ff00ec37d87030e0e1f440508539096d0df60f38e7f1daa0094051800303ce3b5407b8fc108d23efc2938f750176030405f80b31f7a01647c1918d1f6e11f40368f9b0a063d340eb92c680b33b5473f80f71f8211f401280cf03c6016416e87430f960df425b897108d2089e1138f7486fb03dc2af8fc0845f033c0509391045d079e001802501ca039c73f8f8305ba45b407b8fc1000602cc7de80e501ce0b741748fbb08fa009406786f90e021c0c3ba87d106fa079c25e432589d6140c4078f4c83cf15643d6875f00b6039c7c180e91f6e03dc7e08025019e35341928fc503ce3efc2ed97ba83cf01b493981e725810c9601280c1064a3efca4a84eb2bad0df63d680030166039407382dd05d23eec7c180e91f6e39fc07b8fc11f7a11f403680250c82190c7e283171f72) (ReplayFast.packedGroup 6 0x1c1497b826280a7075c3f64047800a3eec005c00100f9001600280d701a23f04bac8e7e800b017400080051e9a585c02384030342156400180011cfe489c7e0856d1f060744bc592030e861bf4b1088830922131c94880531f6d0016201805d0342156400180011c7e042c0c291671f86001473f92271f8215b47c181d503e21d0c37e96211106002c2488397275902d6b1080d1244902ae07080032c421bec37f87070e8a4bdc4b88226800b042c02881830009028e0008473236e3b5204fc3292fae420a03ec191078d018637f80d9000645ac7d24053855a0ac415a8fb5027e3e92012c135086e05c2001c0251f06000c7e08175002315b416484c28013476c26140038022000c0128f832ee605d40008011004a3e0c029820d00c202d436c83bf1c7e000c8d980091f7a0ab412182d1059e3edcb13816280c3004400180251f065dcc71f800102ea00947c180030022014c8d98e7f01ba1b641df80091f7a11f403682d104863e9416382cf00c1014e00880251f0605d4000820e802300247de847d0006128c0128f83037a06d478b8f75002239fc4b68179007a3d34029807d004a3e0c0ba81db1f865b8c28181170cad01f673f808d225501867db90b51f69014e00180251f0606d47ba81bd1e2e004473f85651f86076c01e8009094625b404690c91f79004e96892328023000c0ba93568013000c0ba9357000600947c1800901563c5a004ce7f02ea05e47a685072c1e38fc0b8836d20a6481c24e85328007000c7dd80130022014c7a680691daa035c0128f8302ea000471f83c71cfe05e478b93071f720184106978d248a06840df85650ade3dd43618fc3020a0022030c00102ea00947c180031f76004c00880531e9a0f1c73f81791e2e4c1c030928f00b1018600980251f060f540088f4d1c7e00040ba80031f76014c1e38e7f02f23c5c9838fb903ba01a476a80d7041e06840d990331eea04140308fc3001311fc00490dd1f7e3ed42f982e105820a9a030c0d7011600047798fbd08fa43747da82e12cbe3efc88592f680a70dd401290d91f0500460018fbb02ea38fc008851d02da00cc00f81710d6654c42d084208023141c76a80251f0605d4029801302d600ac03e80d71f7a01b40128f8302ea46e478b80432ab23dd40d4816b01f600c40308fb903b243747da82e1002101860b5802b079e470491740539daa000c7dd801300a6027c0d08f17008613ac06b808b094605d40008e3f078e39fc033850709fa140c7de896d1f860b9c9c28fbf01320fc405180e71f7209c40f080610fda26d497840e7a3fa168420d40a383423b5478b80430d4a00947c18e3f05c24c8c86b8fb903c2004204fcf1713ba0d8c0128f8302ea000471f820d077e0f3c7dc979b033e0cfc7ba81a922ca3ed417082ab2abe1824aed403b9cfe00ec02f84eb09460fcc1fa83f107de551c7df8fbd12da5a04833405380063eec0ba8135003b042ca9f401380063eec0128f83237a000c7dd82910b4e018473f80131daa00947c18175000246047de847d003a11a40a3841e803b00ecb6f86fb0e0e035c0509309034215641074013894605d400083c712da1dec14840039daa035c0ba800108e6000c223844d1f7a39fc1468089051e3e940118fb7056a3a94426870d1f8a1dd4b7640039daa11cc02380530026000c04f80991f7e0f9c20c8135005600740ba88b7029604ac78b409f9cfe11cc02380251f0601f4b8c93090df61c1c29c91e68007014c73f8ed50f56000a009c0531cfe3edc76a80a308e61c243e087cb10163a948ca82ad05623e947e28fb504465ee417582a51f7e178c00940539daa027c011805301ce3e92074d7051e99039e23980d702ea0a3c7db8ea50e121c3c3d887d1232a3f144268fbd08fa5bcc25b84eb0ab2146a04fc175013d01f6240847f1f8a568c7e1402580fa3d340ba81771e2e009473f8051013f0004044407d804a39fc0ba807d013e3f04067c001078e3eecb0784eb23620a341478fbd26ae3e947db8ed5056a1c7a04fc07d004a39fc0ba828d2d7a4d5c1478fa51e2e3b547db808b01a606b48a487052362245c7de8fc305ce01b40ea87ec80fb009473f8175000201f404f40bb8002027e04f80b3803e022204fd1671f863c5c0008f7503464c149ab8fa51daa034c1478fb722921c149ae8fbd05ce01b438e407d804a39fc0ba810b026a5832012c1e302ea01dc0be970d1e2e042cb8a802480b304d40a4402580ee078c16e82e71f7a05f478b970d021603640ba816d09d604d4a9f8fbb11060104932920c8023022c15182ad013d002e085953f1f7600ec03b8883089a141c8298fc123ca3efcba281a102c9001609a814a80071c0cb1e4001800a000c33e852d00020684927800280030014001802500b23b540598f8301da39fc000807d1f7a002c0088f4d019e58bc05d8f74819f028c39b40bb81e63edc0768e7f0006009492781e7036620440bc8f168023045428397048017001403e8fbd1f86000c0ed81df03c23dd47a68fb906de4b6a000c0b31f0603b402c8ed5000a3f0c000800b1f7a00447df40b380b23b5407b8fc1000a3f0c23f8003004a033c0f1855d03aa02ec7dc80b31e9a039c7dd80e90a9a1f943f487290e8e56c40f88f17028a5c32074c0051f86030427584ef24de3ef2073c473297e479a05dc0051f86)) (q (ReplayFast.packedGroup 6 0x3ef40558fc100aa035c0d681a91f063dd48de8e7f12da243437c81471e9a28a41ad414782265c12055d2af1daa005482980aa828b0684935410f892e000482997c51f0603640698e7f1daa131402791a2816b464403d405f9cfe07cc7d280030002190432c8fb701b6596438087752212017c18040559f82035c0028f170086000c02a8e7f016a3efc97692f6816b015473f810f1f82001478b804300060054829896d016901560878fc1000a3c5c001800100aa46f41e38f8303163d3413181d108d2157c063410f9f82001478b804300063eec91391e71cfe1c243d88721021e139c099410f800a3c5c07e80ff1e9a3dd40c591b12c1e0e347de40b588ea02d2073c5d50a3101660028f17000613ac28396851e9900561f884eb000a3c5c0018015021e59742838fc31e9a077caa9905d0dfe588402c8e7e802b00547e080ab891e01fcbc78f82802b00540a38e7e802b035c0a28fbd08fa001478b804309d6000c96e807b21ca1be43d68431002a052c7a685031f8602ac7c180e71eea076c9a740ab800a3c5c0d6855d0155039e2758fbd028a035c00180051e2e010c03d847d0df21eb4218801502963d342818fc309fa0624aac8fbd0006001478b804301ae01ec37c806d0116039cb908fb881cf38fc073414b80064b7482e9631004e0dda0a3c3f100b105161f884a300b225b2087d65d1f86043c95a9053000205147e084d70b9e106a0a2c4eb000a3c5c001800108fe141c7a68257096615740a08f831daa06d493541418116001478b800301fa04fe0ef90f2821f4aec8294105800a3c5c7ba81a91cfe000c7dd92271f8203de247978e81473d3405181d1000a3c5c00180f71f7611b4063855901dd03de2758f4d114e3ef4ae995c081df00048ef8d192b85028e0028f172b621c9c383846f1e6501fe7de848f000238fc03f8e7f2ba6131c2628fc301de3b5402790eb0f7a46ca03fc0a31f7a001478b800300ee036403f86f90dfe1d1407b81a1035a3b54936852711063f0c51492551e9903de2478001098a000c2ac856103e207547e1407f800a01fc78b40a3800a3c5c7ba80ff0346073c05187410e6a066a051c1e31f7a028c73f80d9000a3c5c7ba81cf0346123c001800122de07c2051cf75091e001400095d3098a3f0c0518ed5009e591487140f380060b941788fb71f72037c8c940ef8ab203bc2b68f8281df022c244806d000a3c5c00181d501a606b48ea40a3800a3c5c045848900da156400181db035215b47c180d323a901f627584ef008e583c7a64061800a3c5c00180012c9e07dc02fced5055a4902023c4ef0709002e00583ef008e016602a841c808f3f0400583ef20a63efc01d8e7f01ba001478b803d0ab2000c023904d230a1f2a023c00b0ef63f041f790531f7e00eca298fc529ce000420d85e500c617440a0403b88d2107402d8ed480173eec2ac8fc1001600ec73f81930a3a17644c6400b9f76001478b84e71f823e0c07080051e2e3eec02585590006002c7e181d5008e39fc8298fbf08ca031c76a935703163d3486581a12365011e2ac803b800600bc079400b9f7615647e08003093a002c7a6803b1cfe00bc02c403b8316481a017d25b22ea16ea005cfc11f0603840028f171f76012c03481d1219606840d68ed52cba3efc005844d236639fa005c09108f6119481d4005805e00148b88fba800b0174002800b1cfe011c76a800300763f042b08fc300be3efc24283e708da01f403087c080fb115c7df40618dfa486a02fc05d005e001458c9052807700bc002800b1cfe00ec23f847b1f860166b2e8fbe808f000400291b6805f00140058e7f1f7a00bc7e0896d08fa00ec7dd80dd000a01742ac8003000249acad48ed507e258847df870308d25bd2017c05d0ac2011c7dd805f2b5241aca3e802f03d9011e02e856d1f0615847e18005001639fc06c82e71f7a000c224804100f61be43d68a29241a3d3427583048077001402e85590006028c92d91751035002e0c88058800b01742ac8003000206840028ed5037a06dc7c18f75039e002c7dd803b1f8203840f887430dfa496cb0b8e7e8077002c7dd80051daa06f47c181b71eea073c0e1805d0342156400180011c7e5d6473f804101b207c43a186fd00f6220c8ed930c8017001476a81bd1f0606dc7ba81cf0386015c0d0805d0002002c07b80470ab2000c71f80d903e21d0c3a286fd00763e94b2c8fb7206247ca01dd4eb1c7e5b5c16282d31f6e3ed417396508017001476a81bd1f0606dc7ba81cf034201742ac80031f8203840f887430dfa00ec0058e7f12da45b201dc0010076011e03e8e7e8077001476a81bd1f0606dc7ba81cf00ba156400181a11f8203840f887450ef60182002c05d034215640028fbb008e39fc01d8f8301de3f04055917112d902ae06880032c4202ac37f8fc30e8a4332077c0ef1eea06e40028fbb00ba38fc8f985a5083503de24891810bb6131a077c03b1f06011c73f80051f76026c02e85590006065c4b881c90e861aec1cb86fd0e525884077805d00061584bc395a91f8606141f78f4d1f7a041401340ef8ae63bcc4b6403b808e00147dd805f034201740d98f7501de3d343ac81810ada3f0401d841c81df15b408281d71cfe0344033808b00063f04077872500a6057423e847b09d63ef4079d0531f7d03be7e08e7f01a2) (q (ReplayFast.packedGroup 6 0x157407080151f7e12140ea8091000a3c5c00181af23a9011e037804f002a3efc0398fbb07ce001478b804b00c212140ea800301463b5403e8fbd016e151403a87b10dfa1efc22b840d00f6575c0238e7e80fb00547df8485000a3c5c00180011c7e01f427585071e9a095c2ac91de81470f9c23682991e6501f68f280230066124405191ab00f9028eb9980ac80fb47cc36184cb0d9e146203ac0151f7e018424281d5012201b405b871280df013c00a8fbf00e63eec1f38061000a3c5c0018f752baa1cdc39e87290f865dac236840d1daa576473f88f526ae46cc8cf8f4d1afe03bcb18404f800a3c5c0398fbb0096000c0278f7501fe068c03a8132809f01cc7dd806103aa00547df80051e2e000c71f807d0ab2031c76a806f01b2037c73f8fb7009e40c48f982cd014501be00180051e2e00547df806103aa01cc7dd807d0ab2031c76a806f1e9a23d405d40c788da031a05dc0051e2e01cc7dd804b002a3efc030848503aa150c04880031cfe019c38a86fd00f6492c295888309be4792037c07d0ab2001478b80731f76012c00a8fbf00c212140ea80910006000407e90cb00de43cc0d08ed509d613bc7de93f523c901f603e84c2816f036406f815c814706ec883407d80fa001478b80731f76012c00a8fbf00c212140ea8091000639fc06c90fe80fb01cc7dd80151f7e000c03e8ed508da028c0c589fc80fb38fc02790a523b501d678a95d4808f0184002807d09de011c05d407380c202dc7a68075000a3c5c07e80151f7e12140ea8091000638fc879807301a603647db8ed51cfe013ca7590a520620c5456c407589d613bc03a40b7a34e39fc06c80051e2e00f400a8fbf00c212140ea8091000643fa03ac8a71f7901be236839a80c33f0c00a8fbf0122001478b800300ea3ef4036848307d602dc06b8fc1020a25b407084471daa03ec7dd9357051e0a340c58fb71f4a3d3402480fd00c23ee40378fc50c8643bc03990db0d3610b42768333043e1b2c7814061802a3efc048806109624344685876c81af03dc7e140b79f860004ae88003000a3c5c7e180f31cfe00f406c807b0df201d47de80b71e9a074408740b79f86035c0828ed500b6024c05b8d2700ea3ef400a8fbf09060fac00180051e2e03cc73f803d01b201ec37c87ad08661a5c0368091000238fc08781cf0232074c7ba8fb902264b6482783731f8a44342d68037042e1b7408081030cd213ca087c0151f7e120c03680910fd903ce06b800101ee041476a814501ee041476a8fc101f600547df80751f7a120c036809101e612847e2814f0c861412079c09301c201dc00a8fbf07d6120c03680910006000406687130e3602e48ea87bf0f6e1d1422b843301e612bc12a85051f6d04160028f17035a015207bc0012ba1035e00080d7092603dc26240d7802a3efc03a8fbd09063eec07b80d70df601b40f1809100063f0451280e11cfe1c4c07dc1cf03a20d5207bcfbb002a3efc03a8fbd0906001478b80030ab215847e080e108ca00bc25b8e7f0f921f3438387451e663b548d993570342062cbc58f4c81af00547df800101ae34647e040d78f7e214a05bc0751f7a00547df80051e2e13ac28195d701ee3d32045ca2f24b501d6000807509fe002c96b85d900ff13fc28c4075893a158426585d725ad005600a80752cba3f0a00ac0151daa022c7c180051e2e06b403f805480eb022c7c181d5002a3b540028f17035a015424780d30006000482984eb0a0e3d348b783ac802b035c7e0808b1f0600547dd80051e2e01d405b84eb09fe140c7de8f4d08fa111c90680f7a0be56c205bc14b016e39fc8cf91b300ea022c00285272e9502de06b8fc101163e0c2af800301ae3f0423e806d00ea022c7c180051e2e0c1c04681cf0346082a03ac08b1f06035c7e080e1000a3c5c0018fc303aa157403a873f016e052c39f80b701ee000c00a8fbb0e861bf492d8e7f0f623f0c0458f83000a5bcc03e8047145202ee05d8f4c81ef00547dd84470295035e0458f83002a3eec0028f170006000471f848f00fe0fdc69d9053256a59ec8ef85cf121e144c95082ef026a06ec4db408b81ee3f0406b814b000600547dd808b1cfe496c37e80dd00ce035c07d8f4d028e3dd4046810503b63f0c24c8f9a820b11f438a40fb88fa035c0748003002a3eec0458e7f24b61be439286fd01ba019c0138fc30a4e3dd404681d70e2903a60028f1701f603f407440d7802a3eec00180b70df2496c73f808b8326022a05bc4eb002a3eec3d687252de63ef427f80591f85022e04593571da9026e2818fc2811700547dd810509d6022c0c9809b1f7a02dc7e0805501ae11ccb79847d088e06843d887cb2e02595205bc193091e15b416493c08137026c06b810f1f81026e0458001032604142838f4d09fe3f0c275816303421c5c7e0847f0281022e08284eb0136022c0028f17000639fc06880b707ee13fc2838fc31e9a03f40ef90f3091a21347e240b79cfe13ac00a8fbb000a3c5c0018fbd1106243437c87ad0e4a483405b82e72aa609d20b1d7c500a9041600280151e2e058c7ba81a900aa0414008c1930021058e04580051e2e000c0a38f4d01fa149c7e181df20a63ef417384ef21e6034406a815d9cfe053e1478fb68297414c7de40ab804e13bc39787b7241900560028f1700064abc76a801520a6) (ReplayFast.packedGroup 6 0x45148418b0c805726ac0158a690256291a08cc5ef25dd04560ee836507625bf2089c6a303c9043e09a97fe820b01049be4103a66a2f52080c13517c503ee7b5879d102a532a07bc399249103ce4e9853b13a903be2ac805c81d318542be85b50ffa1ffc403881718ad039e30b83a729160ca434a883f108a1de4403881f0f46420c2f383ed02060f1427281af2399024e8488617291a20c429c9029019214fc37980930c8903761d5947881af1a3ca4040d3868246a2068c1d72c5d02d648c80b4819f182428540c78b0e093a05dc69b02b102de1d187ea814751840518d42816700fc8a593aa815714ec66e40a38bba017469980b30146021c03182530155028e2ed8a55014502ce699909110561de4059806304663a7c1a78a7b025a321a059c5db14aa02cc055c5d30bb635340558914816b03843f040b394aa35341c986d90462028c2e982072b6502ae415877904a232446378b1f05f258d42e98c8a814735346488b491ab2174c14a82c31aa9026e29d8c2a812b0e4c95e409381c611fc137408b81be088203ec6990c360e9ca69407b8d5a20ac41887690de601d680c924d286901ce1d5823e80df4d843f888150fde409430d934d10fa4ee489095e30c8d01864c98847136d017e11983d080b728d446540598a22017202ac85f069d014e00d8bd4809f0a244c7842d1315012e7c48ed9035a3c7200ec1850039011e0f083ae8077161ca2d402f8c2e09a2015c129024e2e4a013c4ef133d00560168bd48027250c0e480eb0ae5004614a834280174c7c4d940098d1622a42da4005806a008c1304003ab763a52000c0111cfe00240238f83002a3efc04880051e2e000c000800b1f76004c27580271f861214015844d1f82141c248856d1e9a132c07e81df0cb243cc06d8fb68057009c7e18013000a3c5c0088e7f007a002400196ff00b1009e00984ff0011004e0138fc10012004c22280471f0600042b680e70995009e00a8fbf00163eec0088e7f0006022a009c00b1f76004473f8009002a3efc001849101163f02005c0051e2e004473f803d0012000c0098fc101ba002c7798fc3219e0162005c00b001218aca73400b8ab2004473f80131f82037400a8fbf0012009c24e8fc300161904017802b209a09b402c402f80263f0400a8fbf00760022005c02700260024b838fc500160fbc288843d0ef6106c4628063152500ae0058008804f00241f78015249610fa009c01100120004248805f098d004600880471f0600540028f170006064c8de93571daa3fdc09a8055136204b44fe40118012011c7c1856d03260b2481b40099c7e011c7c1801300220624000856d26e20022009c0271f7a00547df80051e2e000c7e0802f2bae1edc38180131cfe00f457540138056068402a8ed5008e3e0c017801303fe4d5a017c02b008e3e0c0d080551daa07040da896d0ea64122009c02b008e3e0c0d080551daa06d40e08fc1002238fc01780dd01c639fc7db875300265f1a017c0151f7e009c7de95d70f6e1c0c01580471f06068402a8ed501263f0400880051e2e000c00095391cfe061cbe38025005e11941e38fba805f004400a8fbf004e3ef4aeb87af0f7e565c04d402b804e00447de80471f0600547df80051e2e000c0178fc10056412c73f896d007a037405a402b805e3f040238f830022001478b85590056061c8d98ed500aa06a40678f74805700bc7e080151f7e3ef42418e7f12da00aa017c0471f0615b40238f83002200040c4820e8057011c7c180151f7e001478b8003007a0374017807b1f761c0c3e884b708d25f0c76a4027804e13ac0238f83002200140009705031200ac08b8115004a0472013c4eb008e3e0c00880051e2e000c0d080271cfe00f4b8280e9028e045c7ba838f0aca15b47e18fc112da076c06e958a804f13ac0238f83002200040c380b302d900467de80471f0600047a6804f004e13bc7e18193235a06849ab80471f063b540088054804f012c00a8fbf1f7a009c39387bf2721009e00a8fbf1f7a3d3402583eb0906013c0028f1701fa01b4048800302be009cb18966d06c63f0c7ba8fb9051a3e94024805308b21f04372821b24ea3ed2029c001012a413c00a927510fd013e7a68fbd002a3efc0028f17000639fc01e804f00a60184aeb4053809e001478b8e7f007a012c7a680fd002a3efc7de83eb090601b40238f830122000c4b6970901ee3f0c0ef802723c21c9c10b87bf08b2178c43f90f301b603447db8ed5057e5192027ce7f00963d347de80471f0613ac2778fc30aca013cab3896c809f001478b803d002a3efc7de800301ee3f0406e807b0df21e949c8404b800a3c5c7a680fd002a3efc7de8483008e3e0c001804f1f82014c7dd846d1daa016c73f888301563f0c2b4804b09d6559a025c04b241a01863d987b720ba1c0c870955280b7011c8638f8280a73d340278fc11f7a011c7c1805b1daa014c06880051e2e03f400a8fbf0906011c7c18091000600042b68d1901de04fc7e1405b9e9a013c7e080471f0638fc93681c1001315b4004404f802a3efc0238f8308d2119476a8fbb00b64e947ba804f01ba014e8de8e7e809f128c0028f17002a3efc7de848300da011c7c18091000646f473f896d007a01ec02986f880770fbc01d4047808e041476a804f00d2019c7a688f51cfd013e03080471f82))))) (q (q (q (ReplayFast.packedGroup 6 0x329a050c0a1163d06c643a8ba0814304d4647946119224e2c5ce4047846608543b5881700ea5a84a6f8641055a011c14982b705760bec0ec84a3014260cc10b85628143021c1198215108213744a486ad10561de41a4834f0cca0cb40d880430141076604396a10466085440b86410c8a184c2e98fd103b260cc22e8217098e02fc98541d9842a205c26e89490d5a20ac3bc913d18f6515464140a1810e13744a486ad10621fec1b1864308ea028438487052262099c2da85d31a3623dcc2e81d90191011e11982150ed6205c03a80872d42537c1b195cf23f6184c323864505f6128c10b983309ba2524356882b0ef20d241a7832d008e0aec23a81b100860284384913104ce169c10f4047846608543b5881700ea537c8fd95cf0c2619142518217008d087e051884d051a0a044c0421786c60fdc1f8828d002e028a023c0872d42178c119821510820d8cc1984dd12921ab44158779227a0d24196829b0eca1e54641985d008e032210ac3232041083e5e483ab173902f60c380bc81cf19b43419688811b02340734093811a024a105c08d14a1081e04685b8840302343d341fb811a1d420fbc08d30a107d604691d483e302342f841ef811a51220a9c08d02a507b604685c683cf02346f641dd811a342a0edc08d13a107660469720839302346f441c3811a5bea083c08d020d0706046875a8377023486d41b9811a577a0dbc08d231106d6046938e8367023487a41af811a1baa0d4c08d2555069604690f283470234930419f811a1b9a0c3c08d0dc102e604680b8830b02343894183811a1c520c0c08d0e3105ce04686e882d302343724165811a20ba0b1c08d104d057e04690b282bb023440e41058e56065404e40f982ba041436a815f0bae245441587790f1602a411c83d12e9a0c543de8399242a03e43368293053a18b49d791452502047c0cb8a4082bf175c2c98135122a20ac41887f10ff6317cb5a895913f6057411e82370472201c3f8857912b21d2c04683630c3e5014bcc85e907ce4eac3ad8755024244549e4915682bb04d462f815d21223a7c415939d0256321a0aecd4502564262082c5d70466164c09a815d020a2454415815f15fa36d45a2415fa9be5c42082c641055a1ef418a841b051a385c72181051c9905762eb8175026a0a241198135122a20ac9ce982882b3598c19d414faeee052e2078978828f158402e41418a2e017209dc8d31a3a0acc7d440cd909e0502063d23101e25bda061c69522a501be046806e818309149b3408d811a1ac441581350f1603044708f21117503063c5853b116a3c8446e40af930a501a048c6a30d0a541c6128036811f1e248aa408d811a023c29f8938811f02340488890811b024406080c301220234063886a811b0334046808f07121e4442295031252176405740cd81220334445853d12a103362ef80ae818f14fc46e40c390e214fc4774091812224d4048853b12a50246048805c813318240ce80c7006a13c44f94091812204d428b8e270132023404788a311c24ac411c85dd128d030602e80af0182030c04888a30a76227a048d61121ce0244483894d128e247493e840f0fe50246048808f0a7623fc49385ed1255030e066853b0fb9030606080c3019b21ec29f891c8187006c0608511127622ec048808f12ae1a4c06189470462176c4a68951291217aa061c08d011e08e495888e08183006c71385170133026429d8854813304ac04c853b11b902be4a9853b1269026694b8f20810704d45d84061826a2f2a025c6130a8600c60f182f5146a00a61cc8353307e232a007c31f0052020c02e802d0062177c25f84c1001e384497482da80635a1c30286d70cba18ec1eb8573215a413a007c05d0bb605d4041831f097e1304018828d2f1e022401083d12b5a02bc1eb907100c2003c1ac4031863e00a430285d700ba193c25f803101060a44bc78561251a0f5c7c585fd0cf214b492a928a806300b480d85fd0b1e59f4bc783d6805305d42ef80cd0bbe175c014817508821482014c0830bbe176ca9a8175009600a401880990ada018420d93b4813305d4164408382ea177c0664031819a0522014c04b0bae176c18f86d702ea3cf49468eff07ae24140ba872b00520dc41b783730522276400284fd027500a60b58031003e462c014404b8bbe0c7c0ba828d26ae554404180c3251a0f5c1c9839d21720f4404c814700963aec060954d032e2cbc4d396d8828f42b4ad640c3851a05d49ab955101da022401082a9078e06342ef85db010654d418f80cd07a202640608b0916b22de44d3840f1e490306469800f024e2fda04ccaef14864d145454083850e0a342eb85db063e0264010801f0046020c2c880c10196030c24d80830286561c21b40cdab261482061c31f018624941eb974126e212fc42c40c382860c7c36b843701864a344e3973927d61e5a061c143063e10dc9ab83630002030c1b795211c46390c8748e3881871a944b080c3256a4962061d6d50a41030614693572aa20c7c2eb809900420aa40418143050e030406183b30199030e179837481830c7c2eb80990046007c14386d70c9a4fb431f892507ae0dd41c992528133050c81a8089018203b41eb863f299d025e04b809901860314b5440e5831a022407281c8828b0a844d1414186925ffa09fce250d8504ce18d9408823b) (ReplayFast.packedGroup 6 0x1b042128d4d005e336c058809b107e17646969503190902c61958c84813700c428b87710ef20d2c0958d24811b1b0401884251a9a1824017809b185234d469788fb19b60ca430b857929160e9c84382b1107e211411e82370ef21e8c8a3808c81371b0401884251a9a02c428885171a4e1dc4150802f0062026c0ab82170563522ca85929e842f14ec11740b18c12024e29d8d3e805f1b040188093005e02c421286090c1e30bca308d59042e17646a8421792223534156806f287634fa058c21700621764c0e82a528c21b0404982a71a9a006c35c80b11862259445240b1854a51841948e0b2e9900be091802f054a5182017c02f0126006c0588b8f05625d0c58842b1812600c415885d9185902c601880b1056217649d18d7b1a910ac601880930d821ae4b5b91f706223bfc45290ad191a0ef411992e905da0b5414889f926ad02c6017833100361b0435c82b305625adc03988a515fa08f405842b38bb200c2158c3311aaa01cc5a3402f805e048a153c5df006100be01796b6854b1774018402f8062028404982a500360efc01885d9185a2f1c34a8329294600bc5338b46854b164c32085e3077e00c4152839d23ee1842152c691005d0a6e071883c842f006c62f409381264e8c105cd7b00b9024e018801b00b2024c44e8141086d024e04980310bb201646a385dd28c209c4091893100361b0435c820b114a08e45ea8b9d2be6201cbf7420b80621774a3085d9003609c46a88c8b2e862f1a091c03101f3177c6a640938062024c050c5dd28c1024e00d8271179235646489743169100c66998031026a024ca3086b110561fc40508bd5029e2562050cd330062024ca3080a110924efca6f974d0d1208cca3086b110621bcc41588070fe25ad44ac80f91a4a57c42358d4d1e0e49da07cc6b10d1220a4634832b275d0286a3086b110561fc46ac89fb12b1024e699803100ba024c2c98a5d0145024e2ed8d4d026a22c45ea80a1149a024c5e440a1826a2f542ed8d4d01421b641c982050fa9028609a8a5515fa2f542ed8d4d175a0be487c85d3178d00c602e8d33042e1b8c0168d3301f21ac441987a31a9a04d409180a117922eb448990291076519c4ca83c30c26150c0188afc81435adc699821728c21ac441594df02461e2c3bc829b01422ccc10593cb2fea0a642c382930c2625ca14dc29b07321ac4415878b0ef24ebc14cd7b303c609d2091cd33042e03e437181351a9a51840918299155a29345468a7b00124f2cbfa866315510a6609a853f177e2124a3041239a66085c358883328c204d405082990a7e0a9457e8b4902462cca152d4df177d0a6651b94df149903e610b953501f24e8a138c02d00b9082e09a94611a66226c57e8b49168e02845998689041503e6699821700ba09c43588829204a20ac09a860528c203e43b881ff2e9a0e6418a887705325ada150c53b1a890a66a3093af0f161de43f8829904ea0a6e66d853b02410a660a78bad12261fac2ca427587460e2a138c6b1105604d4a308f6b18bd085e699813504e20a6410b85db1a99085e35888310de620ac3b4821700c608cc03a8274853309c41b18593014634cc09a8a5515f909d60438bac84e3176c6998d4d04e2350c347827500c60a56119807a8513448412142759a6604d46a180630466094c1908afc84e334cc09a8d4304e220ac3bc827500c608cca038bc284eb350c0318233280e2eb45df8231304d09c669990231a8509be34a83ab120218ca136c2391f5d096612c806284d34c94a6c4267902641fa131d3590ae50986119835284bb16c4000413b91a604ec7698edc84af181c2d442558c0e51720a6d28f00b9017e02f913c800f001c0a640cd819a5ffa094c00b149e04a45e5424f85160f5a122d407227a30020d2c1df0349090e9e79179091a0e9c19487a30efe1bd41e183c5280e41b406f81d50369089e6b98da48447089c67e85d302434ff402e8cfb19ca08bc68186b110621bcc4158807044634040908cf70d1a04d41218cff287e57c418642439a0a2ec40418399044634041178d030d6220c4379882b0f161de41138cfd11e631cc74f91450466047c44b8293053a4a040cb80711481048667d813504463404672822f1a061ac4414902510621bcc41587c50f161de43f88083055a23c45d8851326f2492c6828c7313c2065c22a8cdd03d63a7c8a2812103f64a04256840725d611da10ac47f03c20852117c2270bb233f2041c22719fa17641178cfb166e340ca6f8082845f089c2e98cfc845b0a4c9f1418181c611fc0c04215842a0eba113c227045a340a113c2270bba33ea116c22719f62614358882b0ef204d45d8913d18e506a6348861b0aee1fd43fd92c9275616d2004c61b0aee0d8c3588009278e58d4a0d902910624eac3fd86f322624b9ca2a847d01c606a2113ccdd04463404672893d095a21f4682422599ba089467e8c190d321ab441587f119ca297c1138cfa844b33742ec8d03045a33ec49e8225166e513c0414225844634041168cfb19ba17646818c190d1e3394256896905ea24f49808233108e34143568829204a0064112854306a508b604185d91a06297460c422780c608cc09a8321176108965cb909e844733742ef8d030bb633ec2eb8cfd127a0582110c135101233ea10fc39d0715085e0238062842b1d5c0c041d98362)) (q (ReplayFast.packedGroup 6 0x15ca020c02f1ca61a0c2239672801b385c03380410d02003427f85610a3101fe340807e801b010400680b50d6e1af4b7c865c80cf00bc0209675089a11240a38e608083010470b8067001a1a0c01780b1097e106c72684491c9e141c2eb8444816300bc34186810a32141c72784492ce501060338e172cea01040068e550d0238ac0ef864f1cae123405d81752d8202c205dc0b503ce390a049c6810a39019e05d809300ce384c2838e1b1c3e2b2c70c80bd888e00ba05dc09300ce003405a86b70d7a197434180bd1ca600bc226841b0a0e02ea05ece3102b600bcb83844d1c59024e033800d016a1adc35e865d0d025c5c0498e130a3a084c28c4093805e1adc340851d0a3215cc0c48e31089638ba033c00d016a1adc35e865d005e019cb8b80928177396c72e844b1c31019e00685d702a219040ad92b50176019c0ef8e651c4247247314067801a175c0a8815b256a02ec01780690c8202f470f8e211c3a019c232847f01de06ba05dc0b5001a1adc35e865d02a2056cb838e4c80cf02d472380e31c2900360178e17001a394c225844d00ce39343bd8e4e80cf019c05a8290811b02d472140678176385c00685c5011a00ba006c06701b6003405a8f3d05225a34bb740db8d0215b407a81890a41019e70b80db0176003405a80e900ce03d40ca8adb01f503d634080f5207e15b426585190922056a033c68100ce15b48224067816a2b6c05a802f01f605d455280f900ce2b2c72d4067816a019c7198e491c52122c0ae406780ce596437c8acb1cb238dc72f848b03b903ee34085210a3a15840ad40e98d0203a428e8507005e59d407cc4491c9d03a601780db007e02ec00680b502ea062456d8aa51596393c2248e591c8a397c71b81d303e1036e05d800d0d0600bc06d8e3d0892106c71d40db816a2b6a068c24d1b9902ee34186810bc1003600681f31c99003670b80410176395c05a8e4301d21a0c34082810002034424885e1001a414c28c851d1ca215842b68175090e395471a81d503cd00362d58e17016a390c06d8e570ce213ac27f85071caa257c715848d03be003479b8e4b07763902074c0bb016a1afc35b83e101ea034424891ae81a31a0c336866b0d02414205dc0bb1c2e393c060c449005d02ee34186810bed02d605a86830836393401780bb252202f62268e528177393c017844b1ca602ec32c91372d2502ee337959a816b0a3c70b40b399b2335430b8cd0816338ac70b817b1c69028e051861f0c2a37f2054cdf3087237d2051c9f51bf10256289805c8127385c046ce530896393a037c69307564202017c2b3005e6072029c135086d00c61d387830f3a20fc75b80bb078645e406f854903e900be029806f00621b4c01786812066265a037c05300de00bc0188d4b27aa0e644cb406f80de014c6488053169204d45e4832b06c6382c051406f80a630c45a48d4b00a604d45e48ce300625264a3085db0a2e3534288877105f2349c4de90891921014e037808d00a600bc018813515fa177c1528d4d28c24f745d68913012501be046806f026a2e72037c2a5006251842ef85770756014c3488d4d0c36188c88d851f2f46030c41f806b04ca3db403784e307d2042402680a8811b014c0188095016202cc2ed946102821dc4046857707560ca434897a702ae1e0c37a907d0ef21e2c7b688450a96501c99b84d5262a08dc30f87388167025405883ab0652014c3488d4d0c36188c061883f10821de43c588070f0a501c8a291e906d60da402481ab01fe086c0eb80d10e721cdc2be88e502d20fb47b640b180a65d34be48c89073200bc9ea8030812b048c02980b101662cccb5d802f012a00c2059c05301622c7c1d18093014502c601780310d0202c49d183990d8502c601886d1153e00c436986d10d76322466f80ab8c361a4405940938aee186c98a8a7929425e8c41f88411086037c0d4855f0fe21ffc3ae936125ce1f44238967680a7014c1538d4d012600c40518e0b04720c9c1958bff0d3e1f8a029c135054e353430d80930d222e3c5ce80a1175a014c9a6839d00ba4a3cc144053975a20fc403976504e2014a050c2f92b39024e04982a528c215dc09a8691006202846a6861b293222c41078b9d00b24c5488d97a30662030c693883f047608d440f810909a2134c3f89361015311c410040a18aee04d41b182ad0d2200c40a08771001e2eb4a0483290efa1ddc3e987f5147a138c0554093806201f407c408d80b2349a029c05319c100be0548031014200c407c808d01262d240178ce305f203ec7b589910f3a205475f83c3203e120405a4093805e024c66d8093011a02c46a68b43047218146979541190902c6049808d01622d0a059c3a30182540a058c9910126186c01885d91a59024e018809301f102ae0188b4500ba08bc61582390a2243f40ab8d268127024c04680310a7617645a28d3d0137186c4c84093805e02aa046c05d2d6e182404d809301361b0401884251a9a023434f83630c12164c340861701620c9c330832d065e176428886352ebe106c7fe9005082a10243a5806d017a03a2058c6c1006210946a686170136023428b877106c618242c9802f0bb2144431a8d471a4e106c7fe853b03d61054204874b12064dfc54880e9046e1cc43ce87fd102a20fc837842f0c8e1b24a818153034602cc0bf409b8062) (q (ReplayFast.packedGroup 6 0x16c08384110a7603e2083c02f00de016c8488829204a20ac3c587f10036041c00c8109027a30cc304894f016e300a084c02f00de016c84888290f0220ac3bc841b0036041c02e8559108e06841d380e902960edc7f440e9874e1a24a039083047a4a7c37887d72509016e037805b0036041c42380190d6220ac419878b0f4603a46298beb29be4efc5b582330c120e64b308cb081d31de429d8c43141252cc5ed405b820e00bc037801b02ea016c08f8137021203a409f410980ba156442381a1212220a441990250f46042409e94db1cd6409c1d393cf160222e41e2848d05ee07540fa410980ba156442381a10a760424a7b9027091a048a09bc01b003201bc017810700b60ab408f85e3026e1a24848882b10521fc43bc878b0f02051c841814b02c25cecabc4147828e2e4c619834b0cca253a09bc06f020e03a40a38c5281d31a3c356882b0ef2420cc03405b801a017442381ff02ea006409b80f72e963e9c0cb80a702a61a3c356882b105220cc3c590250f025fc402d853b173e03a4650405b908e0064658868f0d5a20a48129027279e150c309805a82a7211c1cc81471726314c848882b0ef21e2c13a8c02828f211c1cc86b10a7661c44158b910ef21e2c14c8c00826f04dc09fc13d021314ec08493bc827b2e4c629938b162904de00c85e30d1e1ab4415882910661fc43c587810f4604dc2078161129e1674332853b172e07641e18367224e407209bc68f0d5a20cc3d18829204a20ac3c587f1026e10440b0859d027a2bfc8828b9e827b3dac1218b5a826f2f2c7b58b4a82470e9c34786ad10661e8c4148781204a03a445988e307865e5c06f81f482132e447b58b12820f00bc037801b0446104420d853b19ea03e61db83351fd103d6344868f184d01be00d806f026a03d4022984a81eb23440d0817501ea23045ca8bf1074e408c97d883b205220ac41488330a860754246878b204a1e8ca6d80df03ea44fc5f692bb229e2e8a07ac17501de20a441990250f02614ca6080e99cd60c8402483290d1e0dac3d193d929ee0e9c41d932f0486536c836848d03aa16bc13280df0306041c9d340d7878a0f0c06f868f01ae0dac0e88267198a511ca7b883b091a07d2037c01b00de039e09a8b0e80df03bc414878110561de4084806f055a039c07c8c49183a088a073c0ef106620a481289cb10b627948bc828903ed01be084834501de20ac3bc80f5034220cc3d18829204a01bc4e5885b2c7e28344d089e522f20f0c81492fb03aa0bdc246853503e901be07788330f4620a43c0882b0ef203e40418c49253e238c0bb90828037006c07380e905ae01bc084cc61144e3af46e0406f85ae01bc07dd7f9141901be16b80ef10561de407a81a110521e04812878b00ba156407d8c49065201bc65340fb85ae03e6077882b0ef2278a07ac9b70bea420c53740efa1225b2a074c0ef0d5203a402e800d2c020e4c36c909d251e144c3c780070ca20b8c131948324ea04f409b983715821842077c05d001a03a4a7d80ef212220ac10286d90722039c16b80f5023e5b4c18883dd073a323441d90291202150c66085730c3e131c2eb8cbe81eb003407494fb01de081436c839101ce0b5c9e48cc11dae1ef466140ef81d2039c16b802f01de37f46c682d718c21a3c356882b040a0e44256896905ea0f741ce8901198903be10291dc81d3039c16b83d104660c84c2540e780ba003400d80e705ae2e54347802f17de1aac41886f301d20814c1b8bd1095a192c17a89c681d3006c16b8a5681cf003400d82d701b62c0c5ca805d01ce1814c1b8a5681cf006c5f88bd5212220ac3c597251745036e00686d707223bd2063c017005d01ce19880728177185c5ea40b5a00a4f5c2214041874601049e5403ba12220ac3c58ec50076592a058c23100b901be34a83ab2fa201bc89c86c906ae0da2049c6130c360562048c4111ed10236256802e810b1044017407f90661e8c415878b2a92455488f95108077184c01d4067ae3e5d44af585870d460244c09860120860af41eb4045826a211c1e882330642295a020c68927923a7c3788049055e1d32006c041001a0114146818b01260a1c72b80010a0e02c42d88e4e808b01fc0228041016a1adc35e8067028e1972033c041001a19ac340806680ff0114020800d016a1a0c336866b0ce21afc34086bd00fe3bccb2e84ff005e17ec28e8877050e0dec00c897f1c99011600680bb010a011404980c702b50116006828d011a011471c408d83220032022c00d032600340228acb02ea0a1c01780db0342023402086bf0d6e1af472b8e2b1caa393409f80011c6a01a40ef848d009a03f410c80df03b606140c387210809036e8d9800c808b1a0c34080850bc219040468e23056a01144df853f25bd02162d5800d01760a3402080b5050e02c40428e391cae38ac72a8e430002411c24681df03de38d205dc041001a02d434186b70d021af432e85e1050e0a342d58041016a38e472b8e2b1caa394c7218001091a077c07181b48163003405a93571c72390c00084231c45019e14380e68083017401780b51c86019c72980e30082003434186810bc20a1c14685ab0b7e000471c8e4f0846086423e84471c4605947269357237a062c71a81d11c55019e24a800d01e2131c020c64f001a1adc0208e4f0b7e213496b80232092) (ReplayFast.packedGroup 6 0x1662087c0130a7a055c54740b180260f4404cc3990c1a057402e407f8d6220ac3c5877919362f5467782991b35017e5e5913d192500560f182f502460f24111401380fe004c16b8099002a017409a86b110561de4016959317aa017c5954015826a026400982d70d6220ac02e8f6b0029026602e807f00260c7c358882b0fe24cd4119909d07a101fe03f86b110561de43f88135013202c44ac8b0709ce2d9a058c07f0026026416b8b7f005a182a04cc07f021e02645c180b11655026603f86b110621bcc04c864510561fc430b802f1d4e2daa04cc10f013201fc358882b0ef21fc40b99145032602c604c801305ae1ac44158779227a08f403f9145021e1e2c3f8882906c6164c3448163032205a405841918d121ac44158807105215e430b936f2b7a53942a184cf2c3905ce087801300fe1ac441588070fe20efc5988b2b266a5dc4b56948c82d309e40008247250203fc0e0410f8026038613882d68133004c16b813500fe2c2c0048b0504f2000457c809904e22f5204cc2d70d6220c4379882b100e0d8c1df947f2ee20a6ca46407f80260b5c358882b100e1fc402e8f6b00fe026409a802d17aa040c4ac86170c3218545fa827900022eac9ad8d290eaa11ac1f387bf08ad0266358882b1ed6043a03fc6b110563dac0878013026a0b5c35888310de6191c32280e310563dac02e88070fe20efc0168bd502065fbcb1b40138026537c03f81908027068c03f81910d6220cc3d188310de601fc0098b8701320bf41e480e10c95026603f81350d6220ac3c588330f46004c598832b03521de48a281950fe202649df823d046e22bc5c3816910621bcc0dd81af02e619142528b5a82e701fc09a88470d6220ac3bc8b31228a065445793bf047a08dc3f8809902e61d9c0cf90e5170e1e2c0d0861925c2066c94041af8c8e070c32541a987420f140e78386813315ec2ca84e701310656092809882c715ec8e195bc802701fc9df8237047a1ac441987a310524094415878b0ef21fc402e8559108e0684344811d165a226400986f10792515c4b483a90c3a03840ca401380fe211c00986b110561e2c414902510661e8c9df811d165a002459482790d120d8c17e81a9213e1b1c1d4861d02c506a603f805d0ab2211c358882b0ef21e2c414902510661e8c9df811d165a0bf411b8899047a1fc40d081a920520f1430e81d5032b07d40ca802f0696101c19781ba835301fc42380130d6220ac3c58829204a20cc3d193bf023a2cb417e8009165209e441886f306c60ea4362864508fe058e0b18000832b04ac59140658d1252349b7947f25725dc417e81e108fe019208ec1a107465ecc9e493cb2b924e4c8aa80df01fe5f3439d87670eea4b84b2196dc8027065403f81910706178c4f593bf046e1ab494286f1105620a441980df0ef21e2c812811d068e0c3c41d902903aa12340098b0d112a5eaa009c28900262cb20cac6890d1e2c6a03fc847032a01fcabe419397062dac273895880ff4ef435888290352065409a81af0fe200bc0c9857112b201fa0d7cb41163a2bec59e82230d1221820cad3bd1ed606520d4c05d0c0a4a642f186b1277a064c7b581a300fe55ec0d8407f8ef21904195913d00fe0c3a0d1cb350b2614ec1104195826a064e0a781610bae606a0c8c6b110661e8c09a97ff031214ec5f582230362625c580418995fe2ebc5cf989717b502665b594df17d501161b1833530d900de0ce8099006d004e9af8363077e00641d3878d0f3e2104b0d964b078a427cc2e81970526078c2a186130a5a573c02e8679008a07e42fe86b90d82004a040c0810caa020434786ad105220cc8128289026a55e2040c3630032178c347833d073e062409a947b0d5a4a14187882b1052078c1cc87f10f161e0448080812e750626a60833d073e1a3c52a947b061d061e206802e830707fc36c88be82ff185c1e193690f3a1e8432f88070de6119a047c08f2fb1005e017802323de005a0bdc9b70056263ca4c897a82cb174c11340f7900e1fc42bc839512b1003600680f682bb0034950415b801a10ea0acc00d306d055e00687bc82a700346c1414b801a54320a3c00d2c5104fe0069568827b0034a834137801a3b6a091c00d2465042600686c281f3003433f40f589b629fc0958a4881bb33645fd8dff17125d0c70740b196fa2dfc5ba8009170501d603a810901f204d402d802f01ba08cc09182330d6220ac3bc80b101ea1a2409b943929c104de1198321138903d66218d6d069a2822058c2330d6220c437980f512de14ec84c8321005602c462640f5864261c206ec13501ea507407a80f9026a5ffc35888310de600bc09b813d119a03745c8413d8c36508206ec13501f25ffc3588829204a20c4379802f119a03745cf41378ba6016a07ac0f9026a5ffc35888310de6016c0178beb17960de42e98be280eb042402d8253021208cc07c8135026e0424119813500ea088c07a957327520c8409589c280eb1ac441886f310561de43b48019021208cc09a805b00ea04f45b589a9161652cc58d413d8d6220ac3b488310de60064084823300b601d44149025026a04f458a8af7213204ac4cc413d864244842e98b04826f5ffc091d4ef06424ea4627812b13990426031805a820f42441e986ac81f3176c02dc13500b501be4bb802e80b701bc017801b0836)))) (q (q (ReplayFast.packedGroup 6 0x17e2538135300e017409a806114aa0194580805f2ffe01c45ea8617291a40a417a82f9073a0f741114071826a017cbff806114aa0194580823101060be4b1a85d30201019602e8061026a017cbff80650a864f1c09a80610ba6606a032c1352ffe019c0328bd480cf0964465824900c5019684888330f4620a4812868914aa04d4a4692b905ea0e741ee853b0311018609a8009161d017e00485db01cd015600494c08097501c89e80548077501c89e8b0c805300246e0812117c200a45614037a12220a481288310de6517c2ff947e80531abc6534015823a44f2009c0df02bd002600a8009108e004c1c1805d02ae178c16b82ad005253bc61f8d9f125e33c435683a7105620a4419902910761e2c3c087a3091a3274bf895b92a9240748aa81cf011500a600a800905ae00a460b8cf500260e0c3048c712bee00ec6764029802a00244238013070618241cc85e3055a00a4621868f0d5a20ac41488330fe21e2c3c087a319425cec7a396608053424441987a310521e04812882b0f160054004884700260e0c16b833530ba20ec3098543146a00dc600954922aa078c17a8028806f002416b8015066a4f0c34480130706178c15682892e76012a00ac53b002a002416b8b9700120b5c1128847002601740ab8107105620a4419878b204a1e8c1e182f5006e314c0408dd2806f211c00983830c121a2405b9393205e150c13040158012211c02e81a10ab20b5c29d8225180632c434786ad105620a43bc878101d204d45d04009802a14ec03080b10026182404b86a900be00dc00a86b110561de40328c9d001214f464c8a7d0732019c1938339067e0d045cf834b0256047c4e980cf02b5019e29e8a7d193a002464c85870d4603e400983990c12025c3588829204a1aa4270810909be1b6c033807100fe148c0528613146a07e465d829d0c410296009945705ea1dcc1a9407fa4c6465c29740678b0e1a8c07c852924c61e1ca074065806e3282030c0150d6220ac3f880b1006e017c030859509c6004c2cb853b1052409441886f3100e0ab465086890fa6087464d8c9d11b6019463840618a7615e464d405f802a14ec07080370162004c1df86b11052409441886f3055a326c64e88db03f63282025c135173d00de009804b0c1200dc09b805c806f012c00a80b10d6220ac3bc801300c204c429d805d006e2824538805e806f0e640068609012e3d940ff8bdb228a047cb6981c71f4e259c053803680c3005429d80b10096004c30480970d6220a481288310de620ac3c5877900ba01849fe8cf10732002467686a30b0e01fc44b806705260a7414f93950c26498c230845f129602945d791450fee4a02052c33906bd01fe119913d175e0ce4125825b02a5019e2a1801307321ac441886f3112e0d4c14e812280c3004c30486b110661e8c414902510561e2c3f893932a924554bfa80b70a86078c17a86130b2e28d4119802907a1012e00a80b10026012c030853b00ce1ac441587f112b2102c20b93350d1220a4812880718d2087419b807f19e24ae41c0977080ff1ac441987a3105240949c9954922aa5fd4b21848d01be075449781ba80cf14f455b8399026a01fa030c01500c214ec6cd40618d6220ac3f880150ef22564b4a84e7228a017e09a8bda8097005403086b110561fc4009805f0d6220ac3f880130096366c119824080c302c400a86b110561de43f8801300c2012c119913d02060904009824b2ea20ce4358882b0fe208cc2cb85751b2e24b40048d8f0d46054a030c6b110561fc4009805fa66a08cc025c20b07a1005605886b11052409441886f300260ab400a8d69123635b43448c9300be359ca46936f28fe185c95c97f50095017e02f86130149017e00a80b11ad235b40048d650026324c358882b0f1628d4b32829300be47a4030405f8026182400a80b11ad2324c6b680091aca247c358882b0ef20e741d1822304160f44033823300bd02960098015016235a46498d6d12361ac4414902510621bcc15697f520524e543229457009707840dc40158026211c1cc80b10d6220cc3d18829204a20c4379882b100e1e2c1568135014a1a8c02e8d7b04d2088c02593bf0466043c11b801511be32c40328cab0b0e225c4b3829d024603dcb81813d019d048e009860904f21a8c35888310de60bd418986472ce2184c0f240158d6220ac3bc878b1052409441987a30162211c09a801300ba35ec111804b277e043c119839904d2029441886f3228a0a6408f81230c12225c07b8015057e0732091c6b110561fc46e7830d12b103de1cc800d112e0d4c13581228097004c42386b1105602c402e8d7b044604d441987a31052409441886f317ce2fac5d080f722aa5fd49c9954900962f52052c8470026082c009884707321ac4415878b0ef2088c0528ca91b920a6408040a5908e04d400983990d6220ac058805d04d220cc3d18829204a20c4379878b0fe2058496484710466043c00497310c96373c17a860905be0b641a980a502470a74c00410faffe32b408e8dd2816304d4358882b0fe202c411993351156004c3c5877900ba1b54087822302460e64006951902060a646554123904602c2087c6b110561fc405882330482043c0d38bda821f1ac441588ab016208cc3f8933500ba090408780130c1a20a4812878b034e2f545cf80b7029e) (q (ReplayFast.packedGroup 6 0x1b640038d7b2b121444bd6856126ae43ac92080168167018c00a801903fa02ca091c205019104867ad81771f29004600a8010805f113c017411d885200ba08dc44b005d044e226802e821f10b401741078b02095207bc58104ad003e09a800e81af03142e040758b260bba033d50301a1004606b80632ffe019c019801101ee037c03a94771002210c98a839d029a0322082c065020714ec041401180ce018c019805d2ffe03dc03a85d301ce004407dd489019103de05083a30cc208fa077c279022500c61d3879d00620f12051c07f0a76028a074c40f005d00de1958329006d02060418239010d018e031853b010103462e980de8013002406840e7801209f206ec00901b9024e00480928167002405940e38012063a070c00902090276004809c81bf002419d40d780125532069c0092d05033e0048792819b002413940c98012046a05dc009132502e60048a928163002463640af801254ca054c0092a5902960048936814700246814091801235aa045c0091881021e0048b58810700245ec40818012366203fc00919e501ee0048d9c80f30024499407580122eea033c009175101960048be880c700246e640618012314202fc00916d1016e0048b8480ab00245c4404b80123682023c0091ba901060048c9e807f0024597403b8012335201bc009182100d60048cae806700245fd40298012374200dc009026a0c7c00a83110032006c13e80d1005e0244059401b80120c7c2e98a92803300245c28b810c2e2e2200ac00917f602ecbff4013814602a2004c00914aa0052004c013001203ec00494c100be1a2400d8e750031006e00d801500be002411180290732329cb6886b1105620cc48087a3148900a600d813500521ac200dc05d002a00246bd98208027005452a805d0d6220ac3bc805f002644f400cc00930e9004e00d8019002600cc00a815703fe0d8c0ba86a9083600d47c78e8b0bc2036401f80790b5609e437c800121be59fa01ac6b110561de40178015073235ec3c5805f001200d2019c01b00261ac44158779005e00541cc81ff1af620c43dc878b00be00240c5841b006600d62068d8d19d60a6464b403380ee00bc35484511f1e114c7aa815708fa1784147828703a216ac7ef81ef00010066009805f0032002419088ce8033005400d839900ba07fc01980190bc60684009817500be0024077882b105220cc3bc878b0f021e8cb6693e1120204bc1a38c0901ae31e200dc0130012502a009c01514aa00246e08945006633ec00d86412da21a2400a82ad205220ec94286f1091a07540094033802a61f402e401b801236f467d8dc12da21ac4414902500123704344805f25720104653401580ba005401b801b010e08c403098628037016c00a805f212220ac3bc80af0076016c848882b0ef2005401b825900be04d400d854300ce00cc02380630466012a019c0350066160a023c037002a176c033805b0b020964b5085e300be002409f929300c660f402380411649006e01d805b212220ac3bc8015006e160412c96a10036176c02f883b0192184caa28063306608cc74f834f025604b402a806514ea04fc56a40658192184c03182332a8a1a249e38065146201ec53140658b020964b50813f02c901562709317033a1d2406980f28077016c00a80370bc6017c02a80650076174c0338543278e018c023800916760104594403b80aa006c02d909110561de401b8689002a017c03182330076018c119807b30d1019602a805b003614f401b8689002a01940318a31052a298a032c05f003614f400a803700c6011c14b4055802a176c55c805b002a015400a8985002a174c00d84d100b600dc30385810bb6017c74f80670a8603243ec8cc90b1a097202ad09110561de42ed813500c608cc066403780b6424441587790036005402f803700c608cc29d8244806f016c00d80150bb60d8c03280550a7a14ec64d92290db20efc8488829204a20c43798689291a4dbc95c947f006e11fc0f083af01c608143ca8869017101c63c587790726081410f928e80cb0d8c02d801b002a176c29d805500ca2c84914909110621bcc3a782f9291a174c6634065a12220a481288310de61a2458e88d918fa31fca46936f257251fc17d821480ab016c848882b0ef2015400a4061802a297402f405b803614ec65080150d6220ac3bc805584a2017a00dc015026a006c358882b0ef22614a8c401b80be005402a801b044608c409a802d00c608cc89d804a80ab00542e9801b044600542ed836120520e7402a8063049e082403a4055802a176c1b080c90a8640a41ce801b04464a3c1e683752a264954296401b802a176c00d80150ba60d84bfa8cad20520ea4064909110621bcc3fd882b100e0efc00c83630d1250d497f864511422d8c5b281810afa5e6490f85e8803700542ed801500c608cc02f86891d3e2c8c03d8cac802b0154004940d0d6220cc3d18829204a20ac3c5877900aa002400d8cfb00be370409a801503b1006e00480551b822d8402f8ca70656017400d86b1005a4f244158dbb0f16599caae81ab073a4a3c561405580b6018402e805f00121ac44158055072600b4947909d040a564c1ce82f512023314660948d198501560328055001261ca02ac05f00c20154358882b0ef220cc3d18829204a1e2c00a406580125fda030c0093041) (ReplayFast.packedGroup 6 0x20543c595c901e9005600a805d01ce00241c9801700220d3c0c1877d005a1fd499a8062802b039c0048393068a003c3208239007e01740088877030601c417a802d102a0054323400f8012038c007809d2c020322004c0c9004a04d40188035003203d403f803300c6003436d8609012e04141cc80a3005200241d180ab01be011c020883f0a2600da020c3a3020a011c3ce883f0081011e30483990f1624048f482030526059cb3240418b0e0e8c30491552a920bd40f180370aaa153c26c80a70a5611840a540358066018c051803100fe00a4004809101060104052808707460e64304800d0db600d40f189010f3a20fc8aa950305ea037c3518587006e144c2a784d90aaa14ac07c80a708c2456a01bc0cd01de1a4c9a1403587460122019c0a3006200a401980e7006a00dc0418041010e0e8c1cc805d0a6a011c024c9ad1e02065c08f812b1afe0272023c3a300f215e430b81e312021e7441f915525721b3417e869303aa072423f8485277500de29d80358066039c014861701ae0242019c0a3006200a40198065006a024402f80af06560e64307817f05ea08b411540338052185c05180310a76020c020808700ce0cac1d183990c1e544414982b9294100c6051802905f202a407a9897259a1e8411c86f300a6039a014c07f01c5002605481a100fe00dc07a80b1006200a4023822300c21a5402e855900660e6405b804b05ea0bf4024829300aa018c004826f03c64d9a024d511210a1e343c580490f0a1e7494f90cb2a91015630482d9012654f2025d4150f3604e4a2880630526212c06f403380be0be48f18098806301fc02a807f015203d4018805b01020d1404586950a76021c019807312ea028407380630526181c0494031810202c403f80f5015200dc02a805b0732068402e85350a76012c03c80b7023e04ac092809d03fe35fc48081970f0620fc018808f01864a7c8bc82fd0c3a069205bc69507320ab48a28f010eee078c8128781225209bca81973a8133039c09c80d080ff017405b807f00be0264064407f816e04d403285db01ce01fc11c8f19006902de09a8103014601fc05c877d0eee1fd4812912901e6176c073853b0192055c025808704721fe42cd80630c0a02da05cc0f30192176c073913d0472055c05c407f8bb6033a033c07f0f222114033402f821e00ba06bc57901ae19149dd881508d653d206bc4712239034e0698e8b02363fd2069c0bd02263a32062c0db1e4902ce29894850a5902a609a8104811714ec02540818a7601fa03dcff91d22030480040538ba61d3c06f403380f601fc04180810596022a00cc53b00bd0046008806d213a0322008c06d00220c2c064928f025e0ef2008c06d024600cc00c86a100da0c7c36c801100a6054426c857302de143a008c311063e04d400b802d0ba6034c031801b0022039c2bc810680a704d4036810500a601b405480170d2a0ca484187770f0203ec1b4405380da0096025853b008d006600c806d02450066019831d06220c7c09a806d013a1b642b984c7091e031406b828f00a6009464688bf293e5e747ae86c10d8a498c2e980dc802b005400c82390165041e52c80f5806a03ce29d804081a7017c05cc53b010d02a6030805b8a76022a02ac53b00f500ee74a8ffd01824012019c03300da037c185831f026a005c01d8231005a181c2c081070aa2052480d8001051e097c7348f27023616c4795855b1e5d00ee18f806d0172037c02a805b01a6018c2be8311063e0bd400b8779100e45142f480a90d221b1c42186f30c8e00ea02dc05b01a7205418f82f500da034a02dc06d00c615f4188831f00aa0bd440385e90152016c37980d280b701b418f82f500b61ffc40b80d38c8e038a02dc84300da005c3bc914506220c7c1df931503c2034c02d80e281a701b401f405b900e1de484183de80ab01b409a806500da04d4081403380da0c4418f82f5026a037c07380170066034c073805500be104c04340558aee2b72019c0e726c21fc440a80331e6a0154a43805a806700cca4397fe80eb01d4339406d8bba14440368921213a4a3c029916881d703047c892211ead036e73480c11e4d01b628885d9026a005c36c83bf0292106c79280bb1e5615842b695c51e5a3bfc7828f270912075403680c11cd2441c147828d1d423c7c41b8f10817702f40898f27131a39a200bc017026a03cc10480bb01ea00ac09885db001e036c4db800b12f603ac0994131802e04d40798209017603d40158983026203861d580e08263005c09a80f3041202ec2ec898f0332260c51f86910d9220fc42087f10ffe41cc2ee89b70aee4d8405e92e681e704d400b80f30bb2144428b898f130603d401580e102620eac005800f14b6188c42087852f4e294a098c01701e6145c36c8eff0bb203d409a85dd02f503d600b81350a2e2144288805281e7005c06440eb810a053c03a80e9024e2aba070c0f501e5005e08f95891af61b6410280170ae6564c0758511233e59ec07084fd0a5503ae08f95890db2081400b857301d635ec49081a1077e15648cf90eb007230340168053213a16140ba851700363e646ef8e94802f005c097c6d9000e248484e91990aa6014a00bc6d9000e04d4ac9811f040a0e4c0e38d7b2b12556400b809d233e15840a2812f025602440468028825f5ffc0468082802f))) (q (ReplayFast.packedGroup 6 0x583c008400580ba003c01980050036078c0018b6316ba00540878e8c80070174002805b004a003c01982f91d0e0a2c142805100fe39f42228003047236e2002c025001e00cc09a862f1b7a2d9c74682390886001473e401f8066003c014805b004a05f40bc801b0c5e37146de8b671b4e08e47b5879d0fb61a7427b83c48037016c012800f0036186c6dc8b631ed652a200dc0330052016c92f93671645006600583631e3e3a841fe8f10802f002c0308961028e0dd2005c009004a002c00d80950a0e00cc00c816b2c2a005a00dc04902e2002a00cc0831e76002a008cf571f2205dc793400d805e1eec9b0400b80ba003c00d803300ca002c4c68445191a0044744400b80ca04d40068019003600cc2ac801f0042008c005804f1d1a3fac01e90ad01023e44910812d0095008e09a8065001a05249458865215a0202010c01f0032006c006803300ca04d47ab8f53009e42b4040928a803f019409a800d003200ac4c78983003600cc01180010042007c2d88f531ebe323400491d080430034032855900423d5a011d357026a406c13f828302760b544bd4021a6ae01dc7f58ee3215a010c04080871f2205dc0d681d11312061c473401f931e013c08785b102ee534402f4019803604d4032800d029200cc7918ef1191a42b422280811e4e3c140e8801926ae0a3414782871d4200247888f1f000203548e88219040e3cba00cc13500ca00340a4801b1e4642b40408f05006632342228f271de200640628e690e56007406c800b0e2215849368f2d12ba13bc02f89c903da027a00dc135001a01940a4803300363bc400f8e69006204d4032800d003605240198ef1003e39a479380c5003200742b0856d24da3cb43958f0514d613bc244800b0e22017c4e481b3013d007e9ab8ea1051a0a3c1438f111e3e5f94000401b93060384015400d8082003c019801b001a005603181ca801b0024012801b001e005403280c709461584006872b00ea007a006c00f002a006c0128009018e15842518033034201940318559026a527400f80211eba008c006895b005a01340758e8d1ce213bc02f8227004e02146d589e70c5e31141d397a0804f017c5b68ddb1bb201f462a40238c6a011cbce402180ca01d200fc03300ca3dc47aa8ff51ff613bc3888227143221f450e401b8ada00540078033018e110c1fc8078802b0104147805500ca4d5c03b8033026a00542b0856d2eb203c42558089260a0e64010802323ca006c03d806902760aa407b807100ca3d547fd84ef010d006e01980651ea63eac7c68ff1004e3faa00ac05500ca4d5c0198135003a006c00795ad2c1a0634a4e93d7088602fc0868111095609ec5198399000202cc151806b01ee00241a885ef0276005403481b71fb9006e0329357003e0244b47801a803f0154032806d00723fa200dc06526ae050c01980912092008400f802300364f4451180072c720aac065800f087e118c00a8ff7011e022a00dc01d00aa01949ab813500363fa476f8f231f5611cc033d5fb15fd006e033853b0035024602a80630ae607147c685271fee006a047c05500365faa045cd971b3e187c6c840879fea0f1c74640838066017203cd05308b5006e00d8079188501c6033808500e10116042818700b1006e00d80448103006c106407f803621b203dc01b0e9101e600d833480e7006c8ac407180365b32036c01b138101a600d89ea80cf006c5cb4007ac22001a032c517000d018e368800680c31a7c003405f80364a4a02dc01b0445016600d8cea80ab006c1db405380362ed2028c01b13e1012e0d0803480930504003401d800e050400e4047802602141b0401d800e09dc00e8006807300e4003404184ee001a00ecff9003a00e62ee8074803b04d40ba8039008e5cfc020801d20a65e1c03d401d803a3e5402380392e7e01242b292470a5d012602081750a35010600d8007026a00747ca804700725cfc0ba851100824f5ca8281bf0d6a042402485a52f05012697c80c6808f001c02c81752c1e05b408b801d1f2a05d4329851a803b04d401c8e9102fa602c795801d018e141c1824041803604d401c8e9102ea08440a48f9502fa3caa01cc01b026a00e402081211e5601447ca81752b5a4d5cb9680bf1dce3f8cb06949d029204347bd80e507320ee41518fef1e863f52020c00700b2001c09a8175007e3cacb078f7b01fe00e49ab81711dce07141b180430bb20a1c146898d131e00047d89001023a070201fc10b2c1900e601c836302ea5a3c9ab8287051e3ec4773800107fa3f8a01cc00701da05d401f851102e25a3cad6935701120f1c7ad8fb11e56008c01c8ff900d203f42b2900b03be010480085d9088501061f28489050e0a3c0008f41043206ea01fc01b02ea582a01ac4a70036001c09a805d0a2e052429f803509d6088c2ec85df1ad201744168037803607a40938f052ef65dd42b6863d088a3cac41c828f003100d629f805d1abe00ce28880068063539cae28f2502263caa016cfaf1f5a030473e40298d221a4c11340258bba001a00dc05d000e145c03640199cd2046c79340178986031a00acffd201a02f48024011a9ce57147f481131fdd003e2ec80068013177c003c0a90192002410580090726005402e86d904620814008887722f6001ca5b815505ea006c1ce84a302b2250c0cb800f0c92) (q (ReplayFast.packedGroup 5 0x2f340068bd28027002c02e800f006604d40328007000a4f5c22180250836000c6c68d851ae201646c48b510c36043c17c8011007601fc7f0400b8a760002003c0010a7604d402e8065004a00040098003001e00ccb64800b1406266c5028a090d22186c003400b826a017403280250002004c001800f006604ac0338bdb17a62f5c014800a802701d404281872d8d001602e802508360004007803300ca3c9404281870afe001405d8d890c36007408c8f2e801700cc09a861b000e014c0508ba2800f4d842bb87ef0fe21e6440a85b3286a043c02f400380ba003c00980070c6a000c0008025000a002c29d8d951b3e18546cd40138006000402e802500ca04d40a4898308363c94002c08506b9000e001813500ba01940a48001004a003c019800500ea02140c380451b122acc01b8bd0800b0174012841b026a01940a48001001e00cc7928a3f136e263c0cc8ffd10fa5c5c0468ff5025204ac027400380020174012800f000e18d40018005010a002c29d808b0c3608a2005c41b1ff9001602e800f000e18d400080250066019409a801308363ff403a8187025636146b88f2f021e02d2001c007026a250420d8ffd010a1a9a000c05d004a003c019813500022f845f38beb02022f742bb810f25ce1ff43f8814f26c1000602e805b004a003c01980650ab20004002804b00165034b598af5152a21e44c48abf0aee000a005c05d001e001402d80250732001c31a836108363ff40058dbd1b7202ac653400b80b603a43a588190156324a002c05d004a003c0198dab1b8237240878005000e18d41b0900529ce01bc7fe4005806a2b32000c05d00b600940078033000236ac6e98dc116d63724087869705f215dc7b58e0b0f3a1f6c3fe8667065a0cac1e185b7022a13d2000c05d00b6009400780650002283c5098a0d01362672000c05d0096016c012800f00661564002800116c62d845b38b5d114215dc0878003a5ce5e4c3fe88030a9615243f887a326c241bc07486ed0309000602e8025001e00cc00880030002002c018841b0189002e007803300ca04d40a49787037a015c00a80ad018d000602e8011000600640058025001e00cc00b828500a201fc000844500360c14039837480373c447978f27047216c46dc401980160194019806112120094007813512b657fc01880c4802f00441488f4f0275004609a806526ae0a3c14682870276000400b803f0031001602e8025001e00cc032801f000a4d5c147828d131a00443178dbd04da2d9a008c11f0096016c007803300ca006c0f1817700220be47a88fe12c1e071454a4011823e00cc032813512f62d8c5ae81c5021e) (ReplayFast.packedGroup 1 0x900ba00cc0328135001e009400080030836001c00293d70886002c00980851fea00342e48b52801b009420d800f006604d40088f3501a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36538 : (runProg 6 (evenMask 217) (s36538,get4 s36538 0) p36538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h84 h92 h93 h100 h102 h106 h108 h109 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R (R Z7749 u28 28) u92 92),(R u1 Z3 1)⟩,⟨Z798,(R Z4853 u102 102),Z798,Z798⟩,⟨Z1706,(R (R Z5420 u93 93) u102 102),Z1706,Z1706⟩,⟨(R Z2770 u125 125),Z5863,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z4094,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4970 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5519 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4472 u100 100) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5198 u106 106),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 Z2221 108),(R Z5614 u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3357,Z7068,Z3357,Z3357⟩⟩,⟨⟨Z573,(R Z4737 u93 93),Z573,Z573⟩,⟨Z1458,Z5308,Z1458,Z1458⟩,⟨(R u121 Z2538 121),(R Z5736 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R (R Z7401 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4889,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5439,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2837,Z6018,Z2837,Z2837⟩⟩,⟨⟨Z269,(R Z4213 u106 106),Z269,Z269⟩,⟨Z1062,(R (R Z4992 u100 100) u106 106),Z1062,Z1062⟩,⟨(R u71 Z2023 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R (R Z6891 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z443,(R Z4528 u102 102),Z443,Z443⟩,⟨(R u84 Z1227 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R Z5651 u127 127),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨Z3415,Z7120,Z3415,Z3415⟩⟩,⟨⟨Z652,Z4778,Z652,Z652⟩,⟨Z1556,(R (R Z5330 u93 93) u106 106),Z1556,Z1556⟩,⟨(R u116 Z2589 116),(R (R Z5752 u102 102) u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3617,Z7478,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4934,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5462 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,(R (R Z6454 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4289,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1106,(R Z5014 u106 106),Z1106,Z1106⟩,⟨Z2076,(R Z5573 u93 93),Z2076,Z2076⟩,⟨(R u126 Z3208 126),Z6932,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z480,(R Z4563 u106 106),Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5246 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R Z2370 u45 45) 46),(R (R Z5669 u100 100) u106 106),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3470,Z7179,Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z4799 u93 93),Z692,Z692⟩,⟨Z1614,(R (R Z5353 u100 100) u106 106),Z1614,Z1614⟩,⟨(R u116 Z2646 116),(R (R Z5778 u106 106) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,(R (R Z7592 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R Z4952 u93 93),Z915,Z915⟩,⟨(R u109 Z1914 109),(R Z5498 u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u57 Z2941 57),Z6634,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4383 u93 93) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5594 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3319,(R (R Z6993 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z518,Z4666,Z518,Z518⟩,⟨(R Z1340 u92 92),(R Z5271 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2485 108),(R (R Z5710 u102 102) u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z7259,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4828 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u92 92),(R Z5376 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5839,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3743,(R (R Z7690 u28 28) u92 92),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R (R Z7758 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z803,(R (R Z4858 u102 102) u127 127),Z803,Z803⟩,⟨Z1718,(R Z5425 u93 93),Z1718,Z1718⟩,⟨(R u126 Z2807 126),(R Z5868 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z189 u100 100),Z4108,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),(R Z4976 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R (R Z6839 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4476 u100 100) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,Z5206,Z1210,Z1210⟩,⟨(R u108 Z2225 108),Z5633,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z579 108),(R Z4741 u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z5740 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R (R Z7424 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4895,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R (R Z5443 u100 100) u102 102),Z1768,Z1768⟩,⟨(R Z2850 u23 23),Z6190,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z294,Z4239,Z294,Z294⟩,⟨(R Z1074 u93 93),(R Z4997 u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2038,(R (R Z5546 u93 93) u106 106),Z2038,Z2038⟩,⟨Z3071,Z6902,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4535 u102 102),Z453,Z453⟩,⟨(R u57 Z1239 57),(R Z5230 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2339 109),(R (R Z5656 u100 100) u102 102),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3425,(R (R Z7131 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z4783 u127 127),Z657,Z657⟩,⟨Z1563,(R Z5338 u93 93),Z1563,Z1563⟩,⟨Z2611,(R Z5759 u106 106),Z2611,Z2611⟩,⟨Z3635,(R (R Z7512 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R Z4938 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z5467 u106 106),Z1822,Z1822⟩,⟨(R (R Z2902 u54 54) u64 64),Z6530,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4332 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5018 u106 106),Z1114,Z1114⟩,⟨(R Z2080 u102 102),(R Z5578 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6937,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4568 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5257 u100 100) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z5688 u100 100),Z2418,Z2418⟩,⟨Z3488,Z7196,Z3488,Z3488⟩⟩,⟨⟨(R Z702 u110 110),Z4804,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5362 u100 100) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R (R Z5782 u106 106) u127 127),Z2658,Z2658⟩,⟨Z3690,Z7605,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4065 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4956 u106 106),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1928,(R Z5505 u127 127),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6738 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4412 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5048,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5601 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3325,(R (R Z7000 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z535,Z4688,Z535,Z535⟩,⟨(R Z1364 u28 28),(R Z5275 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2489,(R (R Z5714 u102 102) u106 106),Z2489,Z2489⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩,⟨⟨Z770,Z4835,Z770,Z770⟩,⟨(R u1 Z1668 1),(R Z5380 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3756,(R (R Z7733 u28 28) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7769,(R u1 Z14 1)⟩,⟨(R Z807 u79 79),(R Z4864 u106 106),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1726,(R Z5429 u93 93),Z1726,Z1726⟩,⟨(R Z2821 u102 102),(R Z5872 u127 127),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4981 u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2010 71),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R (R Z6843 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4497 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z5210 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2274 108),Z5639,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3382,(R (R Z7085 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z587 108),Z4748,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 Z1541 126),(R Z5316 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2556,(R Z5744 u102 102),Z2556,Z2556⟩,⟨Z3596,(R (R Z7446 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z4922,Z859,Z859⟩,⟨Z1787,(R (R Z5453 u100 100) u127 127),Z1787,Z1787⟩,⟨Z2863,Z6214,Z2863,Z2863⟩⟩,⟨⟨(R Z298 u102 102),(R Z4265 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1079,(R Z5005 u102 102),Z1079,Z1079⟩,⟨Z2047,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2047,Z2047⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6916,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R Z4542 u102 102),Z461,Z461⟩,⟨(R u57 Z1248 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5660 u100 100) u102 102),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3433,Z7145,Z3433,Z3433⟩⟩,⟨⟨(R u46 Z670 46),(R Z4788 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1579 u23 23),(R Z5342 u106 106),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2632,(R Z5770 u106 106),Z2632,Z2632⟩,⟨Z3645,(R (R Z7526 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4942 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5471 u106 106),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2911 116),(R (R Z6546 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,Z5023,Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z5582 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),Z6945,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R Z4579 u106 106),Z493,Z493⟩,⟨Z1319,(R Z5262 u102 102),Z1319,Z1319⟩,⟨(R u109 Z2429 109),(R Z5698 u100 100),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3495,(R (R Z7238 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R Z4813 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R Z5367 u102 102),Z1642,Z1642⟩,⟨(R u116 Z2694 116),(R Z5786 u106 106),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,(R (R Z7644 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z4961,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1935 46),(R (R Z5510 u93 93) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2953 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4429 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5053 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),(R Z5605 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R (R Z7043 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z544 u79 79),Z4712,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,Z5295,Z1384,Z1384⟩,⟨Z2500,(R Z5719 u102 102),Z2500,Z2500⟩,⟨Z3547,Z7300,Z3547,Z3547⟩⟩,⟨⟨Z780,(R Z4842 u100 100),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z5407 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2751,(R Z5851 u127 127),Z2751,Z2751⟩,⟨Z3776,(R (R Z7738 u28 28) u92 92),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4870,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R Z5433 u106 106),Z1734,Z1734⟩,⟨Z2828,Z5998,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4197 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u23 23),Z4988,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2018 71),(R (R Z5537 u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4511 u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5219,Z1223,Z1223⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5645,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3388,Z7102,Z3388,Z3388⟩⟩,⟨⟨Z620,Z4769,Z620,Z620⟩,⟨(R u126 Z1546 126),(R Z5326 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5748 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3613,(R (R Z7452 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z882,(R Z4926 u102 102),Z882,Z882⟩,⟨Z1802,(R Z5458 u102 102),Z1802,Z1802⟩,⟨Z2874,(R (R Z6362 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4273 u106 106),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5009 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2053,(R Z5569 u93 93),Z2053,Z2053⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z469,(R (R Z4551 u102 102) u127 127),Z469,Z469⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5665 u100 100) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3446,Z7155,Z3446,Z3446⟩⟩,⟨⟨Z684,Z4794,Z684,Z684⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5349,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2640 116),(R Z5774 u106 106),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3656,(R (R Z7588 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4947,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,(R Z5480 u127 127),Z1894,Z1894⟩,⟨(R u116 Z2923 116),Z6570,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4369 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5037,Z1125,Z1125⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5586 u93 93) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z3306 126),(R (R Z6972 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨(R Z1336 u92 92),(R Z5266 u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2454,(R (R Z5704 u100 100) u127 127),Z2454,Z2454⟩,⟨Z3503,(R (R Z7251 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4820 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u92 92),(R Z5371 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5804,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3716,Z7652,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4081 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R Z4966 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5515 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6784,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R Z4467 u127 127),Z386,Z386⟩,⟨Z1197,(R Z5194 u93 93),Z1197,Z1197⟩,⟨(R u108 Z2216 108),(R Z5610 u106 106),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4732 u127 127),Z548,Z548⟩,⟨(R Z1390 u92 92),Z5301,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2512 57),(R Z5732 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R (R Z7356 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z784,(R Z4846 u100 100),Z784,Z784⟩,⟨(R u65 Z1700 65),(R Z5416 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2761,Z5857,Z2761,Z2761⟩,⟨Z3783,(R (R Z7743 u28 28) u92 92),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R (R Z7751 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z799,(R Z4854 u102 102),Z799,Z799⟩,⟨Z1712,(R (R Z5421 u93 93) u106 106),Z1712,Z1712⟩,⟨(R Z2771 u125 125),Z5864,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u84 Z179 84),Z4096,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1002 84),(R Z4972 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4473 u100 100) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1206 u23 23),Z5202,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u108 Z2222 108),(R Z5615 u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4738,Z574,Z574⟩,⟨Z1461,(R Z5309 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R (R Z7413 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4890,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5440,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2839,(R (R Z6062 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4215 u106 106),Z270,Z270⟩,⟨(R Z1070 u93 93),(R Z4993 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,(R (R Z5542 u93 93) u106 106),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,(R Z4529 u102 102),Z446,Z446⟩,⟨Z1228,(R (R Z5225 u93 93) u106 106),Z1228,Z1228⟩,⟨(R u109 Z2332 109),(R Z5652 u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3417,(R (R Z7128 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z653,Z4780,Z653,Z653⟩,⟨Z1557,(R Z5334 u93 93),Z1557,Z1557⟩,⟨Z2596,(R Z5755 u106 106),Z2596,Z2596⟩,⟨Z3619,Z7482,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),Z4935,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1815 u100 100),(R (R Z5463 u102 102) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2888,(R (R Z6494 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),Z4308,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z5015 u106 106),Z1107,Z1107⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5574 u93 93),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6933,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z483,(R Z4564 u106 106),Z483,Z483⟩,⟨(R Z1282 u93 93),(R (R Z5247 u100 100) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2401,(R (R Z5670 u100 100) u106 106),Z2401,Z2401⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩,⟨⟨Z695,Z4800,Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5356 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z5779 u106 106),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3670,(R (R Z7594 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5500,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2945 57),Z6662,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4384 u93 93) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5043,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2141 46),(R (R Z5597 u100 100) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3320,(R (R Z6994 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4670 u127 127),Z519,Z519⟩,⟨Z1341,(R Z5272 u106 106),Z1341,Z1341⟩,⟨(R u108 Z2486 108),(R (R Z5711 u102 102) u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,Z7260,Z3521,Z3521⟩⟩,⟨⟨Z758,Z4831,Z758,Z758⟩,⟨Z1659,(R Z5377 u106 106),Z1659,Z1659⟩,⟨Z2719,(R Z5842 u127 127),Z2719,Z2719⟩,⟨Z3752,(R (R Z7692 u28 28) u92 92),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R (R Z7760 u28 28) u92 92),(R u1 Z11 1)⟩,⟨Z804,(R Z4859 u106 106),Z804,Z804⟩,⟨Z1720,(R Z5426 u93 93),Z1720,Z1720⟩,⟨(R u126 Z2809 126),Z5869,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4111,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4977 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R (R Z6840 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4477 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),(R Z5207 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2230,Z5635,Z2230,Z2230⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z581 108),Z4742,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5741 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R (R Z7434 u28 28) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4897 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R (R Z5444 u100 100) u106 106),Z1770,Z1770⟩,⟨Z2852,(R (R Z6194 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z295 u102 102),Z4244,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1075 u93 93),(R Z4999 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2041,(R (R Z5547 u93 93) u106 106),Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6904,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4539 u102 102),Z456,Z456⟩,⟨(R u57 Z1242 57),(R Z5231 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5657 u100 100) u102 102),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3427,(R (R Z7132 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z659 46),Z4784,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1566,(R (R Z5339 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2613,(R (R Z5760 u106 106) u127 127),Z2613,Z2613⟩,⟨Z3641,(R (R Z7522 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,Z4939,Z895,Z895⟩,⟨Z1825,(R Z5468 u106 106),Z1825,Z1825⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6534 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,(R Z5019 u106 106),Z1115,Z1115⟩,⟨(R Z2081 u100 100),(R Z5579 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6939,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4571 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5258 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2420,(R (R Z5692 u100 100) u127 127),Z2420,Z2420⟩,⟨Z3489,Z7197,Z3489,Z3489⟩⟩,⟨⟨(R Z703 u110 110),Z4807,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,(R (R Z5363 u102 102) u106 106),Z1634,Z1634⟩,⟨Z2659,(R Z5783 u106 106),Z2659,Z2659⟩,⟨Z3691,Z7607,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z942 u20 20) u23 23),Z4957,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u46 Z1929 46),(R Z5507 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4416 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5050 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z5602 u102 102),Z2189,Z2189⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u79 79),Z4696,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1365 u28 28),(R (R Z5276 u106 106) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2497 108),(R (R Z5715 u102 102) u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3530,Z7295,Z3530,Z3530⟩⟩,⟨⟨Z775,(R Z4837 u127 127),Z775,Z775⟩,⟨(R u1 Z1672 1),(R (R Z5381 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5847,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3757,(R (R Z7734 u28 28) u92 92),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,Z7771,(R u1 Z15 1)⟩,⟨(R Z808 u79 79),(R Z4865 u106 106),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1729,(R (R Z5430 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2825,Z5962,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4120 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R (R Z6845 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5211 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2275 108),Z5640,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z590 108),Z4749,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1542 126),(R Z5317 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z5745 u102 102),Z2560,Z2560⟩,⟨Z3609,(R (R Z7447 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4923 u93 93),Z864,Z864⟩,⟨Z1788,(R (R Z5454 u102 102) u106 106),Z1788,Z1788⟩,⟨Z2864,Z6306,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z302 7),(R Z4269 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5006 u102 102),Z1082,Z1082⟩,⟨Z2048,(R Z5554 u93 93),Z2048,Z2048⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6917,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z462,(R Z4545 u102 102),Z462,Z462⟩,⟨(R u57 Z1250 57),(R Z5235 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5661 u100 100) u102 102),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3441,Z7147,Z3441,Z3441⟩⟩,⟨⟨Z679,(R Z4789 u106 106),Z679,Z679⟩,⟨Z1584,Z5345,Z1584,Z1584⟩,⟨(R Z2634 u52 52),(R Z5771 u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3647,Z7531,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4006 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z4943,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5472 u106 106) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2916 116),(R (R Z6550 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4356,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5024,Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R (R Z5583 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R (R Z6949 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z497,(R Z4583 u106 106),Z497,Z497⟩,⟨Z1320,(R Z5263 u102 102),Z1320,Z1320⟩,⟨Z2432,(R Z5699 u100 100),Z2432,Z2432⟩,⟨Z3498,(R (R Z7248 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4815 u93 93) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z5368 u102 102),Z1646,Z1646⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5787 u106 106) u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3706,(R (R Z7645 u28 28) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4962,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,(R (R Z5511 u93 93) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6759,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4432 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R Z5055 u127 127),Z1177,Z1177⟩,⟨(R Z2212 u44 44),(R Z5606 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,Z7045,Z3335,Z3335⟩⟩,⟨⟨(R Z545 u79 79),Z4716,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1386,(R Z5297 u127 127),Z1386,Z1386⟩,⟨(R Z2504 u110 110),(R Z5720 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3548,Z7302,Z3548,Z3548⟩⟩,⟨⟨Z781,(R Z4843 u100 100),Z781,Z781⟩,⟨(R u65 Z1694 65),Z5409,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2755,Z5853,Z2755,Z2755⟩,⟨Z3778,(R (R Z7740 u28 28) u92 92),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4871,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5434,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2830,Z6002,Z2830,Z2830⟩⟩,⟨⟨Z247,(R Z4205 u100 100),Z247,Z247⟩,⟨(R Z1049 u23 23),Z4989,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2019 71),(R (R Z5538 u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6851,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4513 u102 102) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5221 u127 127),Z1224,Z1224⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R Z5646 u127 127),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩,⟨⟨(R Z621 u45 45),(R Z4773 u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1547 u93 93),(R Z5327 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5749 u102 102) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3614,Z7453,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R Z4927 u106 106),Z883,Z883⟩,⟨Z1805,(R Z5459 u102 102),Z1805,Z1805⟩,⟨(R Z2875 u127 127),Z6370,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4275 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5010 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2054,(R Z5570 u93 93),Z2054,Z2054⟩,⟨(R u126 Z3203 126),(R (R Z6922 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z472,(R Z4555 u106 106),Z472,Z472⟩,⟨(R u121 Z1270 121),Z5242,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5666 u100 100) u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3447,Z7173,Z3447,Z3447⟩⟩,⟨⟨Z686,Z4796,Z686,Z686⟩,⟨(R (R Z1604 u79 79) u127 127),Z5350,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2642 116),(R Z5775 u106 106),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3658,(R (R Z7589 u28 28) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z4949,Z907,Z907⟩,⟨(R u109 Z1908 109),Z5491,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2924,Z6602,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4377 u93 93) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5039,Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R (R Z5587 u100 100) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3315 u127 127),Z6977,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z514,Z4650,Z514,Z514⟩,⟨(R Z1337 u92 92),(R (R Z5267 u102 102) u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u46 Z2458 46),(R (R Z5706 u100 100) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,(R (R Z7252 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4822 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u92 92),(R (R Z5372 u102 102) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5806 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3718,Z7659,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,(R Z4083 u106 106),Z163,Z163⟩,⟨Z969,(R (R Z4967 u93 93) u100 100),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z5516 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6788,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4469 u100 100) u102 102),Z387,Z387⟩,⟨Z1198,Z5195,Z1198,Z1198⟩,⟨(R u108 Z2217 108),(R Z5611 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩,⟨⟨Z551,Z4734,Z551,Z551⟩,⟨(R Z1391 u92 92),(R Z5302 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2515 57),(R Z5733 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,(R (R Z7357 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z795,(R (R Z4848 u100 100) u127 127),Z795,Z795⟩,⟨(R u65 Z1701 65),(R Z5417 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2766 u125 125),(R Z5859 u127 127),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3784,(R (R Z7745 u28 28) u92 92),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R (R Z7753 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z800,(R Z4856 u102 102),Z800,Z800⟩,⟨Z1714,(R Z5422 u93 93),Z1714,Z1714⟩,⟨(R u126 Z2800 126),(R Z5865 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4100,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4973 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1992 7),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6813,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4474 u100 100) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5203,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u108 Z2223 108),(R (R Z5616 u106 106) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3372,(R (R Z7072 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z576 108),(R Z4739 u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5310,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z5738 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7414,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4891,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z5441,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R Z2848 u23 23),(R (R Z6130 u28 28) u92 92),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z287,(R Z4216 u106 106),Z287,Z287⟩,⟨Z1072,(R Z4995 u100 100),Z1072,Z1072⟩,⟨Z2033,(R (R Z5544 u93 93) u106 106),Z2033,Z2033⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z450,(R Z4530 u102 102),Z450,Z450⟩,⟨Z1232,(R Z5226 u93 93),Z1232,Z1232⟩,⟨(R u109 Z2334 109),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3422,(R (R Z7129 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z654,Z4781,Z654,Z654⟩,⟨Z1559,(R Z5335 u93 93),Z1559,Z1559⟩,⟨(R u116 Z2598 116),(R Z5756 u106 106),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3620,(R (R Z7491 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z4936 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1816 u100 100),(R Z5464 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6502,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4317,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5016 u106 106),Z1108,Z1108⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5576 u93 93) u127 127),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3231,Z6934,Z3231,Z3231⟩⟩,⟨⟨Z487,(R Z4565 u106 106),Z487,Z487⟩,⟨Z1288,(R (R Z5248 u100 100) u106 106),Z1288,Z1288⟩,⟨Z2407,(R (R (R Z5671 u100 100) u106 106) u127 127),Z2407,Z2407⟩,⟨Z3472,(R (R Z7192 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z700 u110 110),(R Z4802 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5357 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),(R Z5780 u106 106),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3672,(R (R Z7596 u28 28) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,⟨Z932,(R Z4954 u100 100),Z932,Z932⟩,⟨Z1925,(R Z5502 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6678,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4396 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5044,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2143 46),(R (R Z5598 u102 102) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3321,(R (R Z6995 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z522,Z4683,Z522,Z522⟩,⟨Z1358,(R Z5273 u106 106),Z1358,Z1358⟩,⟨(R u108 Z2487 108),(R (R Z5712 u102 102) u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,Z7275,Z3522,Z3522⟩⟩,⟨⟨Z764,Z4832,Z764,Z764⟩,⟨(R u1 Z1663 1),(R Z5378 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z5843,Z2735,Z2735⟩,⟨Z3753,(R (R Z7696 u28 28) u92 92),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R (R Z7762 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R Z805 u79 79),(R Z4862 u106 106),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1723,(R Z5427 u93 93),Z1723,Z1723⟩,⟨(R u126 Z2813 126),(R Z5870 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4112,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4979 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1997 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R (R Z6841 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4486 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),(R Z5208 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2233,(R Z5637 u127 127),Z2233,Z2233⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩,⟨⟨Z583,Z4745,Z583,Z583⟩,⟨(R Z1473 u61 61),Z5314,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2550 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7444 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4902 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5449 u100 100),Z1773,Z1773⟩,⟨Z2854,Z6202,Z2854,Z2854⟩⟩,⟨⟨(R Z296 u102 102),Z4248,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,(R (R Z5001 u100 100) u127 127),Z1076,Z1076⟩,⟨Z2042,(R (R Z5548 u93 93) u106 106),Z2042,Z2042⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6908,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4540 u102 102),Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5232 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5658 u100 100) u102 102),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3428,(R (R Z7134 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4785 u93 93),Z663,Z663⟩,⟨Z1572,(R Z5340 u100 100),Z1572,Z1572⟩,⟨Z2625,(R Z5768 u106 106),Z2625,Z2625⟩,⟨Z3642,(R (R Z7523 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R Z4940 u100 100),Z899,Z899⟩,⟨Z1831,(R Z5469 u106 106),Z1831,Z1831⟩,⟨(R u116 Z2905 116),(R (R Z6538 u28 28) u92 92),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4344,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1116,(R (R Z5020 u106 106) u127 127),Z1116,Z1116⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5580 u93 93) u127 127),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6940,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4575 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5259 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2423 u45 45),(R Z5696 u100 100),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3491,(R (R Z7217 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R Z704 u110 110),Z4810,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,(R Z5364 u102 102),Z1635,Z1635⟩,⟨Z2665,(R Z5784 u106 106),Z2665,Z2665⟩,⟨Z3692,Z7613,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z943 u23 23),Z4959,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1931,(R Z5508 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6741,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4423 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5051,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z5603 u102 102),Z2204,Z2204⟩,⟨Z3327,Z7011,Z3327,Z3327⟩⟩,⟨⟨(R Z541 u79 79),Z4697,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1378,Z5279,Z1378,Z1378⟩,⟨(R u108 Z2498 108),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3545,(R (R Z7297 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z777,(R (R Z4838 u100 100) u102 102),Z777,Z777⟩,⟨(R u1 Z1677 1),Z5384,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5849 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3763,(R (R Z7735 u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z7777,(R u1 Z16 1)⟩,⟨(R Z809 u79 79),(R Z4866 u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1731,(R Z5431 u100 100),Z1731,Z1731⟩,⟨Z2826,Z5986,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4193,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z4985,Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R (R Z5535 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R Z6847 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4509 u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z5212 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2278 108),(R Z5642 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3385,Z7090,Z3385,Z3385⟩⟩,⟨⟨(R Z593 u92 92),(R Z4750 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1544 126),Z5321,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5746 u102 102) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R (R Z7448 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z4924,Z871,Z871⟩,⟨Z1790,(R Z5455 u102 102),Z1790,Z1790⟩,⟨(R Z2872 u127 127),(R (R Z6310 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4271 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5007 u102 102),Z1088,Z1088⟩,⟨Z2049,(R (R Z5558 u93 93) u127 127),Z2049,Z2049⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6918,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z465,(R Z4547 u102 102),Z465,Z465⟩,⟨(R u57 Z1251 57),(R Z5236 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3443,Z7149,Z3443,Z3443⟩⟩,⟨⟨Z680,Z4790,Z680,Z680⟩,⟨(R (R Z1600 u79 79) u93 93),Z5346,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2635 u52 52),(R Z5772 u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,(R (R Z7568 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4007 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z4945,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨Z2920,(R (R Z6558 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z337 7),Z4357,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,Z5026,Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z5584 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3304 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z500,(R Z4584 u106 106),Z500,Z500⟩,⟨Z1322,(R Z5264 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2438 109),(R (R Z5701 u100 100) u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3500,(R (R Z7249 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4816 u93 93) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5369 u102 102),Z1652,Z1652⟩,⟨(R u116 Z2697 116),(R (R Z5788 u106 106) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3708,(R (R Z7647 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z4963,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1939 46),(R Z5512 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2956 121),(R (R Z6769 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4442,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5056 u127 127),Z1182,Z1182⟩,⟨(R Z2213 u44 44),(R (R Z5607 u102 102) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z7048,Z3339,Z3339⟩⟩,⟨⟨Z546,(R Z4720 u127 127),Z546,Z546⟩,⟨(R Z1388 u92 92),Z5299,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2507,(R Z5722 u102 102),Z2507,Z2507⟩,⟨Z3550,(R (R Z7322 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z782,(R Z4844 u100 100),Z782,Z782⟩,⟨(R u65 Z1695 65),(R Z5411 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2757,Z5854,Z2757,Z2757⟩,⟨Z3780,(R (R Z7741 u28 28) u92 92),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z4873,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5437,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2833,Z6006,Z2833,Z2833⟩⟩,⟨⟨Z267,(R Z4208 u100 100),Z267,Z267⟩,⟨Z1053,(R Z4990 u127 127),Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R (R Z5539 u93 93) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),Z6887,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,(R (R Z4515 u102 102) u106 106),Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5222 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z5647,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨Z3412,(R (R Z7108 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z632 109),(R Z4774 u106 106),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1553,(R (R Z5328 u93 93) u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5750 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3615,Z7454,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z4928,Z884,Z884⟩,⟨Z1808,(R Z5460 u102 102),Z1808,Z1808⟩,⟨(R Z2876 u127 127),Z6374,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4276 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5011 u102 102) u127 127),Z1103,Z1103⟩,⟨Z2055,(R (R Z5571 u93 93) u127 127),Z2055,Z2055⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z477,(R Z4556 u106 106),Z477,Z477⟩,⟨(R u121 Z1271 121),Z5243,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5667 u100 100) u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3449,Z7175,Z3449,Z3449⟩⟩,⟨⟨Z689,Z4797,Z689,Z689⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5351 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2644 116),(R Z5776 u106 106),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3661,(R (R Z7590 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4950,Z908,Z908⟩,⟨Z1909,Z5495,Z1909,Z1909⟩,⟨Z2928,Z6610,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4379 u93 93) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,Z5040,Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R (R Z5588 u100 100) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R (R Z6982 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z515,Z4654,Z515,Z515⟩,⟨(R Z1338 u92 92),(R Z5268 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2463,(R (R Z5707 u100 100) u127 127),Z2463,Z2463⟩,⟨Z3506,(R (R Z7254 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4825 u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z5373 u106 106),Z1656,Z1656⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5810 u127 127),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3722,(R (R Z7688 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4084 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z4968 u93 93) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),(R Z5517 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4470 u100 100) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,(R Z5196 u100 100),Z1202,Z1202⟩,⟨(R u108 Z2219 108),(R Z5612 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3353,(R (R Z7058 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z557,Z4735,Z557,Z557⟩,⟨(R Z1392 u92 92),Z5303,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2518 57),(R Z5734 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R (R Z7361 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z796,(R (R Z4849 u102 102) u106 106),Z796,Z796⟩,⟨(R u65 Z1703 65),(R Z5418 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2767 u125 125),(R Z5861 u127 127),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3786,(R (R Z7747 u28 28) u92 92),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R (R Z7754 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z801,(R Z4857 u102 102),Z801,Z801⟩,⟨Z1715,(R Z5424 u93 93),Z1715,Z1715⟩,⟨(R u126 Z2803 126),Z5866,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u84 Z184 84),Z4104,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4975 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1993 7),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R (R Z6829 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4475 u100 100) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),Z5205,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2224 108),(R Z5624 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩,⟨⟨Z577,(R Z4740 u102 102),Z577,Z577⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z5739 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7418,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4893 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5442 u127 127),Z1765,Z1765⟩,⟨(R Z2849 u23 23),Z6138,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z290,Z4228,Z290,Z290⟩,⟨(R Z1073 u93 93),(R Z4996 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2036,(R (R Z5545 u93 93) u106 106),Z2036,Z2036⟩,⟨(R Z3069 u127 127),Z6901,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z452,(R Z4531 u102 102),Z452,Z452⟩,⟨Z1235,(R Z5229 u93 93),Z1235,Z1235⟩,⟨(R u109 Z2336 109),(R (R Z5654 u100 100) u102 102),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3424,(R (R Z7130 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u46 Z656 46),Z4782,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1560,(R Z5337 u93 93),Z1560,Z1560⟩,⟨(R u116 Z2602 116),(R Z5758 u106 106),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3632,(R (R Z7502 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),Z4937,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z5466 u106 106),Z1819,Z1819⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6514,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R Z5017 u106 106),Z1112,Z1112⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5577 u93 93),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6936 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4567 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1296,(R Z5253 u100 100),Z1296,Z1296⟩,⟨Z2411,(R Z5675 u100 100),Z2411,Z2411⟩,⟨Z3475,Z7193,Z3475,Z3475⟩⟩,⟨⟨(R Z701 u110 110),(R Z4803 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5358 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2655,(R Z5781 u106 106),Z2655,Z2655⟩,⟨Z3689,Z7597,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4955 u102 102),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u46 Z1926 46),Z5503,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2947 57),(R (R Z6721 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4409 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5046 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2154 46),(R Z5599 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3323,(R (R Z6996 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z529,Z4684,Z529,Z529⟩,⟨(R Z1363 u28 28),(R Z5274 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2488,(R (R Z5713 u102 102) u106 106),Z2488,Z2488⟩,⟨Z3524,Z7293,Z3524,Z3524⟩⟩,⟨⟨Z768,Z4834,Z768,Z768⟩,⟨(R u1 Z1666 1),(R Z5379 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5844,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,Z7697,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R (R Z7767 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R Z806 u79 79),(R Z4863 u106 106),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1724,(R Z5428 u93 93),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z5871 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4980 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2007 71),(R (R Z5530 u93 93) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R (R Z6842 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4490 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,Z5209,Z1217,Z1217⟩,⟨Z2241,Z5638,Z2241,Z2241⟩,⟨Z3380,Z7084,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z585 108),Z4746,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u126 Z1539 126),(R Z5315 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2551 121),(R Z5743 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R (R Z7445 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4921,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z5450 u100 100),Z1782,Z1782⟩,⟨Z2855,Z6206,Z2855,Z2855⟩⟩,⟨⟨(R Z297 u102 102),(R Z4249 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1077,(R (R Z5002 u102 102) u106 106),Z1077,Z1077⟩,⟨Z2044,(R (R Z5549 u93 93) u106 106),Z2044,Z2044⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6910,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z460,(R Z4541 u102 102),Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5233 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5659 u100 100) u102 102),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3430,(R (R Z7136 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z665 46),(R Z4787 u100 100),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1574 u23 23),(R Z5341 u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2626,(R Z5769 u106 106),Z2626,Z2626⟩,⟨Z3644,(R (R Z7524 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z4941 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5470 u106 106),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2910 116),(R (R Z6542 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z334,Z4345,Z334,Z334⟩,⟨Z1118,Z5022,Z1118,Z1118⟩,⟨Z2083,(R Z5581 u93 93),Z2083,Z2083⟩,⟨(R u126 Z3301 126),Z6941,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4576 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5261 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2428 109),(R (R Z5697 u100 100) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3493,(R (R Z7228 u28 28) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z707 7),(R Z4812 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5366 u102 102),Z1640,Z1640⟩,⟨(R u116 Z2693 116),(R (R Z5785 u106 106) u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3694,(R (R Z7633 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),Z4960,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u46 Z1933 46),(R (R Z5509 u93 93) u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4427 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z5604 u102 102),Z2207,Z2207⟩,⟨Z3328,Z7037,Z3328,Z3328⟩⟩,⟨⟨Z543,Z4711,Z543,Z543⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨(R u108 Z2499 108),(R Z5718 u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩,⟨⟨Z779,(R (R Z4839 u100 100) u106 106),Z779,Z779⟩,⟨(R u65 Z1689 65),Z5405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2746,Z5850,Z2746,Z2746⟩,⟨Z3775,(R (R Z7736 u28 28) u92 92),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,Z7811,(R u1 Z17 1)⟩,⟨Z811,(R (R Z4867 u106 106) u127 127),Z811,Z811⟩,⟨Z1732,(R Z5432 u102 102),Z1732,Z1732⟩,⟨Z2827,(R (R Z5990 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u23 23),Z4987,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2016 71),(R (R Z5536 u93 93) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6848,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4510 u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5218,Z1222,Z1222⟩,⟨(R u108 Z2287 108),Z5643,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3386,(R (R Z7097 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨(R u126 Z1545 126),Z5324,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5747 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R (R Z7450 u28 28) u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z4925 u100 100),Z873,Z873⟩,⟨Z1791,(R Z5457 u102 102),Z1791,Z1791⟩,⟨(R Z2873 u127 127),Z6318,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4272 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5008 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,(R Z5566 u93 93),Z2052,Z2052⟩,⟨(R u126 Z3200 126),Z6919,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z467,(R Z4548 u102 102),Z467,Z467⟩,⟨(R u57 Z1254 57),(R Z5237 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5663 u100 100) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3445,Z7153,Z3445,Z3445⟩⟩,⟨⟨Z683,Z4793,Z683,Z683⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5347,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z5773 u106 106) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3651,(R (R Z7578 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z4946,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1893 u45 45),Z5478,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2921 116),(R (R Z6566 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,Z5036,Z1124,Z1124⟩,⟨(R Z2105 u45 45),(R (R Z5585 u93 93) u127 127),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u126 Z3305 126),Z6965,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z503,(R (R Z4587 u106 106) u127 127),Z503,Z503⟩,⟨Z1331,(R Z5265 u102 102),Z1331,Z1331⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5702 u100 100),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3501,(R (R Z7250 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R Z4817 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u92 92),(R Z5370 u102 102),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5801 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3713,(R (R Z7651 u28 28) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4080 u102 102),Z141,Z141⟩,⟨(R u84 Z950 84),(R Z4965 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1947 u54 54),(R Z5514 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2957 121),(R (R Z6783 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4449,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,Z5193,Z1196,Z1196⟩,⟨(R Z2214 u44 44),(R Z5608 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨Z547,Z4724,Z547,Z547⟩,⟨(R Z1389 u92 92),Z5300,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2509 57),(R Z5723 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z7355 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z783,(R Z4845 u100 100),Z783,Z783⟩,⟨(R u65 Z1698 65),Z5413,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2758,(R Z5856 u127 127),Z2758,Z2758⟩,⟨Z3782,(R (R Z7742 u28 28) u92 92),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),(R Z4875 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5438,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2836,Z6010,Z2836,Z2836⟩⟩,⟨⟨Z268,(R Z4211 u102 102),Z268,Z268⟩,⟨Z1056,(R (R Z4991 u100 100) u102 102),Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R (R Z4516 u102 102) u106 106),Z440,Z440⟩,⟨(R u84 Z1226 84),(R (R Z5223 u93 93) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5649 u127 127),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3413,(R (R Z7118 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4775,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1554,(R (R Z5329 u93 93) u102 102),Z1554,Z1554⟩,⟨(R u116 Z2587 116),(R (R Z5751 u102 102) u127 127),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3616,Z7460,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4931,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5461 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2877 u127 127),(R (R Z6410 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4286,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5012 u106 106),Z1105,Z1105⟩,⟨Z2064,(R Z5572 u93 93),Z2064,Z2064⟩,⟨(R u126 Z3206 126),Z6925,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z478,(R Z4562 u106 106),Z478,Z478⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5668 u100 100) u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3469,(R (R Z7178 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z690,(R Z4798 u127 127),Z690,Z690⟩,⟨Z1606,(R (R Z5352 u100 100) u102 102),Z1606,Z1606⟩,⟨(R u116 Z2645 116),(R Z5777 u106 106),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3663,(R (R Z7591 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,(R Z4951 u127 127),Z910,Z910⟩,⟨(R u109 Z1911 109),Z5496,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u57 Z2939 57),Z6626,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4381 u93 93) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5041 u127 127),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5591 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3318,(R (R Z6992 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z517,Z4662,Z517,Z517⟩,⟨Z1339,(R Z5270 u106 106),Z1339,Z1339⟩,⟨(R u46 Z2469 46),(R (R Z5708 u102 102) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3517,(R (R Z7256 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z4826 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u92 92),(R Z5375 u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5815 u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3742,(R (R Z7689 u28 28) u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4088,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z4969 u93 93) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z5518 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6808 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4471 u100 100) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5197 u102 102),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 Z2220 108),(R Z5613 u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4736,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,Z5307,Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z5735 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7362,Z3570,Z3570⟩⟩,⟨⟨Z797,(R Z4852 u102 102),Z797,Z797⟩,⟨(R u65 Z1704 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2769 u125 125),(R Z5862 u127 127),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3787,(R (R Z7748 u28 28) u92 92),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36538 ok36538)
