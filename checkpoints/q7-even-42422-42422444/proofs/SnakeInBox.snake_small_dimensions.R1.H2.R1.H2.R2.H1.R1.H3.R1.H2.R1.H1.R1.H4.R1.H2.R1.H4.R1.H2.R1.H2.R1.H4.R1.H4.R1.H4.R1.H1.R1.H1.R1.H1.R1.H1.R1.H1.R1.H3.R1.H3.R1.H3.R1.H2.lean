import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38802 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391803) (lf 8560199061995336056858) (lf 286731)) (node (lf 55528357437477) (lf 1053952273028038728) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668971721) (lf 9150566939844758159404) (lf 128107668971721) (lf 128107668971721)) (node (lf 61029942616135) (lf 972868787232243750) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 59926672416781) (lf 1117019160485757030) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 105565599039546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1639370194860933164) (lf 114359276273686) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 86871553228934) (lf 981870490002604060) (lf 86871553228934) (lf 86871553228934)) (node (lf 169328146415636) (lf 10469687324) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711950553) (lf 116561655005256) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 118759067680816) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214846487) (lf 116557292929078) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 704552) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 8634085152666482901082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 891813890684928012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3227973) (lf 6494019616045590200356) (lf 1597603)) (node (lf 56628540153895) (lf 1053958870366240852) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 1026922976333217846) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266394310) (lf 1103509466014089296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 10469310492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 8412697184591615311930) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 93469226123296) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029859676187) (lf 9328574504) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104749883086422042) (lf 136349911810076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 9150611991234194735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105533) (lf 122058542137406) (lf 2105533) (lf 2105533))) (node (node (lf 12819095703) (lf 128651921014838) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 864785690750533676) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 9150621011627589025888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195163) (lf 7969714097152671875092) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3277139) (lf 7305703377987562766374) (lf 1237127)) (node (lf 1333091880732508196) (lf 136348502523990) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 1026937269984591926) (lf 5436465227) (lf 5436465227)) (node (lf 66527500509225) (lf 104463000387596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 85767678771228) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 109964048269376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 11006410788) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 125351036780555) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 125351036895272) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 9150566961834990714964) (lf 14832853205) (lf 14832853205)) (node (lf 16577716415) (lf 130855843250256) (lf 16577716415) (lf 16577716415))) (node (node (lf 123708011454623) (lf 981886979388424203) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940559313576148996) (lf 7822284272944942678060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789603) (lf 16442933274) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887652990688889487364) (lf 3178845) (lf 101166881472560) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 15033491552) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 1117012562409111606) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261412394) (lf 108861583835156) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704425477) (lf 85770967105564) (lf 5704425477) (lf 5704425477)) (node (lf 864788446912544912) (lf 105563585773596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 123158187999296) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 127554489745446) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186389) (lf 954857684640038923) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405471) (lf 1035933474257109032) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 14630469718) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 1008911876090232843) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 954857684774584364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139018789) (lf 16443490398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 6494019610548032061466) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8191093047033168429088) (lf 1204357)) (node (lf 6778298373) (lf 1117002667811340360) (lf 6778298373) (lf 6778298373)) (node (lf 1044953874766045382) (lf 8486529189186280128556) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 11068532857727317475340) (lf 15704612970) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 8043735281518988918842) (lf 5704933395) (lf 5704933395)) (node (lf 1941733) (lf 87971265249306) (lf 1941733) (lf 1941733))) (node (node (lf 14564139159) (lf 1026906486276390940) (lf 14564139159) (lf 14564139159)) (node (lf 65424633159703) (lf 119857237147676) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 1053952271081717832) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 13289062470) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112411) (lf 5771804683) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1117012562409111592) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944727638820388896) (lf 125358956118106) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293455) (lf 8191264172823892541452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 828759099465662500) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1117009264881107028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513099) (lf 1026926274868150326) (lf 15906513099) (lf 15906513099)) (node (lf 9076870068535266164902) (lf 1103509466953613406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 7822194192156302082076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076869) (lf 123157785346106) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 10737975328) (lf 974931) (lf 974931))) (node (node (lf 85232590957989897410068490) (lf 116557292929064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 954857684640038952) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 136352864600136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1941725) (lf 14496235588) (lf 1941725) (lf 1941725))) (node (node (lf 1318945) (lf 1138742) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 981879282806997036) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397715736690848) (lf 126459138850916) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106507) (lf 3473749) (lf 1044936279760633894) (lf 106507)) (node (lf 32438747504683) (lf 1026940570868416602) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1117009263874179126) (lf 5302214727) (lf 5302214727)) (node (lf 136904835899593) (lf 114358605185036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 85770966892555) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 1053928081825644572) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 116561118134336) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 118758262374436) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 128652189450280) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 136347495350312) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 123159530176596) (lf 1843421) (lf 1843421)) (node (lf 140753998954686) (lf 130856782774366) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 106113677893777) (lf 12483354682) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 8412580083304722071596) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442819) (lf 16443031590) (lf 15772442819) (lf 15772442819)) (node (lf 3408169) (lf 8560262110191096102934) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10537279629) (lf 3342687) (lf 891817192172601406) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 1117015862219309152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 15033172022) (lf 1712209) (lf 1712209)) (node (lf 131407411962059) (lf 127553281785876) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670547) (lf 837755296490422283) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995960976) (lf 8412616103305648078876) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287332425) (lf 125357211287616) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023655) (lf 104465013653546) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638229) (lf 1026915282100977708) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325103) (lf 1008916274136809512) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 1053965465221333078) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 828750301761896460) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 12885426187) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 8634031084182186917932) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134550210374361710628) (lf 1103466581033435156) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309873) (lf 7674611231267590848538) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044923081460056096) (lf 1204359)) (node (lf 94569074278532) (lf 981901276059746388) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 126455380754476) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108203214782563847118569510) (lf 127555697860712) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695883) (lf 3539307) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 16644137080) (lf 130304007577771) (lf 130304007577771)) (node (lf 102157552558725185994768402) (lf 116560715481146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 61030076833871) (lf 104463939911706) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14564139169) (lf 10470088732) (lf 14564139169) (lf 14564139169)) (node (lf 93696104730988573316399126) (lf 123155772080156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 119860189937736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 14899675230) (lf 1007675) (lf 1007675))) (node (node (lf 86441664369572614550798358) (lf 119856096297014) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695649) (lf 1053967664244621352) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490649) (lf 128657491050586) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 6125012668180596998164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 7969786163542802956324) (lf 4630814725)) (node (lf 1035923583015338118) (lf 123154362794070) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832771213) (lf 109956934729782) (lf 14832771213) (lf 14832771213)) (node (lf 57731273498697) (lf 82472767504396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3506553) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8412490002516081475612) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429731908) (lf 9150611983537613340730) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007667) (lf 118757993938976) (lf 1007667) (lf 1007667))) (node (node (lf 120407060603027) (lf 5771689995) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 1035922479140667432) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321755) (lf 1035944469373567060) (lf 6510321755) (lf 6510321755)) (node (lf 17249001711) (lf 118760544075846) (lf 17249001711) (lf 17249001711))) (node (node (lf 10625612834976808796176) (lf 864793387331960843) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 11543167020) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 128658296356966) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 6272631657866327261206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155211) (lf 3408215) (lf 7969930279830390702118) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1053962168632688730) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 126450683002934) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093896) (lf 82473304375316) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 109960223064075) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8043618171436002656284) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 1026926274868330560) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 12349390886) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875818004) (lf 1138728) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356211759) (lf 1008908577555300392) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810589) (lf 9150611997831264501844) (lf 1810589) (lf 1810589)) (node (lf 2105569) (lf 7969660049559096819724) (lf 2105569) (lf 2105569))) (node (node (lf 15100813457) (lf 1116994971498381370) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 9150449846254446313516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430972003) (lf 16443228222) (lf 59930430972003) (lf 59930430972003)) (node (lf 3195179) (lf 7010483408616565243930) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11610988677) (lf 3490145) (lf 1044943977549987910) (lf 11610988677)) (node (lf 1417261) (lf 1053967666459263076) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 15301640246) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1071986469458690218) (lf 91269531746326) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117108525670533) (lf 900805696709787676) (lf 117108525670533) (lf 117108525670533)) (node (lf 483379) (lf 954848888681562140) (lf 483379) (lf 483379)) (node (lf 123709622493385) (lf 128655746220096) (lf 123709622493385) (lf 123709622493385)) (node (lf 206716307161176) (lf 114360618450986) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6936696433977169445004) (lf 11543085067) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 981901273039798312) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 15301640278) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 7010501415318493364236) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 109960223178824) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1008900880974135340) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425509) (lf 1103469879971020826) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473717) (lf 855785094605422618) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 8560262115688654241824) (lf 1335435)) (node (lf 1026915284114751620) (lf 1008922874092453972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 954865381221548086) (lf 15772278987) (lf 15772278987)) (node (lf 135805726957799) (lf 972886379418288198) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 981870486713860124) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1053944574500323386) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 114359544709146) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118759605059732) (lf 1116978478823964700) (lf 118759605059732) (lf 118759605059732)) (node (lf 34638576050203) (lf 9150611967044938924060) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 123158724870216) (lf 122610379350219) (lf 122610379350219)) (node (lf 208915397443676) (lf 108864402407486) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14966595743) (lf 125353386082358) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 15704342568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890961617) (lf 8634103170363527299168) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 7969687075554907602964) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3178833) (lf 8560181053094384680996) (lf 1105927)) (node (lf 26940786663461) (lf 126452897726550) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756332376204) (lf 13422362678) (lf 129756332376204) (lf 129756332376204)) (node (lf 57731273269289) (lf 91268860657676) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 837755296490635292) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 136351925076026) (lf 119311307530389) (lf 119311307530389)) (node (lf 13651140118577370775602) (lf 93469494558756) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 6862900449933387776138) (lf 123154362794024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 102258474139688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 8265123246295321624660) (lf 6510321693) (lf 6510321693)) (node (lf 17248936127) (lf 118760812511306) (lf 17248936127) (lf 17248936127))) (node (node (lf 106113677910173) (lf 954865381221548043) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734143692867) (lf 8264979109117012951084) (lf 46734143692867) (lf 46734143692867)) (node (lf 106993846205060452603936802) (lf 16442818572) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244321) (lf 828755799991205910) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155085) (lf 3391835) (lf 855785095679164458) (lf 1155085)) (node (lf 102815948431523) (lf 1117012563684425818) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1008926169741606966) (lf 16040730831) (lf 16040730831)) (node (lf 61030076604459) (lf 91269397528596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 85771235426332) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 102265050841116) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 119859653066816) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 111061815083046) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 837764092583575563) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 1116994970222805032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001951) (lf 136353669906516) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248821441) (lf 6125012663782550487052) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 105562176667712) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 8265042159511796252716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930162520101) (lf 16443326538) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326251) (lf 6493992588950267789338) (lf 3326251) (lf 3326251)))) (node (node (node (lf 253969) (lf 3375461) (lf 8191327250706466537534) (lf 253969)) (node (lf 59926403964965) (lf 1117018060974129252) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 1117021358502264886) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 104463671476246) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 85770967367708) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 116558702215196) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 8043735289215570313288) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 11811717168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414155484147122316) (lf 102258474139659) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421881) (lf 14227767336) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 1117021358502264918) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1008916276754251848) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 1116987273641639980) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1099005867797004452) (lf 1103475378200330276) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408183) (lf 7453376403172240179226) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8560262112390119358490) (lf 77978150488493595035746308)) (node (lf 6778331173) (lf 1053952273296474184) (lf 6778331173) (lf 6778331173)) (node (lf 118761216090310) (lf 8412724198492798189612) (lf 118761216090310) (lf 118761216090310)) (node (lf 61029942616103) (lf 1103509463195516966) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3539301) (lf 8781695136252470034526) (lf 1187979)) (node (lf 59926403915789) (lf 1117019160754192486) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 118757322850326) (lf 15906726117) (lf 15906726117))) (node (node (lf 12416376981) (lf 1008892084880637963) (lf 12416376981) (lf 12416376981)) (node (lf 20669825044) (lf 1116978477548617756) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 9150539933640156676168) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 127555160834096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128799) (lf 116553870131211) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 136347495612456) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517664) (lf 123159932829786) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211535) (lf 1044936278015803404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 828755800930730020) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 14228185172) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314768067) (lf 12482723894) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266394278) (lf 999917872787210328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 774704901438930972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132995625029) (lf 8634058113476532584506) (lf 51132995625029) (lf 51132995625029)) (node (lf 1076488969238724782) (lf 96767761055776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738724379) (lf 102263641554984) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 94561624227880) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 126457259802696) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007277) (lf 13288128580) (lf 2007277) (lf 2007277))) (node (node (lf 14966579351) (lf 128652189450294) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 900814488306368556) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 128657893703776) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244315) (lf 6493992585651732906004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3375445) (lf 7969786164642314584102) (lf 1368199)) (node (lf 10920940892388331929636) (lf 136348770959446) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 1035944469373550646) (lf 5436465223) (lf 5436465223)) (node (lf 136904835916005) (lf 9395798028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 981870486713974812) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269854716052) (lf 954868679890862144) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2023651) (lf 108862657576996) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 125353654517800) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 126450682740776) (lf 12953559197) (lf 12953559197)) (node (lf 1810651) (lf 8412724220483030745172) (lf 1810651) (lf 1810651)) (node (lf 16040845503) (lf 122060286967896) (lf 16040845503) (lf 16040845503))) (node (node (lf 10805813393) (lf 1026922976333217803) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 864785692227010604) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 16442982432) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887652997286160605194) (lf 3211615) (lf 891813893100847152) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 15033171979) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1026943867054456886) (lf 16040714439) (lf 16040714439)) (node (lf 109412288167125515646877738) (lf 114359142055956) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10182981046450943836164) (lf 85765531074571) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105564995961004) (lf 900805693153017884) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 9150593972437638709312) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 130853024677926) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 94567060389932) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1053947873035026472) (lf 12953575611) (lf 12953575611)) (node (lf 12913148743045081579550) (lf 1117012562409111638) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260675) (lf 7453178237092054122508) (lf 3260675) (lf 3260675))) (node (node (lf 6644097059) (lf 1026926277217255488) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 8043735273822407524396) (lf 1646665) (lf 1646665)) (node (lf 59930162274341) (lf 16443572328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522861) (lf 828755800259641370) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 828755800662294560) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 116557292945492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557846040777) (lf 8634103141776224976940) (lf 127557846040777) (lf 127557846040777)) (node (lf 108203214782563847118798918) (lf 972874284790382640) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786243596) (lf 1117021359777448042) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 8265096210403906191418) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 91269800181786) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416458901) (lf 1035913685262712860) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 9150566931048665137180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278171) (lf 13422477384) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854496202495295672) (lf 13557497930) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112407) (lf 9328836662) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 1026943867054456872) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212113) (lf 9150612001129799385178) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 7010555471708161441828) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1117009265149542484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 12885426230) (lf 14027415693) (lf 14027415693)) (node (lf 9076870067985174806694) (lf 1103512766159634536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3424633) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 774704903586414620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133264076821) (lf 9150593969139103825978) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 108862389141536) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 116553870016523) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 94563771711528) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 981901273039814740) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1941693) (lf 14898937924) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293663) (lf 136348502523958) (lf 53330676293663) (lf 53330676293663)) (node (lf 6644359235) (lf 1008900880973873196) (lf 6644359235) (lf 6644359235)) (node (lf 9445746396616225063072) (lf 128658162139236) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391773) (lf 8191246162823429537812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 221195) (lf 3490133) (lf 1071957877524906022) (lf 221195)) (node (lf 58827831877675) (lf 1026940568519524363) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 119852807929910) (lf 6375989323) (lf 6375989323)) (node (lf 1117020816129425608) (lf 118756651761676) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 9060139019) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 10469425180) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 9150539929242110165056) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 127554355527716) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 327687) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 954865381221548072) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 140753462083774) (lf 6272559594774731063308) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 123705863938193) (lf 12482723851) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 8486367059599694495788) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442787) (lf 16443064362) (lf 15772442787) (lf 15772442787)) (node (lf 3457321) (lf 6125039693076896153626) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11611021453) (lf 3375457) (lf 1044939579503476798) (lf 11611021453)) (node (lf 8633913991695816810634) (lf 1035953267681312868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412361) (lf 1117015860944044086) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411962027) (lf 84672461881366) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537312389) (lf 864776899422322716) (lf 10537312389) (lf 10537312389)) (node (lf 105564995944592) (lf 8633977032190565351452) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769429) (lf 9150611986836148224064) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 11409063978) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 1035922481624170540) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 13422362664) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 15033172054) (lf 15101321423) (lf 15101321423)) (node (lf 3326211) (lf 7010483400919983849484) (lf 3326211) (lf 3326211))) (node (node (lf 15235063971) (lf 1116998269764829248) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 116559775957036) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134568224772871192612) (lf 972859991139221526) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375413) (lf 8191120065332397817882) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 7674737335355692335136) (lf 1335431)) (node (lf 125355869642914) (lf 981901273039798283) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 128654404042796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563297027211302) (lf 972881981371777086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1302663) (lf 3178861) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 774704900767809564) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 9150539925943575281722) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 10335322138) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101165808402580) (lf 10469212171) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 9150566955237920948296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007725) (lf 15570763880) (lf 1007725) (lf 1007725))) (node (node (lf 10805829787) (lf 123154362794038) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 15301640232) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 9150639022727563657306) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 891813892295540772) (lf 10000375941)) (node (lf 126455045701766) (lf 123154631229526) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906513037) (lf 981894675969933366) (lf 15906513037) (lf 15906513037)) (node (lf 57731273498665) (lf 84671790792716) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 3539321) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 8486276978811053899804) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429731860) (lf 126456320278586) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 811091) (lf 122056528871456) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 119855827861544) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 1053936877918584872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869909) (lf 1053958868151484500) (lf 6241869909) (lf 6241869909)) (node (lf 17249001695) (lf 122059079008326) (lf 17249001695) (lf 17249001695))) (node (node (lf 10625756950164884652048) (lf 900822189115768890) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1116987273641377836) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 136354877866086) (lf 7181492323) (lf 7181492323)) (node (lf 3490079) (lf 6493992586751244533782) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1269899) (lf 3424599) (lf 8191327237512327004198) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1053962168901124186) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 128649974693942) (lf 14027448523) (lf 14027448523)) (node (lf 136355080077512) (lf 84672327663636) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 12013756563) (lf 1105931) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 8264979100320919928860) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 12885606464) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007269) (lf 104464745218086) (lf 2007269) (lf 2007269))) (node (node (lf 10478164982626875817996) (lf 136348502523944) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356211743) (lf 1026922976333217832) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 126458065109076) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 5682272791614206427148) (lf 2105537) (lf 2105537))) (node (node (lf 15101075617) (lf 900825487650652224) (lf 15101075617) (lf 15101075617)) (node (lf 113812943986883) (lf 7822320301741961707564) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139264581) (lf 2007108) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244331) (lf 7453205266386399789082) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11611119757) (lf 3514795) (lf 1071965575314260038) (lf 11611119757)) (node (lf 26941055131685) (lf 15301927012) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 1117018059967332406) (lf 14027448521) (lf 14027448521)) (node (lf 1071986469458493610) (lf 93468555034646) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954848892909928580) (lf 954848891969896476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417811) (lf 8043735265026314502172) (lf 417811) (lf 417811)) (node (lf 136904298930389) (lf 9150639008433912496192) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307046488) (lf 118758665027626) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8117288054694580748428) (lf 11543863340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 1008922871206674472) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1117018059967332438) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 109960491614280) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1026915279752052780) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307766132901) (lf 1103509462390210586) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 891813891624452122) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 6272640672762163413028) (lf 1597579)) (node (lf 125355869642884) (lf 1026937272333533268) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 102260353220662) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 1103509465343000646) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 1008892084880736284) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 12482953274) (lf 14698569875) (lf 14698569875)) (node (lf 16040943823) (lf 118757591285786) (lf 16040943823) (lf 16040943823))) (node (node (lf 118759605141654) (lf 94567060045864) (lf 118759605141654) (lf 118759605141654)) (node (lf 32439015923739) (lf 126454307012636) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350171) (lf 9150593976835685220424) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105589) (lf 111063425695806) (lf 2105589) (lf 2105589))) (node (node (lf 10671579287) (lf 125351036895243) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 1117021358502264872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 125359358771296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 6272613642368306118676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3211601) (lf 7969930278730879074340) (lf 188423)) (node (lf 57727112241189) (lf 128652189450326) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298791052) (lf 116554004594742) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 66527500738633) (lf 93467883945996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 936845490254913676) (lf 3391869) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449468971) (lf 864776894657511452) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269854716114) (lf 7822320312737077985344) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 123151745089547) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 116553870131240) (lf 12953559227) (lf 12953559227)) (node (lf 6241820701) (lf 8412697198885266473044) (lf 6241820701) (lf 6241820701)) (node (lf 17248805055) (lf 118761215164496) (lf 17248805055) (lf 17248805055))) (node (node (lf 123705863954589) (lf 102263641784378) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 8412553061706957799468) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 16442884116) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 828759098526138390) (lf 3277089) (lf 3277089)))) (node (node (node (lf 24740957921293) (lf 3440987) (lf 909828291207708714) (lf 24740957921293)) (node (lf 129204227498147) (lf 1026943869671735392) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 1026940568519524406) (lf 13893198023) (lf 13893198023)) (node (lf 58830516477995) (lf 96766955749396) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1946329107) (lf 774704906874748956) (lf 1946329107) (lf 1946329107)) (node (lf 11215841098488869093392) (lf 7822284264148849655836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 114360350015526) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 900814492534374444) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 954868679756480552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 1008926169741606998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 981890280943468608) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 8633977040986658373676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531981545509) (lf 16443375696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391789) (lf 7453223280784909303834) (lf 3391789) (lf 3391789)))) (node (node (node (lf 647185) (lf 3391845) (lf 8560262132181328658494) (lf 647185)) (node (lf 59926403964941) (lf 15436144742) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 16643981366) (lf 14027399313) (lf 14027399313)) (node (lf 7315742821) (lf 10066886678) (lf 7315742821) (lf 7315742821))) (node (node (lf 10256632915856606773254) (lf 85767678558219) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102266595197074) (lf 9150539909450900865052) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711885013) (lf 8265096218100487585864) (lf 16711885013) (lf 16711885013)) (node (lf 136905775325369) (lf 108863462883376) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414157133615890572) (lf 105562176487478) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 1117009263874179112) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 16643981398) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301))) (node (node (lf 3020202019) (lf 1026930675263766600) (lf 3020202019) (lf 3020202019)) (node (lf 119311039013063) (lf 8265123224305089069100) (lf 119311039013063) (lf 119311039013063)) (node (lf 1099008066820260004) (lf 792723702625468452) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424567) (lf 7969885237237047148570) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3473723) (lf 6272631663363885400096) (lf 1106053)) (node (lf 3020201989) (lf 13422878792) (lf 3020201989) (lf 3020201989)) (node (lf 127557309112518) (lf 8634085127377715462188) (lf 127557309112518) (lf 127557309112518)) (node (lf 57731273252903) (lf 1044926381270302758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 15704580202) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 109963645616186) (lf 5839167571) (lf 5839167571)) (node (lf 1941739) (lf 122055857782806) (lf 1941739) (lf 1941739))) (node (node (lf 12416458903) (lf 1008892087766876188) (lf 12416458903) (lf 12416458903)) (node (lf 30239992635415) (lf 8265123215508996046876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 981894675970048072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9445854497302812360920) (lf 12752191550) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375612447) (lf 116557561364534) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1008926169741606952) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 9150593986731289870426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3211591) (lf 7010528450110397169700) (lf 1089541)) (node (lf 56628540137507) (lf 14227767307) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058124478159274122) (lf 1116994970222805046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8781695141208057757862) (lf 1103509466550960216) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 6862963500321660567580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995624981) (lf 119859250413626) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007735) (lf 12349341728) (lf 1007735) (lf 1007735))) (node (node (lf 85231410240267290920763402) (lf 105557411561483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 837764092583575592) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867210) (lf 128656283091016) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2007261) (lf 13556596804) (lf 2007261) (lf 2007261))) (node (node (lf 14966841503) (lf 1105974) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 954857684640120876) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 9150639026026098540640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277083) (lf 7969759133148945661972) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3391829) (lf 891813892429758502) (lf 1630343)) (node (lf 1333122667058085924) (lf 1008926169741606923) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6376005711) (lf 1053958868151468086) (lf 6376005711) (lf 6376005711)) (node (lf 128108608659657) (lf 108861046964236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 1008892084880850972) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587207) (lf 8265096213702441074752) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 111061680865316) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 126452897726504) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 128649974431784) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 8486511196778003169364) (lf 14832853149) (lf 14832853149)) (node (lf 140753999085790) (lf 127557845188696) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 12953329821) (lf 1035930177937129530) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 8043645201829859950636) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 16443015204) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 1044936278686892054) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887652997285959254020) (lf 3277151) (lf 999900284157935664) (lf 9887652997285959254020)) (node (lf 129205167022243) (lf 15033524320) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1035951066443415606) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245323) (lf 118757188632596) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10537312403) (lf 85771235541020) (lf 10537312403) (lf 10537312403)) (node (lf 97318457409680) (lf 8043681221830785957916) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 8486529200181396406336) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040055) (lf 96768432144426) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 981879285827190828) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 12885426216) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 1026943867054456918) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 7969687071156861091852) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 1035933476472012864) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 8265096202707324796972) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134568226422340206660) (lf 16443621486) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178801) (lf 7010528444612839030810) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 828759099197227040) (lf 1597573)) (node (lf 125905692565667) (lf 116554004594699) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 125355869110316) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 118759604838488) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3441003) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 16644104312) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 8412670162993851039802) (lf 5839151171) (lf 5839151171)) (node (lf 1941677) (lf 93468823470106) (lf 1941677) (lf 1941677))) (node (node (lf 14563942549) (lf 1053928083772227612) (lf 14563942549) (lf 14563942549)) (node (lf 11437512784544503578646) (lf 8412724189696705167388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1117002666804428872) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 13960151120) (lf 1007723) (lf 1007723))) (node (node (lf 6375596055) (lf 119855827861558) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 15033172008) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 126458467762266) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178773) (lf 8560262104693537964044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 792723698934480932) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 119852807929867) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832722061) (lf 1116998268757737526) (lf 14832722061) (lf 14832722061)) (node (lf 1908841) (lf 1071984262918291560) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8634103149472806371386) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 111061412429856) (lf 1007715) (lf 1007715))) (node (node (lf 120407194837147) (lf 116557561364520) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 1008900880973791272) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 1008922871206690900) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1810621) (lf 15570108484) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293661) (lf 136348770959414) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1026915279751790636) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 9150639028225121796196) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 5903651740395191353366) (lf 3440925) (lf 3440925)))) (node (node (node (lf 352267) (lf 3539285) (lf 7305766428382346068006) (lf 352267)) (node (lf 58827831894059) (lf 1026940571136852058) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 123151745466422) (lf 7449731147) (lf 7449731147)) (node (lf 136355080093924) (lf 122055186694156) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403111059) (lf 102263641554955) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 1116978477548355612) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 981890277923536960) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 93469628776486) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 1105960) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 102260353220648) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 8634103163766457532500) (lf 1810645) (lf 1810645)) (node (lf 135255903944894) (lf 828743704692031500) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 123708011454621) (lf 12483387450) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8633941012189639344172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8634112179769926238370) (lf 16443113520) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522857) (lf 6272613645666841002010) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293049477) (lf 3408225) (lf 118759604551748) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1035953267949748324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750363153) (lf 1035953265466703926) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411765419) (lf 87970996813846) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295474325) (lf 864776894657298443) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8634112159970596012096) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264484952) (lf 108863060230186) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506840682637) (lf 1053936877918584843) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299262110) (lf 1117002666804314152) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 1117015860944044118) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 7969714092754625363980) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1116998270033264704) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 9150539918246993887276) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134568226422339960868) (lf 1103509462121775126) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391797) (lf 828759098794573850) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 7969885240535582031904) (lf 1597575)) (node (lf 1026915284114751620) (lf 981901276328181844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 9150638997438796218412) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777123) (lf 1103509464806129726) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 85765531172892) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1008908577555529786) (lf 14295916739) (lf 14295916739)) (node (lf 16040943847) (lf 108861986488346) (lf 16040943847) (lf 16040943847))) (node (node (lf 118757994446996) (lf 10470121500) (lf 118757994446996) (lf 118757994446996)) (node (lf 16644571321) (lf 8634103132980131954716) (lf 16644571321) (lf 16644571321)) (node (lf 104576584816600607743361050) (lf 8412724213885960978504) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007709) (lf 15973417070) (lf 1007709) (lf 1007709))) (node (node (lf 10805829783) (lf 123151745204235) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 1117018059967332392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 136354072559706) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211543) (lf 828747003763834900) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 1044936279626416164) (lf 11074117765)) (node (lf 126455515504774) (lf 125353386082390) (lf 126455515504774) (lf 126455515504774)) (node (lf 129757137731786) (lf 1008916274136809526) (lf 129757137731786) (lf 129757137731786)) (node (lf 66527500755017) (lf 87970325725196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8633850931400998748188) (lf 7449485359) (lf 7449485359)) (node (lf 12544200348022960848916) (lf 128655343566906) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 811059) (lf 127554087092256) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 119852807553035) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 11543085096) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869853) (lf 14227783764) (lf 6241869853) (lf 6241869853)) (node (lf 17249001663) (lf 127556637229126) (lf 17249001663) (lf 17249001663))) (node (node (lf 10625756967207516225552) (lf 900822184887795723) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 7084387488397454164012) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 136355146301546) (lf 6913024067) (lf 6913024067)) (node (lf 3178785) (lf 6494001593950499291158) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1400971) (lf 3490135) (lf 8560262118987189125158) (lf 1400971)) (node (lf 102816082665643) (lf 14630871130) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 704566) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 87970862596116) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 136348502523915) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 8412553052910864777244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1116998268757917760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007253) (lf 11140628518) (lf 2007253) (lf 2007253))) (node (node (lf 10478164980977407000588) (lf 94567060127788) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576148527) (lf 1053944574500093992) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 128657088397396) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 7453160222693544607756) (lf 17249018081) (lf 17249018081))) (node (node (lf 123708011454609) (lf 954868683179196480) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 900814489246040108) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139264549) (lf 16443293766) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260715) (lf 7969714100451206758426) (lf 3260715) (lf 3260715)))) (node (node (node (lf 6346382602072256233604) (lf 3539297) (lf 1044953873154637912) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 15301640203) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 15435874358) (lf 15101206735) (lf 15101206735)) (node (lf 1062978719843958954) (lf 96767089967126) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 954848888546885643) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 8265096193911231774748) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 136352327729216) (lf 15101272277) (lf 15101272277)) (node (lf 141303956300009) (lf 12349472816) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8117414157133615939732) (lf 1116987274916986924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028256) (lf 1026937269984591912) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 15435874390) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 828755799320117260) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 981894678989979720) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1053936877918928940) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611234) (lf 792721503602212896) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3522869) (lf 909828290133966874) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 6494001601647080685604) (lf 1335443)) (node (lf 1368103) (lf 1026937269984591883) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 981886979388424246) (lf 15772246211) (lf 15772246211)) (node (lf 131407277777063) (lf 1044943973456347206) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 1026906483658653724) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 1116994970223034426) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16040943791) (lf 90170691190816) (lf 16040943791) (lf 16040943791))) (node (node (lf 118759605141652) (lf 94567328481320) (lf 118759605141652) (lf 118759605141652)) (node (lf 11585104751532957909034) (lf 128653330300956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 8486529204579442917448) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105581) (lf 114361960628286) (lf 2105581) (lf 2105581))) (node (node (lf 12819095707) (lf 125353654517814) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 16643981352) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441489) (lf 9150612004428334268512) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326231) (lf 828750302298767380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3244369) (lf 8191291207615796346916) (lf 319495)) (node (lf 57727649128487) (lf 1106006) (lf 57727649128487) (lf 57727649128487)) (node (lf 129757137682572) (lf 981901273039798326) (lf 129757137682572) (lf 129757137682572)) (node (lf 66527500738601) (lf 96766418878476) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 900805692213346332) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 900825484362317888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 12349374500) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 123154631229480) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 5771804712) (lf 12685107373) (lf 12685107373)) (node (lf 12839366271999406669852) (lf 8634058127770183745620) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16577847519) (lf 122059750096976) (lf 16577847519) (lf 16577847519))) (node (node (lf 12953329823) (lf 102260353220619) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 8633913990591875072044) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 16442900502) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 7305703369191469744150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 7969930282029413957674) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 1035951068658057312) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1053962166686400566) (lf 14966972619) (lf 14966972619)) (node (lf 109412288176133265261609034) (lf 12349243412) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5704425491) (lf 774704900767711243) (lf 5704425491) (lf 5704425491)) (node (lf 106114751783085) (lf 8265006121918684200988) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 8486511185782886891584) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 118758396592166) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638235) (lf 900814492802809900) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893667069982) (lf 1008911876090232872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 1026940568519524438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 981890277923356683) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930430971973) (lf 13959651408) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440941) (lf 828753601236353050) (lf 3440941) (lf 3440941)))) (node (node (node (lf 385035) (lf 3424613) (lf 8560262136579375169606) (lf 385035)) (node (lf 26941055082509) (lf 15435874315) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 7315742765) (lf 108861718052886) (lf 7315742765) (lf 7315742765))) (node (node (lf 10256777031044682629126) (lf 981870489734168604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20669939748) (lf 981870486714236956) (lf 20669939748) (lf 20669939748)) (node (lf 136904298930377) (lf 8412670170690432434248) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185305) (lf 111062486171696) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302559) (lf 105557411676171) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 123151745466408) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 8412724223781565628506) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 7010555458514021908492) (lf 3260685) (lf 3260685))) (node (node (lf 6778298403) (lf 1035937874518523976) (lf 6778298403) (lf 6778298403)) (node (lf 128107132035271) (lf 8634058105779951190060) (lf 128107132035271) (lf 128107132035271)) (node (lf 1099008067021611172) (lf 1103509463061299236) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3522871) (lf 7969903251635556663322) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1138821) (lf 3506491) (lf 7674584212968361459744) (lf 1138821)) (node (lf 6778363941) (lf 13422911560) (lf 6778363941) (lf 6778363941)) (node (lf 127557845983430) (lf 123156845821996) (lf 127557845983430) (lf 127557845983430)) (node (lf 56631493189671) (lf 1103509463463952426) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292772) (lf 15704342539) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 954865381355978810) (lf 6107603027) (lf 6107603027)) (node (lf 15906726061) (lf 127553416003606) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563942551) (lf 1026906483658555403) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 8412697168098940895260) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1026930672914841672) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1507396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080595991) (lf 9060401206) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 14630469672) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738332016672) (lf 8634103167064992415834) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260687) (lf 7969885229540465754124) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8560054952304818077732) (lf 1409392645)) (node (lf 56628540203047) (lf 14228217940) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771275) (lf 1008911876090232886) (lf 14832771275) (lf 14832771275)) (node (lf 9076843046387410583718) (lf 1044953869060997208) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 7379472334386467536924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 8412724206189379584058) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 104464342564896) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 109960223064104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 864785690750451752) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 9150639012831959007304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2007229) (lf 13959299140) (lf 2007229) (lf 2007229))) (node (node (lf 8191210140627843104918) (lf 442379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 94563771793452) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005126304) (lf 136354475212896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326235) (lf 1044936278552674324) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138699) (lf 3424597) (lf 909828290939273254) (lf 1138699)) (node (lf 1400875) (lf 1008926172627337306) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 14227767350) (lf 7449747535) (lf 7449747535)) (node (lf 136904835915977) (lf 111060070252556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1026906483658768412) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 8412670166292385923136) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 114360215797796) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 126453166161960) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044787617948) (lf 442408) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305045) (lf 8634085149367948017748) (lf 15101305045) (lf 15101305045)) (node (lf 140753999085758) (lf 127558247841886) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 15100813469) (lf 1053944576446644282) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 8265006130714777223212) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 11006861348) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 8191327228716233981974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 7969885249331675054128) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1117015861950873696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 1053965465221333046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407546245291) (lf 122055723565076) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295408787) (lf 837755301658050588) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 8265042150715703230492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 8634103152771341254720) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 12349423658) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 981879282806915083) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 1116998268757737512) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 1035951066443415638) (lf 15101321435) (lf 15101321435)) (node (lf 3293443) (lf 6272613637970259607564) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 12886007872) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 8412670155297269645356) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134568226422340206628) (lf 1103466580496564236) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3309887) (lf 891813892027105312) (lf 1138823)) (node (lf 125905692565637) (lf 116557561380948) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 9150611975841031946284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214755541699262988326) (lf 134705745166440) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3457387) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 16643981323) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 8634031091878768312378) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 12349292570) (lf 1957999) (lf 1957999))) (node (node (lf 14564139157) (lf 1053928084040663068) (lf 14564139157) (lf 14564139157)) (node (lf 11437512780695877238806) (lf 8486511165991677591580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 8265123239698251857992) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 14497022040) (lf 1007707) (lf 1007707))) (node (node (lf 6375858207) (lf 119852807667723) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 1117015860944044072) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 9150621008329054142554) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 5682272796012252938260) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 7305703376888051138596) (lf 4630683653)) (node (lf 95668720124038) (lf 119856096297046) (lf 95668720124038) (lf 95668720124038)) (node (lf 15906463885) (lf 954873077803057206) (lf 15906463885) (lf 15906463885)) (node (lf 66527500755045) (lf 81373255860236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3473785) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8264916049926136627228) (lf 3288719403) (lf 3288719403)) (node (lf 51132995510293) (lf 125356808634426) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007699) (lf 114359947362336) (lf 1007699) (lf 1007699))) (node (node (lf 102814874558611) (lf 9060401192) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 1026915279751708712) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1026937269984608340) (lf 1810525) (lf 1810525)) (node (lf 1153055660864929980) (lf 114362497499206) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 53330676293649) (lf 864793392096739386) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 1053936877918666796) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 136354743648356) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 828747003898052630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614411) (lf 3359063) (lf 7969885243834116915238) (lf 614411)) (node (lf 58827831861283) (lf 1035947770123173978) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 125351037157430) (lf 6375989319) (lf 6375989319)) (node (lf 128108541542600) (lf 127552744914956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 105562176487435) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 7822257242551085383708) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 1008911876090413120) (lf 52232641470487) (lf 52232641470487)) (node (lf 1108019663920054450) (lf 96768163708966) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 51129505521685) (lf 327691) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356244511) (lf 981886979388424232) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832803997) (lf 125358553464916) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 7010429357724455305228) (lf 2105593) (lf 2105593))) (node (node (lf 12953329809) (lf 1116994971229945914) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 105564659515436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 2007224) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 828750302701420570) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10537246853) (lf 3440993) (lf 936857586492899398) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 1053967666190827620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513254010252492816) (lf 1053967664244621366) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1071986469458690250) (lf 90170020102166) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14295408773) (lf 900805696441352220) (lf 14295408773) (lf 14295408773)) (node (lf 450611) (lf 9150485866255372320796) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 126456722931776) (lf 66526963769417) (lf 66526963769417)) (node (lf 206716307161192) (lf 111062083518506) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914386137229) (lf 11543830572) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 116554004594728) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 1053967664244621398) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 6272631652368769122316) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 954873081225707592) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 981879282807259180) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132963) (lf 1044917585177280534) (lf 130307766132963) (lf 130307766132963)) (node (lf 3424565) (lf 7453277323980437848090) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 8560181050895361425440) (lf 1204363)) (node (lf 125355399856260) (lf 1008922873824018516) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 136350985551916) (lf 14698537163) (lf 14698537163)) (node (lf 128108608643239) (lf 1044939575409836094) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 954848888546983964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1026922976333447226) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 111061009776666) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972878685320429716) (lf 1116978478555529244) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1531963) (lf 125354795368476) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 8634085142770878251080) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 893021) (lf 12751241278) (lf 893021) (lf 893021))) (node (node (lf 12819112095) (lf 123154631229494) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 15435874344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 8486529217773582450784) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 1044925280483311652) (lf 11074183301)) (node (lf 1035923583015338118) (lf 125353654517846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960239353996) (lf 1053952271081603126) (lf 120960239353996) (lf 120960239353996)) (node (lf 66527500754985) (lf 90169349013516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429617172) (lf 9150639005135377612858) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 679987) (lf 91270471270436) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 119856096297000) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 1116987273641295912) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321749) (lf 1117009263874195540) (lf 6510321749) (lf 6510321749)) (node (lf 17248936159) (lf 130855172161606) (lf 17248936159) (lf 17248936159))) (node (node (lf 10805829789) (lf 954865384644313146) (lf 10805829789) (lf 10805829789)) (node (lf 1017928978064261315) (lf 7822257251347178405932) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 6913024035) (lf 2007163) (lf 6913024035) (lf 6913024035)) (node (lf 3211553) (lf 828753600967917590) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1663115) (lf 3359067) (lf 828759099868315690) (lf 1663115)) (node (lf 129204361732267) (lf 1117012563415990362) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 136347495612470) (lf 14966989007) (lf 14966989007)) (node (lf 59930565173291) (lf 90169885884436) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7748434236364146507923) (lf 85770966990876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8633913981795782049820) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8412697187890150195264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875768844) (lf 94561624227851) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 34638576148511) (lf 12482723880) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 9150639019429028773972) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018049) (lf 6051225687487578062860) (lf 17249018049) (lf 17249018049))) (node (node (lf 8265006124671624773776) (lf 954868679756480523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 8043681230626878980140) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162520133) (lf 13288562758) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309867) (lf 6272631660065350516762) (lf 3309867) (lf 3309867)))) (node (node (node (lf 139275) (lf 3195235) (lf 1071984267011932264) (lf 139275)) (node (lf 24741897609229) (lf 15301959780) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 15704342582) (lf 123709085573321) (lf 123709085573321)) (node (lf 1071985919098699946) (lf 12349259798) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832446984211) (lf 954848892238331932) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 8412670146501176623132) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 954873077937373256) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775456473) (lf 104465416306736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414157133615939724) (lf 102263641554998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926222913568) (lf 1053958868151468072) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051153) (lf 15704342614) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 981894675969933323) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 11543429164) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041039229092) (lf 1103509462792863776) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 7453340374375221149722) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 7969741127546529169444) (lf 1597587)) (node (lf 30239321546787) (lf 1035944471588290644) (lf 30239321546787) (lf 30239321546787)) (node (lf 15772377291) (lf 1008908577555300406) (lf 15772377291) (lf 15772377291)) (node (lf 128108608413863) (lf 1103509465611436106) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 3473779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 1053928081825529884) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8265123232001670463546) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 91270202834976) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 3624206347) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 9150638988642703196188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 125357748158536) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105565) (lf 118760007204926) (lf 2105565) (lf 2105565))) (node (node (lf 14966579355) (lf 126452897726518) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 837764092583657516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709622460577) (lf 126458870415456) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162395) (lf 7010483405318030360596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3342673) (lf 828755801064947750) (lf 581639)) (node (lf 57727649128485) (lf 1138774) (lf 57727649128485) (lf 57727649128485)) (node (lf 129757137731724) (lf 1008922871206674486) (lf 129757137731724) (lf 129757137731724)) (node (lf 57731139051561) (lf 12349177868) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 954848888547098652) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 8265042170506912530496) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007251) (lf 104464611000356) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 125353386082344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 123151745204264) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 119860995244116) (lf 15101305051) (lf 15101305051)) (node (lf 16577847487) (lf 127557308317776) (lf 16577847487) (lf 16577847487))) (node (node (lf 15100813471) (lf 981886982408585274) (lf 15100813471) (lf 15100813471)) (node (lf 11953868501719538221060) (lf 102266124582956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789635) (lf 10067337238) (lf 15369789635) (lf 15369789635)) (node (lf 3260709) (lf 7969786155846221561878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887580933094851559428) (lf 3539291) (lf 855785096081817648) (lf 9887580933094851559428)) (node (lf 102816082649251) (lf 1053965467436007520) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 14630469686) (lf 16040714443) (lf 16040714443)) (node (lf 109412288176133265261609002) (lf 9932668948) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5704491029) (lf 85765531074567) (lf 5704491029) (lf 5704491029)) (node (lf 106114751766673) (lf 8412580074508629049372) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 8634085138372831739968) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798679) (lf 122056931524646) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 954857688062918700) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 1026926274868150312) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 1053962166686400598) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 981890281211904064) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 9150485875051465343020) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930430971941) (lf 16443441240) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457325) (lf 7453232287984164061210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 647215) (lf 3457381) (lf 8560289158177139441734) (lf 647215)) (node (lf 59926672416805) (lf 15436177510) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085524113) (lf 8633941019886220738618) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693613) (lf 111060741341206) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044239291965446) (lf 981870486713761803) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 20669939732) (lf 1026906483659030556) (lf 20669939732) (lf 20669939732)) (node (lf 15101272265) (lf 8634031099575349706824) (lf 15101272265) (lf 15101272265)) (node (lf 141303956185273) (lf 114361021104176) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846491) (lf 109960223064118) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 125351037157416) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555735073) (lf 8486511200076538052698) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 7453277316283856453644) (lf 3326221) (lf 3326221))) (node (node (lf 3020234789) (lf 1035937874786959432) (lf 3020234789) (lf 3020234789)) (node (lf 128107668906183) (lf 119858310889516) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 1044925281758674980) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8191264180520473935898) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c05f81450249202e2e4802285ab1a7416a47df8fe205ce44b87de82e305cc39681708fa31a3415147978eb20d0484d4783831200f418391b281031f4c3e888a5116e1e5c3c1808101f90f8602283e08ab7459440540818ab602021cec867101d0e561ce8721072920de40888368f3f22d43cf51eb817a03ea8f4c2a923cf02c417451e580a6067c8ef51e3840642828a7c043229d42960f282d10f49219602a90a48abf2254432855e8f0f1e1c04047a3807a1e8a8f0c4ff0b55477e05c91dd88ae027a8edc01d002604028bad17500c1476616382e88f2322543c851d7860e1d92418c8b71061475602a82c1013d1fa604087e901f9474e05891ce884b015c21251d180b210ea8e7c0430586027a8e6c08b013a0b928e4c6e321511e068e484248ebb02043ae8780a397022c17451c9802a027a8e3c59f09011e2e3c58080a38b021c04c82e4a3871e040405155a2aa08aa44dc8bd11361ae2406c89510191e8e0618187009a0c641838125236645943d15159800602048ac875e8faf219c3eb515d80aa45728e0c09d090120864528820a37f079c153482d902220b28bad175010146f601a82952377079c10851b98f0602028adc3190102456c09251b7a3460dda8dac0b105c146ce06180fa84a30c6412851b18a62122c2aa8510a32f010c8cb51af813246a28d6c04d04a146ae16c8376900322f440051a9810e0ba28d3c0b505d146960e985aaa34722ac40b476d8eda20fa117c2c3045d4686377919f8e3222a445e88baa33b090c8cdc7f10f97225c3e5519980e605ea3b8c7711095465e161914ea32b44042c14859917a216289cc6dd0dde0c2c11e83728fff44e43ff48ab915a22aa3c4c7890101211645e8844a3270bc417f477586e61dd43ff5191839a0e6a8c7c2f105f945860579160a31b0bc418f87ff118e229c377518b890e42a28c4c459013d461e0f28210a2a7021c0469152a3070bc48c1518584a602048ac87d08f9f22d43e7518385fa44ac18f5181918e1ffa8bfc2fd22fb450437747e78fa21f9c16d4779916e1de23f2c7e505b542a635c8719215222623e1c7c322f722dc3e85179839a0e7a8b6c03d22d945de040805f22eb1e0445a8776a2e7029413e82da8edb02043b6878a8f0b1e14040517181020f3c3c28827914a209a8b7c76905b545b60ef822aa2d71de43f3c8b70fcd45a602b916788a6027a3b2c7650101459645287968fd31e5c45287848ecb1d943c347698ed21fa28b1c03504214586028816722a51e4e45a8792a2bf0b3c3d2c043045d1e6644a87a48ecb1d943cc80fa8f4322dc3d0515d83ce09ba8adc7a122b322dc3c148358f4a225441a413d80a604f28abc799112a1f1210dc0550435435602b90d48f8f1da43e3488b917a222a8aac7c701021da43c4421b859609aa109c2130016086a3f2c0810fca22d43c05153806601d28a8c043059e453e0f2822ea29b00340108210917322e438c414180a605028a5c4610b411ff636a854d09751dce3b987fca25744ac3ff41f183de07c4367510f8686154488751498da213dc32387048ee31dc4458514780d210fa8a2c12302a1450e06c8114a23f447c3ff514191521fb645e87ec8edf22ac3b7881706e520e616b83728ebb1d7441c846ea27f1b7c1e384d4a25f1c642c2912f1175204e0f580228eeb1dd4409513d8b061214437913b908e12ca89cc77510260dd289bc375061a44d640987f7918e1fda899c58122632114897c8bd10d944b60d683748fdf1fbc1ba876f102d44ae46387eaa2530bfc86cc71921b21fba893c2ef04420c2a44ec89d0d71211e456884690af215c46387a8a24b1b943a3512390ba21cc4035121918e215a88fc8c7114d44760e685aaa237210c427c8c7109d4466199833505ee09a288bc7ad222b22b43f751138aa201a40e58176a22307d41668268a21f07240348176a1631af4858510d86861cba885c2cb04cd44262a686890869441e34291058a86107c21a51038dda1604880c8ab115a21ba87fc6d30bea1ca425d50fd8e9e1c1a87dc4df21f3121425841e983d2079c19b50f786660cdc02a81e7059609a287ac1e70526099a879c363066543c602b845b075a1092385c7550e151f0616d87c1116a1f92877c33d066d43b6043808b0ae543ae23081a30ae543a63a990e786821cba872c3f707d63cd21ecc04507b1438e41490e1912a1e6286fc1a3020143762f690db8e3221f486cc8ad117d07ae0f481eb0d9d435e022845b07b1435622e8424a1a7011438286e707c1434660b833d1971433e2a4843aa19b06642b950cb8eae1c2a864c549087d431e042809303ad431636886e50e11430e2cb90c188ae120285fc09903ad42f637286e90c9542ee2ca858b0e5d42e638c8373117622f440a50b78d1a1afc85ac551068a1cba859c6bf21630d0c857c5510e5d42b628790ab8e32215c854c8c71171429e33390a5859a09aa851c1ed04cd428637785e7213f22a443dc8bd10f5427635f909b8d1a42662a4872ea12f14c4288447788ee11fc04f509581aa04ea849d0931a9213846b5509389ca13ac69a50918dba1bc2847c495092e008a846c67d1731422e38882f506960c7211bc1ed059208da844c5310e1e1554245850e997f422427284e7197d422665e84ef199d421e8438c3109de3132843c4e509ce30d2842c2210485) (ReplayFast.packedGroup 6 0x1cba96ec54709754b6e0638138a5b312ec96bc6c90be94b5624987fca5a70b3487a52d18eae4b3e1898708a59b0eb41ed488d90fa2232965c2ef25931fd417e52c790962262962c5310b054b0e2a0849309794b0633d9270a57f211443d85e50d6612c295ec49309814aee2a18073257304cc0bc52b789d61bc295ac803222a464a959c25d21dd4a9e27092a709654ac62de866ea55f07341cc52ad8a86107c29252a98a8a4aa2955c86d0b014aa60998526a54f212c952c8b10de14a8e89d885aa54319f4331529f91521bc294ec8ab09661aa4378529b81e2130294cc5c10b7e008a0a9c53902a54a5e27584b301b205ec21f81a908d2162294ac4930a494a4e3628524a5230cf439752678a66499a947d1a306e906ee0e581bb013d4a3607684bca517037c0aa52898fc60a22943c4e10de14a16270926ea507222443b5281a3021ea293fc25d0ce149f60878174a4f71c6435286f0a4f322e41789181064149de8cf86eca4eb0974198527385e20c82938c04f009a49a2937d19f0de149b63a0833282a7012c02481ad02a549ae8d8885b11561bc2934c5b10cc5499e2438514a4cb0144057809ea4c7002410852618aa2443c1a1809f00a205da92fc72b0e5a10d292ec5430a55496e3069259910e1eca906c1b1241a017292bc037042d47760cc80b723b949560a6805c86b30acc1b88358a4a71b4c10b52518b8619ba927c54b02f53e2e7c586091f094936163924b88b21a8a924c19b019a04e2923c68d087916a628f90948b4716a438f85a2a48b0b14172524380ba48340d9524183160c1c07d523f818e064c0ac8138a47b029c0158060a40f1a0c903523b827204f406a8524916b100445a523981720b92405c5cb101548de2838572a46b153c397523387620ebc367515b809a0ae48ad4393858a0dfc915438b87260e2c397523188aa0f6a917c345055148b6243850e8efb1e643be805ea45702e41745229810e0db2913c3870e5d48963428674a44716f42fa52218a62218290fc2c705c1487616382e4a43706941b652198a9a1cba90bc361013d485616281a523bd1ef60ee82530f7a082a909c5c30ce948460628100a367068402091b2a41f06cc02f920d8ef21eda905c46107c1482623083dea40f16f433a52058f1e1dea901c46107b148063cf8126a3ff0bc418e51fda31e44ac18e51fb88aa0f628fcc2fd0fda20541b951f78c360f8214fc29f053a1cba8fad181117147ce1c1872e8f831f0411551f181fa1e4c3c651ef8b1e12028f5c4ad01c51f9e05487e683d307a410851c3834a15ca86fd0df06d9463607191838f221d8a8bac013042145563b587eaa1bf0b4c3a250d387460f3a862c45507c10a9604e836c85430a9439582a0a12f00d4057829d02d601d2463c6850e5d23163428b988fcf0abc3f348c38d0e0a9a460c71910360dd245fc74f218922f618588bb8fee1faa3f3c7e704a51ef63de87d2916f22644388580916b1c0c3284081831a0202456c04922e9229601e915491471b748c64251809a0942450c6d121a5227e0c091ea913b1c448c14897806e084244ac04121bd198638686608cc71c34331465f8e1a197a32ec70d0cb9145e38785168a271c3c289450f8e1e143a092c04b024908a601e822880c30124030406580920192129c04d04a5049e02581268253012c09443d1807e0f421e7c03f079d0176024805c8823013c20843cd807e0f32115c03d045508b601e822c81fb00ec07e40ff807603fa07dc03b01f5103e027840e80bf012402f40638092018a209c04f08250c76388831c8a2b1c3c28a45118e1e1442449c70f212d0c863888320863f1c4418f488f915a2272429c8ad10a51fee45687fa90fb22b443e4873917a224a3edc8bd0fb51eae45e87aa8ec322943b047bd914a1ef23c7c8a50f1d207645a91c28eb722d43ad481b903a206a404c81d10111fd640e87f48fc720743f147cd903a1f323d8c81d0f610646439819090e321cc438485d90e6217242ac87310a9212e439884a8f5f21cc3d74889912e223a443c897110d20be44b882e90ff225c43f476b918e1daa442c8c7111121a6463888490232044434483f902220fa411c8111045124644a84908f7722543dd45b9916e16e23afc8b70ebd1c6646287189133230c38c489391761c6243bc8c10e31218645f87188d73228c35c484191421ae23d9c89f0d711dae44c86b88d03224c34045b990ee16e229ec8610a791246420849083231ecc0c840038ed6000a3b3c76700051d8e3b180028ec31d84001475f8ebe000a3adc75b0005203e0bf880e845f010c11751b18e1e46c28a4c6e72291444602a9110a217015488550fd8da243f2385c6d10e1543d602a90f4a1971b4486550c3816e430a2fbc6d30bed08ce02182328463010c1184235808608d2137c05504dd099e02a826684d30154134426b80aa09aa851c055214509b602a826c8e0b1b4438244bd8daa12f2853c055214d0f6e02283da82030104080407580a201d22fac6d30be917f636985fc8bf31b4c2fc45fb8da617ea261c6d5098512fe36a84be89771b5425d44c18daa1302383c6d10e0d1c263688708a12b014c84a413b80a604ea09cc053027104fe029813e87bb01141ee43df808a0f7a86bc3ad21ad08de0218236a3db1d4439751b385a6462284dc6890e5d219e2df83b6901f)) (q (ReplayFast.packedGroup 6 0x9c400382111286015475c4943811e00643d2827100aa250c766808f00a201545388e731c760dfc9938ee91d420c1c0a388e4928709c4047808300a201540298ebf1eb524864a8863d14ed0856047827101060b9410a43919ea63d641838f60863701440298f8f1e9d0856125838906262a4400c827100ae001c02a831b1eba08547ab431b8e3e1cb480d83910736092c394805700aa014c18d8949240e19cc33a87430d9214b42a685491286268c4548f4b124223927a5c6dd0de24d04091935093471fb417e49498a864d4a1c8c27100a2001c00c838107220c644a482111e950e46138800700323e6a1c4d36506262a4413889a3071a0e24746824b1eba0e447ab4e8d80aa014c7464389a036074c1c44a7184723b924cbc0551dd1252613b82731ef90e4602b800700aa006410ac215240e2a221c4c38907220e041c6808f00321e94138805700a2001c02a82111ee2248453883191292481c4a18f4a92431c444908997268a14e40ff8de9a1b2463a538c271000e006410880551f62250c369909a93474d941898a91203629c46f48f93134624546f88123269a379e9b78a549347379c4a4c24b129207fc4d14de78d0a1d4c6f349a393464d4c36e936f267e1bc47ebc8a90fda463a7c9c271000e00647c993791f373d741088f569f27023c138808300a201540298f5b1f223f5c75fc27d05ca3f826f4c05100aa014c1c38de91d7e4d9c7aec05100a609dc1398f5c9d7f0de41c38f7102463afc7c98df09bd30de41c38f7104e2001c00c82111eae048c6f48ebf1f270c647a74f7184e2001c00c8211011e1e94028805511ca23640ff8f571f620c647a5cf7104ea40aa538d01b122a09c4003801914e208441c3837926ca406c02b80551f263afc6f88f4f1e960c6490389431ead3afe1388007003208441c38379011e1e949a6936f13223afc49b4f9384e2001c00c821100ae015429a81231eae3e4c903894383fe081c4a14f9384e24cc417881ff12923dbe12591f494e31d6480d8de714e224546f8824b0d0a2a227b3c5b10bcd3d2e6f8824b1e9537e602b80531bf13d2e02b805314a637e62b385289be301547c98df1028e052c7cd4df19f26014402a8f4b028a3d9a6f4c05100aa3dbc0a390049bcf015c00380550032014c39786bf0d7a4d1c929852b0cea37c46f38a531bd224da6f8c0070032494c02a88d9121e37a60ff824b1bf1379e02880530246379c6f4814d1be129c69a6936f003209c444b8a711242023c13880830d121a144ce82e526ed29c69a6936f003209c444b875905ea29c29bcc271266d29c6138808f01061a2434282e507360d249bd9377121229349bc8a70a6f7236449b894926f314d47d2537780aa08047ab935304963ae29a9d353121d4a762a581cd02ed409629b84eb11322184425929ca0370244047808d001e014c0e292609d7f01540ff8f571f620c6475f4fb1a04a3ec4183901aa6eb121c25953738966121c4c85371849619829b7c05700a615047d6536d89664dae17f93698fea21329b3cf5b04fa3f827abc05100aa014c7ab8fd704ea3f627d6c4930a553e46003801904213e3e7c883071f1e3eb40a68f52a6cb023400b81009f971d4c3a446158c2a1b3a7c8c05100a63f2c7c8814d1eb147d638891f506414d8e1a08051000e015400c90e926c3494c154535f8cfa092c190865f26bb22244024f9380a201540298f5b1f9a05347c9535b9112197a9acc08f01060ba29abc0070032085a941d2830cbd4d5618687738ee61bba9a9c12314a54d3e3888872a6632a2433e89729f4b1c449984f9794ee19ec5444f4f80a2014c7a78f969ef31b749a74f6b80a2015418c8f7902963e927a7cf4f1f3e052c7b54fd190021fe27cbcf971fa14d4636e82f50e22241447b8531090e13ac84888a90fda226c439918f0b5a19e42ec81f90bf624229a7c30d0de21dce3b988b2a69b005c00380f2a68b015c02a867d0cfe4d144d1534b890210ea9a4c2f122514d1e00b80070daa03ca4efc34b0ea6277a9a2d20713394d0e36e82f505fe22ec1865341942a13ac523533f944213ac52f533d930a13ac4cb533b80a2014c2a59339838e05da3b8c77109654cde047808305c944ee89d8860a58f4b1c25853358e5a0e7a7cbcf97029a3d827a7c145028e3d3a7b6c14b1ed94cce3f6887305060c0a998c67d049622e48c0831ca65f07cc0fa86cea65b1c8438d82f726571b3c0fa83368f1301341578788a65300f40ed875aa64f02d41c682e0a64b030c3f45323814a02a471a5321833a0cb409c531f816a4c760cb809ea6370e341715319816a4c5e0cc809ea62b118c1ef531385820b92988c1e704cd4c3e388831b11354c367c180271f4d4c2e31d8d22a61318d43178d1ea60f427c37745eb8b6217aa982d2fd013e014c19b5303a33e4242092c18701860492980c2c506d94bfe4388898a3d700bc8f552fd80aa0b2c04f52fba1e24be634286708b1b16340b681d6a5ef034c0a047e980761fa297ac1dd04ee46b2979c7510e894bc616f83410d1a01ac15352ef8d1217ea0cdc19b019b033408052cd88b64b32976c19d065a0b2c1b642eb865a442a171c2eb01120b8a975d115102d46662a89198a5d34ba41cf470b8a021c2a974d2150b554b9e2d785e6a5cb121426e84b2a5c721a443c52e18a02152c2d252df8eae) (q (ReplayFast.packedGroup 6 0x189a998c097010a4c962408f0ca5a7150c39752b7808a3c2294ec0050026085a943c537090a44fc2c0884f10d5496e04b80850901484e393936086b3060c1ac48a58562229289bc187031244da8fac6c90d9a07da8cec33d066546464108832a1cf118c1ed50d98d2e170c310451f8a3e0502865c1f10f49431603a90af867e42ba82dc04d00963bc41968e98a08f0ed4367503f81a2040280dc15f25b5402e01b85faa00b4a3c3794fe382c24b6a7eec4b3108e205a7dcc1d508fa169a7d8c34502ee493c7d7c0c702813e76677869519e13e6e36d86dd18a93e560e885a69f27047c20685289f1f06ec7a64f7d90ee222432e4f758fd61fd43b588b30ba61bb27b8c33b0e5d3dbe37487449ed71d648734f61880e43142054f5d89ee1ff27acc6b506013d5e1de8f538b6217927a7c6a90d564db27a6c54b0b4d3d2e395871d23213afe1de92be9ce716f490392d30cdd297e20f843c948f16ec5234a3f8b7a095c33849a9868a1a3403982a6851719fc10082d90515196602b805524250c4673989cd00b6085432c87570e220d0402b80551352254453f82f504421b8475f8a77062216bc34386e50ce6297c384868f0c9e13dc92d8a3f090a289a188ca7714fe25447cb831110f221a610192e6862329fc54485b30122023c35186e112a208843ab87f710d21dac307912506920c442688a3e9d7f014402a868b054e0aa416b81f9233a463a32cc08f00321e9410a809100ae015475f864d240e1a8c4d4895114fe2a24110903f208e19648254ebf9ce6023c00c87a5042a26a44a88a7f04424122739ce730c5a08544a88a7f0c6e18e45488a070a06432a739c6e90c5a016c10a8a5f1522254431e8a770d16379e2dd85f494cb1b9c52fc7570e0d296e430911505f923de3ab84fb0e11016e4e6821511ee1d6402d8a538dca1404384405b80b62a42523c6450be928ee2d990a8945f0d243a348f780b623dc5484a21840217b250ac6a30e89280e02b80530a8a14a247bc6e511ed277e1d4915891ef085447b891580ae014448a89df0e5210e24efc091010612024c8c08f130b00643d249158122020c02b8051090210da47bc7570a061c22141c2fb0d9d09ee97f858280b726a49b2821512e6016c14188f7122a379c047805100aa0064029853502460bd43888fe31ebe3ebc13d871910120c7c18387a51fb923de4b9805b042a0a0c48a88f7144e092c33e82f500a2015429d91f5130a3dd40a381d32015261633e853b0e2221cc45486dd250e28ca47bc97300b60a0c48a871100ae015447b8a1914be14ec9038a5b0cfe240638c87f5120123de47b8985120a28824c2c05b050623dc48a87110a76261436e933110e622a4378875909b613b450181d3131711e42d5498591ee241602b80510d0a10f247bc97300b60a0c2a4852f0e520bd436e871100ae01544828a190a86291c243812311ee297c903867514b616b433f90a891ef0bd433e8f6e889721041aac84b09610a0e4968a6480b725cc028805300b60a0c225834306a9112e4b9805b089623dc1414901840e463a47bd36f120214c438888f710e622a438c87f50a9a1b748c986f1121f036426d84c291ef015c02a867d0cfe243c90389088507406c14148e58aa210ea141c21508961b74388805100aa23dc29b84eb0de222a43f68873231e0a0c13c8f74910b22a4848444b8aea1c440288053268a23941a1844b267a261429b8899109607140bb81710a8a03649b9444b8686014402983558a9e07140bb405b92e61c4429c8e7300b64d144c288b926de44844c881232362262a02dce730a7225cc388821526ca016c33f887311520d5484884e5141d0d569b2821512e639cc29c871100b619fc43988a90e32202417a936f06aa0c7c091909109ca28ba1aac34926de4d9410a89731ce60d542ba8091011a015c02a85730ea61d24361922486ab14e4388805b0cfe22e489082f50dba050c2ba835526de112c5299353236228ea225c7110cfe22e444282f50122023412585b11f4a47d432f834902461a3c4ef83578ae61d2a1aac7110cfe22e402b80531442092c2d891f50ed6048c241925d1429016e36e85390e22015c028804700aa014c75f889910e621c445486f109ca016c51d9207146d016e17a853904963e947f18fb91eea416c1ab835500b6051c99284410896161275fc05700a2015433c867d14ee481c5108e8d8a9a10f2739c973042a14e42758e731096127c0a1871100a2005c00380df01e612cc35486f11e9a4ccc4544e738e2222c444c9091268937e67ce8f95028e3d3218dc53f1bf108569b28313152208544e6831b12e529c617f89978fea22cc378431b932e023c00c87a5071a0dfc1c7834100a201544d486dd063629c434582a903f2463c73986d30e5e1fd448a854f0a9622cc51392b714c939ce0a1934724324d32538c37f071a0c6c1a0805100aa006453b925714e20aa218dc05100a605c448a8df11e9e0c6418d4a7192a21b7433c86871512080c2d889510c7a42824cbc34100a2015415382a10d164d5a4a4c4f10975250e2f3893d90fe1fc249bc2ef05fd085610a89cc925b0d0c02880532539236606c8178871344548c7421586262a449b2901b071208544a188d9125a37c42a6934c925b23641c08e8d024624dc2a0853f269a24b449e8111132e13ac7b549438032) (ReplayFast.packedGroup 6 0x25404280130d1a1a1421982e504d2391477d93a30472246a44bc3e3012a0214021804107ce0fbc76a8e7b1d523b0479681db0996060444b872f08521a2434684331e4a193c1728e43009e11242ff8ef90146229611c88a4912f3b04395939300863b5404a8085062624bc17482391df108662cb85950b16025c04980430082005400880050026086444b9253053e42ec9238293067a0d147f180f325ba1b2424984250ce21d0c34a93af275a0f9c76a938f1cf54eb602180411d063b747588e4b1d363bcc9d68f1ea75f011402180411cfa3b5c7558e451d2a3bb478c93ad828e1e8a9d5c6e50e094ea602182b1055e3b329d3d17d126d4e8e13a827d1d714e867d58e512742163c0878f10a74339449d093a307ca043c78353a5812a021417253a39ca2043c78653a19ca201140878f08a71714cc9ba4997932e464a87ec6890ca53eae87e8a609f531aac17f4e6791521fb449b4e519ca20114733938b1f51399e0228e511f560104733902d87c6496a733c58f0b2e0452732c1e303c21daa728ce670082394472e90fd205a39540888e6507d6132c7318597146140b6733804103520454816858f273f4e2c731539d8dd218aa816ce6707c6025c0498241205943f61f18097010a15d44fd90fd0902398a87ec57521f94c961108952a1fb090487e9324a7371fc43e58244a6ff0fa4793532593f60f8c04b8085264a043c04b808507c627ec9bf53998b6219ec2f353978b7617da9a8d3511dc14e5648b81ad13d54e4e32986510b7617ea872c095010a194c34582e48c531fb418146258c521b0c31249fb808a27ec8728f08a69b038c24f8504a67f153426052b7883e19ba902c29905c1439612090e521fb13bc2718a40a1cb27ec0228f3307c6090404b80931e62043c816c5050ae63e7e249854109813d1e3468073087d27ee12083eb07da0f9454686f3115221144fd8a230a6e43ec51e49fb93f615341f583e51e52043c04b80931e561304744c4930ae5394e1d4840e9c6b03cc0894e2f934622a26e3c203231d2a165108e551c5e051c7294a21944238d40a58e88944305340a28e3293f3081c33f85ec92734814071424192724394120870313f24adc4fdc3e51e0d27e687285031409251629b8582848328844f3893904823d1c04b809321ca15cc37d8111021e13ec3808a2114c2150c4a28469220e2a124a2c6d1012a02144a689450e5e1a34344821905d2288c4b7896914e60b641de902c928b1c340028013128a084499f89a512de15fc17781ff0cfa296a4a2c09501260cf41a2836d144626944e48911069606b406f8f9e8483090437dc6e521f9090651090e509b61bec28184fb13a627e44f7897f13e2249c29b82ef090a264c17e87f310e2160c3f582ef05fa1fc43e586e3124e0114021800500261fdc12089fd0c4e25142d682171b8e1daa120c22106160dc4120499383f2080c0ff89fb1326256a89ec57322370cfc9a64a218626439427d875714421b943834a21a1ca140c5028a210c8644f406c8a2321ca136c88d4a21a27a036487287570a06298431684db0da2025c049894d140a288c5398a3d0a6e0ef424284b3109221fc510896f06821a3439785430ae63caa510c67f14414e46242913ea27b4394281939112724e2c89e511b94c229ec51e8537090a44fc88d92e4a27b4e4487284db008227e44f781130a6e27c40d4913ca7234394281804127224d4e4f78113038a4d4a9c8cf07127201141f28f08a717011473083e51cbd4dee9bd89289e8f011479983ed1e8d4e0e10b937d8d161cba872d0e5117e1b94189874f0e0a253404a8085008600140098edd2716085c764823926f94396872894c8813191c20450e5a1ca4de618988bea1cb24e4234804526f24394204864727054e3e2659360a3f30bbc8fc50e5a6f224e404a8085008a001400990e5042e28141f58ec304724e361748efaa1cb01149c590e512fe08844fe86e712894e2e3219382a6f3010c0209367210639c29b3c04500863b5a49cc93926f24d9c9c5938d012e024c2b9849314454e363fe8a22a717298426e8a3ca713455417e5383934a088453d53819332088453553678dca24e43a7870526ce0254042800500264e0432482e9042e4e0c4a693879d9208e47805385927a0bf29c1c0431db94e0604b808526ff120479d537d85d23c029bdca1f044226029bcc93926e74dcc51e536786264d9a9bbc6850d454dce02280411e863a142658f32a6cf24e445f53619472261c110892ea107132c51e508180823a141838f20a0ff420c83f86032101420e302860921054d4e06f88eea6a308e47814219800a004c344868d043146661a29198a69b1514099817493cb4ca44f2881ca68f445443753459d3e08f47515341812a0214174533f9d6a010c74f823b1d394cf61b1933186760e6a4b4c1ff040625a2943c5450e5d29769b491929273140c99884fb0a061b9426d8097010a010c38183131272120476d49e586a20c2a4c9c68b0bf924e649c8a5d13ca08844bf8993130e4a1c4c04a5d812e02140028013128a085c2408ec704763cfa4f2ca5d143e267c4f2853705de1604436886f10ea1fb4429881b05fa08e41b98a39090a1b8c18384d6928b0114021933c927301140218939125e249c4948537090a1604436886f108a214c87d913f077a251449f933d8b76)))) (q (q (ReplayFast.packedGroup 6 0x364020811500f215743c7cf3b07ca3ca22aec07904320f8c04b8085090202f404980110aea165c7a1818d089e134c44f879d038e204447c855d0a0e04ec74d814b0a1a392c2158f388eef3c14111c307134903ee03c878f1d5d017e0138049017a060402f80a30ef61ddc8b28761103a088c07d491b8b3e04623c7c78f07c6025c04291c704320364456c0410231227e0c684d301f9203e13e805c8f6f05ac39747698aea1da23c9c6db09aa2154952478f8432036402081128b23024c0428011000a058c456807488e3154447e42e18b323eaa16dc00522e9078e1c782e080f3011410c8095010a01046ea8f091cfa02f40f180791e6211c4755818101fa45943dc82db0b223cbc2cc878f014602a47228efb1f5610cc1c792048f1f16642ba8045008239f40c08dd503661edc0a68fab1c8916462ba8045008239f40c080bd01fa45943dc879d1022375404980850022001405581b30f6e050c0a681451c8a3a5403a813b0a921a34283872f0b223ccc222855c85b701140208e7d04323c240f184711d56060405e80fd22ca1ee41f1925b1e5e02ac3b481b30286053416d8e448ed315f44fd42db808a010473e8181017a03f43cd8769010a001403a82710f1e0b6c776478f815601140208e7d030202f407e91650f721e548bd80431dae024c008804d056e077c3f491ad08d60c5c0d98139028a3a5216dc085000a01d41388043008a3b5c3c7828f1d863bec11c82b101520b6a02fc14d00bd1e3e0428005052a01d2264c04d03be1d7a02fc0a300bd11c6022807902223cc203cc04500f212b47914079808a036426480791c8a136c23884c3141511c60228431061311c47974079808a010473e80bd00f23a540c391f1061101e60138045008239f405e80431dae02540498011027605040a180e30f1a1e3c3c9877b248203f478c807903020cb402e8eab1dda09c413a93271df5132626d92c31415078e02284c91e5e078c798847187e23c8a184c0270296038a0f1c4db008a3954784850102220c242a481e2861301147848e55099204447978eab0b223ccc2228e550eb201140208e7d03021324797857500863b5c04a8085271a02ac158803911a611c20f1c219008a3c2472a85751d56132479780ab0f6e375404280050b4e1cbc2a993ad0c5a3c8c0f18143029a3914346807483c70864017804509923cbc05580411cfa060472a8575017a010c76b8dd7007206cc3dc878f22ca038c44f848507720c1418484d510a2215444d88b103c61bcc46a87608f6f01140208e7d030202f40218ed7012a024c48d81b30f721edc8b287a124823c641bc836d062e0c944078e94923701140a68e45012602140228011000a050c0a2891b00e9483e0a6920e8993395410c80d92746132428093ad808a3cd4546864112991326264804102294e8e10c80411caa132406c81150c5a01142348f0909b61c0c1fc882f115e1bcc54644c9808a010473e85970b3e3ccc2648f309cab0f8c04b8085090239529cfc5f51fc71b242604e55808a3cbc78480411cfa395479881111d563f8c2be8a609fc727ec5304e558992138c273824114cd08661f18097010a086424080451caa3b9e7848eaf9e0e0f947864ea5808a3aa475783e51d5539860228e5f9cbe3c8c79783f31e69397e9bf8f2d07ca3cfa72ad3a3273d39261f28eda9c7f39241f28e428ac33be41f28efe84333f8c10c8561276e167c0878e548ac308647f180451e123c1c75283e50b3e3c3210cd3b30aea3f8c10c8045030a397c6e78e5d1e123c1c22783e51e1a16642b08e611c7e3eac0b793ac9cc31dfc01c80110092028c015878b057a0adc7828ee700be050c0a393211d1d15860228f09008239dc269844f0ac1397e7f180451cbe043c7304fab8b3a10cc3974e5f9fc6086472f8fab27514eee0d48039275e1e2c99180a31c794ebe15893aea773113c0c285750ac320442b053b7821e4e7a9dac0411cf60f94740537f87da4dfa9d7c2b71dc94ea61f180411b7a39ec1f283e91d023a1c2cc859d0e064eba72fd3a907d2043c72f53a9a7524ed439687270e560014009870304223dac18a53a98e560f8c9d493b5821e39a29d9cfe300863b440878e58a763010c6e493afa1fa1cba9d6c011000a13d407953a98e064e4a030c27d00c1489e45786f28edb01040c2818d1cd90e3e1c7922688e31db423853a3821e3f8a9d0c24b21154e3e19f813aa6e71fd418152f58db61bc28b6c1ad0b110fae1f583e71e4d42ee377914105fd3f8e10c804500823f8c7988fab1d053f8e7f1821887df0fbc1fa8f229fc701140208fe31cfa132451e4fe3898e28f27d5c4d314793ac615b92f48bdb24f42f64e51856e45b210cd3a11f56394410c8eb10ea2152408585aa9d6301147848f0f07d63c3210ccfab27424dcc02085970432046a48dce95115b0cf409c48979e6a0f9c796438787ce3bea10ccfab1ca24e849b98387043116561b68f18870f01146ef8dd507ce374a10cc2190b2e16542c58095010a011402080390026225c7988e831d623b24794818100620e1c39784290d1a1a142198f3905ca09a472584491e024ea405193a311590e1e76480431dba02541c38fe31e01225e10c85970b2a162c04a8045112e3b0c48d90bb271e3bec1c3c38724554e3e02180451dae3f8e11c894c9237011476180431dae) (q (ReplayFast.packedGroup 6 0x740048216919f0ccc19c833d222122961c681d6913f079411948358b7a1a0c2fb480fa42204723f4c45f059a19b435147b98ea21d223dac03701e51e86270848509b11e763ce8f6d1fa91e562a384bc8f1333f406f8ae88edb34849848d1c8a3f035428f40ffa2ae03fa3b4c4930a4d1d7e0cf92da8b3314d48a245918b8e008a2b0c33b066d157630d90e6819b067406644c98c3a08d21c1c6850b921074337435986b207fc1018ab086b32a4c1038a9c85c3097415142db838a0d0c3a983988433012c061818722b1078e0f18a1709ca282a0f1c4eb09c228c20dac2ef215101e62d7862f0dde22a443d889b0e26179202fc097012a4dda02ec05d00be01e40208e8307ce39ea07dc55102f5017602e805f00f240b49da405d85c2163c2cf804100be03ec03c82191b7a39b4742876d06b206c40da838300ba38c20dac44f0082164473d842b1cd60e8c73f80bf028a14342078835024d0176020805f05c201e407d83590b3e163c742876d089e39b42cc857504320f8c01380a3029a017474381b504e2490a0dac05f0082010c73880790c0a113c6de80fb012a021416d8e6f036a078c73a405d8082010c738803911ae39d415891b90ef2203c02e8e6f04e20b6a1acc72b27510b8603c805f2769076e0ed86f2853314cc24384b0852f2114436858883b722a42998487113d06d60ed88a4824b4bfc2c4407b8a4204ea02fc55d01f6086403c829706b2049481681110ed206d405e85750b1e0a641d1802f030210ac02f807b089e483c726405f808600e41708ecf00be38f2170c181017a010c054920f1c721e2472642998302010c76a8ef91e560ac405484d3089e1fa20dac0bd07c6010c74f8ea30562496c2c78eb3031a113c26987e908564c8a0d8c5990ac1049603c855d06b21da414b80fb0222086405e80430072049414c8449075206c476a8ea91df23c5c15881810152475a0d8c0bd008600e401781b11d3e3a8c75382b10316490418387650f2a4c8c3af84c903b63a848de8e9c836300bc05e8043007206040d88ef71d9e490418382bd0f2a1d943af84c90146076c7728e3d237a3aea0d8c18107d202f406c83e3012e024c021803901520b847708ed30e060dc415987b90f6a134c0da81b11dbe15d40a685050ae638e421892bc85c302a40c080bd012e021401c82b10eca1ee426991ef21010a661f1804300723ab476c8efd1e36060405482b106e21ed40da857524b5049603c855d06b21da414b80fb0222086405e8095008600e400982e11d5a3b647928efd03020e8c01780a905620a643d087790ebe13240ed8eef1d8a233c17582671d2e0c5c0a28124919f09c414a92551c8d228e19190f485c303ec04a809305c20de4451836d0e4e1c843958085000a0cf486248a38e5a2076395843c8f73060405487e88b3b08442fd42e180f203ec2ae83590ed20a5c088821907c60b8492d8769022216642c7859d0a021ee40c0818d1d651ee63dc872f075211241f180950026491c3428269103a0fa445190fd1d69228e02188a327623b82451c3a9089200e402f93bb1c9a134c9dc481d808600e476a8ea900be390a3dcc72308790b8622480bd008640b42c782e11bc2370c6e48dcd0f13063426980a905621fa23b4c7690706013c1f18097010a10ac6ec82e109011da61c1804f00920f8c04b80851b72391c2138429090215862ce872e8707012c024804d012a024c0088013070638cc71d832704ce0d1409c43838096013c2c8842b1d2d0a663ca829923710d6603c8dd7052e1584158855d01f6044475280a91cc21c0c0c08219017a0f8c01c8e9b1c7e1e241ac83e50ed206d43da804d1dd643f48de939286b3375c15881111d4a02a40c080bd012600441c19241060e1e6c8b2839d0f720d640d883170286051409c8e9887073c9c01783a31cc21c0c0888ea50302375c9bf80bd07c600e478e881d0706194c32885bb119e06c43da8f1d1bba012c46a905b1196228c46648cf9bb6024c0428011000a050c0a2807525de3a6414f8543027520760c080bd0072233c3da81b11d56395477884c923711e2614b80790ac2157407d81111d4a0dc43c484510886113c7a08e491e391e2614b80790ac2157407d81111d4a0dc41b78e9b1c7e375c15880a903020864049808500720044002881d07ca1da478b88d30366050c0a280751d2609c409c9321062e3bac0ef91ad0fae1e22469c181017a00e43da804d00963bac9768e92903b044475283711bae0ac40548e610e06060405e83e300723c9c78e83a3005e234c3da91b909923bc475581b30aea2072755c011028605149908e98903b02f440e878d26993a6e03c8dd7052e1584158855d01f6044475280a90302086405e8039009205343da81b303621da41b88f271e3a0e8c02f8e5588a2113c7a08e498e863cf23dac7b90f6a459440e8299878a03f214bc55d01f6044403c821907c60a647528e6103021c0c87293a526824e4c138836f052e38fc013814d014648326ebc0431c923b5214cc3e311ae375c1f18111012e021424093a50b32167434682989baf378c4fdc3e91ba50a6604a8093010a00441c7872f05ce0d1414c833d0272288448848d7812e0254042870324564394240865305ca16643698f6a913f211425848119252037c46b479d829a05147b2455d8aba420c03c455d8432) (ReplayFast.packedGroup 6 0x1aac7a3546397b2139c5f8546183fe2e2aa10d4210bd52ac633d867d156150d633d9434a8bf0364260545d92860c0aa2dc4f90979516601b84c0a8af4454a0050a9a15209a2a2ac6c70c4d514e5f1853117c951462458be095eb081ca184af395e614c429a8af495e734e429c8af28edf1dbc37753078cf64c1c7a9540d85ae5032a27c48b1a6d513633f887286ab0d547a94e99877a3a641aac3551101512e2428d62a88f081c1018b26a79b14eca2351478aa2451a86dd3cd0dd9431686d8f52a153170486245d38ba642a2a1fc7f5287d512629985371b0112c627483bd0961511e2998537160951163d28626a88719f444c5441890e4b1a94fc2ef11364a7aa1fc6ab05f950f600e8268a87713ac6315439840e4f52a1bc0af00e950d633e8bc8a8671aec35e8620a86307fc5ba542f86c63772a16d36b096d4fae06f853b27d617aaa13c3c70c6a139ca13542b826a0dac29386c50e914a2626f8485251150a629b8ac4a84f1bc445788870c1550962d786e1254d508e17786e10ed520e61a48838a6834d046a15421927a0c0aa0fc33f0a8604cc29386c90d9a43dc2fd520d83f248327d8cfb11cfd5076242941ba51224daa0cc6cb0be9505e10393d1a7a24242a0ac2071c5f0bbc71786f0a8271bc4454887b0fda17ac2578302a82301a40e18176a81f01640ab540d83520ddaa05c4ed212150263728744a80f138462753dd8db24f72a02c1d30b49500e103940185de0bf271fc545067e38fa823c3b3208d4dce9b98718a7ff0cec87953fd89c213ac6b253fb8d7e1cba9fcd2cb0e314fde22f809ea7eb13ac9f9c0df25494fc60d688c0a7d7220444187f510964fac18053ef85ae0a8a9f6c4eb254b3d3c95253eb8d6e12d29f4c93722821bb29f3c7f706154f960fc82fca7c7126c09b8526a7c3138457f53df8d8e39ea9eec62f0ddd3eae06f8faa9d573aac25a4ddd9bba1d229edc67b10e54f66198819d02754f5e18a8112a7ab1c342d8867b27a7436c2f353d185de38ba7bec70d0b6219ec7be53cf8fda4f1a9e6c8a910b242229e5c45309014f260458424a78f464c17f82ef18414f166c093c389ca357a9e0c6290de14efe31d8aeca77b1094229843ea203160c88086eca777007c212529b8a9a4a6a9dcc34121e54ede91f85a4a76b0d2c7b653b38e9e3aca504c05d1411274e02e89d2940301745005393a72617f29d8c6db1d414b9604c809b25c94aae42c92aaa75b047c93953ab89d64a5c37953a981b20bfa9d1c485111d4e3623d809ea647005499153778da21d54397534d85ae0dda8dbd1b70de14d062728d2ea4d319ec9345327836e027a991c09708494c861da8424a52f154445488b1108a21c494b531f8ea23dba985c7530e89495638685b30db2226c92a5309890a358297fd12b23fd4bb63889348a5cf117c16692e584de008421252e189c213b468452df89d613846b452bd89c213b468552bb89d64ac62768d18a54f0bbc8aa8936a54b1bc4756c8a90fda21147565289a6d212ca93cc1f90bf549c605b8480a4b738bc3794efd86c63bf292ac8a90ddd3ea64398861115244547d486eea427190c2dd9212a48706b40ab4f259e4a12ca6f3c6431bcd484e3738620a41f2c7406f8d54a41b445418152058fd60bf28f8c4e509de33da314c6291151478e06f91e2a3df080c5cd51e3835a475e49b92eb06ed471e33d85b1234718f48f1519f86ee468c377505b890a416a8bac67b19b54576890886aa2b70c0c8abd11510b545160068216a24b1aec397511183260e6a816c485205943f6407811aa1f7004c04a826ea1eb0b7c1554efd8ea63bf2879c6d125bd439e88086f2a1cb49cc895918ea18b079c2fd50a3877a43ea841c62b0c46191c1ec429789ba037c0d682971cfd420604a8022a0b7037c816c6db254d3f5673390909f6321347d5c7f5126d3db694790909ecb083c2fd4f579642037c6ac4f47a22a0bfa7a1d115126d348627484eb1a413d0627484eb1a4d3cf627584dd14813ce616082e89e5f0b348ae82aa9e57037c25b8f25a6d20c0a4f7c05d13dd3c5e0d681509de310047784efd8e961d2437487e89de30fec3124eef8112021c137801d02713ace37287489c5306b467a4d0d89d213ac26e8d0c9c432c7433d8b169bef37dc714857d1c413abe33d8d4e9d5b12cc755c6b705fd3aa638892789d4b467c3794ea189ca49ba092c1ad02493a6e2a58fb0831306248ad48cf8e46484a452c6cb119d1e8605a88a485c31b6c3d040618d0e0b82014c02900c139ce3958e729d3319ec7ab4a5f8a86297a74bc1c725c13a4e317930a8b1b06642c64e87858a4c7a742c33f2575094615c82509293151c4a44e478a8a391a54ec5411539132616184c880f7067c03d4e838aa23d1a51fc687147d24162a489048bd719ec2f548f7862623da73fc53725c939ee19d90f29cd71a0c958451f833e147a451c2cb114539863a793aa8b53067c2d44e558cd64442726c74f2249392616490a29c8f04cc2944e3f8266149c36683369c67012c02692729c631194166809e9bbb1b1c1984dd985ae0e6a6ebc2070511347627885a095d307347a64a9d82661da2549d1210a2917e63218623059e453c2fc48918d1229d433c8049009a1a343428a8712e249c41039289112128c61b18746942f18cc100867f25cd235e161823491a7))) (q (ReplayFast.packedGroup 6 0x1b44857867904be140ca5e83b7026604ac08f8e610c8e18b4a8f82352a9211cc1e98349065a532429b8b271b221c3ca894b278a6e084c3868b2721722264430871910ba445440d951106ea53ec8d8857d0af640ec828905d04e608e45954b278a6e2f145d08bc309ba2c9a5d0c70d28722264668885d23612c9e1098bc917422f2c59394470442407a5e2cbc52872335aa64d4f32a1e226442e94c8aa8f42ac8d8554584421832a21d1b110ba510aa8fc74f013a552a1e9c74f1c9a119475943b78e9e1b4485785510dca0cfc281951f0c8e5514a5e9547076e023404780912a910ede3a7833f076e0f4c04c954b86d215cc75943d3a2320dacaa443b7a9a611cc04b86cb0d9a154421b806f29ce0f4c1db55498ae61a8ca045547867e54caaa2c5512a825044366925d083610a4aa1c3e1080550462a89541067e42a4a3a83370666004c165836b282155062b784170a5154fe22e8572aa7b117c8238424a71b11cc9c64a5b840e296aa9dc1ff172154e617e862d12853eb62a781331f5954de27d8e60aa6b081c5ff4c37986e51f45ed51c985de122c8e45533a8ea0cdc00e8021093a4cbaa98ce4d059a09a2a97c2d1219554b6281952b8c923982a21c70d288517e62dd85f8aa5302741668356aa4f11942b943578ea60d5aa92c6e90e8d548e34783491c9954868908510a26744cc14c551f8df649f4730551d89d2546e26e8d0aaa3352845ee55178aa654561a493b2aa23317c5ff82ef2a21544e38c87f518262e64a508c76aa2352e45c3550f8a6234faa86c01d00421272a6dd4d90266536a12fd50d04bd49f6088927caa1b1d3ca5652b180424ac2a84d0932a1153661b194d8aa1733c4a7e8c2aaa133554a7e8c46aa0f0bbc894550583ba1d843e991acaa071d6c40f83c0a50b1b6c94255018aa61d22a7fc2ef061953f63869302a9f7121c4494d818e1e1c346c054f9a4f61fd417e86b10d5649baa7bc05d13e953d66aa867d17d553ce387870d1a7953ae36e86d9188553762a88689296301bc21f53238aa21a24006806f277947c617786dd0615361629b85331b09343619f8333066a343417b9322a1030b641b9500b9b0a121c6a5425fa95a1544344833f04be04cc8f8873b06660cd436686cb05f20154295908100de402c0bc541f811a52c29a5c417086947c6344941e9a37014402b808301224d2a686c053001e53c2681cd1b1a1a47c468154c99a7e46c469a52b1803a1274a6350f7a9ce0cc268dd0f72562346aa0cc5311a814c8ea7994eaa1ef34b46a584e719f542a6029801928e9167605b914684bf52b434494c90ea642a42ce825f0d12154499184350082004c2ce93bd062a0cfca6e916102b60464a3a8401283142a62a88689299242a487b4d1b9a36137c6b650a9810a42a287bc59d04bf52b42a88689067e4ef487b805100de1b1c39a825f0661537619f811b022610040af85f50d9651d287bc5510d124ef487b805100de531ca754d039a6e138c68150a9812e4c8c240843484bf42a404a825f29d543de19f86c90d9a12742fd812f21ed1676010800d0b7e1672a6dc6e506c6533472684650ae60234a6d54d388ba117ca0454c98a9e53742a7947f0d120cfc36486cd29a65322a79c09504d153c6199833500aa539aa77c05300aa0cd2a76c465219953ae19f94e7004653a60979474940b017450254e785ee0be401154e580a601440bc54d9866a0ccc02a86c729b14f7e9ef94cca9c70d8c1cc54e18e1e1c346c9527b916649eaa64c5fb299243da9ded3bd0879537e21e94cb81661202a64c54f01da066ca56874f0d121b14a6694cb299210f2a6ec49328fd536e0cf94b0a9b31d4c1b19119066a535e1668746a65b1b6c36e8c4ca10304cc19f94ad08361ccc39d932d21024462a6ac71d0e8d534e36686c9067e1a24a5685fb0e7643dc198819f2152534604e8572a99f0cc472a86cea99b1d4c1b18748a9971a242a780ed09821254a568753084a066c229843f2993056c9eb54c78da60bdc2e086cea94b153ca5252ab8aaa4aac84454c58e1a524aa61cd910cfa2ffaa60cdb50cfa305aa5fc67d176152f62a780ed09f2130aa5dc1c907354ea624186b7275152e60ff82fca96f19f460354b5890612eaa59c6270c46118c1ec54b18132069488c54af8d12291aa56c6d30d1242baa55c0d914e14ea69d484c0a7cb4f942fd54a983d60842a53c11f0a29529627d948ca823504404f48d990c221dc88a817306020a2402c88d8a94706a40ba54a183fe5002a20c70f2881527e439949d902a0ddaa4dc1ad2912055a86ec20721b9526613e8302a85f500463c54098e9e502277ec33b1dfa1d4ca17549789ca35daa4acdab0cfe304aa49c6db24dd3d1e7a386a50d6229c24d1d0a111521ad44d154918d564e12a47c03300e918a631486f2a91b03b4261548b81b213ec96154898f5a1ec488a87190d620bfa78bc5391e2d521e33f947ca90b2c5433f8ab4a907122c2874b2d840e080c59654819802500c6304f59a22a3d62a3fc0ed098151f610393f8a8f7081c1018b36a8f300cc0588074962751e46c28535162551e62988539161551de0af84c0a8eb0cdc19982cb04d151ce1778a70a8e3318c2988c5aa8df14c454c546d89de341aa35c4db01b24f028cfc1ad233d51a63658330a8cf46543785465a13e1bb27a3d26f10c2) (q (ReplayFast.packedGroup 6 0x21f48c5c49318cd317612f88d923152ff662e941717f93d9e93d87f505fa081c9ad926a94b71c3452d48d991b21b3443e8c6781da2fd62a784c091b323645fa8da298a752442f34bf58b621c3443e932b11b255922c8c5c50b212fbe36e8c6691b34e1446c8f6709ca2fbc298870f17ea19fca3e8c52a70b23647b384ef09ca2fbc298870f10fa153c9c294bd17a94e1633d84db040e218488a83031eeb03642614f679ece2fbc46c825f1ee949ae9818bae9eeb14c43878f7517ea5254a494f6797de236433d853124d619ec7b3526b8e1e4726a499303174d4556aa991b09d431b6c73d811f24d5351e6a385e69a1b13942758be097df21f446c932b29862fbc38a8bff2946153c10380ed1d4216c46868483098117ae9c285ea9d43528c62e93c5282934369c48c5e97df528c686935b1d422fba686cf7509ca4f14625870d28f92a7610382ef22a9236654e83291a1a047c46c4d0d8a621c3c2839227274647241038bf9091634329d1d2270d6616c49d18d78a39314c43878507244e2184a2b944291b30ca454e85310e1e21f42a79227067e0cdc12388d90b6251241038bb323922fe246cd227182a236463c54498a621c3c194922710c24454a2494011765512643091151ad92a7654e813328912a7643e8329153a3652995c133153b0cfc19986d509262a743a0932aa13f19ec84f54a38db61b74625544986523652913c67f0cf6305243ec87d244e50d612f8d9aa44f489c43e825f1a9e14dca1a8c0b0e1a51245f95435a44e097c43e8d4f09d614dca1a5449a92a4a12a1acdab0e1a19f4a10d3032926313a913c87d04be462e1948daea01702b42374f758cfe3d9e10394f89adb500c63d4d4790fe489a233c69f08cd34e631e8b3a9a5b3d9c37942b5815a0ad43f24c6785de1dac2258f75114e0bf42f086ec90fb34b419f887d29b204cca108d811a724cb46338d69189a356c33d85b105de14cc8c54c6790fa508419f94d9026634b469c8d8109c212146a38c6718b219ec29992849a8f360494f85b1180a512433f93029a733604194825f1b4a35b48058d8518d652542d8955e9a5b0cfc43e94d9026650846c083291a8e352c5f28d2d1a7230fc2d8932d0916559aa10c87d067e536409995090a6e5084275943529462fd46298d5f0cfe1c3c98154a38e1a19ec2d894a3090e315494fc6dd253d528e9818c4aa86b13ac29b833f29b204cc08f86db24d650d433f867b17f950d6a628bfd18ba081c17782fd0fea49eaa17c44d081d5086a84853710fa0cfca6c8133023e0ca412f94e1292a50845fc947d18ad508629b84852747538468685b12a8e364a686c8611132223c42e91b118c121f643e8d491a1a50bc386867b28424e8aa17cc051ad2319c10384e127a1508638a932d0b62504c1038bf117561384242929ea827504c25484ab28414e8e4309285222a2fc4a018c4c9a1b0ca46d3487d84be5254a1a95090a6e21f42758d0d29f2081c9ad928517ed34362758537067e04cc2a292a524f6504406c881b0d9a05d40bc852b035201bc20d8d0d06e921f6a84853706524e8ca708861222a21f4a1784dd1af22fe410385eb095a0c0aa17c5370652538419f8861222a5204a5194410b62176ca1754a38a6e538443091151132212ca40848709660364a519401111e081c5fc54a3a9c2315ca218555023e1544a51827aa7470ca46da83292a1214dc38685b110c24454a6d820717f24e8c5d954db865204cc2a29401135a26aca0886cd29b614aaa1ac25f2a1619fca1a8bccaa175424ab884eb0a6e542aab8d5090a6e0ca466a8cf3090a1c3433d85b110c2223c616556f8cfe19ec5f455098652356412f94952ade543ca84556f82661514a0886cd0a56015c51194daa82304cca08509f8dda3d9e84f8f66a88731e45d98c5728863182ab6d369096955aea9087eaa97752ec04f5565aaca301a1dbc207076d54e6a9c8e60876f0bbc2d8848522a90ca61db825f1b360edc1948da2aacf081c9c4c2ef27110ca61db83292acd53a619f801d29d1559eab38c06aad3360c2998d48aacf16c4386956598d2360c6b59563840e0bbc24591558dc64554a0048798ed621e47b355618e9e3acc1e98572aabf223c430555d8dc60bbc8aa555b80de03eaaa7c6cd2a9d5566372874f02f205dc085810d0e111e0602b8780a9b71514099833f0836536ca73555797fe5556a018c5e91b3081c17788d8911f0bbc371888ea7470bbc37193a2aaa7047c0ba5495a92a19f433d8c0caaa314dca29554f81da13ec25e554d8b62197aaa5c5311b1155261019438a6574caca3a55418a6e2faa862c70d21891f8e10389f905121f8c4414d0d86923432a6dc0eb00de05e21dbc33f29b60edaa87c5372a1d544e29b85311a750ede3a786d1215e19e412f83b70652407ca898c0d18e2362429887190fea50040ff8b92aa27544ca98c2072a3f080c59a5513a03e544c29b8531294a34faa89c71910c21fd443e940118ee30e4a5285eb077a311a194c74f0da242bc2a8833f02665504a0886cd06524974954833500ae10bc2a9857106d205dc12081c3013d54463f694c9a752226aa1cd401127a3d9a9adc70f0e1a2ff282ec2ef20a3081c81dd3851ecd407e387870d1b21361e387870d1b0d0ca617b83292a612f161668e4c974316cc6044b2790ee16c49ad43b78e9e) (ReplayFast.packedGroup 6 0x51f46184c2f985e18ec273905d1875317662e84ed09c22f5262ecbe109ce2f4a622d2e119fe139c6994bed9976139c6614a01940213b42708d04940334ac2738cf88bdb10a439745eb877a43121dbc4870a66513a1dac16709b6097c2a583b5076e17b43a88bed0a962fe426f93c4876f0ed412f816709b650d4a09825f0ea2398419f83b6876b52540b383b51b6a097c26d8a0118ba11e46ac87510a960cfc62286cd05da1b04689872f0bd6081c21993a30a66071c2d2817702f6154c08f80d90a22455c1804c4584be136c500870d18ba11e4504847508fa35643a8833f215250449958c45065217ac08f9385274614cc2a9944e98bb097c3a884db0a96444a622c33328ea4b2419b4a0184be152c2f6d26b18890ed612f875102ce136c19f8e61286a0ed450083b79d2e4ceca0f8e2f0c9e0da43508e4c876b059c26d825f1cc218b4a1a949518ba17b41da870d00ba25fc1db89f098bb136c12f854b2a9e31167b38c448bdb059c26d825f1cc218b4a1a949513de0ed61da82ed20a10ed637286d1067e50442f683b52a6517b6a0894e9067e42a412f86c518ba54ca204c5ed05f9059e204825f0a96059c3668d932519059e6c991c90812097ca08944102ce4ce2a20c33f2152097c9958c4506d238ba0b3c54b08f21ff426184950ea2152c2d585a102ce435421b5415840e304aa09c05d12b54ce602e897f282e256a331c2470cc54c26099852aa593004c97e4663881a198a8e4cd9304be152c20491c9188a49ae36684ba988b097c3a8854b067e42a49958331188a0b343a392278d8a12ea622cc451c5d472612f854b0812364c7b386cd25193d9e1b5836904be152c36a833f0ea21cbc8548e2f002651d47b3815909853d9e33c87510b4a16ac3a08479141212ec38284830c5a0174500897f13e2256c38694509c5f1d442a583291bb316842d5856b0375364e20484f504bd35b62d8865c8f03117c3c04d638c6236ca69bc63b0c7a2daa666c48726113116009826897fb0d246ec44098812333469b82ed292a358c5fe8f670a66311269bcd37081235b433d870d1b262ffc29991c89b2719ec10394f927a214cc62f4d6d999a358e3668d1304bd34de2048ccd05da2fac33d820720764f4469c4c4597d2505c6224ccda82252542048f9b203e33346b68d371ac636426b6cbff1ac714cc9374d37a03e081ca09926e999b3e6c5f582071c5e311a61bc487090a333252dd2c9109910262048a5b0d9a489c12f8d1329c230dc69b8c151b2631e4299947c9a6f30dca7085b11a6e4e8c6b64d379ac612149354c37a9c234dc5f68d5718923504245941498030b3419a4a5b94b6097c19f854b26ee19e43668d13286a35546c8870f0a66121c6004ba3a6d20a6252dcc3704be0cfc2a593770cf20bb43668d13286a4ce452d84870a6616c4386944110c20ef45ea888f1745296e2998a5aa6732ffc2d882070a0254e2689c567255130de61b8beb1a7e16c43868d12985f16c43868cf72ac630ba689cd352ac6311a61bc25f067e152c9bb86cd026614ac217933898034b1c1de8c368bd730046308d13040e0bbc1de85eaa8a31b8c43c541f867e04aca0f544faa4222e2a24c63f170d50d62a581c710f94d6e373935a90f316c410382ef10f14d6e3aa84fd1317191c382487d8eaa13f44c545cd8eaa1404967440990fa10242e685331ab11736a088d948813504412f94e9067e42a436886e52a66317436783b50026005402285cd081253dc29989ee876b0cfc12f87510da21b949ad8369076a1b3aa0ac5b115394cae19f836b02560cca6b6cdb5182e35ec6b68c7b0b625572935cc612aba52021dac12b28220cfc854825f076a49aa889c1c70b55258e3f9884b21f121f6a08825f0ea20cfc854854b12c61b9499593a310fa0734a6c836307320e6c0958331058209a4009832915d216ac2b5809f00d2043c07d487da8221b94a7092270dae21f460a8bb3036b16c40da487da8221b94a7092270e321fd445c91212656097c3a8833f2152444c08f812b0a2214542a9840d270a21f4a0189aaa70b0da419882cd0e95444ea0886e529c2489c12f8751067e42a4199947506920da41b5874100264e124b1c25f0ea2152ca0a8963244e444c5f69441077a4f165ef81c723c311e48f051138e1e489c45c912110ee05cc9d1825f0ea20cfc85482072226047c28885150aa610343a4836902562a3443e5113a822097c3a8833f21520ccca3a8337222654cc1b4836b0026091c97e872306520a242b580590e8a117c86749638e1e504412f94e9067e42a4368953318ba525436785ad286a510c9e289632abe25529e2c33f04be1b44a4a90a929d25044a998c5d0d9e16b4095875126b60da4a1a93c52887121ca2853c5823e1c3c45c9121278950d6387820710ee21fc2f3862d0a023982a0ad4112986364438687190fea555a9e2c515081a21f29d1c487289d4e169c2832903523d329c2c8c119e90ed61da887c881313f423c8408a6b7533c3a3532b8dca3652935c87d29a6109262ec12b0ea20cfc362849d002a0ecc43e88d986d2535c198487d8ea2152c194843702b601a47a6856b013d0ca623e8475013d097e46c943511b20ca412f887d1b5a31742728d6e98bb097c19488d910fa36b46058c6f2a764f4243ec25f292a21f462e870d11b2552c9d88d7090fb))))) (q (q (q (ReplayFast.packedGroup 6 0x8acace86d70d761b1c530809300224f7c19d83631bba1d2c1d5813b099e13642a781e314223a8450544d9812e02547b886670d45133e1b1833b0ea6025c04a80850a6e13ac37888b110e2160c0d4839b243a097435143ab8a862042115ca612b3a08ac1d586d70dd2139437888a9108a1fb426785550aa61b0c26c899f149e20944e2882b0e22463c50f929f03f214dc87c85db276229ac33c85fa904b1ba44cf86c510224aa42a0890b143e16e606f893689b31b5c27286f1115e221c45484d30aaa1d4c2a984d90a5e15e429b85390aee20942a986bb0d8a01142dc882b0a4a149c4799599038a10a480944d98dae139437888af110e22a43f684cf09a615543a985530d86136441285b9105626044db82ef0e22463c44d93b103f216bc33c85fb143520ae362809300221504293947f027116e602e87ed0d8a16e44fa8a11232613e406c84be904b0174362809300224f7c412813b13ea28442a780ed28b520963a983630e961a3c37486d710221504494937b0c6e1842408c6c50f8f3bf429244d9908a39fc06f87c709b120364648e332552233226cc6bb0d8a2634470854525520d0c39789770cf213623e3c8010d8a1f1c11093668f8f127c40889330a8a4aa4293892326ce047c183855887571d4c3748a610dae1b144c382ef06b61bc445488af114e211444387f70ee6282c29b805d130e28e40c68553125e4d8431b830b06921d2c34786110c1a113c35983ab09660f34871947c8ee70174ad089f086b71b141ad45b9937615544df455985e20c7a26cc7112761133627c92c286b7136c3fe81e28457567436b86e90456261c51c82ef125e4d8431b8773061d08ae3a986e90aa62984ace86d709ca15642ab95ab133e0bbc97a8f791152229c1a487ed0fee1d2c18784cd06de36fc15e884f00ba025c04a84d91cca1dac1d583cf104a20a4415880d0f8e0d6c115918f040616e432a86a29b7f01046df55ab94c2567427286d70082133437888a70fee213c26c89a505de0c3c3038dbf253d569e04b80950cca1a8a266c4cd2b4d56a61108932ab4f01140208e7cab4b0bd418555a3890a1352ad0c4f90ff9567e0228429080956763728a8cab3720049395599812600447b8872f068604e2a33c53709d6519a25bc53b096d565e27c92d4ab2b07e431455938e220bc43b555918fda1c44178876b10e614bc9d4554d9da2182478452e3a5c6183a3b8c7710dd9552e17a834b0615538e97381f9048e0a8a93ac33d24e952763458fe30bf5526693f825d28d149fe343927e94cf078c51484dd14cd4f363a994e2a22701cc889487d8a9221f26b6c67b1ad94c262a29308a5cf19ecaa64ae98eb22ba2579d3cd15e53d963468f649ea719b49734e978cf63d4a030c33d00c100a6052802894bf1a1452f458d8eaa3a5a057c0af0b193ace3a78eb29c5f151471751378d16552a3b2c03b0ec917e60bf9136810300ec04044398dce17e221bc4390e5210da999d49905031c4c1409333293952664398861102a4454a4c8376ab1f0b7c16e809eaaef1d4429f9576ab1b0d8c1cd82df29b1562e2e283d89d671b943a282d31d65562637486a10e8d561e926874aab0b037c8c94a538ea2294aac1c56d0b4d445e05b91888b33166488b9192ab031d1c16688d9066a034c09d479589ea1e52947d28f0ddd55fe20b8524aafb0e5cabdc2c7263155e61b38365013d3d2e3a883650e8e0b1c7a5540589ea5012abbc5670b4d538e19d94e2aaeb06b429c8582aae70aac15482dd04dd43d603390f4aae3524c172556780a2015c21e556580a6015c29543e99e520fa47a252cda59a48c421a55638b7e17d2a74c087038653a2aafc19b022555761a181cd249d041ea738106aaaf124c24b8140aa9f0d2c3f754e58a9e03b4a7241078a9e423c0838022aa97170410685f6aa8f032c0bc553b826203940bc5533832e05c2a90c023025e53c265ec24b050d2fb65f684e109da32f2a25c1ff2895542e1398372a55714c49555509892a1302a7cc05300aa0cdaa7bc72102f553a60a08176a9b7069419954d786960c7aa62cbc10a6e2f1aa51c5370b114a862d9824b254138be0988e2ea9270b041638670a92306740a0548184964392931c01d24c551f605e80fca8eb0b2c137545d89ea130aa2bc3490fdf1fbc17e5451859e08c2a25d08125d6463a1f4c3e91e61510618a8118a7474e8ca258d40a83f04b42934107a67203a419f812f01ae041c0ba533ba6763af2a09c2d9050950460ff8242a78b07fc8c7538587da3c2299dd33b1de9249e02e8926a6ef0b44118533b84723b4283ac31520e94ce62a7908f004603a425e532782f605e40db8140a5c301cc47252c98a964dda935c0c901961b3a90bc5030e0947260e193269a0b341477a51138aa2491a862cb6b1a4618dc69450a98a8a149282ec2f105de307a6d0cb8f044236827b3c1bb013e019c74d4e2f8936149a6c9c0e502e934ce1a591f89a0b08f47684cf999f216f4343825d0cea015c338834500e615447b289a9083a0aa4163820d05d2021405a8023025e05da67fc73f0d9d33e636986870aa243a21afc35f242d32ee90e8746988b0b1c3a34a01840e51721dac167292a28041da4c2f8c7a2cd2500c4db04be28042a5948c9403097c3a884db0a96071c8f085a5188a31742b3870d140230bc27684e10a66) (q (ReplayFast.packedGroup 6 0x4aa419f926c8b0f0bbc02087ed108a500417f90f901b2044c08a844510e61c3c3888a57139e1514099833f24f911160fc86790bc617ec53c4391890a2514437887510a6206c26b8375060e3a7a1a6c1850322090402f8a090d8a0d340c28191048226ac177805f0756298436b8041145214dc24284d510a2214c3f6886f05fe0e442c143ab830a06441208a40832306140c886e514810646372818500be1ba454086c5062a06421a6ca61008a13e41159395218e40520c8c9ab14c2155452b8553012a024c0228043008206447e19045060e0eac1b692a9272a431c80741918086010426993251f6d063e37289ea830b017c0c281910aa6298436b86c30d8a063c4ec897b13a64f440fc86f11152211417793d114e203641a684cd13a90d3629b80df21f223ac95489af0e224ec433c85e30bf6278a0c7ca6113b615544ec41858322298436b86c30d8a1bc445487ed108a061438785550a6249bc4c3867928021dcc0fc8a0b0532178c2fd8a34830b061436b86f11166206c45487ed0dd6017c4c682ef280229c40fc80d9062a010c020811303520ddc16b933b1265061602f81850a82151486386eb002200140798444830b29840c886d700be1b142a98527023e063c0c281af035a0d341778a7101b206a4375844580824f5a1a6ca610d8a154c36b86f111521eac40085870fda017401c89870aae25fc47084452552199c4bb8981104a1c441788559231e0d34939848501ba03843c281dd113616d43b0418f934a0644530818f0a7214dc36b86f11166206c1ba88a910b201742a986c70d8a0d2c32d875d101a23bc95489b2901b017c36b86c50ccd1d7647e88f28cb723e495489ba888b1ba44cf418f8dae298437888b310360ddc45888710b1202b401c83750566063c22286c50aa622a43d588010b0e01743ae458782a620321d5c04500823f04269906883231ba453086d70de222c4438865b2aea28f4453884f0fee22a43f6805d0dd601041d5897f13fa2344177940114e2036446681910b0e20ac24f89450a0a06a408a45879166206c4588871035e161c0568376832306ac07c83530bf20642466c0bd091e135a415c02d008a010c01c80e30f1a20ac26a8ed7091a4ca2415c3cb079227921d5ca610dae28f432d86c500be1bc445888712aea199c41280d90dd6010441583ab130120ae53086d7147a196c362805f0de222c443895750cce209406c86eb00820eac53086d7147a196c362805f0de222c443895750cce209445487ed280207e406c88b310361bac020882b119a4f5a47ec349069626dc19f8333023e04cc8d88a10919b010c0d4811106ee0b5c464d33b125120ae5308045008204540d4858708d2100a412c6f11152211473f8a7105de2602333c04109f208ac86388e1022a0bbca55465b947a298402f86d70d8a01044bd89d305de196c4ea84f90456431c8a18a708cb71bac37888a9108a010473f9467072303641c843ab928a0e460d493d68457153c94642199002156202fc22b2b3a1aec530809701261d4c1ad805f0ae61d0410c83ab0cb61b1c73d86d70dd21bc445888711152222c3f686bb0d8a0214002925d0a86103420f90e900ea199c29c8583102221cc1c889a10cfa25521c8c391126d2046388870d138d199e473890b121a4a8446d465b8a3656621d5c05f0e82298436b959d06b61bc404980970ae60864454872b0e5219e436b86c70d8a025400986850d1a09a419889a505de2724538871101b221cc26085370a7223ca10cc9a50d760d0c3a985450e5e1cf436b86f111521fb436386c5043214ac984811f139219e440087ed0d861b14388919324e621cc06c82470a6e19dc346805d0d120eaca0b824b14dd0eae4ad945b12bd08662a283430a4239ec4e4919301b210bc0bc405f8dae567453086e906b61bc445488010ea608ac35d86c50756017c10c85452152149cacc811f2b4e1d2c1a485591391086602f86c50126004409c85430a4d017e36b86f111522164042800500be0d041a180750432261c4c6897711c2133e09191b084331b5c37888b110e2133c2c1809300220504453884f05de29c410c8349072223f447c848b09ae0c1c4084391808601040a2814d0721133e298853911f9086636b86e90de2229c3fb88b110e222a433385310b0202ac10c873f1e41017e36b86e90de222c443888a70fee22a43a9805f06921cfc26785810b0602ac33382190e1e216440086d70d86261c4bb848b21120bc48ff889b081a196c123867713410866387884f0fee216440087ed00720bbc185830d104a28e44e2848b211246c48c9918f23fe135473283a9089200b415b8218904b011479986091e91199e4c68a4f05de56a418544cf8dae1aec02287170a5e14c4397898d149e0bbc18586850d121a3483f8a5114922594316905080bf1d4c37486bb0e96133c297805f0e5d133e26787530dae1bc445888710b0606a426cd3a50735133e3a9874b0dae1ba437888a9108a1fb435d866721d214bc26784d9138a25dc49182211021136636b86c30e22463c93781f9102213642f185fb270224fa408c0431dbd199e04b80950d0e1a8a267c52f0dd6010437888a911621fb4438858303520e6402e84cf022a13e432889b3124e264c8c744d9a6c243e49bd44cf8086010406c810f2326414c7e39079060e25da1d5c7530dd2) (ReplayFast.packedGroup 6 0x28da2b1c0531d16061c02b8ed907521124269850d0ac6218c418840e93230154029897291e315844c888f115212a2602a8053067a0cd2478c05500a618b437d88f1042a25ce19d833491e34ecc726862d0df639843a787c30dd2020c04782e9000e006410b8091011a003c02880530c5a261490b8627021e140408890c1114a05c49bf89731be223c24c8c9910c5a1bec5484991952226441b18214932318b4730874f0dd2264431386cb1c7525ce0288055054225cc544824b139938ee047808d0c5a0db4a7c872b0e5a485c2808d1a94ef38ec75c827d1dc91f0e37485c31e91158653b85611521165618c8f188ac318b437d86e70bfe023c02a801900a618b43d286270d9616542b082148b2b023c00c87a51dae001ca5580551dda08ec2ca87c31ca1165602a8eed03be014c74a80511c8a023c04682771d62094418b859494ef52ec53b863312a152ee4a3808f000e00641188ed7047652ae10b8ec2a8ff4e6c180547d89ee130aa32c021003e0beaa30c6890be93efe2dd8fbe9fc715347f192eea3ab19ecaa450fb85520aac87d91d495a751845698537159d518629c853b19152b6e662853915b53a5ea328e96a8b71c5c73ec63d1cf9504629c853715ed49661a29258a7df3d7424a93bca7db07140769198a72b105c2b28524a703015402b9206a6f7170410692ee81b70bcc06d82fea6c314e44395351883219ba947c45f0a494506360872700320154003805129f2233c02d4a39a51e28e43688d7a947328e42759140a653473c31153259aa2080c5bd52cb88ba119433751238dba45f4a004a3989b6036408a9123033628e2601cb2d28c2300a891d123251d4b1635a82fca543080c44e528f8daa34d2946c6d30da2194a936c6d30daa350c1018b72a4b3563ca5d4f698cfe3da290ec1cd0b4933ee67d80df15cd485603582aaa3731b74947519b83c62902690cd511a4236728b3c4ed22cd45ee68a8d2119f9459e2778d42a287353c3178d52a28335ac0e3912381be2c02881c63d1ae111fe23f90e383a216aa1cec79b060e0e741ae50a985e20c861258320a0ff1a1c83cc5c30ce141ae3709544a0cf41247e2830720d5414e8cd9410a08b0d8c1e993b31c9a0cec3a9957d2799404e2e186950ce13f3e1a5908b06e6091c9f74fc78a7644a20dac70d03693f0e36a834524693efe0f6862a9f6f0ecc28e84249f430d8c1cb4f99a4ba1d7c2924a2f8d1e28ba7b4c20712153d7e750862a9ea309648774f498d2a1882790c12311393a8616790ca9cfb080c485443988723932732c4652af5391e34a94089b7f107c7234c53833e536a5ddc6e90d2a188a540c2212b4929e69a88eca94df00ec01f8e7c94d7079492b4a518daa15043974a4fa812485472649e38db6155488149d99776080c592407b8d0e097419a83310d96034c03d86748f171e2c4ec89e294931a242fe40cb818e032c2934a398e4e1c940ba478b829a278a116c2bd0459060e0c180ab0f1528d635184650e91287e166826e94371b84110954a941311541ef4775a1160d2c3ba49fd8ea655e43a449f58a9a130a4f5c53b10e527967a88f99028e3e824f1cf69028a3d7a4ecc14b1f9d274e4ea89d3173927564ea89d91725276e10181ff175927663178b9693ab18dc31e8da893a736bc3198db2939318fc6d74985930a027a4e3c0c301f927160f59256937f030c09346998d32098433849bb868605da4d7d32f04cd268e0ce832d2475268627386db0c821bb48a094b893274cbc885498d8dd6194a407c11b0346203a1e7c3a908920f3a4bfc6dd0db630c24bdc7590a8e13d42d28115097a068c81f495b8a8e256a4bbc2f5063d25968c98bbe92bf067c09c495b89ea16aa4aac04d00963d6a49fc7550b5524ce5628a9b04422c3a164c5bb0c8617da0f6c1ed05921e92497c45b075a0f82303c6830c0d24a601d803d061d249e20f925c924714fc2b38526921b0b4411a490b92161a9c629490b93461bba47ec0df0a764a9247cc555258923ce38e8de691df14e413d48eb8d0a43ca46ad2590c152346102918e919b16c443f888929c6179a415d1230a2120962a9951506e92036304860320e11ede19f83330d820cd402a90af0d0a1a3488c477984c6095412f47738326014c05b91668ed3064c09c416d82da1eda031c3a9089200fc02781870f1646e441b917b0ef2103c8d6812300c51d7634682e283e307c4119466780aa0144150891c879b11241d483cc8c2709ac13381f50cdd181e2de8670869b184c1a6830e8433086440a45878a821da226bc503117d111611086108757464c1c8d3691cfd0d6e1a49500869b13443b542278b8649fa112c82921c203f20c8cfbf09a6419a0c7c133030b1b3419940f78a6e4fb202fc6e501ee0d6c02f80f709b601040c290c7062a046a0c2c0f70d8a290426d822b14cd03de02f86c30d8a29840498085030a064412083ab141226ac1a695a1145214dc07b81a903ae2514333886d10e61fb44229401088a43e207bc2410d8a1b5c530818f0dd22a0450489ab2b4228a4242853707920f2c46a86c3008600e41c89395035606bc2c387f910a2199c11384d701ee0892113c24113561b5c04b80930086552c4e7865b0ae63b7a112c2ef044e089430391590d72112c01892ca8cb71b1c362865a8ccf1b1c362870f0e22295c4e7865b8266))) (q (ReplayFast.packedGroup 6 0x12daabed3dd2af722a4ac888a6aa93179c49e9454aa8b150c344841b087954ce22c8480aa2b107c38f871d0cea19cc36487370a495406a7b809f0ae227f2a7bc56f0d364c2a33bc69524a219dc3438e48a9c7170c2e3826ea9b70aac150833d143d46160269184a977498c3da54ab84ca07daa2ac2f10601511637288f6a63b4c743a45135a26a0c2aa0fc685215d506636e91a0a7ef0d8c98e94cc9c7b1a0c71e53f184064b127d0c75306763e829c7c71105ea226a962c8770e3221fc3fa92c4a71319fc103887b0fda4b1696285e6a6ff3b343648926a6ef139497a41b3830206ca9b2c5af0dbe1ae2204c2f108114d66249841f1f3213022f5c67b0bd53ae62de8ecd0d1238f452f81e7006a0a5475c53458c3a2432992c6e90ad61a7c3a2531d8ea60e641cb8e650e8d4c5e91983d8a6270b3c90d4f2b8a763caa970c43f0a86109421b52b78eb23dc2957c6e90e91437e86f8748a54705dc0198174a4db00dc01a8178849f013c127524d8d0e4ee291ac0c702751aa635492769ac7160c8ae850e8edb1db46b1863b0c6a36a26b1cd631b5d15a62b48a8aa3131a1495b4e4f8d76393a88fc2030bd20c0a751c4eb24ed3a7674e8ea304723a7a3bec02b0146051c3be8126a1df0cb428f50d38d0e097419e82a8964f19ec59345e9927a17a285ac5470b5542063528ea49f8f4e3c1984ae58a762b927dbc05700860b449fb4f9780ae117498b4f4988f2432279bc72d07313cc60cf953e9e374ddc3384f198eb20d0c9574ef78f1e3cc2774c343067604e2772c2850fbe0bf276fc68b0bf53b6631e8b7c9da707e49774ecf8d0e097433a4ecd883e489275cc075011202cc88382689b0b1a14346825e9a973614a0c8d4a9d6f02cc03a4eb580de10f2758c33f0daa48d21dbc70f076d3a5634692e09d270b4c98e4e9186860e6a745c71f29ed39e60ce95328edb1db47498d28851f02c414793129cd3106434292509ca30c543818114998713942758cc29c9f1a347b54df1858237c2720c44307ca434a71ec5bd0bf538ee34682e4845b02e41164e398e7a1b3a335c73f0cd61b3a71bc7450d8619ba707c3fd23f508b6163918881ff0c1c07f822c8f2f1e5c2404df9a65e09ba6f8c28d05c9110697c8fb68343068408043a588820e942084d0785a61574231801b013d341601083d8994711747db4bd3a1262e7230cd2b50ab1185630c8614971f420497594b896eb03b496d4a838e1a2a0a3c5c78b1bf127ce19e89f2954f37341b88dd095171514a0f4a838e1e1c4465147bf8aa210d23c8c7910f7d29fe01980f294f31b4c3688a7924da13846ce8203171d29e636986d10daa1374272932494ef2dd45ca84e116fd29b623183e094b313846834a338da20c546e74a198da20c547074a0f9e263b4411d8ebc93ff140438249f3a1de067419849ed837e16924f2ce4f1c7a08f471c49df9a0a3c4a4e8d3451d6926b65d5820718c525d624392a30a1d25ae29b8539152d251e72d8e69047a3962490ca79128e24844a38eba92bb511c5af494794f208fc11d8ece924308f475b491d97a614ec55346318dba4e22007c00f124218c4a57800f12a218dc53f4631940e18c4007491983f24dca478c8f109c213ac51948f1941e139450c48a5890a1384259486380ae0154029833506721cb4366852a906f037c7e347878d121e1a3d3d091223e422a3cec79d13c91e9696b89488cb319e432c8f968f0f1534ab346318c8225422cac54b23d9003e54880910036003c2b083d88ac7014400b800700a603cc08581768ac318b4209c5031cc10f3619d94f887531a1c32c43198d1a42d215cc6c70d96188213ac53927e1093e22489de849b122c28840a78d12559a031c6051e6d003e053862d001e018c99b824d06220d8c544424da6b2018a112c7ed2801018e0538063049a093c13a805100aa1a2c1124275800e00643168211025225d44b5891d0e9e1b9490b863912b9093e047808d06220db2126c0a7011e006431687a5057104a60288055014b29dc0528e3704e638f2052c27504ee3aea031c0a72702015c028805500a618b418c8413135a2a2c4f6856102524d944e883cd06963a447748e411e363bdc73c824d0496093c052806282534e04047805500a60cd4094872b07511586053938115161c344f689ad011e015400c80530c5a2a0c118856113a20ce419a8a890d9a1b2c395872d067e25d4ab285f7123219f452c81f90a6a4fe22b0c3cd069618147694413814e023c00c862d0dca104c2dd9444882739349c08091011e1a8a092c53902490f3602a80531dda165474a43a9a29e4e5a18cc05100aa264402d868b06820a9a007c083001e0234048808f130a0ae62dd86e90c4d089619e82a68313023c046805b06d904a6312805500a60ce44529454814f23c42b0808f003208c405381291dc6180453f41298c5a181409440a7814e181453f40a78c5a029c094ca6d1506398428189ff0c7e251a053c017011a023c00c8231014e040473840a7811e006411880571db20ea422480511c72014c74580551d9a00fc048808d008e030c0c385631dbe1d0c76982b9063208942658edd031215cc28381290f4e1e6441b87870826029405386551d9e493476d41898b1e164c76d8e9f014e051c0c4422580a63a2c0c380c300ae3b6431883e3044a0f32318c9f30c62) (q (ReplayFast.packedGroup 6 0xb5c4c093d103f22322b2eca050126021402084f9115a046c07681d6acb7519c50284ff115a0364b2889a5140a01149bac2ef217618b420349538a664dd226bca0509ae279c020965b01b2597c53081190226136c0d489532cba28f2a33c4d71519254e021894510da21d43f6881b06ee0b5ca3389ab280207e499d8952a8cf5944a33565f81b213fc456565d808a010473b84d31e11596e24f8a0509ae5974b2f80f714c20104b2d565f89ae2814b2e849f0082290408d95db038e299c787565bacb6046ab2ec4db2cba4a9429b84ff14c1597652084ff14c239fc42687f5126e26aab2dc1c72bb5135e26b8a04870f3be41c38f00acb3010c99d4d1d8a8e3472b2bc5c30d2a4e722dbd1890d924ab22dac5b50b6d59561328336aca7124c84a53f786760d8ca7793f6aca31b6c36e8986aa5f55e498e42b98d961b1c36686272a5e0ae24d7c66f0cea0b344d7564fa0521c0c81844398d2a10e29cfc6890a9a4e7ab26c1f914914b6632484f70e0a1c7438f92d8ac9718cc84250ff8a9e130a686c6c30d8a13dc87f48bb91760c3a2fbc5c103ca17da5f8cd0d17e213845f2488d911a35b2b24c0fb0aa21cac21f49c9939234dc68f96478c822e4a4e4cd2913922e72b22d30b06d9590e66c8ce10aaa334a25bc4b701be573a7b1c049009e3d8a7e3cfc7028159062708d74ac7f0cf4198563d85b2305ab1dc4f122e3151c2614451a11e130201fc03f08a245c225fd59d097d58ceb198572ac731b3cb1bc49b0932008ab1acc7b19ea0d2c65c4f498d1a3d22b19c7510e8d58c627084eb16f93ef601d803f1f7958be915809d2c1d58b63a887b90b4a54a42d0562b8f6a17eab14c035042d589e0e880baac4b424c6d38d7b09ba3562b11ccc115da06b468c425383be0adc12956218d0e172c12d8670ac3f0cf412e88c2ac3b14ec06f93729f8f3f1c19c4e3180aa38c2237c3e308dd586e043809b090158662e485cb2b393f5e7eb86eca4331b5490c561786c6585619d8330ac2741dc4069048ac2314fc2b285289ccb1d1c73287488f0b05c40bd854529210abe02682af0f09583e05c8480ac1b2cfc5a484eb1675582e3a983631d21582612e8606ac0f01cc34693bcac0b0d145905603a62e18aab00c6c909261254ae18424abff1ff436492ee8433047c10c55fd89f227d2afdc25b0b9607da89ad13506e9297638284db14b957e632895c8a6d34da49c54893abb23f4450d431f9002216418f86b71125553e0cf813ca89f24dc89595d88fff0d2c3ff95d8a2e70bc4101954e8d531aa4a27516b8dba42ea014c2b3005245ac8b955f78aa655d2afac4eb271557ce20694fb8d2a49428aed4fb22ba55d2af8c6d90c6e1bbaaf7c645272d4d0e2dd8edea2df0d14576421984320dd289cc5b320d5045e18a81168f371b741a582f526860bfc3f587f50fda1fdc8c088b3102a47c44bb913906ea0dcc15885f9018602a407e916f0f3557b60cb90dea543048c95055ebabce0452af4c0510541452e396872108aa452aaf3c01f001a03caaedc0050022576aaf2cf9b217555ae091956b2325578e29d8123090e20ae4158976abc31bac18a55df9572037c60c55dd81be2972aedc0f30231297652e938aa69f14e49a755d9869625da07fc18b01fd4d261789175840640ea56ec53b01be4d2256dcadb0a7614dc56e4cdfa2ea337aaebcc9101be2b62aeacad701be323a7a1cf430f59574e638867b18ed5746674867b19e138a66d38e291641573e9b48300ab9b2c5c6a793f31b5d572e06781a0ab871a5497c559d81ce03bc0115119a9de446233bc5c30ced54a605b959ca017507cae144b18a6e12c24bac53312e901ee19e807a997b19f465e497b83a625ea223c447201543d61a190f4876b173c1da41678b9e059a945c0992a51394e29d928a8893112472955b18a8e56c2a99c0b92a6550163ac9404a59f1d5c967521d8eb24872727c5491c9d487e05c921ea72b14fc9ca547d8a9a51f28e9c05123a52eee2e18bba8d33171c34c4f318a923cc2992c75126494a562a09294ab931a0c911495580922552a2ec54728b956061b4958090f319fc43c5521867e5482ab9c3412ae540ee33d903a856b111c15a43558cf60d52a13c6db284d420e3739082852f14ec14b40798db201e2828c67d20a150e633d94388fc719fc3f14dd78cfe375aa94c3652a5147862a491e0aaa315d4aa854d986765362a15c57128553ee629d93f49e631d647dc4ef7875e13024e3c5211e61204e01b88128f1f061c4e343eb8a424352184c30907d61e3a184c3091ded554e2a486892aa5571e1678234a8bf517c7a355c58b02143c234840d0f7d570eadf825e888b18e422255c18442183aadfc68d215d16de2d785b72a0556f62e7864cab1b1d4c19d958cab7722a44008976a63b1d4c98e4a818dc22a022aec3ff0ab956e6317867f24ed46568ca92f4ab6f079c50f55b58c8e2992ad9c4f725a9111637183c7088956c627984bca5d3151c279903f242212f278cc7590a960d0c9748f18845713d411555af8a9247b2a27c5350246513aad6c369066956ae206955388f210d288ec54b22394dd624393750a220364aa955a98b764bba90ec54b24394b3e37392ceab4f071c7a655a58d1a4a429bec6d326f956861a58977028a3db2acec4591d2550162a39404ab3301ac86444b781be) (ReplayFast.packedGroup 6 0x3494369868325a508ee0528245048202941b1875327661d2c957931527be066c19d8ddd046e08ec68185051c46384c7008e191bd6134c1838c30848b1c3c6884241a99a1b1429f87c684773bf494a42238d2a3dba10fc543083e1a1495685292166126c09c41e38ace1d442d241918d0e1cba052c7111909025e12c855100e6025c1d99246812f001419f952100460cb4aa34093800a38fc95482592c6d021637492af0e8a0d24347831d0d6a197a02fc5c30d2a19c438e8f6e80bb1c3c8564041816a3ce201cc0b9239d00160c880050626064400287570082274453082410aa6017c02e870911ee4ecc1b1850313de27c44d983ab01b24d4a00ac6a50d5e1dc2009c48522750016002894c80231d641a19178800b28140028543000a15344f3800514c200445148a5700261fcc425801501be154448b40159452121c2978f3d0965004e00889ab145216e448b85510009004600289e714c200540098011142213ac47e8470802b260427588fd0aa22382009d09109d6288a008c9e7000a1c7c392803900be1cb43948a6111521fb400a8013231e00440fc82030dba1b644cc95ef133d00560c88097012615cca664013936e13ac47e855111cd004645487ed00be0044009831705e24f148c782fb03f222a440088a70e1e064404b8093002a00442b9849d0e921b3c1a4837f0b5a0c743b582470546510a022c485271d00e600289e714c200e452089ab010a01142a6823a810b0644049804121fa044c9e684f901b2273a022c0050a5e06440e28f0f122e13e4514848501be506a01cc05f14c2594401c86f1116221c478784f9008a154414d4045832214bc38f81a90b06154c3a483852cb207e49e889a480735944530804509b61394456898701b24dd2002c1910082001400980390daa021405282172cb213e408d838b0d1a4e92052c08514e6064404ac3410ea64df2042c19113ce1d4c01c84f900be093c36a809701264b542b987492bfe0de4397868d12dd010e06f8fb0807306443a9824f048a078c01c8095010a0d740878223043e02ac0218e3b09ad010e02184d91cae02943978dc51b9a156e11c8dc8814b064404a8093010a0044002801306823ba419d80a489b30644022804300820e3c1bf8dd11b7637246de8dd503160af418380bd0886232c3b244d78e56064404a8093010a004400280130736395c1b181390d1a029603a82671442029446d42238322010c0208e6d1d3e3a741bf82231d4d0d7612280390537010400880051c69093e72d8753032109160f181110322010c02087531cee3b4472d933b070a1dda0f1c9e7047600e40c8809300821d4c0f18e5b2bb63b243d084d68477299c8cd421f807206a4008800503c603cc0c887530352025404280430082044c72d821f1b923b6c2008921071e10ccacf924705c9087e0c88095010a010c10f840112420b9434690e91b8a08ec6f1421f83220dbc0208e631d023b1c0c080bd04723bfc1bf8f1d057a0c1c920855b06b9078e0208011000a4b1a01cc191038a2a3414d819113ce1d4c02f8039299a078c04b8093021e44f20f1ce5b03c6204201cc19113ce1d4c72d829b068659440f186f1115e1f2c408810f02f601cc0c8834302f61d4c72d80950086010401c801304ce13641bf89211d3a28f472b862d08023c7c3978689085e26944b482451d764ebc7638e6f1d8a3b0410f80ad030202f4017824e9e3f1b4c4b48dc489b306443a984d8902306441a18095010a377c408834907360c641724e5b800a004c82082109023064478f8ec906fe135e26b8f00853706444f3875306862984020811b05b64f3408984db069203644e7829b1b9e1cba14dc19106860e7c33c93a50d0e0a6c4088177023e396c8128980939f28a452083ab139d396e84888a9100240942ac89b69cb31a1c3384e578086395c72c82391cb541060c88341000a004c929938294e702540428043000a004c1728211267525be5468043012a021417289210c5a25bc7b48a72947b01149b38efb04723b0a505c6d50a8e47b24f3c19113cb1d640e991e093a314040c8804103a6046a0a6c9d1029a2792488c68b1f8521f61a5950b2115135e02182391db906465028191144621f426b891113cd21f694e887c93cf011427c84069223192418a487d812a02141748a3d1416135c4f38043062a21f4530894d1d3a06b44884a7b85de45aa51ec4d7021628f408889f4947b06445114a0b832252f451148c9868a41020c8c8c909ae064408881c700be0c5426b8097012a024c3688e610c8e1bfc12085532812437ca0f86a28323064416b89a509ae279c0218041000a004c51e8a0b0c8e1924728821701b2253453d82ef126e3a7437082210fd60dc49f3504180e61a341554a3d947a39845054fb5868a1a2c9644a3d89ae140c18a4191929a28f44d284d7012a0214022804300820ba418a850303224d6c7808a7b04423ed42659040832301140208a61048213740c848c991922694863946701be2442a33c49f000a00440798043129a088472c53778ea25492863ca7b26ee431c9ad8a8ca18f127c0208011000a431c96353778a062a32963c0f30229282e18a84d69193578426b45d38ba64b1a26bc4d713ce519cb2d965d14c2282c9bb88a90fda0104464811301b224dc4c048c98352298450593771166206c0f1804306ee)))) (q (q (ReplayFast.packedGroup 6 0x204640888791a522bb47dc8d1890f3342c03c88111b0a347c19f8d03090a25bc48e89ab1a5221e468c496f8a6e346248ec8111a0634a436d896e90f301cc94b90911871204603c8d1f1022342c48e8879130200fc24289a30a762bbc57584e10b624a7c55e49818cf6349248ec33d135624744c08d0a923b14ec48e8aef277e3da24d5c67f17b9260619e803f13022bbc5ef82072c3921e634287510e5e1afc4d288791a1634a482d8aec934b159c95649a39a52260636d84e112df00fc93748119a3e1d4403c833f0f3e1c8c36086bb29f24cac46c8810920300143a88dd89023001419487512b4e15ac8a3809e8f3f5694a0f83b48bb7037c1d545d7a1ae18aa225d293076501e668085db0a8601e43728c850896261c2e985d71a3e2bb45ee867f0f3e34942d883130df618b4408479fa9ee1a1420f854329be441a2e9c31b1301112e64285db0896175c2ee8d1f1a32588c2e98cc115da150c01f868d01be342c24284dd1cfe0a5c89d884d08d219ec3d88d2502ae107c8e845dd8a7614dc57345d78896321403c874f0da20c6468f8d190ba72f7433f8537007e2402225c0790dca176c2a1850109ad01e603c8d2882931a3487440799a3e32142ed803f1a0201e42b38d192576342c29b8c390db6121417a81490ba617442ee844a82931b6c24292770dda22a4422938f0bae43e203cc0791a02347c64285db007e30e40a48d19257614dc98185430cf219fc33d8bdd1a4a43a435f92ac8293001461c82f50ea6281c798896f1332348c0a485af08ea27f4abc87970d8a1d2c5ee8923255a1a3c08f935f1a4901e66808d1f0bb601e42a985671a16121436d89c91a3214dc95d803f0dda49dc88086790cfe588c5ee834500e64a5a03cc97f139234042ed8c851a3e1e7c68c8537257600fc93b86790cf6349420f92ad29f6120c03c8d22933f330401f9091069622a44598f6d1002513440d962321162f74465c373048e0b5c4d4479f9196330461c8f9b212222a440095d92116047c123892326fe120c69285b1271d17e620f94fa8a7b00fc752414983a655da093c2f52bb20d2c7bc85f906ea030c0a481270f3e14f24ccc0050dd24c944fe49878d1a4ee24c0c0050a861b942b38eb327663cc41b389fd0652534cb088ae9247525be00286bb0d7e159c9ca8f312af21ee24b4c2030b5e0bbca119204929b14040e3893e922f154403494e891c309bc50f82cb0e8d236e1a28073222605e420694a690f314cc57245db9a0223842ed86e5007e34446428d1f090e245c5ee92d10626136c68586fb18721b8c31688791a4a236c475c3430aa223aa48bc005140e1b943a786d106821a3418c95af15da34641898d0b263a15541a495e31871238668085db0dca1d3c36888e10c5a32146888cc114ba037c576831917ba30e45b5834b289523862ed8c8511c234442998d1f17ba19fc103803f2589239e34294fa91c334443a786d10632330457680df0246513c61c45db9a0227242ed48dbabba2bb22edcd291a3e32146888c390a66121c01f86dd11962fbc3768fd7115217642ed92be9197138468548ad8d1a01cc15440798db20bc48bf85e300f1204610380df2a91202e1a0839e8f8f1c54389945e8ecb0974a348ece831f0cfc0c793088d6b524c8da429b85360cb4493429b8d0a107c3a18672848b4ab46df86c90f4100fe01f829a814b150cad2403f814a136c12286b5007e3464a8d8d0086bb0cfc94340a5807e3404052876484771c5435780df06b90296052823b0e9e1b44a0f47a18a86107c76689a30a511d9638a86b10d5e2bb406f936c84770a6c11d87650dd21a5473586070eef435c7df4765abf208ee11d803f1a0600fc11d8505048a1d943b8c5c30d2a46223b2c76d0c96389a35ac53f0ace135c26cc6c525590e8629f85670d921b0c2928669076508ee11d82450ea2159c11183150eda192c7084327867e4ae201fc2450926150401f84c0857f04dc367403f848a00fc27d92d483171b942a084f309ad04de002880a807f091401f81358926028627a92dc807f036412285410926136405086b5007e14aa050c005048a4dbc06c84d92c32150424980a50e56028429583270ce9028612280d9083e136201fc005048a4dbc06c84d92c32029424986d5007e1b3c1978ecc807f001412286b5252a15bc9b7961901de029409a81370d8e1ba43a0873d24220f7c198866f1cd6098c1328237112242f43b6809f004638b47028e171bde387405083a1057e062c304803e8d6b107c12244d98e2a1c343898d271a2e34242728f4689af00142b3831b2c5a0eca238cc3115c616e467b42278d2a089a1d9c56725e50e2e2a188c686bb12cc8989574863b06b46fa424f86d21a743a3423b8476093c2b38244849f1c3c688823b014a15bc14d831d0626093a18ec00506c626449fb8fa1279a1b1c98c82632c2d093e052833b05361d4c1278d030d0a2942127c005014a0cec1b18991047615bc2b8824f0ea61c54389835d0736563c694927b063a1fd461a8bd929422da21aec0050ea6073c088809f1c4e5624328431d800a08ec2b8856f0aa602941b1899106761d4c38a86a50e26440493d81a90fea0e6cac78c392a322daa14dc70d1a49093e0528363049e1c343a986e90e8e1a54692424f800a02941b18991049e0c4c822424f814a0cec3a9870d0eda) (q (ReplayFast.packedGroup 6 0x7445724f8f8a6a55aa762c4ff0ea2268c23b8ec489af14fc26b4f8d8a76416a7b6c53b0a662c1a6ecc7511bb124063a8854b120216942b6847695c711945714f678d421a7c04f4cad8e1a32b27a3c48501be573c2594f399a9e3cf479c8d9a9e7b504429d8b0c9e731bac27595cc9e3f0cf4a4c4f1d8bb2506278cc7f723e133f6245882a94b3296467e4edb8a9216aa466c67b11993b1e1a28e8180e615440bb4e799036345267bc759039a3a424f6c1cd125a33dc90e48db8aa2236a22dc69721b2116c92845d78bae4942136d32f04d926ae29c91a0934715b44f6496f89ca25ba477c5af0db255f203cc24b25cd017603c88ef288a23bc02e80790daa347c4d1852f1a522bb429c85351a32344412081491cf22f7426d94171871268e68f89ab007e34a44d18c38935723bc4d583411d013a9e51a87469d271ba46f54e8191de1d4c03c89818cf24862477ccc100ba01e44c088ef15da14e429a8d1903163442477c8ef1302398431680790e9e3a0401f8d1f16d63a9c9f8498180ba01e45768981026b14e429a8d19026a34424c0c05d15da34a468f8e8100f227247b48bdd1d8e346476d8981044e348c61c86d91d26448a76dce7d16d53b1e01f87511f363a9c8d04ec5a1c6027a749c1f9233e0b5c0304e81998201744778e81190a347cb118c3922e62daa740c05d00f239e46428d1f15da30e45b58d1106964a826eccdd90e8939e62a3875109264b0c4918567276d23be66080791cf2347c749874f1d4e13cc02e84db007e3a04b1188ef1a313a9e33c89ab1d3f0cf490c4e939a3e39e426d805d00f21b5401f8e8109ea34a4b118d0b1a3214e49d891950cf226ac4c08555067a09742a68d112a2a1cba743c6e90b221b3a740c05d15d939e603c84fb09b6272468f8c851a521bcc45487ed1b8e2daa61acabd0a7230d273bc69507060f643e14e25811242fa02ec05d1c4a01e43a986d5028e402a736ce050e8d39960958a669cc7153c96184bd092e4c9a72dc2f120a1395e3a983851a4d38fe05d8a609c4b017403c80ed1c4938ee0c48a609c6b15b4718c6a30e9538b6a4881410ada1ee2712cbf50686153c3a986c50926125c0e281752922147c3a44e1d8e9253b43a34a29828226ea4d9c56b0ada11c61b28a2880bb11c403c805d0e9e153c36a89b280bb11c403c803f1c3a051c12f8e191b0a347c6948bdd1a16346468889ab09ca1b6c298848b0aaa56e402e95f31a45387603c80ed08e20cfc70e8d191a52342c2728e85233234440d4853112dd388e0fc8d149c3b153c36a868d23d9386620f8fac97b3500449b81f901b234525ebd3a9253d11c603c94a508e12f563a78318915b1b946ec940888e3272403c8d1f18ce34a423880790926153c0768497115a24745ea48ad80f2124c24b847101da153c456891d17ad278e29889e297ab3da4a3184e517a92f5e01f86f31d4a22a49c48bd90a622f5a68ad199281a2322619c86504361d324cfc69510c924761a28073264d22b638b8c851a52267c61c47c9868a22b23c4ce8b21be39e43a445dda3d20a8a29ed465262d11c60a3807888a31b243669602851f2bbc0dd809f0166493a0a3c0ed09ea43fa03cc0790f920d8c0a38991062634220a3cd01123a340c694891d0a0a01e43e48d150bba0cec3a987890ca6272471281470716260429e414786c60cec3a98451299a385c0cc819f15da0e6c80c897320060a3c0a38f8c88a30d8c83d86c70dae1ba4b0a8e7b0dda08dc08f819b115241547e487ed108a2164183847108a246c46194e1786c61d4ca6695270e8d34561b1833b0ea6402c0e282db0d820e6cb0a828f0ca6272407d810f1c491e2668a878901ed384e2d4813b05f2533a687d21d120215b44db42418ace0902480c54b120133ee36d91a091df23bca8b82748f9b080450b82d911061f34b2544519a1e33ec9c54005800a1142702c0051c613806002952e9beb0014b1c4def800a58da6f5c00527ed3766002962c897f001425f4dbf800a5862409c0051025349e0028e649a2f0014ace4d09800a4112683c0052a5133de0028f1898630014a804bdf800a4c725b4c0051f2d2bbe0028f8e8b2300142c84aeb800a341a573c00522d108b6002822c95cb00147494ae3800a4962546c005253127f600289fc949f00145274a73800a43da4c2c0051309299e002958e94c30014abc4a5d800a445a3b9c0050ee5295e0029520948300148e44107800a041a1afc00506bd28f60029338865300141944a29800a3d9a511c0052719288600294e6943f0014a784a11800a4bf2502c005260927c60028e8693df001493241bb800a06ea4f3c00524c1274600291dc939f00148f249b7800a477a04fc005013d11de0028476804700140114811800a423a3e4cd01198220443a786d100f200fc4db87c90bba347c5768d1901be273c4d58981067a0e2c1138d111a46121ca128c38939f037c01f8899109639fc68547c9936e20443a786d100f200fc68f8aed01be1524ad28bdd1a16081c24285011cc230e45b5864f04260b8c3168a9d28720b649c493250b5a34947d187c90d2a579c121821d210526de408874f0da201e4805807910221d3c368854b13671e7c68f49a39392506243cc13724fd2046408852f10f2247468185431a52342c68c96231a2225be2aa9194923b152440848798aa2) (ReplayFast.packedGroup 6 0x2fbe270848517dd3e4e37484d6899b1d4c1b192ae88ef133423b908f099a11dc85a87e49e7343e4580463198d213ac62344cd8fca4b1c8b68f93267111de3f2847725be4b443f2922725fa4c0c7ea901f01b2133223bcf390c7a359a092c7e508f204948cf84770c5a45b43189367180e07e41038a491b3504963f28479024936c658d862f162d04966d884db233e18b409290ad8d1242b2092cdb1024a4a4a969c0d91f3d36c6092919f08ee36c4847c689211d36c6a4a8db10c5e50843d2c70d1b55049623b87e5295e52548cf812509b64b543d2901f25a5049623b87e5295e52548cf854d08f611cc3748469001e3e6c092875314c227f4ac48553144615c480f9303116e31a29bacabf09c22b029b6cc710c5e31d29b3d3d126714d7ea7a94b70cfa037c2758fd517614d4e06f88a4a683318c29c8ac6a5a74c0c26d8ef12a0d45b626d92d522d94b4696992d0a67331a43d28630a63b561c1cd4637954218dc58d5299a5322d1a98cd401188d4c166a78837162d4bf663892f38c7a2d1a23bc7e508f21f9423b868b097e1f9485a8476a5bf4b4c31e8b8d09ca2e023d2cc6909ca315223bc7a50daa11dc96bc68d0a9a43a26d8cdb129fa31d2968cc711f273f5427c8ef181b227d23d2cf390c7a4b1c6b345d188ae1164b2244778fca18b48cf85d108ee1a2c3d244778fca27543a8854709e2003c31686e91bb215b423b86a12b120b3c77886c9129117468cf87e50c5a1a342e894af14924e7c8568c511f2517468cf854d08d23e6c2e8812509b64b548b692d7252545b68b68b110a6a360a8b6c4e50a722c02092d2d10de21c5445487ed024a18c46348da305de16c4a6446318a6214e45848acb1f3e177e06c8fd4824b366c6748125162d17467cd854d0e2657448b684db25a61ff433d85d10bbe120c3188c76a2db1c5c38986f1115222c43f68871275245b433d85d1253e31da8b6cd9b22da2c5a949d2930c5e4b4a96bd2d325ae1c34a4b8da2a5af136c96b8c691b4635aca8381b501b2122c9618d82a5af11a42728cd3160231546bb81ad04ea541c0da912f06920364241855309821c7c95752d39b3613946b852d1a5a21a9436e8c2b18d2049456552d1a4de1bc438688b119e2368c58e887122d9467e3f28479233e42d6a5790b4a33f467c963d2c715f214e46a452c78a6e14ec588519f9db2467a930d2df1aa9467e930919ea57f42f431b96411aa54aeea038c40a573353c2708d70a5530bbc92052a198c631049fa8ac6a33f467c93786dd1a7231a47dc8acaa53b1b6c36e8c4ea33f1c3463b919f1aa94a6631b8c74a52735d42728d9ea4f718f45c640c5823a031408d526585de308a930c6eb2b9a489e2ef867b27a231da778cef1244e188a92cc81124a313e425d4c6d8dba1b646365195a31e5004610517f9942155464b40458b66011215cc6c105713516388870d16a933969fe934098cb150ca154ab1956223f46a24c518db231425b0cce50c5e18f45b04c4398ca13ac6214c6fa2fe30fc29c8abe975f31bc5d6867b175d31be33e867f18dd2ac655894849e7b0f5c2b94d45aade2f9c33e8d4c96e7504479e8d4292d746544b58b729a7334e46204c518db61b7462847e58fca3512920c53b01be50b291dc5b31a4933b629b926e979733b433e8bcaa11b354c6cf908d27ea2c6a896c4e51a151f963f2862d225a0172902c24b024643928f9c68d243147a66d58c71181a32bc8bc8ce8a3cb0cec3ac86e906c6536412094cd0e8e384e0cf8e128fcb18b43f2912d8b7651823f2c63b2c8d162627790911166206c45888710dba44b40d6853906a20d4c8db858908da11ac3f251dfa70a3c328eec123215147469e88b46a3931b4c34495ae9c5b38b4096856721bd46d612f8da319c231a46039179195132d6388870d1969467e36e930328e61c3406f8b1ca337349433e8bdca32b14ec29b8a9aa2ff14eca144d2f89ce13b4697517984961e9a73cc2ef0dba424447e93d114e222cc58b81f901b239e28b9c10d021e0e628b5c09929a145a62458792a27b1c443868bbca26343543a25117868a4df2886d55128a614cc5fd50ff8ad6027a536ca6d24161d127a4c68b0da656bc14e8f48a16b42d431b8d751aa63e3458d50f796f218dc6a950e394ce07541a0839aa1b300d401b817a9d8b3b142b58dd898ff1c443868c7e9f2707e4a354661849642a47c98660a18f152c3ac910ca17f1a2c7b550bd96f213845c050b5a16a359e6b38b78a16b409431b908d9aa614dc6cf5025971a14dc5bc4f1ba11a2cd26b3cb8d27ea2a826a2cd4516d618dc6914d458c8218d45cb4d31ac6240921bcc37923e5322e11b8f1a897f13e425f4b7d96fa322c2728d3096fb13ac2708d670c6e2df2698cd450c6e2dca645cd310c6e2dba643cc8709ca322a661ccc3199e138466244bf8c5a558c00785f50d92170425f50ada5ae1ff2847c00f0c5a558c9cf85f50b82345a0ebc08b0136075a841cd07022941ee69785331ab9416e29f872e99cb339431b8b5e995b1c4465646138c2619ca822c4f503a642d2820c5250e4a1b3a76cced9204a18f49a0502596de13945b94ed9a7fa13842758ed89f93153425d85c78a9a125468b84c28b8b171c36485c51a2e12f27d6c6250c461184ac54fa3854658a41534fa1834a027a4b7c53112dd0ace15987e49f2f))) (q (ReplayFast.packedGroup 6 0x15345eb8ce88f1b011408d878d15b71b7437788a90fda2b842dc8cc88f1b01143c686eb09f24b5434495fd0ffa1e1c2a684950b8e0c549de937b0faf454c8b090fc8f1b1b7408d86ef1152198436e811b0dde22a43f695fd01b224da330cadb0cc2198e38693da8cc3336c6638fb915bd030617b8259066e27cc91a40458236011406087d7028e071c36e866317da1bb44548bb50f1a1a245e182ef0cc21fb438686dd186e226c2d693e48cc3159c349811b0dba1bb4454888b10021fb42a5870d23422f2c5e3931f19022f3c34786609797129449b4bc782360bbc92a8cee97871a4c36e870d223646842998cd8976b1b745da86ec8cc71b743758663022d2ed606c8e668faf051c66440c1823601143b186eb022e1e3406087d716b7139c02e47d78dba1d8c3c686ed115221ec3f687d68f1b071c8cc41178a96071c27f8117033605d439091e08ec71b74331c0d9274d177e34493928a13066c08a40458ec6330c38686dd02361bac37688a90fda011428285090bbe2f1c33e86dd29422d6a2efc5510dd60d1403985df02f2066ca20450982361b743b1870d19923a8c6698679090a1a4c114c3450a11059e900878c808b059c08d86dd0ec6330c37688a70e1a01146628ccf090a52bc66e85b3284501160b3811b0dba1d8c66186ed116221c4454870d295e177c6648ea3045219f45e5825f178601145da42299d06466423481a92945059e3b1822902361b7466186ed1152222c43d8cc5199e336c66f84850b624e649c781f918fa198c0b342298ec6330c114450980e64e32114c11b0dba1c341148cc72ba23a8a114c6dd0dda22a444587ed0e1a19ec1148ea30a111d8e3b194bd197d1d8e3b180ed1fc607e49e848238aaa4e923b1c11b19d2153c5eb4491a8b62cea1d3c6dd0e1a4682060cbc326723342001c6dd0dde22a43f68937224600b445387f705de24a4445870d0cf616c4960930703fa03044f594191136036c29a83a70ec6000c248882309ce0efa060c02d0dde22a4445870d0b624b0498381fd113603041d3918323d52ef6a00811b283647c4a508bbca8372ccc43e8b5498172e44a508c0aa82335345bb940d84065002a03cb411ed22c8a59fc70d1d4a4d04a038b3f0fb22a52a03c5b10cf6080c6a353fd83f203647f151f18dba50043b7823923e14fde16c8bf696bb2de4a508bea96b72d747518b5aa7eb46649f3c8c900821f22074c0f101d22a325e0c6c50f711f6629c8ea48faf1f5c5af94a117911f5ea2393988f8b046c5d7887326823da485a47678a6e26b2349c67d179d1a4633d9091114e1c3436e82ef094649ba2afc82d0fb1142ea0182e08a13331ca018bc085c300c496085b10e1a1b74177893703fa4a7c49483a701821d9c3b187d7092214242858d6d24d2576415d91ac845319ec9f3418d890a1bb4453884f115e221c455870d0b661a44a1383c724aa44fc3498bb10c1e0b840f0818d0cfa08a44308ea30f8a14cc2af53ef98824fa67b48ba4860b121436e8304a7cf427c2d893df83f2198a9e6c067013d0c162d99255078e183c18282e0a77f121492a53b788f22524390925f19463472348c5b30d220f2c3054ba7989e3da45d353b197ee4e8464d4ef79dee0f729c1c3dd075e12ea71dd5b327052bbe18d8aee93471d444d14a0386c638ea049ca0301251e7e2a8879e8ba709042e9444188ba11024f1c4e513c544763ac911ca08b1d64822494d8a962532193c545064d1d9619e87649a1b192468653af8b7e51827b1c04b1ec54eae24a933ea74b14c4ae2538d8a6e4eaa941c70d250506d633d81b49ac714c46b14ea38a6e3a8a9c2c75513fd4e0e2a693eea6cf0264ac04b278e1a2c9a9acc54326b137a63888de894e753bc5394b9f9ed216c45d38b9f0db65642331c7c90cc6444a5dec34b17794ce6177905097af1bcc45487ed0e1a16c45eb53038dba4fa2228c6c508a14b7e86b8434a5a3046c752801529e54afe0ce8528a52f046c8d04d2ba58e4a5c8498d2a894716c498384a30ed54a5e12f92c6a52731a429b8c46a36b353c4f58b169a5746d429b8cc9188e35545f5917919212bc657885351a5549ee2988539160d30f661e853b0a662b0a61ecc3d0a6a2afa23bc4771b31489e563853518b545b6620853718c543dea0c8c62a16b2a8c29c8baa9a87544c6a14a0586d60da45024ed986d6314c9574e79abda1ee2676c3631d4d329e0e6854b2aba031c4dd48a5996618bc65747e599d239e46a74637890a4e3c45444778a722c52092cad50a72329a08dc11b25fa046c3f294af2531046e87b812522da1f9445286370e1a046c33c8717292a11dca5e834500e6353c76c9091252e121485a411b8dba52f44528ed919da046a8d2c71d0e420a8a8cfc0ed12f545b609281c70fca440e3a891e0a1ef04943f294bd0fca52bc31692bf2c9a4f42577c567264a1d4498f86a115dd42d68818b80a11f14d462f4bef9ae218bc6ba411b9a9e18f45bc40c5823603140d04b3d8dba2cf2452d27b1b3518de6d5863d173111de31e867b1731102e27f8bee824b18b431b84770fca0494278840a8c6f229487b86372532037c95f8fd4914b1f94a5788a497df1d648d248a5914a4bf417787170e2a4c1431e8aa10a762de2452d2fd114a18f45cc8b790e1a16c45f78b80914b353c58b80df0b721fcc42588a51ae1) (q (ReplayFast.packedGroup 6 0x22cc40d88a70fee20045de8bcd0b1352845b1450b8006128425586dd02361bbc17790bb01b222a43f6940103f2097c28594a10b12195c00184a109561b7408d86ef11521fb4a0081f905de42ec06c850b29422a7a32bc5b916ed1626177811b0dba42ec06c84ab0dde22a43f68bb52801142e6028ab51f723f8c5f444ab8dba12ac08d86ef11521fb4250800305de42ec06c85890a16195c58a85b928ba353232bc2ef02361b7485d80d90dde22a43f68f69156a16e4a2e8be88a17142c08d86dd0dde22a43f683b51815162600184a10956142c177811b0dba42ec06c825f1b561b7408d86ef114e1fdc177892911521fb47b4940d12da301455a8fb917d257f42c48bda8a171b7408d86ef11521fb440088a70fee22cc40d8bbc8957000c25544a18942000c36e811b05de142c32b920f2175195e17786dd02362f5c26d90bb27fa4f42285c00305de128436e811b09561bbc85d88a90fda195c28580df2821195e36e811b05de42ec06c95fd0a1651746d5811b05de1b7437788a70fee24a445487ed0f5609c4a06805d0cc2368a285c11b0dba1bbc45487ed162a1316a068a9e8957339c36e811b0dde22a43f6940d16c5078e29f81e2894b1acc25a44a18dba046c5f6800319e1123e7f1937b091b083c0024449a716036446d42a980aa014415443bfa42a027a1a9c67b061b1bbc454888b10f60c321a8c0d903f24fd2186c5b127be4e62182c4790a921d448f085a122c2159c5e3843685c31d4471642bb83f23f3a093cd432a2614cc6be4045a58235b493482bb2a0900b66be85351619000e01684db00061b7408d86ef11521fb41779123126e07e402295ff024e01042dc84ed15d9049e36e86ef114e136caff8689115e221c38694af0bf616b43b584a11a6a42f46a984c52b81011636e804502361bbc45487ed126e036489181f9005a136c00188b310361c3437595ff17b2049c08b8041095613b48cd91a0824f136caff8bf1294234c2020cd3509ce3402016c2e10006010409386dd008a046c37788a90fda00b418288fd156e5284550430582361b7437788a90fda2d72016c6dd0dde22a43f68937224607e4386802d11fa0c349a186dd0dde229c42788af110e2c04576830516350c3634486eb09fe0c54186402d8b9e00b419e91c8805b1b7437788a90fda24dc400802d2b42575a170c04100061a2409386dd008a046c37788a90fda1c34891893703f20b841a884a5253e16b42fd43518dba046c37788a90fda22cc40d8bd906a20c3e19f91c885c31bac02086dd008a046c37788a90fda24dc06c88b310362f640e381430006152409385cf077e0b82016c02d159d0b8636e86ef11521fb4170802d29422d2a020c353024e000c36e804502360104695870d24de19f49af8ab680834b1c89186dd0dde22a43f6893703f2229c3fb86eb062a359c8f883490696575c2ef893701b21b7417786d3295e423476f82210d921b2c361830f03e258fc07a933b0082044a1fcc48504510d4e09386dd008a046c37788b3103622a43f68bd904be34ac1a8c6dd02361bbc45488010e1a49bc33e94f527622efc24287a70cae4a7a186c5fb20da16b4253929e85c300b45db420b89ea151c0a386890ffa27d45eb92d5062a12543eb93bc83bb22543a4412780061b7408d86ef11521fb489193fd126d036e2459422805b448c36e86ef11521fb449b802d05de229c3fb880122f20d2caec87a723e20c3406181dd04161e44071400382360d4c06d86dd0dde22a43f686eb000624dc67280d901f2045c09385b927c1049e36e86ef11521c3475791b481f334bc52c40db86a6011407c83f90aea046c37580db024e1c5cae641278e1a046c2ba80db05de4c1206dc6dd0dde22a43f68937224600b445387f705de24a4459881b11162004386867b0b623a5c960848f267207f4348926f253e036c29a814f05c2123409390050ec20d443e98833235a4b9ca17926887f3050c1a980450236123c1fc87e529290fe607c86dd008a046c37788a90fda24dc06c8143091e071c1a988b310361c349378bd91a9e14cc8f4911b1b110efe19f8175056b066c9eb40f98a160d4c36e804502361c3407c8b7324de1f9455840f9a2461b7437788a90fda24dc01688a70fee0bbc49488b3103622bc417888b10021c342d88e972582123c8e3933903fa1a44331929f0a72036c29a814f05c212345f28127200a46dc07c875b0ec21a34569835105ae207c3e98833067a23341df91ad056a0fe422492688a17011428586dd02361bbc459881b11521fb45ec825f13b1142e0a180450236123e36e909f1d2e00c437788a911164b042d8867b114e1fdc40087ed0e1a0bbc49b81fd24de4a7c34889290a161234247918c818303b419e94f90182345a1a9c11b0dba1bbc45487ed0dd624dc06c83152bfa194c78940f986a603e41864bed8dde22a43f688b310362f624ecc6dd0dde229c3fb88a90fda448c4ec9179069647c459749d993b252845a94b5b869657640a291b895b72d6ca368d648cc3054c2c44045808a046c3308ada97af1e1c9bd8fc8979724bc2014bc7a1e2100a3c6c567263d19863c6866097871c342d894b50ed51e3608d854709ea3dd453d46618f1a011408d866115b61b7465f86ed11521fb449b93fd28012ed60fc8fe28cc301143c6811b0dba32fc37688a90cc2) (ReplayFast.packedGroup 6 0x2ef633f8bb0976b32bc33f8bbe96575764595908a975f321c27084eb19292e9e36c86dd18852e7e17a834b1ef11e86554853315590e862b383a1134a1e845e04b0f8dd22c3a5bbcca90a6e32425b9c6852b5d2d8ea87956896bb2f3c33f8ce8967f154c94a4b2b848e047c9bf4b29866e2c3491a45698ad2027a587c5c325f239243114b0d8662067419b4b0b8362163c2148524928f251c60b4afd8a9a231a57dc67f180d11fe27f872d0e4211fa173d49305cd2b4e8a583de959f14cc29d8afc95832a342fd4abd9962092c6074abb83ae49c255ad3cb08791986a0c8660956345ec8b38d208947128c6a0853515f52a6e8a18d58953311e434290c8952f1c3c3888ca094d31c3c3888ca491e323c45158a6909ba290a532c41d244925fe2458d62928f19fc6d743f788ba4c2a1fad1cd2c1d0fc632586aa87df0fc44bf83f507ee3c9a1f4c3e907de225a0a6c14d128d0fc64bf8f2d07e23cfa52cc67b17251e16745878507352766034848092ff3ca479d83f31e8925b6231930a91bf298498e48d18d0a3a32466d0d7262a39aa446c1ed268a181a417cee700b9207e3fe878710211f962a38f6a8c033b5c1f38ed480c7018c76b86011dc51f5e86b861b1cd5099e16682668f8b19c43398057026d08be117915f073518de9c38edc8c07180c59985b31661180e59b8b2b164a2c8c5948c510c6e1bb2031c60300c51e4662892768ecf22349cc475b9df20f9477d46aba3be3c4a348c6892431195e9049315281117ae3218a64894714ec2998b0a89230b1c351448da0e6412c302907687f334fc29a8af886a73f8c3c3854d0d1254249de8035000a4dec03a808b0166109488443058ea24edc3fe89f5213a0c12187ca990a662a5a186cf6d1a7614d457b420b961e14d46bf418d953614d45c2403191921f241608df88007000c0188c7681c716b493c408588f23a0a018c20b00060d4c187820b0062038c001811b061a311c0e391c90ea20cfc8f08c550a661c5c36d86ef11521fb4400888b09c21b6c3a88bb1184630e462f824b278a159c0c6808518e90c3e001820b061e0d4e5658c471f1a3152187c0e3041600c4386800302360c3c36d8c5118764724a57834512fe52fc2768ea4861f1c3408d91a1297e0c361a291c8841700c407186eb041500c6001803118e10bce7b48aa28063000c08d8031061e22a443d86572731045e8b0807508fa16aa018c1170e2e038c386800302360c341a980310db60fe461d88fd158100c618681170006046c07183530d1a09c42d8852f0e2e1c343779307214222a445380310fda222c248853b095e0ef41dd84a311be464c55e82f32b5601121a9c52f038e0d4c0399199068a1b5c36d817701ca30ec17085330266312a186cf9b0236000c08b80e309ea1bbc45488a713ea4b7496a86cd092a03042d887172b22308a114c2d10e8d045e08d800304521c3408b830d0cf62b1c62092bb27e50c368d083f91d49045e08d800301c608a438681c7022e313c62092bb254a4a1406c9199175d045e386867b2342045c18643f98db61aac9ba88371875045e3758691022d0c3636d897f0bd630ea114c0030236038c27a870d2ba63bc47d440e38452000c07183f92525059e562853518b1038e114800301c64a4c08d80030de622a43f6852f02ce0c341a781f9091a2b14314853501b23e7c62c448d8a7214c456192d30c510d3e3c38fe325de039c0778a8c861b03b412f8fe31f3e07e41868531231e307a186d18f1839059e3c388a90fda4dec2468d1701b216fc97781f90605038e11487170006046c18680e307f245b49f787671215038e18682290e2e000c386811b0de622a445387c504be059c071916d27de16c43b38d4681c7050c071875a82cf1c5c283853128e226b469640e3893e20043f68b9f175a30849e390a911a2092c05f91ff01c60d3c0b3475b973e30a2186c2290e2e000c08d86eb061a0fe48b686639cfa58321fcc4db07f2198c562853525aa3162331c4ef0a6214e41fc8ac32b2e30d21fcd4bd210d0c3638b8b3f0eb60fe437988b3103622a43f6871701da198c68a830d03f251c474291948eb71bcc454888b0e2e31bc8b685b127be351a331c6db01da345462781f912150fe637988a911161c5c6138c290a7216c46a393df157508a6331822900061c3408d86311d4a1d6c1fc8c688eb7000ca5f43f987f21d6c61d8fb915811d6e1fc8c471f1a2b2a1fcc689188e0fe462a42298cc6000c386811b0dd608a4330867b27e25832114c66300061c3408d86f3115222cc3f68873103619e433d8baf1852318c9508c4104524a9435b80d91c460bf2331c0030cc61c3408d875b09b6421c5eb94af18a252fc8d0475b8236000c38686631d4a52fc08d87870a9a4dec24680d901ce03bc546959525dd1236246949c8cc7000c386811b0cc61d6c631867b265a46823adc4e509de1d6c33d8c4e8eb71c3402e95fd0d2303647d4466380061c3408d95d31d491986a1d8c408caf276ca0345899f361bba255c6311d490c3e37786db174d000e25580030dba046c177830f224642ec0fc80d91fc6483a285cab501be2fa2250ca9f01be2dda187c0030942142c25586dd0236162437788a9114e22cc3f688010fee206c1878bbc8b132f3436e811b0dde22a43f685888a17142c00184a10dba046c37788a90fda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec38684c51cfa2cea262c53b219d12ae0ed84ab15f212be36e867b0e1a50649d384af260d12ae55c82f1207612861018a9485e70bcc7b484a10dba0bbc4d5883717c912865d58fb917490bce33d870d05e61b741779051155e3a8c554430f9546396c55c41db9d9e076c36a92d683b73b3c0ed830e87171314564430f98ee1b7489193a7040612820edc3410ea6499418781db07161a9436e8c6f09550e2e0ed830f0dde22a46188af310e61c3c3888e3919123ee464f41db861e076c36e909e83b70d043a9830f07161bbc83f88a92bae1fb48c782030bc6421c0ed438ba41e0e2c8498f9b0d7e1af43798a71124e3b3445495d7023e091cacd430f874215243468f6b238e336ca2d830e99b739f47d48cdb1d4a468436d8a389c731c3c71c51c78b9e3e6c37788a913ca1fb491f91c700b949961b191b698631d4c1a0868d0a86107c1c58a5f26c61aec35e806b0cea095c6184ecf9ed22ec4a8f912295871d6419d8549118e1aec360868506c639ecb0b88d9299a1d1c0cf866d065210d2285cc770a164c0a3d0c7a1158531764f28c5c95872fac7568ab6848b107c76787650d9209120b3c1670a722b0a0c6c18d0a7251ba5fdcbfb0a6214d45884bfb9b0614e45844aad955a14c429a8aae955b2fec29c8aaca4bf301c29c8ab6a4bb122c64d4ac38a622b0a925c9e500b9471e3f68717238e2de4a068c46a47f2b2ca068aa0a00b0ef48025215803e04ea907c2f124c9307617b8c1ca4131bac95c95cc921f3a944878fa89073464c8c780d90bb2564c241879480c349d441c80609d57037c18185e31d55309e1138c26a40318bc9b6941718213ea67d486a50d6242ea871c7512b0538fe2d78e3e983b172ca5540158e2a005257ec71d1839299636a8afc88831b2422045c98b9229927a3c4950ff9343668692d89a1f020c871491d8aa22472140c71705011df629d8f46853724b4687409780aa025a122c29b048905fe0bf877ca3e308846cf51eb868644748b9955ca3d30d0c3a9918d0e8e47148e686bb0b2a0d5a8efc6611d49471e2768eaca387438c04f51b784ba01ec6ee4b3985de0bc459c51b5995a46828cac69526ed15a649693950ad1399658b8fb91a9d25ce12e876512e63c7c22f8e64985f30bc606493d927a27e28c6c1c51d21460e169839aa2f75194823517980a6015c294516786864a1a8a9c09f03a204528a5c1ff20513d363a8874524963d326c0c70f0e1a4f0c6c05143996a3a92647c7110e1a323a64cc7110e1a326289ac4852b2543f674b8ec281d31b240748bf49e9f49acb154ca787b218aa514c1cd0a96329c51441db988e18c40ed8c5e9d5b037c7a78ead0dd9433e06f8fa8a153037cab685b8a13f31a45658fb9188d423e5f585b9156d421e5bc85b9154141fe85d93a705e2308a83bc1bd039e3bf271cc71115a1034e20f91891d9a096c0118def24ba4ab40698e38a0e715b404f41958e5a0aaa08ec2b70f79046608e8119032a0402836cd531a6a0f1c680505b8eb2416a825d4bf18ed401627682989ef318b441a811a9e7f14fc2934f3d8346045279dd22b0a463a52794d541180d399e7338b9c9e4f288c21f4ed58b86570a52cca5917312c9e3478b26880f101c76a4bcb9796497a65fc329197e27bc76d4eff8d2a181a77ed38106413bc64e486531e893b8ea7d86509dab01741f4923107de0172762c45908ae1d2a757c9c71df93a5e76b82391df5175e2e185d69ccf58f467a42d586d2098c16a4b4f8832027a190c69d0d36027a17ac2f5064128be7d28a2f25052d2e5a58953169d19de374869504461d1c33b91c28c431ba47b787470c42069479e4e319c623a9271fc6e1044218cc9718a169c6b1d4c1b295889c632e9c8d04b858dba0bd49aa4b7196e23a8c5c2405f8d2a07b483f805e9c5b091c711c40d240d34ae37486870d2a34aca7d4d7f8ea61ba4343869529f6088c3a3845d06ce15ca695cd2b21d135f66138002967b1b6c59e46778d2a170c33b47d78c8a1f5a6b3c20127a50c1627883048cef0f5c22e86772739358e20f8543124e14a436487372311350e2678c549a8306b44b74d3b835a44d21a9cf9f06a533ae2a395088bef1a0c119888d0bed2f1e0f18bc709ad33766ce8b19035a33aa187c30f0a6a14ec5b8475f8ea64b6c3af8cdc9a5f14fc2b387512aee04442d04d2d82020452449c123112534ae28c930a9a431d4c71f839a9a2b18b4ae4811a99bf1d4c04c809b06ce38d2016d27b0059337604c809b06ce38c266dc70f0e222d3a667d28b2621331e2a89606984f1d4434a907f04464ddc12b8c26998b017c5dd4afb95f6366a3adc75b1dfd32fe19490ce992b09745944a439b6a19ec6d74a2b964214e46d348f1a08e10f2009ca43145623c40094c879d661a8a1f8c3f100b931f66548ce1069631a2625cca919c2535c6344c4389fe3b1255ecabd1b5930de22f8744986b19d4337869d262108a611894510451309e2b6836c90cb1c443868cb68437219410d8746980b1cb43908c050b4d307636187310cdd302e655834b18d5301620085a497db04f40ce819f0e912a2e2b88a8a80834af40204a158ae628525f4ceb708692f6e33f8c1087f30fe429d853316111e863d0853b0a6a2f8a5e6cbcb08692f1e362923f12452f068478aca80bf170c34a86e91c92017c338931329a9) (ReplayFast.packedGroup 6 0x1bac282811f069201142e7864d07fe1ba434f84670aa615bc28f8a831ebe16b42f38c03040621644228b3d16960c7c5b847d9808a05d406c88328ac70e6402285630fb220de05c91468fb30d941724563808a0d0c1cc924500d203ec06c86850c5e20ca1ccc7530c5e01142a8834307360e6403485630fb219e41728e350c0639f469846039ed2011412f86eb1cfa180a3ecd1251975158e3a98685216255c21ccc04506861d4c1cc862f0ec20e6c2a880fb137603642b180e50fb220ce84986f311521fb4022825f271225923f3d1250e921d1c0cf82c7136e0504290843a8fb31d4c34288c7026e449436094930e921d1c8e289cf0876107c336961702811f1e26288128f7725ccb0f4795a3321e5432987a11bbe3c3c3468551071e26a446481e724ad1e862008e828f2b3c4c0878f448f27027c511934a8edf0e7c0878dde87070e0c97c826500451d86075955a8ebf107c98446a58d0a4be43378779169d198e2a8841f025a14a2317c0450c5e178e039868d1c9e0a6c2f1858f219118be022892d0dd6173c31783b50c42159c2b5856d145201a4501809f19ee38d4163864d13ca47a402e83df0cbf10cc72f462f925a1d642a883430d0a231c85986bb134a178c2b5856d0c5e11f48a3462f94060c848f44621925a07343ac834315d23cc44cc847511bd178e4968ae91e6211d44fe44af977a503459a429b895e0b7414d44c580424512257c1cd125a487467b81e32c1626ca0edc1db14ad11360f388e0881f1a14190935083fb19fc6b3404583fa173c022840f00061bac226822713a511362578045000607f4207844d0c5a1a1426285c7a02607b45dd45ab8a9a13e42e39250898b18bc2e78db1182213146c6444d8d0a173c1d0841f048a53ec226920109b64b52262c70f0a6a521a207c4af0dba07f431d85cf00ba18b402280030d0a103c80994fb198a2eec3e18247083e35f410e83c3098a16ac2f1908b1fa2552a2f1cca51936350465445ab95b22c0458884e50f4d13166698cd92c86338424584e50f25103e31786eb0b9e2d846d88cb3081e3634091944f01b2037cafe8a9a881f0e84acb840e895f4bcc0fec045000607f4257912303f217e436e86ef11521fb453d80d91ed213142e7908f2bfa01745fb84e71f3e2ffc387853509163c7494f44c59ed2448c0fc85f9156d07f625786dd0dde22a440081fd14f6448c7b482ef008a131453485ab113617642d791a10a6a2fec5ff8d7d1b1916ae2d58b5b24ba32922d5ccd90916334a262c4af0dba1bbc4588871115220048918a7b03fa01140018543074213142d58b5b2bae32a464d8493135613943e345ab99024d3c67044c580060e84400820305de1b7438985d91136120c95689270aa6047c6258b6516b655d42728c9a83fb12bc36e8045000619543778f69224622a410181fd100213120d9c6dd0dde229c3fb88a910020d2caa5908b170a46e43b7825301521f543dd81b2898b1b745708ad921160d2c8dc87e70edd12be0228f690006131456584af121607e42d585f917521c3c29a90cf0bc517e6342833d04ba434c038806b0b9201445108a73161a281419084190ce5178e7b48ba517521534387890e8b573da40228003074216ac12290b48b573da47d480d901be3e7c1228ba4895f01147b48acb00061a1438b8c2b176212bc19e822718be31d49ee88a90fda21147558c47141631a40d6896f18a9131602280030d0a483c6118acb0e22131441b8c470a9a23bc4878c750bf22f02262c0451856000c38b84af18be3e6c6118acb0246483c02286ef217622a445380df0fda200442c8c470ab220e46a18c7c895f2b2c1d0841f18d23e6c62a8fb9035a13946238b3f22010186869806100e22882255c5af2845128637988a91d7e3a943878be283b709945394045808a046c31d862d0b9e076c1a0805d13ca1d4c8f9840f0d2a170c8c48488881f18bc84641db808a046c3428753081e128436a854d1ee24d645fd81da8943173c316811b0c7601743a986eb089a274c244c6950b8618820edc62d023629a41dd81da889b046c2e78685083e424ca7d9200881f173c31d924a87771a5458742f384ca2ca20edc62f18ea18bca438c1080ff11e42a48d1d09e22524b1d85ab1946458421b4045808a1b542a68149008a01fc17981db0a9a19ec3868f69121e0c3c55642f380fe01142a681db0cf61c347b482f30dba42d448742f383b601fc7b480450cf61c341798bb913562a92187c36306761d4c7cf917325a901fe022854d0daa052403f42f38b6219ecabd86ee80ff011436a81db0caa0bcc022854d03b616c4386807f0dba0bbc3779511115101fe02281db0e1a19ec2a6890f00b63da432a830f0a6a01fc5d442f3a3ca0904a6c8cdf0413594c91a879480ff124c2b38f9f12463cc44cc875e808b076c25584c505e601142d8867b0e1a01fc36e91a312d6506203fc67b0e1a1bac61f84af157d011613883170b6219ec38684a10dba0bbc37790a1260e22a4453820903fa0eec445889b0fee4b04243848912521d8402287d31066103c03f844d235a197a250c5b10cf61c3463790cf158a13ac2508d4685e713140ed867b0e1a0bca262c4ab06761d641b1824129de131425582411ed231743d044c59c9e53349b3856d0ad6470a257c6630fb112ae0ed84ab098a12bc8ea8b78898b)) (q (ReplayFast.packedGroup 6 0x1c5420f9113154518f610686890a9a18f468b848e9413435c504843493e70cf436982450b7a582412e8f650b9229cc51092b313e6425467f420184022d2261bc75916e114f629e83d896e31b4c5b84be9811248a25f2c61b26292f8e19592f68bdb54340f54427884e17b25adcb5b17c608e474b84cb1ce12f8e76184cb1cdd065e0cb819927652f569198a6c96b72d6c2658e7497834c0416291a8977b4ecc726856d0641164e2c987691e7d2eee5c08bb9a7ee334a5dbc6950bad2eae726931328112ea65ad83e71df12e9604e91ca970b0b14b1f4b718d1242625b0c2c51c992d6e74b902e91272bb46918c39190a224c6884b4fab8e24347264b4baa66293a59fc71f26692cf6321870696772e4c16c8c0c965b4c842fd491d803e01ccaa2891c9653321ca044b0f8ae61d12579c72d053a491a571d12b28a901c6345800b041e01c471e957290231b247b28810930f150c4c34ac98da22f52562c53b26a51d6e96f875a957f35643be8b20955f1a0c86348d58b662352556c1f91c792a8e34485bd1c7a107c61a4a9b8a3a15ca2e0ca9b0b82518254dd3af1a2e4e7a54ac1e519151a4e3498cf094e3154484d497f8aaa25fa534cb1f01be355a51ecda7140b14dc6ac4881970222045cc49d984064f522bfc06b017515e66708537199105fe061817e8aef15fc2bc8577200d15fe804857f207926ce33f8b34935b1c74395839e93571a1420c8475086926960378a5e883b107488940f19e8e28f407884c292e7332c29b8ce29103121426f8e988ec30d0c0e287608bcb22042f247e794be1f9c4ec910692df00d475b48dfa1ae10f2440c6af11be22024b5c71f1e6d25962a68be91d1924e60a291b09253081c419490f8cfe4372485c08b08f6550a477c05500a20a9a46fc84b0961116e22d8e7690f7151c92c47d98d820c623d0c09d05a6329a31ec54d0b92107414a843c8c631524ab29395013d170e02a95e8894313e41ebc0ed1cc5046619f85510fb101961eb84db00ca062402286eb094203b41158497062a0462250c065094211e402083d6895f1544a5843d783120f5c03286eb0b9e128423c86531a6e41d2250c04500ca0f5c0e387511db50f5e03281890dd6173c27f86531a6e0d4618a8f128367096c3e440bd825e0cda032c189008a173c032863b0c7a01740d992fd017a0d420d9c5cf008a019431d805d0c7a21ec05ed4bd1a61019602285510312050c37585cf062a06cc138834500e60f5c24f80ed297a05e40cd86531f8a3e0c7d3930d017a24e403243d7808a06cc0c483d70c6224a437743d7808a06cc3758189062a173c1eb86530f423c3a1ebc045121606ca1a8d3d106a23f520d9c6eb03120c5402285cf042606cc1eb94bd00ba194c2778b2d206906ce2e7821303121bac18a80030d0a01142a886f311521fb425781b3297a346c3298e11206a300c4398531121e54d20d9c18900061a14250841f29f6062437586f311521fb425788010b9e084c18a8003008a19347089035180638c429b871529d606ca250c6f311521fb425785cf11de128402e89652102170a257c67f095d170e0c480030d0a23bc0c480030b861bac18a926f0dd21a548098e0d03da237a4b2c6f311521fb42e781890dd60c543268e1118a249bca2684ae8c631b7431849299166206c45487ed19862f64318490f8daa1a142498e19083e4a6c49392ad026204dc8c4873d135d242e7a2875f1e25128637988a9108a23bc250867f17fe40145f544a19ed212823afc111021e466238ac6850aa20cfc48593fb0ebd06ce7b48189298a1c540018655008a050c2e7890f1d4626b40d98bb8921f06240018bb716564fa23ecc7610fb20e0a485c1331ac523be7b4910c91c311ec8a348df8c560ffc3114189831218ec2e7924b008a07140c4863d0b9e237c9f6919901b24bf46988fd491bf01140c4863d0c76173c02e94bd1a62062443dc63d0b9e4bf4a0b8b3490731b149ca483390c23d649e947e78d0a027420c87930c251f660978d928f7f15bcabf47958aa20d0c07d89bb01ca52423c9c685083211643df462fa77605020c4c04503124fb431742fb83d6204c17d90468f0303c4aad462f808a0714317476f96d230da317c04503121b543a9879f068618bc1cd91c5063d18be02281890ea61b543cf8367063d180e2a89476863f15441a180ed02ea555c99f4189808a15441a1862f0ea60624346814926c644943608399063e07142b1c5510d1a4d8c1a18753224a05243608399216242dc03991991376031c2b187e70735158ea4891890e864ab21ccc75306860d8c99588d9299a2b8c3a3431f868615443a9868d224a4d8c1cc8e57063d0e664d4844d11910c7e37585cf21261e520c4c045038a0114317839906ca0d9c1b181890ac61bac1a187530aa20c7c3978603224a42c41eb819b0ede03ec0348a03081e174408a85cf0a0a022c3c984351bc610541f587811ede1932301c3430ea60e7c2a8927d2126377a18fc6eb008a0d0c3a98563073e0e641b1818906ce0d9431785510b9e19e4342831f01f626ec072810f02820f5c30184671a42288c77844678ade1a7c7b7431f8c5e0e641b1804500d20d0c2a886790d0a10cc50187d90336057c391842f063e04521ebcd310c62080c891431f8fb21bac26d8505063e10141eb8602863f136c37988a910f6) (q (ReplayFast.packedGroup 6 0x1c540998e851b4a3a0406c9439035224dc0fc87ed119220549a64c93a58e02143154b859aa214dc6ce47718ee228f251fca3f15fb0d2c10c4a3f992614dc65547718af24b1c3b8808500ca049a3b8c11b258e1c540428771114a019410c834b22d91bd637a8f28826304c424d8926923b1c5412f46f595924b1a315cd4f0a6e366a20ec8c92b6e26a2107c1f91ef1070e37387048367137c9c840d394223814b1940a79dfa1a8a042c6d30632029c8cc83451d02031c0d9805319be01cc06981c30f9226a41078c8b151a3a0c8d78ba5275e551401c822d22264bec3158003010a58bc32483151a21021666f81c313521f245d28345014e3a0402991af041e46640638e830072034c5468c8b222601ccaa2822d25f618ac9d780851f6a19420e1c0d3014e46641a28e81018e06cc02980730da6070c64595452226411c19792e525ed070e0539199068a3a0406381b300a6070c9918a8d1dbd070e46482c1068a029c7409199018e034c0d98cdf0da604cc79d8df881a71b0c76f80d3014e46641a28e81018e06cc02980731916551488981c325ca05020e1c0a723320d1474080c700a6322c9d786f501a61b0c7b286c70d8a1b4c12a812b19963a1c32840d38d8e029c8cc83451d02031c0298cdf00e61f244d48c8b235e3a0caa2922b170a0502053c0a701a603940d9c41d0b7a3d949c08c8b0366008a069c0a719f224741a2855100e605e40c980a7270216f47b286d3118e33e4069932725ee0354367873115fa28fc20c8a40814f3a0c66f8551014e070c9f380730aa20d14645953b198d070e0e181b7038e337c0398551068a1a2c369801b275e551488990f115ce114c5388ab519fe52bc68082551352473c8ec8315000634466d9954d1e29340600f9327021645ec39a80032c6a3c1267fc64924e23a0a66fc5510129336eac287eb224246049338e2d24e5232e24380df254d086610c80d923261fac3f69181102a232c8ff42198aa201cc1a2919902f206a410c4765a4ea097478f876500f61b1c978845f13f9332e5118e8299831fd4a0644a590961292557c6d3155d09ee2aa8531113209ec42e81a922a932ee1238e230a2932168a68e3c98731d542a485a096b72d6c31b46318742159c34685490ea21afc39386bb0a4e0ecc3a4819d05a618c4194806b1dde55dc05a82a697bb115c7d040d78d921b2c06b4b6b98f606246384b3d842637f4503d47b140d2bb6184803e941747148884a07972a07fc60748938dd6177a41ad2811ca504d61a186d3140d00fe01f8d29106a010409a8aed028e282a41ac8930c5a00fc694805d023620d40fc93d11871282e4498d19007e18b4694805d023620d40fc8c39225a4f422c4c7f511661622449ca0b00ba00fc69488931c7a000a449c03f112634a2505c05d0da604d45768343140f1d4c53849ed9c7a4c8a488c689158122ee38c943f2341224e0fc88ba826b244401f8d29023604d4680853b141504d601f8d290236224c68f814306a6036409a4629a5fe464a09ac629007e34a409a8fa88c53224c68f8143007e34a450389112336046c4f6835326f6036440887fd09b618a4528c1f90bbd282e0208eac93db00fc69487171a02037c02092a49223224c68f85bd007e34a4977946103f218b445dd1231871224e0a1803f008a34a23bec5490b49176e189850113d917363738b3c83170bbc11088bb2941018e2dd86430dce52cc8a7809d05a20f64909403f83163214372803f19820c4c6f5403f987201740318bdd007e18b43218d2316d608a611082da807f2dac0318bdd0b9a340461c805d007e332ca508d190fea14dc38c95c92335018e02e868b16d6379c372805d0bb644dc3a782291a46398426d85cd1a0230e41b782ef0316321401f8d0b0cae1214449806328021df43f58aed284633e491d406383f220d44908063174a1242449c2211dc1176e0c58c850e9e01742e68d0118720bbc372862d0c86348c5b585db0b7252b457645db8dc2088419e805d0fe21fac44387f706160d243a38cbb0d1e44e469245cd98720bbc0c58c850dca1d3c02e84fb1cc22dac31686431a46088437082db17ba1a2c488833d15da29449b3831714160d2469d8d18862f0cf465d8ea685b7528416c9052831730e40c58d190dca342c18b83490696330418988f705b634042ed8aec862f017418b864303162dac6918b4f04422a043fc87fb0fda200440b93c5231e2f740fc868b0b9a33041898ed08b9b34641ba8fcf035a45ba18bc6fb062e0c4c66043179872062c7308b6b1a321d3c368834b2896342c27d8bdd1a020eac06f831915d9062e372818b0b9a33020c5cc39062e1b9402e8b6b270a332c3218bdd1a463ed450d8aed11261fe40c587ed2b0a3402665cc390dca0174a5081ff05b24e143f8862d0c861f2c8428d2292231d3c48849eb908a1fb44f5853b1d5532ee67c91b6994f0b643ef4c9f8236448a3efc1ff197a1f7c9e24c0b9816338a3d0c2cf0f41326e59d8ce89917083c1068022990f3bec79a823d1dad1dee1f2877a98fb17c4469477b8ef6208441383a31c820f042ff95bc92bb511c4ae81ff17912eae9a28baa98df50c45f34c618312000a286cf0b1e2214347474b899b1e31841108b8887d30fbc91883e898bb139486d47bb867a1d4c1b187bb236d312e2b38620987f312429b8c6a9547) (ReplayFast.packedGroup 6 0x1bd419381790a420b3e001808510ca290c38c881b19ea23041bb834905ae10743a6426d94be056c493426b923a00e463381a901c7049c071826b10ca399c38c881b06ee2d9c6418bd10fbe33ca135c12702360e648a140e3a92a530478d869329ea046c1cc86f31152229c45987ed10360ddc8d58bb9177e1b6c242959301c6463a0b5c03915161544ab3809f00f206a40a1826b0e4e0cfc0b4834502d6057486f8f9f14be10f421f8553024e09b420d90c3082e0d2416780030942399c90b952d0a06383ca4a8709020a157446086b10ac5157610982e319a62d6c5b244a1800611a409381a9094254b4a4a855d0d6231fc2b1cd45171e44f22aed12f21723382250c12710ca530489790b919c5105e234840d024e0b8c0d4874705a2000c20b831510ca399ca60912f1816417a20bc7470d1e049c0d492172a5a140c31694950e12041420b8c9b09424b1435685598d6254e2250cf7d2829105ea4a821305c6105c6018cb5225d105e7ec901d204240ac3d18fb287332f4c6618bf124c2329c5d7426b813e1dc494386d104d6562432689d3143109ae36886bd14220b147668315135238240018e6680f3159c1d982d30f7100e60e2875300721544ab38399082e42cc3df9167068643cc09a80790736280c47089c9042b194c6f140798aa2559c1a18753224a20dc3a982e514c2311201cc1350ea61c8c3468685189601e480586c50d921b3410d8213042a47148e6933709421b1472b82c3007108562ac868d026a1a1403c87530e46312c80582130d8a086c24d8493068615442ae81c507360e7c4dd878506ce0d9410a826b1446043c4e486531a063d122aec6c50ea60144034806f1bde47d42ae87490e8e3a442b8856f05a227ba2aec75314c2119cae345598ea6156471a84670ac615dc2ae81c9037226122aec3430ab915de2b187530ab2119c71a83430aa201e434686850e46312c80587630d8a471472b80398072474c4f3826b2c91158e3a983430aa201e434686850e46312c8058763026a084c362821b0d9a1b2425045598686154403c868d0d0a1d4c3918c4b20161d8c09a82130d8a086c36686c9169e12868fa87611be909ae80d8523086d01e609a868d0d0a312c3a987230ba601e4887811f0686072403480fb01b21544ab28089063e084c13584a1151619e42b1852528124ecc20684290d1e0d242bb8b33165e2c946b6935d0ab115de3b38b5116aa2d4c10385771ef91d9e2ac8803100a44544449455040e4dc45c8456386861d4c2908437136e1576189839e8943128459b8b9b16b2281c5a48ae305e9128608d8c6114f62d02226cb3717362d645039480863f08d437490ca84d71a143a987230ba61a3403c808904d6443c03481c90aa21efc6258135063e02e421b841b0a421134a048b2927660dfc45f86fb2b6a1574417444d886e10341a180fb01b21a143468679026a1d4c226837f141e18b432686531ede1a3c30d840309b61d9c25085628ecf1d9c3ec8a0718c21b6c8da47d98fb232b47528abd20451f660c4886510651d9e64c87d91ae206243b38d788fb3281ca0c89da889b1d4c957844c863f01e41a181c900d22a2c2a881350ea60e7c0449565124202ec51183130ca501e62a895650f7e0d0c03c86e50626380203cc0790aa21efc5459565013e1d4c53095890e46174c3428c4b0d1a19e409a864d13a60e643ec87470dae071418f85632c4a3b2c5038065195a49da3ecc2d109222482226c7530e9612448c640798aa21efc5459565013e1d4c530958900f211322e9cd132015113609a844d00ca2e4a03cc5510f7e559453081351c9a174c51f868f17261a3459c8b35040e0bf43f8888916ae01e4462444d8d0a1a3439181350ea6274c59b8b9b172a1e7c72d8b58882f1d4c3e488c90d1a444c74190f5216e0b045458ae6873304d41a187530aa2084c039868d222630c485b87d9224a105c545839914ce1134153480d8ea628c2246c80d0919035e046819f01ae008a5b1c089058e4ca2595c507084929c696e95e6940b11e420147c788ca027a37ad3570f8d18ae06781008af31d3c372940924361d1a093c1270af21bd2093d2c7024e09c42bc825f16ed15e60938271258e2d8c48e8579140a2dda2bcc12704e24b1c5b1891d2526158c5bb85790c562cac4019115280528fe368874f201528f68a692630939281681285bd0ac6049c38b81ff278a1fc40b98b631d9a091c14382d90af11bd681286f50ac6049c65385788ee31b4c5384563a04a1dc42b1945b0c551dc609a92c68ac7158c51e92c70da60d0c3ab8a708ac7158c315476380a60144aac4563a58e14bc1a1856321e628f22b1ca3d024e081c5b18271258e24743428b7705e21bd41258563069247f22b1c12704964b1c5b18271123a158c3f8888925ce1a3c7264389997a0e243ee4563824e081c8c794030ac51bd66aa85371b45158e60c8537183d049e79492c70ee214bc09387630d1a158c0a49363039206e435e83212311049e3b892c71e52337c37a8d4b0312049a3b1c6f50ee21d8c0c48a3c93a32da44e88e948ec71dc49638f2919be1bd45c2916d02361bd43b892c71e52337c5c281c50ec646624b9c179048e4eb23b8c6f512e628143b849739e52324c38b8e7d20491dc637a8f29192601949638973187e28fc61f89731a96324c3b892c7068a)))) (q (q (ReplayFast.packedGroup 6 0x34bc194942b033a14a42158427068e2a14b0240cb805601e4374831b264a05a488d8aef0022159c065842b0f11032e03c8567063614fc294802b0dd24c940b4911b002238bc170402b8a7e159c03c878d0d421d449578f9306360434abb802b02b214a2015c0791f260434abb84f50a7e0c6c00885670ea2088c065828f0f1a1a84992842b02c21afc23e832918ca109c214802b0f6a03cc1a3800b05d2536a0b0c0790f1a1a842b38751255e0c6c4918159833a0ca2096cf972aed01e603c812d0a02078a03cc2b5025a55dc0b0856700f202643518663073101e609681590022072c096853f02b200442b387510e9201e41b693e302024f5a15ac5672812056409680110766072e36282b5124505862b3853f08a61164225415982c205641d0416182b204b4abb81e30ace1d4429f847502c21b1435d89231616072c3a5819d064a4b6a0e5c12d2aee14fc2b3847502c21b14292842912461b0c35d8b2903c6056406580110ea20e6404c92db2b4a13d43da962b0891058603c86a30765056609681e32aee14fc0ac86c50d76248c0b08b0a82b3159c3a88749002205640ce813321bd056629f85670a5204b403c841f1e9904b618d85670ea214fc09682d30396056449185290d8a01e43b7816885a714fc2b3812d019600443a882d31cf22f1c362859285a704b4147853f0ace032c3a882d30d8a1b0c2928923125e0fc42d0877306d21d2c3f48ddd25aa1cacaf3962b0c9a101a1f8c10d02590b4e096810d09ad0a3e29f8567063614044564027804e00bc72141bf9cbe00fa0c9cee7007d04b609680110636159c3a8853f037e4ecc3dc874b0d8a1494491819b032607441908fb7051e274c169864d20cd0b4e0018c7a851f4ecc18a41bf83a204b418d85670ea214fc0df8ae505a6341c39f84630b42310c2808d2f07e106fe1d986c51246066c29f85670a4a24bca04812d002206fc2cf9440837f1d442d084ff00ba192c72f412d8022159c3a8853f025a14a429281930d8a1d2486f832516e104b600885670a7e06fca0483b3125e1b14491819b0ea204b20dfc45f051e1a8c0e881bf1df90a3e00885670ea214fc75980790d8a24bc491819b025b0c5448d85a109fe00fc32886aa8023074c318812d0ace1d44008874b1e62280a008c5671e620042120c635007d004614795770c6204b42b3824106361d444cc8a0313fa4ecc1cd86c51246047c00880990d3a0b4477484790ca2498c5248921089a1d860c48b928023159c318831b133200441ccc3a10d450a3eabb812d058e48e2008d5770ace1d440088cf70f721d2c16380b9073100461a1957703c618c4096856706361d441b38a0306ca0a3c05c80108c63074c23a9576825b0c6c31887630ea20d042b3824106360a6c574812d0ec20d943b3828f14ce004608780108ecf20e42e84631848214fc31881488ec70d043a8909d12451d863a88cf71d8a299a179c4bb09861b3424a82f31a2d1cce1cd82d704851bd61908878840308045d946b186820642349c46112d9196e3a9933c8ba71914ae441c38c86070a2bbc5492b4915a60f691510545158e37188ca87630ec48a692308abb30ec5b794a117c10ec691883b10bf5148e2df85fa84c7098c1a345218246336a28ec361266112866d98b83078e2db2246c359180606b44ae444f86be5852100c20118e511260018315140e3af220bc53b1d59075612a8cca838307540e08e35264a027a074d4610f0e03a21e5c43302ed0e663628568859f136c26f952b007d0ab636f83cb2b4505ae71a816a84ef1b4c85f426d95463ae2135c9e5007d07c61a986890a9a13d40778f4717ae01d69de8075279225920ddc6db1a2a278c62e8469081a4422050d37b102202820bfc2211da105ae2dd86831dfe4c442fd415d81f22794672415b890e1122071c551068a01cc4b987c88147046c67d40938146024c0718c0d172607fc8918c7081c7028c049953101c6448c5d840e381263da4051c093042630bc18a806505c6326c8a58b9281270b8c7338213140e0c54814402b81c6024c2a880390a0e10f401585710a4205c417180031cce0c5490880a28057154421f803901c60b8c04995670a0e00ac29381770d8a1c843a487452366000c18a8e67014741847bd900d1f7605fc7f6402b9c5e154421e841b087e038c04995670072050c099812d0a46027c156802b00f2437c6198ab50e363a2c409800305c6399c18a8f7b20ae40a45038277295e2cdc0f8933a80570b8c37483e100060c540808e6720c23dec7dd900d20ca418c7de8049014600ac0c0844f22ed038e04985512ace00e41a2808500e6444c5648e8114be106c099812d0a4243ec04f90d9042e079c0f289a9058e0b143a686e907c219344e98003062a41242468db281271544ab380390352057435f86c5092605a4093815b02d6038c1a2911327ce1474291926d01260b3a0b5c5512ace1afc3a7816d148210f428e8eb282b7297c0b6815b1ac505a603c81ba81c700e448e80e282bb06a401c8551151609b40b586e50dd2196c0018db304d60e64892816902ba3e7c49180e287331b940d487510e66038c2938b75098109ae37283150dd21aec042831922264f9c32689d30e6224bc44f961282d709b42a895671516027c0d4803900f205ac38d87210e9e319c093826b010a01cc88993e711a6) (q (ReplayFast.packedGroup 6 0x6a40d581af22362d5c3a7827f03f22e040088b8d16f200fc3a786e50756038406e812700522a845648b352a6207ec5c9868905922e5c1248807103221f45a34249966a0bc45bc8011171a13a4093894f1296212c42a90f903660ee42ab8e3d0bf645645cc8f1b0b5a0924517427f96ae00440938de90cf24a1c1a287e71e3505a60088b8d16f2049c01f8b8100522a840908b8709d21b443a7827f05660d249d981690aa62d5c4a29347231d0ace00887ef05e20a5e51f8b5684ff2de401f8121170e00445c68127170200a455084e912a207e413f88151032211443890a3128a528c5c9855308d21a24a6e8e2f158109fe0088b8d06ea0d241bb86d1024e2de43a793b302d2154c5ab89450e2221c444c867904fe4a1c1a28b34805306b406f8e7f109a206c3d887f506ee0dd49218029060504860088b8d17022de401f84e9129e252c2aa848f0fe6206425f8aa1035a037c14b915d06ee0dd4181846d08d6048419282b2897f0044093870f007e2e0424788990cf200445c68b79007e2e042aa848509d2049c25f913f172e379c5c990a31366210c89088da897f2144429885910de4e92247c011171a2de42aa848509d2049c425885d10e2428caba8b9315421a249d24475a6d224da104c5512abe05d2008cb81002208245ce8003044601145c9868315422d1c7c68b79069e07e489193d1097e139c01f43b3876639da228c6bf08a1113e36e94fe879b0f34227444d8aa23ad2078c54f01e1112e2a489aa85c3026c17044498daa1f92167c759059d10a6299922c819303243da4187830e26fa065c7870195101e3c385c087e3150c3df43cb833a2f8a1d9c6971cd1004e09380128743384caa741178066045a1aed5671e4d0d6e3ac91ea864f14ec85442e1813a1742167c0871a1d08265c086e505c22d5c280802b170e2d1c4a88209023e0b3c5bc8547134622b4974856b064e14044a88547115a154c5a386e300562e1c2458e6105de088c55085350e1e1fac3fa91210ed6520c206835b0c862e4c2d888e717310d6e28089510a8e22b42b589a300562e1c24586e505c22d5c3aa870f172e4d942d98b9317321a0c1278cbe859f2d1c371870f04462a842dc88cb01be1fcc425938b059e137c5c9803f0b5e4d6c5cb420980562e1c24582e116ae14041118aa10a6a2d1c4a8820916f216e43f591210a22154c2a488ac8413122c37285010a8e268c456820925d2154c2b5851110b64454193c93701b256c408a86cd03a2027c069836906710b862808223154200ac5c38535168e00445b2895102460d2caec8803222a56145bc8b810a8e122c4158553115909de06f848702463e3c1ad86188447088c115c1c72205088e0158b870ea200fc1118b9d1f3608ac5bc853309da1bc44548b810fda21148518b930bbe52b40fc918f16ad08ae0088223173a3e6c01f802b170e1d445c0848b09ce1bc445488a70fda08ac3468689012508ae7588fc316ae0b84049422394a6071c2a58011062a1b4411591ed04461fb45a38937129a140406c8509079508ae11188010fda2d1c0088b65068a0cfc59a8b5728064e84a008b93155a2e62111c011062a2e040158b870dca1b444289385038e163431685530ad6088c0a38bab16f214cc881803f0a7a06cc5cb86432cae09da111c1c70ea247840158b870022088c366822b16f214cc2a583150da20cfc8f6858d0aa61b949c2862d129a071c4288b81007e0f2c0d9832b172e190c8ca827791022e4a111c33f00220c542c6856d129a2544372875111b20ca2008c75903a6004418985490a02203c2d24011973a00445bc8223069e1d82111c9e5007e2e0427381f923a100465c08011173a0d7424282231542037c29d8b4705de16e41898501259e1fcc3fa870b172e212c9b284b31726137c19342238022176c5ce4011970200445508ac5109a1fd42dc8b468023127c85e8f9b0a96088c08d86ed1152211442c854b039a0d0c0088b8712a6154c310422384ee0d743ac8223173a06245c986d30d062abc7b88aa115ba2d5a111c6550eb2231447593ff15422d5cac287eb109e14040e992cf13ca2e042d28b97044600fa13bc5490742152413b86790da6431c78d85bd15421d647b88b570e2e00445c38b810246122c97781f9186a463c2068a930fd50e865c98679031226cc9dc8b9c8733541c5a3435d8e1e00445c343278c9200fa192c53904fa09fca4d431b85c64192170d18f2b2607e42d692ee85a7234c09d42b59b4231aa0adc84510b2056a147c6952026089c12b85788447154c0d941e3810a27ca0e5c3210c0d05ae34a86e9101a05aa0c7c685220a02cc52f416986ba063c217832682c35034a508daf012a305a0acca2b1c520564a4f8cf482b31c3c388870d1b2a32e41228db4825b41aca918a808197153424740799dea1c0c781406380c64e5a015c5670ea201e41118011000601e43c686a10ace1d449579325063600ac491819d025900ae1478011005601e43c685670ea24abc99286e9063614fc35f81590196569484e96051f2e55dc86f819d0a5210ac3c540cb80f21e3435085670ea24abc992831b0a7e032ca15812d865204b2065c6bf019600442b3875100f24abc3c693250dd20c6c29f83471f2e55dc86f8427257d056635f80cb00560a3c03c878d0d42159c3a892af1f26004418d853f0222) (ReplayFast.packedGroup 6 0x4ad471941b3a6f2011c02580490626140c27d81b3145a27dc50984851a1227047198803100e211c3d784b11ca6292c09a88fe8367011c189875726f2140c27d878b10be20247198d090f16216c4298847137226f44da84870aaa12c40d989c30b9a29f23c5c04b009e499c8448a0c8f132a3c3c488910a864ffa3c4c7570da21e244e58e3305e2200c88a878b144a150492689712972253a3c5c04b009222447199167100e244c3d78e528f131e24025804d14c6244c4e58a870a723aa433e898712e11e263ab86d106861e1644892868577277401589e0849b0aeca00415182a2215c126476f88f23b6a3b3c54302911d8e0398ab51d051aae00386aa8ec3367c1108c688e1729cc90a83348db746fc15546ab80324e0431a4697804628847a84217a8b2085a31ac729042e0aa2318ccf51b4e490c59046218e3e1c8493641fd8b5e18cc0fe460194860214a6045df83723a422edc1990f8d0fbe1f7803e8b83170490143e987d200fa2e8c6d10dca2f522e0c4612416191c45045a1811247022cfc1ff0406303206dc70f01b5163636f86e31685159e49e94028a3b0d2425f4237921a08dc97c44e78be6193a22ed1c50a3911261018566872f0e5c0bf437d89be00fa062c37d01890e9e3008edc872f571c46b839683f7037c56541f193e2349a051c4db03f6028c00183a709ce11740f8868d08911176aff924a874f07ec26d80a300060e9c19d802b18c20d048cf845d2bfe35bc57f8d5d16fe325c5f981ff2409117600183a70682028c0fd84db03e307c410943a7814607ec001811b060a342c26d8f47280a1bac9018c370ca6225a0f8cbd7028e01d20e8c1d108fa256a051c58d09c235541d381fb0b1a138422e81f10cf6028a1d3c1fb0b1a138422e83a703e235342cf80a28b1b0e9c2c68c611add163600183a70b4216341d381f102363184a0c8c4e8b4319ec0ae459f8cf64ae22c9c11b117516360fd870f0e1a00ac2c9445d805653ca1d3c1fb0082136c3a8802b0a9211e48f095530d1247242d090c908ba425c59641fba12631840fd84e5074e366438686db0b1a07c494b43a789b657fc0fc81fb09ca327c63440758a9a3d1c1a9868901de4b5403a41fb8b1a07c408d81fb189a0e9c6b441fb8b1a07c426d811b09de342c2cf95971b0207ea2cfc58d18c207c408d8c4f074e35ba2c6cc6109b6167c2728d770b1a35c22cfcc6109b6046c6348a7b224603640fc95ff2bfa2b6a2c6c67d17ae2fda2b3c1ff17e507ee0fd95fe83e316342b3814703e116362c680408b27357c2708d3c83e301142c985670b3e17042e881f115fd17462e0853503e235722e0cacf15e1167e2c9856709c2167c29a8d3f0a6a07c46c4459f95f207c458b459389b6163496a80408b1b159c4f280028acf159c5fd84db25aa049a2b3c4db0a5e52340934557a32632a229fc61b24065022288c2c716c1142611c8ec089d3463c65444d7975a06245d944c3825e1724a0f81370d0a29cc39c8670853b0a740b7948e897f0bbc45e8936894b1b9c4c5448f927223e20c8c3450321083e36e91151156500410786ee88db16bca0682030c66250a235c53b0773037c1ccc2030606447c25287f28567080c06e429786821a4213fd33b01b908262a59116835f13f4a9540dd82d203720d5c0f726f203220b4c0f7288a032207bcb9d168e00a6124802901b229ec0228d15172503761248168802300a406c80dd005203640088b8d0fe6212c07b81ab16f103de36a92d7019309245508011171a14e401480d916ca06b413f8679052e03dc78d8a59067a06bc78b8157023e016410487ed102a0ddc1ba82d706920aac8ce8037041a000c064881f09f62e720d7c02901b21eb488a80dc81ef09fc389824916ca00445c68aa1035a14e401480d912a203dc6df81af166a26cc9998b9302ae4bbc90687ac835f0a5c0088b8d04922a845b281ad0a7200a406c833d048a32541768b4705fe475c3f982d70f5e503cb0f40f7852e092401480f7035e0cf464a80c90bf106be13f8249005252ec4d981ae81ef00445c6802901b209245bc80f7173a1b4414b827f0cf209144d98b930b7a58ac372926a852f09245b28011171a2a840d6802901b22d5c8c987ed102a0dd41a58b4684ff00445c68249154214e401480d904fe4bb45ab427f80222e341248aa10052036429c827f17321c341cc427f84922a8401480d900222e345b281ad0a7252240ab80591e2e047c13f8b35067a097495990d3066a0bb40fc945684ff00a41248b6500b200445c68aa1035a14e406c93330e1e297c5c3424980222e3401480d9049203b45bc8b5707562e02124c011049228fc5ce4249805203640088b8d01ee03b45bc42098052036406e41fb83f222ea090cfe3012500a6014854d02422e7401484fb098504865a3802900ca2e4c7f181f91a2a448a014c01100522e746988121168e000c9e881f900ca06be71e8b9282432de40088029173a2e347dc8aa1031204d45c9402980522de4008952d17262d1c0d78aa102420a5a0d7c011171a037c2dc87f3109606ae73f8b80824300440938ac9136654c46f4402996f200445c68b8100522a8406f812082d32a845bc80df170200445c681219cfe21343fa80dd926e2d1a014c02916ca0d0c0e28313041100a65bc8b8100222e34368812702422e1c0148aa102d2))) (q (ReplayFast.packedGroup 6 0x5ba0a9c1f302da16f402381e302a507ce11181f303f208c40fa823983f21f6c0b180af0dd60124026828505b203da118c7db02c601240268961050a0b6449542238fb6058c0248a7504462584145892a844729d43ed8049009a375c0fac04f00962164933896710021eac0b680491c66394c4ac871511b907ce71e816c836750044ab416d815e058c1b7800282cb080c07b4163815e27a40b280af02c63e6c68a86ee82c727a40b1816c833b50044cd416f9c66270a0b6c0af02cb062453a416391521fb43d580af134e058c4b894a10051058e0258049280224dc0fc80d9010a3f8c4898e531449054e4008e330fda25e47699400815f06cc4f48153015e25c20aac4d112d1054e0a981b30191054e0ff82d902c6012c024804d050a1f743f091150f5e054c72980cd060626540b28982829f07fc06e40cd85de012402682d903fe3b92057ca8f019a013c057874f029e05540b688ff120623ec844889110be20247198e9f11d105b65478155029e02bc0d9816d148a27740a981ad0f5a1ebc88a8819131e24dc1ba80d9069213ec9d983d32ac2433479e416d836627a40a78a8f14c614d4025804f02a606b43d487af22422064412851282ab05540a780af036605b45098d4913ae1e2c42b815282db012c0248e5302da1eb44c791150b7105b6025804f00921e220aac14f024e02bc066804b009e23fc47a870f24ce216c42e911502da22620a7c0af019a05540a7816f11fe14cc47a416f8a6a14ec509414f808e2a3c37281550a5e13cc6ec85530e9e02bc36880cd029e569447485351381053e54780cd0366012c0278e330962201c06c885d2b62120c28b88ff13ba053c3ff898e82ab2a3c3a786e5015e1b44023804b009e22440b7854709e64a446ec855302aa217c28989c102ca12c20aac89102de2a3c3a786d10a8e4a4406687b1101238cc025804911d205940aa416f8096013c0b787ad0f524454890819d015e033447f8a1301be24dc4c7416f819a05bc489419da4ce14542458a0c82df289402580491ca5059606c945c815f059454781b3009601240b7819d0e9e02bc4d8833d23e6275c72980df1e8502be0b781f311222a3c3a7819d02ca1b440d9804b009e054c0d687ad0f621ebc88a8875103224dca0085b906ee0dd406c81f905ae0d249d985532aea136c96189b9067a4a44155851b0a3202bc7e941f3951e1d3c015819d02de0594025804919520cf40f987f30f5e394c8f98d4883e700ac49b85b9291635220cec02b132a2a3c3a781650da222440ce8541252225e20cec16f036625f44c1815301be1eb44238e7f131105be0668a8f0e9e059447486d11122150c948416582ca058a0b6c8e3280223ec0fc8485111e16b42ec8edf120d05965478165291612c20b2c16d0096012401581651a9105b60b681530f524604719416d8a0e2a3c06681b30096012415d88ed0a7238cc40387af1ca60554a4589d682cb20d471941639226033654781b3044628fc118804700960134372874f019a534c0b18165276650240b68feb17d22b947e68955009601342158fe90afa298a0b6c66d043505960b180cd29a608c43a786e50da2012c026816502de39347f2819d009a012c7f289550cca19a40b686b503e63f320cec04b009a2554023819d0ae210bc0b680691f9a027c16381f39fc20dc44f4419daa7a519486a416f82c608c4066816512aa06743a18441034a0d24a69874f0da215cc217928702de2fd40938971150e483c7d289ca833b0334118816302ca1d0c22081a529a6249c2b94165a9a61d3c37286d1043619b472681a51536264a0b1c0cd138e4ecc759819d06d903363a782310da203340b1816504621d3c372804b009e01347f3821b059607cc448861283e7013c025804d1fce08c40b2910b03ce3f6c0fa81f31c923f7c3a786e5043603343688743214e267c7ff816d0d6a3f4c7f782391fea099c7fe857b1275099e53e874f0dca1b44025804f17aa1c0c7fc86052001059611880cd0e9e1b94368804b009e013472681651fce3fdc724821b04ce429c72a8fdf03ce05b435a8fdb1fa63fbc11c83711249059611880cd0e9e1b440b1c16302ca224439740cd8e9e1b94368804f009201347bb8f63043603349d98e4d0a3e429c72a89ae819b1d3c3728049009e01347bb821b1ec61b44885899303e643bc7c48e4717aa03347c282e31eaa134c7bf8bb9126108c6368804f009201340398785147e08c43178f771ec64ecca048eb329220f2c00e80d50cd609ba317d4d3147e1e1403987a30f7e0d144aa862f135246bc0a080c7234e4662317c099058e230c31747bf846250223d1c231147e1e147a99408846328fc3c28073009601240268231033e06947b18f5b1ea63932118c785147e01cca9f86e50da23d8c0a092f70a3e007436785730092013c0268f77013a119423094e314fa3e2c1188f728f0b0d14368874f0f090f961f2803e8e0b4acc12e82f9066a0dac37a42238da21d5418c94350a02088c44892c884471d54024804d067e051c3df8223137226d44de84df0f461b9c0e18705138618b41de87e28f7f012c027896112b238cc403885d24ce00ac4b347a3867e26d44de804b009229f456983c71f0e058c7fd42238096013487281ff044506ce0d98a8f0f1b14049bc4789a4ce215c72941b394c61e240d98a8e8963) (q (ReplayFast.packedGroup 6 0x47546c88fc90d0a1a5476a82650d3215e203fc07f1b2a00fc096935b09fa06bc6c68d890b5e2e1c101831105ce34fc62f82d312d10b9e09681af1b124d6c6c685af09fa2e1c101831118be33344b4412d825a54b46c441fd9c3a1172096c74f025a364480f81fd09ee45247308d8d06ae18b45c38ca513b228fc5fd41fd825a364433d901f024e140c730862d27e22e1a096c2e71b1a07f465285030b5e39843168b871b8e1fc43f588870fee04b462f435785e216bc5c38dc71ac21fac36f876b05a7120c7ae41fd85ce36342d7874f0da20b4c27b8b8704060c44532941f067a2fec0fe8bfe86231c4c2ac42e78e9e191c24442d39ac2317c69f8d831f62037c51f8b08857722a43f684e880ff01fc01f82bb067606246c48753026a30dc3488b091b063ee469f42bb8312317c6c481351a2a2c241698d83057609ba169cfb9224629ec9fe8d3e8577358465281f9231e1fd44598f9b0de2138469f8479208901fe03f81d28517037caf2407f80fe329401f82f1295e363468a86d921761bbc06c88a90fda463c0fc8e3d1fc6364469f8ccd24a901fe03f81d314aa078c001407f80fe074e0328d8880ff1b4c344803f14aa52bc6c68d150db21bbc45487ed00fe0cfc47095af04be16f471e8a9503e60b9c0fc82d505fa027c176932a80ff52bc6c686d91a2a1bbc4548b0903a6530c80f936110e6360c1fc875100fd074ea578d8d0db2345437788a90fda38f40fc830303a60364afe8d3e85132ffc7b48d88850b1bbc45487ed231e2b440e98c8884df1d443698e3d25de1b2c36185bf2aa654f48984267a3e60c32122c6c72c2e4a2c37483630ea61a8c3a58c5306ad08e627f829a80970d8c025876484630e8c3054223867a46da107cb4f02fd07d6281937883a7037c2c4830280f301e478041b3871e0b8a0b2c3e7007d05861bd83670ea61ac434382df0d5629841908e590ce61b0c1fb4121840636b2057c13b1dd20552027c6e90dca36cc36b86c30d761b1c36280dd18f635ec11082ef009e0c540bf95c703da235c44f831f121a08ccb1f8e59234a026404e874b003a0084b1a8cb91b6a257c08083e106163fc482c85b31f8241a43fc84d1261d013e3728b2118f60bbc3748db301ba088436b80af06920d8c3a0830b097e32e43fc804f1eae1fb46d381610a820592057c3410ea61b943748db318f603741108d7b0d8605546ca870f091625a46d780950d1606cc6d38121015e07e46da94010b66036c3f541b383a6151c7ab89370fe21f2c2fa85fb0c5a07e439940af8dca1ba40578765164232e40b2c6e5036607e409081651b5d06ce8c787eb224236542678d7a834f037c1d58e7f184a3eac426419d8612100c01f416f8ade4a3c3a541558d761d9c01587530d7605540c480dd02de062e6388d9b1ae2303427281ff27a1055637287530dd21b5c35d8db3033a03dc0d3868f0e9606cc1098a0713a619346ff8c7b1af6305c6d7818b02aa38fa0d9c6831cd6146439741a78dd21b946d9802b0ea61aec63d8d7b182e0bbc0ff94a10fe221fc4438a17088a36bc01f86832b2e4a1cb128abe833b1ba437286d71b66305c07b8c7b1af636d411094a103161c342d987f10fd6221ca11848509a2356430795970c7243120b7c543213505b690782fc82d3365c5c5822118c5054e6d98b89056a15540a9416387220c0a0a9cc5702fe2e0a09ed18f183605fc5a641218d864bba071c7531c6a119c04f40cd8ea61d1c7b38650815f2644188407da99a385c19d8c5280ef02641b0812b0f6d01861b1874b045a196a027d4051ead013609e813b00121c2a025c36306861d4c3dd825d1bba3c7c0338335033e0c82024c63310d1011e06c80e280530c8439f81a68003000448f80af005200060b68163015e011c45495f114fa00041138971019a269a000c9cb009a058c4d3908b100644540578775008e22a436e86ef0ff2552c11e8077000201f402493dd28061f02024c04d015e058c4d3908b1006083c02388a90dba1bbc3ba87f92a9608f44a04047808e07e4024804b0bf205b2025c04703f2012c40080af1c6625e436e86ef1ef205ba023c061009e01243f6816d015e011c4f9804503390186027816d00921fb467c8060809f20043f68e33024101260b68049009e054c11182391c79013e0b681f91c7a088c024c04f009225c41038a748093013c3ed8049009a054c144867f14e9013e3ed816d0b7a4bbc0fc804e82a71fb40d94121a80225e2030c0af00ca0672027c163009201344b8941302d1012e4008e331396054c3f68163024207e418180d905fa1adc03087db009201347cf81f50096259ca098934809721643ed804b009e012402685150e2e14d414488dc83eb153426084970d9227d49d5816d0d0a1b54023833f215e084c07481f507061ce40ed41f58a9a1b5401a84af0f0202dc0d88401156907ce34284190f2619ba090c12105de05b471e80af00ca266a090c06102c602bc0a987ed06de1bac17f80d9024101860b181531166206c3f6816d008e09742e4806102da0cf4122816303e609740fc830305fa036417692b324ea2c341a483750352466416941f39c7a07e418180d90195054e400816d008e07cc0a98e33137207d40f18a1c83eb0194057415383e62164057804b009e499c0a981f500ca292a0fac16d048a2004057816f80ca) (ReplayFast.packedGroup 6 0x51491386ed1e32229a0a2c0a302362a5c94e949524ed049603593251c6a00143a983410272062409282671ede154c2b68145013e1a340719598828b062454b800f0cb20ea44e68a4d1212028c3544125868200143a9818904ce049209cd3251c6a0d8c2668991059e41ca092c189000a1a546c3811b024a267432c9418824b0d0403593250dd21d4c0e080cd07361d0c7988a60819b299c16f80cc80d738d44c6805d000a0624016814506920d8c1b38a9702720d040b7811b02d2049434f86790cb2027c53392f100d63cba0b7c6870b8d05a63a98f6f03120d040028a970dd20174375811b024a574c4c086dd05de2ac437888a70fee0c2c10e8fac827300140c4814506c62a5c016898d00ba0eec09c414582d21ba4002898d057201f43a9805d0dd20624002802d0e8e1a546c381390682046c4c686eb17da0494ae9898114f62ac470e850520322c5c0a2900282d31d4c02e86e90312001401687470d2a361c09c92af0ea6001487583410dd63874901868d2432134209cc11b292a049675284ef21ed038e9928e350dd211f419480cd8ada27f201cd17b08490016066802b0312038c002929d024a0d042b8856f0ea6150c34691f326c644946728a670de222a43f6803903f21f44155806b14c239b2092c0cd005606240734039a31e4f44610400994c21d1a002c753000a038c004874906ce087a004c4d9000b038c00287530a8605248bc86bf0d760fc429387492616298416f92f1083a3bba002c0390a86038c0c480cd195a046c01594950012149c08f8525081a04e434780051c6a314405186ed24ee22a49a08477024a200444582f51742197209cc189019a00ac0718cad02361d4c3a58f6f253a028c1a487910dda4d04add8124800b150c01580cd0312046c0718cad292a00243a9800502d10026249812723bd00162a180e306ce149c96d8139003a00240669495031200ac2a180e300b632b408d80050a2505a695787490d461b140b740e3819a00ac0c480e301cf062c5c940e3819a0cec1b1886303124a740aa94cd0ae215bc2a987530e8e039c0158a67231a4cc48db81a9039e044408585db0236028c07192c305a20dc40939055220205a2073c15517bd0336073802b0dd6033428286d30ea6150c0a481350d1252bc7b88d1504da0052066c02b01ce1b4c3a9868922ce111431684ff019a191428a8543012a005605180150a2653d447e850a8a2b1d4c19d83631ee205543a387491d4e146c60040cd89fe11143a986d30d12459c375851506760d8c4318f7102aa1d242b8851b019a073cac6450b8146314437688a90fda142c56b867d1549142e178850b297219f454f450b8146142c5558aa9277e2aca28ac0e70c5a00ac36987670dd6294417d45138146049c75242fb81460bec00ac7110e1a323caea801489ff13fc71e4507911a19443748bb689ff00ac07387530da61a248b3844503f2424c31684ff0de622a43f69401159513fe222862d0056039c0fc90930de622a43f684172631111601580e70dd6589468a86892446111227ed0770735111636987670d1200ac07385fd1c4e07e417dc2fb061f4f4482542fb824e164a073c54126de124c3699597069e462c1878f9f25aa043c08680e71f3211141b38b750b0e1d0417d44459f3e150404a849300561d4c0b783952c1e51e422240e181c23f52279c6df2269134e52d90f889a31414af544cf99461d1225bc34f0a0912c606f8474893b528497591aa89131c3c91041db867e076a233c20705cd117689486b722750d3611086df05de50043f887eb110e1fdc1a64037806e52a21e5c49510cd0c261e58308888b1a2421f44398b7a1b3c642849c885f04eca1e804c88571b4c7a740018002540a1fbc0010b69060e00081828103000404043e18ad6034a1e5c10f1dcd0e4629a91812242048c65d9272871f07fca40430181be4da4180437ba6f638f4a3a43718c9a07d432743578b9a1c7416442e78cfe4b12169c6e5032e15b42d18703270909361168a4e841f16e406f9288825b017c6c48b8718be04b466c83130bd6083c6c6412d825a34fc62f82ef00be36245c3807f049a14046c18d611f62037c58482d317fe0b9c5c78d8d069610e412f8ca485cf18e411442d39a7e317c6c18d611f62037c169424d98be017c6c4874f0dca1b4473081c30c5a36345c386e104420b6c5ff82e70e5a0934652835716124d9c06f851d062d0d5e02f80851b1109363458a1b0ff21fec3f68801102e0932173c68b222e4a445848ca501be0d2c25f412d98be017c6c48a550e9e1b94368807f07c623dc27d8cd92a6e070c5c3862d1b1a2d3c370822105b62ffc3458d610cae0f1c82784e31b06151c9488ca5069612fc82680d9178256c467590fd092e322a02fc74f0dca1b4403f812d1a7e0ef402f871707f2049c564879f17fe329410384090c5a4e1202fc2e706ae360c03f812d1a7e0ef41b785cf0e9e1b9436883e318be27fc3168b870c9e0ee48ea8b091b221a143cf869500be175a1abc07f06ae18fc06e4357825a34fc03f83bd06ae243c5ff8ac916120d861dc80dc86af0ef435687130bc90b9e173812d00fe34fc5ff83bd289227e444187f52aa90b9e096807f1a7e33641de937918be136c17780dd040612dc169cac9161104b627d8a550b9e01fc1f193791cc218b462f8b870c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x136c68a80af8de622a43f680ae817f01dc00287531c3a01340008749019a15cc0d18115011a1d1c00a868b0da64dec05f8491148e14f4b078aec817f000416f8077002a013436985bd1c7a3d949358df1004645ec9034077809a1b0c68a92ef03f21b5c00a8076804f028c01386f2815f07e40b68015809a1d4c0008341000a0d8c4c8804b002a1b1c36182452c2e39ec7628eaf25de0a5421b4015809a00041b1875306821a2c00294cd1c3a385c8b590ed2662067c18b83351be2291c4494001809a0004977804d0b76001409a80af00020d3c05f811b0d121bac00a826f272503567dc8c18800302bc026813500021b4c06a8353006e12e403a40d5a29a07e405f80af02360134344813500021b4c00285ed042200d49de854905f502fe057804d026a000436980050ea60cec1b194cd29b20e843a340af815e01349c08ac306c60004002875303fa385a057c04d1c7a01342de816b01ce07e46288077a2fa05b2030c96f1799016e93185ed147a0a0a000c001009a1a2437486c30dd617d44f2865080531bb4013c8a90fda05b2000c07700c2013402d86830dd21b5c36186d30b9e001437587531c7a498c0fc8c35199e103449786070d1e039c0148efd020203543978691015e10b4a5d80b52b920454537850709b60f8c376807f115222bc38787ed108a216444384e9211235d42ae93c1090e0a649338027017e0fdc44d860d0c1607841d1800081ab013402d8e3d24c600a408080610d8a035409287fd29760452092c04d0dd2016c71e81f900ee001466786070e7e1b0c8a680e70dae136c37688a90fda13a4457888710b2211406a872d24c600a40808efd0d3a1a3c3418c35125e10349c086c50da6173c3758a6f024a06cc087813b017600d401195c9267e076428383e300fe42246ba855d27820a6493380bf005e0fdc11880008277288c45a84070a0904961ca80b9016210fa06ac04d00b638f40028077199e41dc3034029809a016c0028e3d00ee333c303907700b6013400280771c7a333c30391c5015e021c36180e70e7a1cfc0309263027e4e041ca80290212040c06a40e78c5a518206ac72d0d8a12f434186c30dd238f461a840d24c604fc0fc86d70dd603541f1807f179625bc84986ed0f3a22a43f6885909d2422458040d58d06340c2838f44815f1cfc026875309f901de030804d00b61b1c3a9833b06c639ec71e9263141602ba030c1350099016e05186d700b6018403b926e80b7028c08d86c3009a016c97780d92b2901de05186c3009a19e493c830e80c3001480f405b8d8a14bc2608126809b00143a9804d0686062402d80610132026c1b381b90aa201dc54b80d50d761ba489288c70cf2046c05186a3028a1d2c06c819f02e903560c4804d00c206e43a9855100ee0d9c0638005152e0d0c04d8087011a016c4fe819f02ea036406a88c70236028ca4a814481ab013403081b90aa20d0c043808d013627f40cf817501b206243a98077253a016c36a8ce5024a1bc2063cec70632067c35d874880c301340e2804d000a0d0c02d8061018e097c2a880e7027605d40a080d50c0606246c38127023652548ef413b809a0364076800500b601840638189024e361c08d94950cc204ea0a2cea51faa51c209dc127292a4b42073c1771f5e05ea063c05b009a0d0c00287530aa2231c34290b10d76450407181c9221e01a407d80c71c2e245a071c7530642103c587406ba1ce160a030c04d038a0184026875300d63a4453380cd0d760c62066c74908ca1d1a030c04d038a0134039806080d70d0c0298019000e014431a817680c301341b180050f29016e0268343000a1d4c49681cd00b601ac0308ae90ad6299c32d847107350186026892d00b60a6c2c7806b000a1d4c0e6806100e63a6a035c1cd0a9624b43a9808701360d9c2ef90e30472033435d879680b70134496800501c6016c1b28363065228a4574806921fd016e375804d01c601ac2a58343000a1d4c3a3874b19ee4ddc36391250ad619344f2805d07be016c04482c1079a197c514405b99ee24b4194805b05c9038e3a98367238a177a035c753039a0d0c071892d06522ba42b58743013e016e034835a809b06243a9800500b60134035813b0cee31b437580e713a657f437780d9024b4f3c45440e781ce04ec0c4815d024a399457d40e780d61bac3a9800500b6013409d867713a606241a091f302ba039a09dc9e500b501ae08d805b031201ac051816880d7028c0359495024b001402d83e300fe1c3c0c4929d005a49ba035c7530146046c1a0806a81cf0624092404d828a0d8c19d805b000a039ca6c816f009a04ec00e826913ca4a2a0b7c14501ce53641b1833b0ea6282a0b4c3050249039e0a2818906c6264456180e6828b1d4c19d8363236e046c051806b831247cc092405b831201ac1a0875323e603e40358753068247cc0c4805b0dd61db4092cb17082e353a071c2c7230501ae0c4805d0dd62dac60682ef1ae2268406e405b824a01ac71a8005028a1a5402d833b06c6133488c856d085d016e0028189028a1a546c3811b024a5254347806b00b6038c0b78169283230820b7c11b283231da0b4c11b04964a0c35380a324ed038e375941909ad016e02d800503120c340719044828b062409286e9131a00143a98f6f0e8e0d241b18fad253a0eec10e811b0146) (q (ReplayFast.packedGroup 6 0x34d2038c13d0ea22dc40008029068e0014127844b120a15241b58323013e0ca430387431f2901ae00080290ea22dc41a3802b000a38f454c92b122c501862a49566805300a4022802b009f0c3490440298052345409e8e3d03f2448a014c001027a309c71e81f900521fd44598c750dd657c407b4029a702463c18181e32bbd0016027806b000a1d4436b86c30d7601c45b980d700c2507c05f8aad00510386aa5887d023a1e9a014cd15005102fe26d92bd0ede4bbc84b8a9880c302fc06b804f0d0a00142a4807100d61ba436180e109b64af4977806115310386002802b00d601c406b804f01c22ab49e840e1987a07ec95240bf800a035c027890500e201ac3a8802b0dae1b0c10481e31c7a039c0fc8f49050a448c95e8533017e4a9206bc6bb000a013c03880010caa01ac3a8802b0dae0384138831901ae01147b68a97024a13840aa8cd7185212c456f415589c2011497a8f8d24de229c5638ad50d021fdc3d387cf04a6552a092c045189e33440928afe81c31aec002804f00e20004035875100561ba436b806501c235745f98c4f20f63344387815515fe037c5f78a7a82ab507c0e38c9723c203e49378145a7a2050613c87a681c31aec002802b0ea201ac027807100ca138447e80e10e1e2a5ca0f8b0681c301c40328c7100e201ac27086bb000a013c36b86e900561d44032814125ea22cc40d88a70fee22a4400865527a203840aa941f028a1e9c43e834b2a960adc60491270f790556035807109c20014372802b00ca3db4ae64145994214cc5da928482831384000875100562f2466b8c2905de11d406f8adf038e478402e89a116bd049664b80df0f3501c6038804f000a1b0c8e4812528c24bbc54c9097237a301439e92f8824b01c402786e90dca57e2027c6e5027a1ba46d9804f024a001401594e1274601ac3a886d70d7615240a083190d1a4a4425195af2c0a037c0a292a718ee309433d92ec828b31cc6b985631b15050637286e9000a00ac09e93a3009e36cc09294e11b5e31ec6bd8a9d182d04f60008002809f001401586e50dd236cca708db50b661b94002802b0dd236cc9d18c7b28461fac0278c1729422e72027c7510412013a07ac3c711a901ae372806b1ab1025619f859480d7000403580030d86039c5569123188d01ae002802b0dca1ba40358db3274631246a8807716f501ae0008003000a1d4436186bb0a9224140328b7300d6136c07c89a323c211fc20781c70642027c97c825704c501ae00080650006310466486d70de24f447ea88a91166200440d806b191a035c637406bab420d2c43e8af704322f9a002c09501ea01946a78095000a000c03580f50dae1bc445487ed188e2ab4a00413b890a35c207ac09500ca0014001806b0dca1b5c34280f5090e04ec37888a91162216443881271b3635c441195cc8277049c035809500ca03d4243800500061a1436b86c30de222a445887ed108a216443884b301be04ec09f8acb1046315207ac00500061a1407a86c3027a317c442813f8fda49e4a00413d800a000c07a8d8882771b9404a800500061a1437486c30d761b1c9c095c90bf6194444681f9062a3b442748933283e4cac47087310d49035e36186c701ad04962d785b31b5903d636186c523121cf495640d7a4ea1cfc93f40af98f235e45348fb0812b1b946ac80710dca1ba46d9806b024e1b5c6d380dd18f635ec1778485012a02bc6da870d0b66210435c884b0fea12cca508f57010a305a057c6e51af631ec54880dd0dd236cc36385f702fe0c541b18e7b0676012c0aa811f1b2a305c8d89157294102563728c7b0dd236cc06e8d7b1b4e1b5c65c81a7164202542fb817f026a0c5204ac711090a0bbc6da8601147501c603886e51b5d01c603886e5173a1b943748db300ee4e8c3578633040616bc3618095090a47541a68d570d1e462204ac6e51af501de4b4871308d901c63728c7a80d71b94b12404d84c21f12013ccb91e422c82000c04d000202542a48005809a00043698071004e0b7c0028df102c2028c02686d300e2009c00082df000a37c40b0811b015d00562f8842a800b01340008015004e01dc3a980052686314403883670d160d041548a6705c21a4c37593930806136c1f1807f052e3de437988a90fda211403580d90aae57d44cb8a7b183101ae02680011ef201c403b8015004e0d9c34583410552299c17086930ea6001437593930806136c37988a70fee22a414b934306fe31441f1807f1c7a2a0c76f85ad070a0d2408980f5241e113c44d8487188d009e0388015009a00041a0802706f61f42013c0010682013434588ef00e20d9c03b87530da60014375806b004e16f4071857f08f6109c77195c8804f005408d81f9004d02fe7eb95de80d7013468a80770ea6001400a8071070206a4000804d041a07e41a0868b0ad20d9c1b280950a5e1bac06b812528ea0a9c4f78431052e1a4c05f806b080902fe2828aec80d70f8c322807f18a21bcc03580bf115215543f6813d1ae9049606b81f90002001400a8d7f18a200a206bc071009a00041a0868b11de0d9c051804d0b7a01dc00281cf01c501c603b80010ea60d0400280711c3a0e6a05fd17d09d101ae03582bb0de501c605f804d0ea6000404a8077000a38744b5810f0e9203342b981a3002a4dec0928edf00e216fc06b4125809a) (ReplayFast.packedGroup 6 0x19c407180c702320b5c36986d10daa35ec5b58d591b6a080c37182ef090a1c342d882430f961eca071c6d101ed03860708a3300121b4c1b840e19b9e28cc4f280090da21b5407083ff2c4a377a070c00914660dfc2ff80e101c6039c2008dde81cf100c0848ddb1b8629bc6ea8dd11b92110c15e8183105a39046e940e38da21b54b1240e18d761c6c07091a7013a07c2070c38d1b9d02c636986d10daa2f4c53c820319ca35ca004c0b1001202e420240d58c4e274a004c11d001203e406380b10e4a1af435d80e1013603a406a80e70816038a070c0e10d7a1c8ca498a6702fa0dbc35d871b14c21f0c3a48e15046a067c0d18120801303e406380b107c61af435d87270e3604740708e1b04e204945338009037a17fc313822f03da00840ec8e0714c21d242b88e15033e10946f98e1f04a2157c1e74125818e038416e80b1024a08d434f9432824b031c07082dd0162386c39286bd0d761c6c36886271c0636cc3048e57019a310c6768e2b0e860ad41708df6823b02c436986d113a650cc34f80b10da21b4c4e986bb0d7a189c07c80c7023a1b546ac83e30d821c9c38d8a67232e07b45308ed90e9215c403f8cb904ee1f2409240b18e4602c436986d11bc6171c4e94119818e1b443698dae818f1b5401440b18daa00a408c80b10d761a4a058c1190162047416e83e30d761b04393871b0da21b5404f81bd0012356453089fd1db215c465c807f04ee031c092c6d1164104866f68df31c061e0c15e839c80131aec38d84910011047636986bd0d761b448e291cd05ca03845b189d281631b4c368808b017202c416f80e113a60f5439192e082331c8c5d280f9017202c408c83ad25c104663928723087503e65d291af0d761c6c04f82c51889035604d808b013a1af4391822d01a903a635e87232595039e35e86bb0d821afc210904081c31b4c3688b3c81af1b444e940d595ce19ba057c5ff072d029689193fd14f5018632880e880bf1a1c147405d80be35542e7806100ba02949bc84db077a049c057863f153e4aa45a240af877a0d8458e40a58b9e01741de80291b4a2c7c7a08b9b02423caa030c02900c236946aa802914d235e48f7816280c307d402fcd5500be00a46da405f963a017c3168e6109b6173c030805d077a4aa463b40618ac2017e02f85cf0052290c02f87130b9e3884ae88da313d606b440a886d06ea0d246bb93b309ba57da02fc02900be02bc6d2405f8e9e1b4409380610fe21fd443f87190e1e1ab4388805f0bce080ca0a80a516a9018603080df0715018649b830304062d12014c0290279010619e88d9062d00a6020802901ae013c0708e3d03f201840738ca927a2035455c40e78052035c07080611c7a07e49e882f12532496a030ce3d03f20182070c5bd0d0617d431693810b7a013c97789f303f2035c62886ef11521fb4369800524c60bf413682ed0871035e0028041027a1a5477f8e6b017f174c3bb40418052013c093804519ca010204ac05500ae4892038c2f72ca901be03785510d0a04ac097813300a60cfc25790d9087a16743b983210ef20da435286cb1f8d01b62a88685025e014c19f84c304ca0cbc4788022809f00a40278067067e04f400086eb01260b8c36993812b92223416a8715201601b4097812b00e2130c8dd891080e31544341844d13da01bca6e90d908320d74938406d827a1c5400086eb01260cfc036862113d901b600086eb012604f4035c5bd03d24bba033c13d00021bac67c82270c9a27541a8405b867e0144033806d0e0a04bc09586f4809f013c09e80050d0a107c098805b031e01ac33786730d921b2c35e8055134a0afa035c56f0ae21a7404f8e0500a64dfa02dc54522f216dc331818f0641013e027808500b501865be8ba70dde22a43f684e909d6463c648405b80ca0004674806500b60184454909118e1018604a804f0052019402d81270002018440b88ab212201c469c406180ca049c0358060812b013c014806500b6000409386f3115222cc40d806119d201ae035807182b6316a035c7ed17b101863f6806519922f64620405b80520194672404f8dd60004049813d1c7a001436985bd00b500a60008029009e01843a8854b027a064461391170dd608ac3258a1880c31d442a5813d0002309c88b86eb04561db2027c02900c201ac000802b00fe3e6c09e865518be0a2469f8cd917fe448ca0585cf009e13b410281ff1152229c4598ca510021fdc40d80e080d700ac03f83e3027a000431682410c7636246c6804f19890186387813d00560014030806b0a6601c436985bd00b638f2038c0711f3600040328caf181a31c495c8ce923420504891407180d6000409e862d198a01c4452806517de4db460692b919d205149424071827a00ac00286d30b7a016c7bc406b800200a46648c91188e2fac1a5944b04910186387813d0052013c035853300ca00a409e804f00d61d44002824f067e4a74038867900c202546b886c10d7a40b499581c701b204649278069064101c6014928524de28dc26d80f9038e2402035c0651a9d013e3698683012900a6022802b0052013a020c6eb2b9900a609e875116e20004014834700d6001412785bd0d0a24142a4802b1f3601c43a485530ada010419486f1115202fc09f8c5e817f010437888a910b20fe434280bf081a10d205fc4292906))) (q (ReplayFast.packedGroup 6 0x1fac890850f0aa63f2a03ed4bd2bfa03bc0138965081a00cc2a684f909761b2424180d90146565c022807525de35ec0fc8b2106061fac8908391211232a2032c007004e153427c84bb0d9257f407780a3297a00ccacb83470e5e0194a57807525de17dc18a91bb1da2181c0a9873700f901960498027800e1534ab385ab2bfa036405194bd0066565c022937b21d200f458980270182019461286e31939030656686e316050196091806518ae31ac6168555035a0542032c6e3289e3352013c0072b2e011401994bd014657f406c854d2ace16ac9bd90e9007a019458984f90976120c3878027184a06d49538cb70b5e096c8098db2804f565c0228033297a028cafe80d90b564dec01e80651626153427c84bb09060bc4387912905fe1facac985d92c6a009a032cb1919ba1664658403d80ca00f494e8c2118c6313c27289968147252436480e2806752f4019407f80ca028c08d802d1d4901f618a8e67063500ce2a680c100fa0004032813d0d0a559c01981e300fd00ce2a680c100fa04f4342956700661c8405885aa8067030403e813d09f21a142a684bb0d8a1b34127803311a20d741b587470e9219b42d483388067153425d84970d9227d4342956700663adc1c1869517990306003854d09e258ec1828b730ea22a6419e811680fb01f4acb80450e1e153458980c10d0a559c27c95fd05e63f2406c833b067a02b434a80c901ce31ca064cdb30bee0c5406480dc8183565c589807d008a1c3c2a684f92bfa12ec7a3807501b21b3463980c101cf251ca83407dab2e15342e784f92bfa12ec7a386c50d921b3406080e300fa024a071c305012a0132064c17f18f5030e9c0863c800704f400186890dd602a6283840680eb2f5c03a408191be1154a654067807e442486b830880771f5c466400f8a860112001c065000233a463880010006195401f803d0dba050c064800f00ce0d2c56d86f10f4e2e7c9da88a9114e22cc01d818110021fdc40d89772a960dcc06182b103be094c05487d30faa46148b28799030e03f404083c522d1019e0078001007a32bc0338c0c801f000400740c9800200f40a3802880ff00f4638404f82461862022c12d01ce038c6ca80c918be011403f804f0c820292073c1d31b29038e0008d9481ab0ef401f4045825a317c0228b091b2a035401e40d7800e15da063c0051bd5011606380d71b2a01146c440d7818e365462f8b0901ab345417780a5051634fa063d3790a02031c06a8d6118be010c58440d5a88a34fa063d445024e07d401f8b0518b235241078d5a8163172c00e826505ee01c476693d8815b172c00e800b2c420e0c1a3404d89ea3f242e5801d001615243428751134607442078321009a027a01ec0ad0bfe1bac32680451ae200a4056803d14f60364afe80290dd602b401e8a7b01b24eac2ff803f07ba0f1c18a9070815b000c34280ad0c5a000c2e389d4815b01146d480030d0a29ec06c86eb00521ba4afe865308b5003e375800e807b17fc4ea402588c647da004cd4f01be2c5a003c6d101ee001c06a85ff0162002436986bd0da21b5439180e703f2031c6db8dc91b9e372c01e80d71bc6194c6e980251baa186c1ff86711bbe028c6ac8a43095a12a49b940259bb602b41e184431c82100c413810902220abc6de81811b85001e0038dcd001203a48de80e303ce494c01286d3042609c406a80b10da2376c6e48db91ba6035c91e8de30efe1dec329883f1baa0f8c223861b1bc903a605886d101ee039e063855b1b89035636986d101a902c636986d10162035632689d31bc502c605880d481c3167c06e40b18162187c6f140d5818e02c42ff80090da61b446f1861d0ca637946ed83e31baa374c7208827107a111a063c0071b9902c60038dcd000e1b4c393872301ba08fc07c8dc48013001c00480b1018e37346ef8dc501c208fc36986d10daa29da063c0b10da61b444e48009000e1c9c39183fb018e03540f682a281c337142f08dd281ab002436986d10daa00a45038dc4818f02c431686d30d7a1aec36880d48163031c05884011bc502c60638479001237140588dde818f1b4c3688214801f09c40494009820a00241a480c7001e18b46e780070da61af435d87270e361b444e98623062a0e6c05b80e68013001c36987270e4603e46e780e10011035e003823d1b9900266e880e901b2031c007862d00121af435d80d70c4e188c1fd908281d3031c36986d113a6001c6e68dcf0012031c07483fb023236ec08581030d7a1aec31686230bfe1c9438d86d10daa377c6e4823d01fe1d0c2d2962481ff370c6e48dbd000e1c9c38d86d10daa37441cd8aa7060e03fc66484e1185904663698a6b1b7503a631680e881af031c36980d6818f002406383fd1bc5041600386d30e4e1c8c07cc1e503da3e8c10940e98d7a1aeca1990a50c4d039e0de8f6681c31b4c4698105000e1c9c38d86d1062a06841cd40c780120f8c6e786d30da237546e98de307461004469864d1bbe17fc0638dbd020636ec51c84c7112a3782063c6d311a6084c00387270daa1c8c2658a3907a236ec41492570f6a438436d878f02be3702004c03f251a031c3698455098a0f62003c009000e1b4c36889c91bc5031e6f189fb1ba9002694680078012001c02a801900a2233c99b40098012038410e8a330c5a1af439181ed0992) (q (ReplayFast.packedGroup 6 0xc5214195800643420c8c0031521063e0018d7a831b000c67a418b80062c820c4c0031b69061e0018da68307000c65c418180062d620bfc003166d05f60018d5882f7000c1da94ad1b5d05be001860082db000c63d41698006305a0b3c6890a45058671780448053124c0224003800600a20afcc1105b233ba0adc2d9185503fe2a480fe82ab194c1d9413f9e722be2001c001000504a6328840681e33e7c02240a58a9a2324346833d0f9209640788e83014a02e43b140f5825607544d440d38686154409f40a789be09aa051c0a32666526a051c7170502490c3d687af222a2064181832506ed019643987191bd22054404887c80b7446c022403580b6434a012c06f02a9006e346854901450036280800c80232d6c0d5400d804a398401a83fd129a004445f86e50eaa129453680210036003443d82d3003e04040798115125e50dc21b403981be2faa01aca05004b00947309379002200fc01a8039276639342b6921f268a2f940b4838700ca193c350832900aa029c33340658056011401c93790022398401a8e4d243e00fc5f283871776122c012934502d21a3c1e9862d0e1e1d540e18e3d0b1a1a8c04780d316462ccc59882ef01e900e601c80351cc200443aa806502521d0c30d85a50c9e1ca41d8412988aa1b94a0491fb029215b400d83690651019601a88bf072600fc012806503da05ba032c03f006a398445f8393004a019406983870c5a4de40088755035605a45a78ed50386326c60991d51761034e1c380250dca034c0598549115a05ec053c129014e09cc77983e71dd904a676082731dd5034e1c380d31d8209f472140d3814e09f472583e71c89029e76183e71d91019600c915f02d204a43334039806a00fc0128e61117e00443728197016e4c6c2cb87b928124d14575816e806b398445f86e505a630e44a6819d0ad605b40a48be50036007c726815f02020da48a940258022084c0128167033900960088e61042617cc0928e610022084c8a680250be63e4439688ad0ada15ac015847d277a034c0e540258022084c0d78755038600ac372803502b6195c0ce80b323920a748b88a3c80231d5400880250a920192012c0250022140473080a71c9a50248a88039098a05b40b0965708f2193a0b0c0a72812004401c84c5005643540539409004a162c9234039804a029ca04858b0ad6004401586e50eaa1a2c9be80c10526181c01c40a7804a00ac3aa80a70b161d0c0b0868b018205f49c0847d177905f622c86e5007300e421e4161814e00942b685011cc200449ab81610c9e11f47b3416188f20092053c501014e1d543be40a78a02009422c80110eaa065c2cb859b016e3acc45693570386029a012c1610a0200447308167098a05b4012940882db1d542e041678eaa070c0d7865682c314040ce40118a0200440b380b9016a05820b3c0110a2214049bc82e880231b942e180110542059c0b6817b0a0237620bdc02b0ada0f820b7c169035505b6008847d2c4d00462a4801081a7027c5088bc4802314042e1802b0dca22b42b6856b02da022406987c90b8600ac37288ad0ada15ac0b6808901a61d540b78011007e1f443958755094a11e45e6416f867a4d9a0b6c9ef013e02cc49f40118b861b941f188ad0ad605247309379175600440b4c3a70c6e43f45d483e70a11059e394819482c31d5476d415fa81215ac32b853f0c3e11445384047a31e464c0fc804680c30004030415d80560112003c00711e100e60038038806f001c01b415b800e52a2036c00700d9055600384c282a7001c0c84151800e0c7a0a4c0070a790516003905a8283001c695413f800e231a09ec0070b2900c600380308263001c8f2412f800e431a096c0070f3d049600395ae8243001c0a4411d800e204a08dc007283d0466003900a822f001cad24109800e56fa082c007262d03fe00392b681fb001c30a40f9800e47b2077c007138903a60038ea081cf001c18c40e3800e49aa062c007215d03060039290814b001c0d840a3800e3daa04ac0071ee101fe00390ca80fb001c9974065800e0a7a01ec00721d100ce00381ea805b001c3974027800e1b3a000c007000213dc7ae84950d9a1b24362848328fa0364ad980451a1a1534051874f22921744a5e890b169e100c0168473006616ac01e8685118e009c94895fb03f22bcc20680c90aa64ecc1a48065195222740918b1080cb011438785551aea0c0c3f587f700ca45fc5bf8a81189d01962d7942318a900f63a78b2922d62f747534033811a023c04a8a14805b011438781670a6200b40c689690415009e00084f726f23d74364947d1a1a084c1a3948f1c7608dc60e4001814652f40199597008a153427c95fd0976036424180010cf21a243468685004e2c4c38788b90e3221848c087f5007a01941818201040e17544478bf880cb20cc494806504021b8c5fc4065917220cc4948201182a0bbc5e1403d9b5a2c6465891dd181d009e022870f00fd0006afe80d9014652f40198027007a417499680011a2a42ea01ec0a3004e52f4afe803301b20194000c001007901960139597008a345405281bb18a9009e03e80652b2e52f40518b132bfa03bc0138965081a153427c84bb0d8a120c06c8045140e030406280c9a2b6143a062c54d09f212ec36285530ea6486406287488183001c02283790606) (ReplayFast.packedGroup 6 0x35a011c5bd0cf217ec0118549000a1d4407c802525f2228c3a34025800a16f4a3080230a924e0434a869d18861942011c0230cf20094017c2011cd616f433a82cd001e17ec02a843d2622004c4b74025ac4a061c0be818f090a16f432a85cf0e2e19e42aa8025295e4bbc0da86df00760ab426a83c9005e43e4899884308d24484287840d0cea46f421b402f8aaa121404a886d108a216473f850f005e10448c8821e812b160c2c080ab08de20f441d88211062087c1d2802f12e900ee2aa848510a2214c422885910de39fc9d2848f031500960c3818f0aaa58942de87170cf21414a30803b0ca208b4435858108d20672011c085270219e40be81cf0316060c0118521001d008e2de8f652b0a14843f58201230219d4123825b24e6047c012820903c6008a00dc5490ea2025409886890035036e08d817a818b05a49e280dc817f003c09040bd819a48da05acfa303ca4692052d0d7010210d2038cf13007e3c32037cf0707ca3c22036c68d001e10ea035d50702d901860fc830080ab003c100843480a7498cad440458e1e057201ec551007a0634138805303062bf40b640078e3a001c342817a805b45340b34013800e0cfc09e825f002604cc0f08071005a009402281fd00aa015c0308a412545015619f87792b5901160f08133067e082c104873b030900960f381fb0411004e0098005000e0cfc09e825f00aa06440d780c5004a1ce439d86071cd609941758044804b0cfc09e825f0b7a0094995833306621de40f985fb013e01bc034806c804b0cfc09e825f0b7a17ec035832f004901ae19f813d04be16f42fd855124da01aa02ac0a5016a1c3c009833f027a049c02a87190fea1b2c17693e4814b1d4c0624055800e0cfc09e825f00aa10340098127017a0ccc05287390189029638780a4817b0cfc09e8187067e004c09e81270e1e226442e811f2362063a05ac007012502967358003012f05b40d993f880ab0cfc09e8013024e1c3c11b4045802600140228007067e04f412f877900aa1fa43a6874506d61c7c20c809f00d229040bb4045800e0cfc09e825f03960114049406183b6008c39d8160808b001c19f813d04be404c34a94fb002600147df94af21ad004e003833f027a097c02290130dd253ec34a80bf000e06bc001825f0026014c0c3820709124454a00816c80a7001c0b44045800e05a419f813d008a01840014045836a001c12f80130cfe01142988186808b16bc38788b902da036c0c74013867e53942a7813300520824038929b03f6041a003c0350caa01141b183690d1a01cc2a880e70e6a004c099832d065626a40038ba52456025a009c33f1d8e1a34022836b06d2014c00994e50b3a027a009c053067e1544039817901b23b1c022812506d2021400180350cf61c340098a40812f2cac4724053867e15440398179012203940758697082a491a025c05127990116022875302110116025824704aa0114148828d067e04f45448085000600d40528005024e014c593874c80a7014c76389cf1d05014e05a89d0808b012c4648045067e049412a8a89012e014c4e88199011648da029c0531d05025e464833f0aa201cc346825915123b1c86c832f14ae025c0038c670009014e19f81250aa21a3412a8a89016e02f40298762817b0cfc19986c70e9a06dc52e40458aa21a3412a8a89067e04cc763926d0b3a2744022404b93521a3419f813d06621b1c3668335026604ac05e808500960c548f385dd234e03bc74581dd0225012e04e82c7246e1d3201ac0850312089c01a89d30c9a4d5c0258350808b058402281e70d2d082e09981e1041508b689095f3045908de855822c846337a40c141eb88ba1abc792417580160074079401b8036274c0da8003025e06bc2d7817482ff000c500817e82eb28040b4412f846204bc3c681b0825f03640978759039a152caae82370b4d04be06c955d00d203640e6854b068605d4118823d0472047c09785e30cf224b40f5875901a507ae2a9823f03d60edc0be423f83120d7c0b48183071e037211cc2390b1e253211ec2310bc607343ac834307360b9409780051e9508e6aae911d046f10cc097423181b225ea117d2ed030508b60c39089031d03d601480f50979086663a821901b908ae22b923683d31a6c0fe81e91c6d087e1f183c0807f0fb401f42198c7200fa10ac63f007d08461f9803e841f0f1c01f420d89c600fa022c5270089082e2948044841314ac02242058a5a0112100c41f008907f6210804483f7108c02241f1883601120f5c565008907a62b78044826704cc02241e7893201120f1c49b008907862a2804481eb1504022405380a603d2052c0010149077e323853e82731b848934131827204c20a2c49f028907660068a3e817b0cfc05e41d58e1e09ea0e9c75b007d018e3218062828305046bf4131839604c20e7d38103c5051601581270a660d0c0a2804483971a54374880c8057072c01580450a6a062a094c0010251072e0c58539030d0726601895d04ea0d620e3d00f0e0640520e0c033042d06f67b083e8830305fc1258180824b1a3409240bd85f202f2051c1ad0145000e0018dae8377000c3184159800605620dcc003094106d60018db28367000ca3d41b180063d5a009c003002506be00189468357000c73341a9800638a20d3c0032c09068e00194c0832f)))) (q (q (ReplayFast.packedGroup 6 0x15402393791cba0434a5d806107ea064a030c0dd072a571c99d4057808e037c57a803880a3000c23480510cae064a028c003008e11a402880c719221c440098beb0df618b400681270bd6119c6a74051808e031c907800300d6037c009806726f2136c92082ff01aa1fcc425938b1cfe003c6b885eb005a1a24027d2cd0325004e001807100d6011c063937909b6013c0288057011a023c0488a27139a01b400982f100c1013e05f80030dca0d045ef8349009e011c063920f00e64de426d936b2715013e039806b008e031c648804f017d01ce001834100d6019c023800d024e031c37280552bae037c5138d3517be02fc62383490246155467e407180061bec00693790802245400186e506822f7c1b38047018e00343ab824d05c249c4405406b8006019c37d862d008e031c02a937909b601ac56c8af90e220bc4242805300e22c5c2f586571636037436f820f00e62adc0ff94b920661fac27385f1109e13cc26a85b30aaa2c741008c3480e7000c37d80550c5a01ac02380c715b21c440298071162e03742f58b1b0eae0d040578aca80e3000c0238af9090a0034093937909b603541aa90f900ba2124421887f13f22adc0a08acb09562c6a035c0551601019e001805500ce003458840678006003402380c719523524093937909b6037cac287f3109612cc2428d6a80cb07a4a6f4055838a000c0fa80030eae0d0c02a839f239a1e341fa81190dca05240c9405580061d5c073405383ea000a026c6fb0005011ea228002808b2d2c001403f83da011403f403b8076084401f8f2280773cb41f28f34806b000c47985cc806308d4119809923b500be26e8d74805749243b48112804b3c244ef962f00e1006e06e800304264de41718b5b1776112475d4007a1be02f41529236800b000c06e8d9b180e31a40e191f105b5000e00d8191030e000c00280a1000d006e0038003010a001400085750006001c002878726f6032c40887fd09b612dc0618d1700ce11a401a840d03e24aac0c74007800a001c0148c67000e00ac0018689000a00bc0d181890e1a00a499f80d90ffa13d400280010006246425b4007800e19e40d18003000a0004054400782d20094003803102e600ec00280030d1200042a6801b2b5206ac01682e303f2074c143896f048e10f42299013165500ee0028129000500c63878007005621da012c0250a62061c0028147005500960c1870f05e2000c002912927fa37a2001c005000200c40da803b008e00c400280010c961db4012854d0d1a2824838800300e60d143af83d68007063c0298003004a00c400280010c961db42a6868d141241c402a804d03124d2407b40558036061c0d4820d202e044483e404d832201340024053808e060a018c18f0dd200140008053004a00c40aa81888063039c3a88345008e0014000854d0006195433d8031030e083429881d501b208ba018c0050a9a011c01481c10061014e00d809300360014000868d00aa014c0cb8187035253ec106840d12fe080202ac68d000a00042a6875103a213d47a39567264a13d44d186e91ece171404f87a126ed014e001804700560acc1184047831e001c0238189032e000c015870d10c244542d88053111e05b2029c0050a9a4ea2023c025000a153419e80070bf209740588217008b1b345869653066d00f624a80290e561c844b28b2b08be133a012c0930037001401286e90ea61534090803d008e000c02283b51d26006c1b194d9099a03340cf85a9246e12ec08780f0808f153409086e9026a014cad48353005a1e1c08e84b900e9011601286e9007a1d4c002854d0242086c0c48001042603844e48653204e060401e8189000a000c00089c92692060a01ec0050a9a04840008025076605ac3294035800a1534000868d1a360d4c05283cb1a2d009600280010ca200d4012403b841e063a01ac4070009009600289d30c9a15340008121035e00940da8003000a153409081af08da05b2012c1b5000616bc0708213000a06e40bf903901b23bda009c3410d1a0aa453383be800b05f40098187000a001c0d8816d1f62063a002c18302fa00940c58711000a2b72012c1830e22004c09380050e321fd44048047002600940018183024e00140d98de8804b00140c18013024e021438887190fea0312009c025002605f434480ff030605140c7812f23261fcc4258485014e12ca012c54900261d640be8003004a062c01a818301fe045c34281b303124fac4f280d4806b0094015818f0006121409791930fe6212c4f280d5096900960018759025e178c1a180db039a034c0b481b303060624125838917fa18a2009c02504e2004c015800503624bb4a448183032a04940ac81bb05ae0164b0f81890e1a01aa012c005002605f40c5802503121c340b4814f2c39009604980130362062c0be802b000a2ab4b0e81eb008a5892009c025000f001c009402583061c44002817d031a05b4011802500062bf404b402582da063404281690e220192011c1270a660572002c023000619fc33d800502fa06bc0128187031e00f40c18035007500f633c8023000619fc002817d035e00940c3818f075600f40d84025824a1d440ae81a704ee0652011c0250046063c0b7817d030e00ee0b681b11f61009601181890cfa05a40b7818b004a060c0ae817d000a1d4413b40258ea2) (q (ReplayFast.packedGroup 6 0xac09785a1135200d48a7859f1d7900ae010811d00c2049c26d802d00563a0c04f859f20520b645d88b3b17d600cc0b5402d82da0214a6e9186804300d4010802c806703544b1940c805b00ac741809f267500ae741821280430474097933b0426277c04680e6803b028408e801d00c2030a00ec01501ba006c177804d023a019c29b84db015202f406a820309a5005608e80eb0012154400c804d004204f40ad802d009e055406d80c70aa2586c015811f0902537c04481451d4e08ac1004009823a01840048035003a006400480dd003600540898161024a009678683df00dd005608e95e707ba0094066803301c6064c2f7812f002900ce3da933b025e064a00ec23302ea007200ac11d13be4cec06680148013006c00480218c9e013200ec019046a048c089401b81d60472004c0db01960064093811d09b6025431680a70012037400d806b003a35c47d88c70803b318ca0e8d648037049c01c806c801303740658095014e002408e8019024e136c03680d501be04fc5658cc110990066072811c80230df41068d48801700fc342801b007e002c00c801d026e00f42a6803300e618b40108a21011600441ed8087018e036c0068027018200a491b864f0b9e000c025816b01ba02b41078f328097037409c8555000a023a001cef900fa000a01fc0730022193c01e801b0022022c04380c7001a04d474494c6807b01cc008864f01b60074005801b007a11f408c80f302fa021c696403d806605f4043801d017600fc53f8d2c8067022c010801107b602e40ce401b80e6021c04480b1002205f400e80190016006c54680c701b6003407c8ea70aa6476c08a80d9007a049c0798771009607e40198e7309061034064820080971a0c2fd403f810a01a404f80ba807b4dec34880ed01dd006e3278011802201cc0bd803d0d1a07bc0548087003a040400d403d80221a34044803d009601ca01ec011007a1cac00c801d0016164406580211442287c013803f08fa36142d480f8807f022c1ec819c807b032c008872b00e6006400e800b0b22022401081451442009c0bd8155007a00a401f870f0d1a0034054821302360d2433c817300f2037201ec01100e6032c38e809302fa021c0a74011811600841ec801100e6032c0be8087003a002c0ce80b9016600f436d8721068a0cf4049903f02b203cc014800d000d01e687e863702ca3b0201ec19d016600443668073019605f404580870112006400580db001a04740258119029e48647469601007a19b403c414f803a002c079810102b1012e0548213003200740058591029e051c4cf81f6802305ec00e808902a2021c06580330202012c04f817f002205aa0bfcef91e0201f60b28efa809704740be8073003a021c08081590196002c044803300fa05dc025872d097603ca025c08b010e0224025922e82fb02dc0ce817b81163412082c54d033a12ec23086cd020905e62a684bb00ae12540b4415b8d12193a009c01302b500960098024800f004c0034177802617720b9c0130391057e009848c815b004c0af4079802602b2001c079000505be188800282db0d5c001416b80262eea0b4c1df0005059e0e1800280c7018c001416180262aea02fc0030026017a0aed537000505660098e5082ab0764001414f8006004c5d5414b8026326a0a3c0130af2000a0a2c01317d105060098ba4827b2b24001413980262ee209acb29000504ce5a780028263004c9fa412f802658ba095c01316b904a632b8002824b004c0eb412380263892090d64f0005047e00990de823b22fc001411b80261d72086c3d300050426a968002820f529400140ffa812000a07cd3b3000503de0098f9c81e3393400140ef80260d1a075c50300050396280800281c31bfc00140db8e9e000a06bc7550005034e37c8002819b1bdc00140cb8dce000a063c6e5000503160098ce68187004c66440bf80262b8205ec01319d102c6009836c815f004c67840ab802633ba054c6430005029e32380028143004c615409f80260b8a04bc70300050256383800281271c24001409180262f3a047c01319c1023637e800280f71c04001407580263202039ce61000501c6209800280db011c57c406b808e2bda033c01319a5018627d800280af15349c140558006195c10781c7202d011e0238c4680a7000c17781ad28021fbc3f9834910e257dc9d940478026000c177800d008e33246a481ad082618b43248d4f01ba12748ba820300ba1fbc1a4834b2766324403d8bea808f004c0018d35001a3524106874f0dca33240d68c4701ba12745f580531a9e011c1a4834b27661d1c1e98c910aa601ec19e957500a221b40fc822480a7004c0018cc9093a2fac1778203042a1fbc8ea8349069601749d9807b19210036006800280a3000c34582c9092228d412a82a2808f004c0018cc9093a2fac34582ef06ea1fbc40b81f90ff60b2409c8d528027000c1898012807303541cc402b80061b9417083d28027000c0298013008e031c37d800d0dca01549bc802b0bd6037410980392bce04340ef819307ea2cfc1ca89ad26760b84074861d1c92537c220930a8073000c009802b0bd6084c0358e5d00ae3af2015c00300a60144009806b008e031c02a80dd0cae018406c80df007241b40ff906f2066498c4b7802b1f02052c7f940618006014c32b8013001a) (ReplayFast.packedGroup 6 0x4c05e401f8142004e00980251596003400085ff01ba004c00f8025026608840048033021201b4588951d0bfe04a40158b00804b000c042801f8026006c58b813d000500760008d4e802703740018013000200243168109002e00340a1804701be14ec2ff801f0692009400e82fe804b00040a180470a761adc63481ad06ea54747ee401f8002036c0848009006e050c02380df003e0bfc8c982ed0082308a00fc001001a050c02380df0a76007600e848518a900763f9884b0966547463440178002050c02380df0a761b8411085b9097e1fc43f98349110e212c078868f0c1a1844359832702ca12ca009c00101b600243168143008e037c06e8003003631c437082210b7212fc3f883490696221c078868f227236ac1118cae800703740098003017e0074004862d0452000c0098aca80070004009801d03fe011c06f83030fe21f2c004862d002e0b648428002802f004c0068017011d00760488013156e2ec40008013005a003400e91e3180d007606f8bb1180e3ec40b5401381ba0024316801d03fe000c110939b2941000e00080db03fe003400480370c5a027c00d85ff0026311c6388c6902125474090914d14da000a00ecbb10002036c2ff8133001a0024019809f01ba006c1108c0d01222fac60381092a3a410c00e94ad003d007650d87f90fda50040fc86368037000400e80c30b9e001406e813d0426027c62387cd00350076000802501be0374319801d0b5e008c0048033040605bc5658467027a2ec2012c0dd040600740068c6902c6315200ec0dd0b5e18cc101803f00ee0884101863305de129ca3f401b800201b44648bea8033193c0044015801200e4096400f814e0022005d51d1c15002603880078002001c005870f001a049c03980dd001e31c462380d5042a080c1dc82e7159600245d8400f8002002c007848b01ba001c0068127002a353c10a89d900ee35541d98d52802b001c00c80dd001a036c06a8015017a04640738caf0296167c69940198016037403984db000e0a6442687f5281a528400a80091819003e00080dd000e002c03984db1a6a35c462a80d517465032003c001001601cc26d800700da003c58084b118a9003e0078007002e1a240128073007a136c00c8acb043231d40d680548033000400780070d120094099812900da00347d880df004e04bc00e4017800201b403380a1008602fa007c001001601cc26d800d1a9231a423a80df1622001e00580db001a031c34494ad004a001c094961b004d002e000801b00da003c00680170016035400d8015801a2c5c6b88d9b008631c2005c01b00e6136c014800b006203742cf82151e562c5a005c0010052006c0078073007a00d406d84db001a049c063868d022e029400a802700761204a6f961b003202cc0f8811f0aa60fac0058a851622388445b4031842601cc01e800d2022057c81b4029801e003400bd5c90d124ebc03180a5004e04bc00b90c10166037400d800f00e600f401a8689275e018c46f8133029a007658080dd1636083c643401b818e01cc01e803500b6036c00a8149001e0034013961b0902047c059801d01f6271c40e400b80020034386805d018a2c5411d8d98800b01b4000c54d0002002c08b8004802b027404d80b102190006000800d018e002c030815d0a9a12ec0bc80290036586c003400b8002002c01c803107dd002e38e80050e3e00e406b8031010242b47a3800b002a120422c8625037900fe2f4940080131d7c004403d8222002201cc0e1001100de0698008806b043c0044033812e0022018c07b001100b60238aa8804f101400d4025a75e018a010c6ad02dd007605b80b302e1002e00080610106002c7e44005820e008406e806101b600340ae862d003a023c634800505b60bbc8ba821d0ec2368cb2b80a702f1007600480250206042c06c815d00420374030809f03fe0c0c3f887cb004e007405082ef006200b4033403183fe0c0c3f8887f0c5a003406380bd025645d402480af01ee02ac07f80f1014e041400c81a5045500b605080db01ba01840848167041a015c0558133044200ae107904e803b14e400e831d0145009e06e81ff0c5a027c05f8acb003a0b6c8fc9085060e2c6c7d980a90425009603089f480430374030854d013e02445d88bf7156e0034603925f035a00847ba85550e1e06b417782ff22521fac3f9867922421ebc438908902ae1614206805908d210ea010c00902ba031c03080f50052042c01b8e9d01d24d14078401f977e007616c80dc803700240ce8097037d005e07f845902690026004811d01d6005c00e8025023a03ac00b804d0c9e006c066800900420394b0d903f0202033c01385f104fd005e026811d00120394075819b002e2254080809b2c36009486b83d9075e14341024017802e002406780d101fa03c200bc0cb0012572c0d080d1004e008408e80eb003e005c072804d02d231f4012804504fd009608e80eb0325008608e80e501d6002401080cb009a185c30f8025207e586c0c9402580fe009c04c862a804300c4004401d87ba0f7c00f809b0201006e08e80e5028204bc0124019801e036c342820100c9002608e80eb00110056390871d03da02d4161919702ed002600480150032037401a811d00c2352409384db18d2366c0198d6a8013037400d801d002a002400c802103da))) (q (ReplayFast.packedGroup 4 0x16e40fc80d902622c6a005c007000a0024054803701ba000c1a480250aa602ac1a58cb300161fcc438957502aa2c6a005c009015204340788037280252840fc8c110bf20cf40144007800a0024054800318e900060008d74800b006400480dd0c5a001c00280230016005c00a801d27e1005600480dd0c5a4fc434a80f10cf241e400a82cb028d005e00580070046003400c8009006600140098017003e017c34a8b3b0426027c0789031069254748fc8c62803f31c49fc801d827a525200bc0dd000a04f42cf400b801a006400480dd0066001c0098011002e1e9402f8b3b013e002c6014017801200cc06e80110e1a005c02f8daa802f004c59d8213013e37ea008c6ad040605ba003c019003a001c316803301ba080c010800d004e276410182e7003e017c00b400180020042011c001004500a606d8050804f0004093402581b61d2200fc0011aa9006e0008d52802f00045f54005800200140358c71002e0df46b8401780022c5c03585b90fe6212c06f853b027612ca002c0090c5a006406e800501aa11ac565856723aa2adc02f8b1c802702f406e80130012000406d8203018618b405380d508d602fc2a8812d00ea4d2420480af02a604aa009c0ab0007006c00980bd0006021400f802501ba002431681090026005c05f40258036) (q (ReplayFast.packedGroup 2 0x80c0088d9f18ea014c9fc8b1b027a2f6a005c0051b51001e0068d9f005e006a002c1090003003400280090152000c0008005001202a40018d9f0016001c1778005001202a406e800301562e3c60880150fda20541ba81ad027a2c6a00ac00500060024054800705de002c06e80ab171e304400d9401126e) (ReplayFast.packedGroup 0 0x40078003000a004c003800b001a009c004803301ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38802 : (runProg 6 (evenMask 217) (s38802,get4 s38802 0) p38802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38802 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7386,(R u1 Z13 1)⟩,⟨Z877,Z4498,Z877,Z877⟩,⟨Z1861,Z5290,Z1861,Z1861⟩,⟨Z2619,Z6435,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z3782,Z7831,(R u7 Z317 7)⟩,⟨Z1092,Z4702,Z1092,Z1092⟩,⟨(R Z2081 u120 120),(R (R Z5518 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z6759 u4 4) u68 68),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4092,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R (R Z5669 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3116,(R (R Z6835 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z710 7),(R Z4330 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1638,Z1638⟩,⟨(R Z2475 u64 64),Z5819,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3382,(R Z6994 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z7501,(R u65 Z33 65)⟩,⟨Z926,Z4576,Z926,Z926⟩,⟨Z1911,(R Z5425 u91 91),Z1911,Z1911⟩,⟨Z2660,Z6682,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨Z1123,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨Z2140,Z5560,Z2140,Z2140⟩,⟨(R u127 Z2869 127),(R (R Z6781 u4 4) u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z603,(R (R Z4132 u84 84) u91 91),Z603,Z603⟩,⟨(R Z1472 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,Z5696,Z2336,Z2336⟩,⟨(R u126 Z3203 126),(R (R Z6853 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4354 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5209 u91 91),Z1659,Z1659⟩,⟨Z2501,Z5845,Z2501,Z2501⟩,⟨Z3443,Z7078,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3703,Z7581,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z991 u4 4) u28 28),(R Z4614 u107 107),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨(R u7 Z1981 7),(R Z5467 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2686,(R (R Z6722 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R (R Z4957 u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u98 98),(R (R Z5595 u56 56) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 Z2953 121),(R (R (R Z6798 u4 4) u68 68) u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z651,(R Z4167 u84 84),Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R Z5096 u84 84) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z5766,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3256 127),(R (R Z6877 u4 4) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z794,Z4391,Z794,Z794⟩,⟨(R Z1735 u38 38),Z5237,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2542 121),(R (R Z5966 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3742,(R (R Z7689 u28 28) u98 98),(R Z270 u38 38)⟩,⟨Z1062,(R (R Z4662 u56 56) u120 120),Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z5486 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2743,(R (R Z6741 u4 4) u68 68),Z2743,Z2743⟩⟩,⟨⟨(R u26 Z460 26),(R Z4062 u91 91),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1229 u84 84),(R (R Z4988 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,(R (R Z5635 u56 56) u120 120),Z2245,Z2245⟩,⟨(R u57 Z3033 57),(R (R Z6816 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z684,Z4215,Z684,Z684⟩,⟨Z1582,(R Z5122 u84 84),Z1582,Z1582⟩,⟨(R Z2426 u63 63),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),Z4443,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R Z5268 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2576,(R (R Z6018 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3533,Z7332,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7408,(R u65 Z21 65)⟩,⟨(R u26 Z884 26),Z4506,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1869 u68 68),Z5298,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),(R (R Z4712 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),Z5543,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6764 u4 4) u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4100,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1361,(R (R Z5033 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2300,(R Z5676 u107 107),Z2300,Z2300⟩,⟨Z3120,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4335 u91 91) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R Z5170 u84 84),Z1644,Z1644⟩,⟨(R Z2480 u64 64),(R (R Z5825 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7512 u28 28),(R u1 Z41 1)⟩,⟨Z938,Z4582,Z938,Z938⟩,⟨(R u102 Z1953 102),(R Z5437 u91 91),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2664,Z6702,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,Z4927,Z1127,Z1127⟩,⟨Z2147,(R (R Z5569 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u57 Z2940 57),(R (R (R Z6785 u4 4) u68 68) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z625,(R Z4150 u84 84),Z625,Z625⟩,⟨Z1484,(R Z5063 u84 84),Z1484,Z1484⟩,⟨(R Z2345 u125 125),(R (R Z5705 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3207 126),(R (R (R Z6859 u4 4) u68 68) u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z758,(R (R (R Z4360 u56 56) u91 91) u120 120),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5214 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2505,(R (R Z5854 u56 56) u120 120),Z2505,Z2505⟩,⟨Z3451,Z7153,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3712,(R Z7595 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z4626,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z5471 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2706,(R (R Z6726 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3899,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z4962 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R (R Z5614 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u121 Z2961 121),(R (R Z6802 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z656,(R Z4176 u84 84),Z656,Z656⟩,⟨Z1553,(R (R Z5100 u84 84) u91 91),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z5771 u56 56) u120 120),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z6882 u4 4) u68 68),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z798,(R (R Z4410 u56 56) u120 120),Z798,Z798⟩,⟨Z1779,Z5241,Z1779,Z1779⟩,⟨(R u121 Z2550 121),(R (R Z5978 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3509,Z7288,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3757,(R Z7734 u28 28),(R u102 Z288 102)⟩,⟨Z1072,Z4668,Z1072,Z1072⟩,⟨Z2030,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2030,Z2030⟩,⟨Z2757,(R (R Z6746 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨Z473,Z4067,Z473,Z473⟩,⟨(R (R Z1233 u84 84) u120 120),Z4996,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2253,(R (R Z5640 u56 56) u120 120),Z2253,Z2253⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6820 u4 4) u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z690,Z4230,Z690,Z690⟩,⟨(R u127 Z1594 127),(R Z5131 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2431,(R Z5798 u107 107),Z2431,Z2431⟩,⟨Z3326,(R Z6936 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4459 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z5273,Z1821,Z1821⟩,⟨(R Z2584 u58 58),Z6106,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3550,Z7338,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7466 u98 98),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4558,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R (R Z5304 u56 56) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2638,(R Z6563 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z326 71),Z3809,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,(R (R Z4724 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2105,(R (R Z5548 u56 56) u120 120),Z2105,Z2105⟩,⟨Z2837,(R (R Z6770 u4 4) u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4110 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1367,(R (R Z5039 u56 56) u120 120),Z1367,Z1367⟩,⟨Z2318,(R (R Z5684 u56 56) u120 120),Z2318,Z2318⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z728,(R Z4340 u91 91),Z728,Z728⟩,⟨Z1651,(R Z5179 u84 84),Z1651,Z1651⟩,⟨Z2486,(R (R Z5832 u56 56) u120 120),Z2486,Z2486⟩,⟨Z3417,Z7055,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7518,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4594 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1965 102),(R (R Z5445 u91 91) u107 107),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2669,(R (R Z6714 u4 4) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),Z3863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z4931,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u58 58),Z5575,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z2944 57),(R (R Z6789 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z632,(R (R Z4155 u84 84) u107 107),Z632,Z632⟩,⟨(R Z1495 u125 125),(R Z5068 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2351 62),(R Z5756 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 Z3242 127),(R (R Z6865 u4 4) u68 68),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z779 u12 12),Z4371,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z5863 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,Z7203,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3718,Z7623,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z4634,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6731 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z4971,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,(R Z5619 u107 107),Z2204,Z2204⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1558,(R Z5108 u84 84),Z1558,Z1558⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5777,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6897,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z802 76),Z4416,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1789,Z5245,Z1789,Z1789⟩,⟨Z2561,(R (R Z5994 u4 4) u68 68),Z2561,Z2561⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),Z3762,(R Z7752 u28 28),(R u102 Z292 102)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z2767 u125 125),(R (R Z6751 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5012 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2279,(R (R Z5647 u56 56) u120 120),Z2279,Z2279⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6824 u4 4) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z699,(R (R Z4243 u56 56) u120 120),Z699,Z699⟩,⟨Z1614,(R Z5149 u84 84),Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z853 65),(R Z4478 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5278 u107 107),Z1829,Z1829⟩,⟨Z2590,Z6234,Z2590,Z2590⟩,⟨Z3568,(R Z7353 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7484,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4564,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1900 102),(R Z5421 u91 91),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2644,Z6639,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R Z4913 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z5555 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,(R (R Z6774 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4116,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1461,Z5045,Z1461,Z1461⟩,⟨Z2323,(R (R Z5690 u56 56) u120 120),Z2323,Z2323⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6849 u4 4) u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4346 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1655,Z1655⟩,⟨Z2491,Z5839,Z2491,Z2491⟩,⟨Z3427,Z7064,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7550,Z88⟩,⟨Z971,(R Z4602 u107 107),Z971,Z971⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2676,(R (R Z6718 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z4952 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R (R Z5584 u56 56) u120 120),Z2166,Z2166⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6794 u4 4) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z646,(R Z4162 u84 84),Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R Z5088 u84 84) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),Z5761,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u127 Z3246 127),(R (R Z6870 u4 4) u68 68),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z787,Z4383,Z787,Z787⟩,⟨Z1714,Z5228,Z1714,Z1714⟩,⟨Z2530,(R (R Z5954 u4 4) u68 68),Z2530,Z2530⟩,⟨Z3471,(R Z7228 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z247,Z3735,(R Z7643 u28 28),Z247⟩,⟨Z1054,Z4644,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z5481 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2735,(R (R Z6735 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨Z440,(R Z4052 u84 84),Z440,Z440⟩,⟨Z1193,(R (R Z4976 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2213,(R (R Z5629 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3020 57),(R (R Z6812 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,Z4199,Z679,Z679⟩,⟨Z1574,(R Z5113 u84 84),Z1574,Z1574⟩,⟨Z2408,(R (R Z5786 u56 56) u120 120),Z2408,Z2408⟩,⟨(R u126 Z3306 126),Z6919,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,(R Z4434 u107 107),Z811,Z811⟩,⟨(R Z1813 u107 107),Z5251,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2567,(R (R Z6006 u4 4) u68 68),Z2567,Z2567⟩,⟨Z3525,Z7309,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3775,Z7791,(R u7 Z304 7)⟩,⟨Z1083,Z4686,Z1083,Z1083⟩,⟨(R u102 Z2067 102),(R Z5504 u91 91),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2772,(R (R Z6755 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨Z512,(R Z4086 u107 107),Z512,Z512⟩,⟨(R u121 Z1280 121),(R (R Z5018 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),Z5664,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3106,(R (R (R Z6831 u4 4) u68 68) u98 98),Z3106,Z3106⟩⟩,⟨⟨Z703,(R Z4315 u91 91),Z703,Z703⟩,⟨Z1633,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1633,Z1633⟩,⟨Z2458,(R Z5812 u107 107),Z2458,Z2458⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨Z864,Z4486,Z864,Z864⟩,⟨(R Z1843 u4 4),(R Z5283 u107 107),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2610 u98 98),Z6354,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3574,Z7377,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7393,(R u1 Z18 1)⟩,⟨(R u26 Z879 26),Z4500,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5292,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2620,Z6442,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3783,Z7852,(R u71 Z318 71)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z2083,Z5519,Z2083,Z2083⟩,⟨(R u126 Z2803 126),(R (R Z6760 u4 4) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4095,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5027 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z5670,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3117,(R (R Z6837 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z713 7),(R Z4331 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R (R Z5163 u84 84) u107 107),Z1639,Z1639⟩,⟨(R Z2477 u64 64),(R (R Z5820 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3384,(R Z6999 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7502 u28 28),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4578 u56 56) u120 120),Z928,Z928⟩,⟨Z1914,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1914,Z1914⟩,⟨Z2661,Z6691,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z3841,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,(R Z4922 u91 91),Z1124,Z1124⟩,⟨Z2141,Z5562,Z2141,Z2141⟩,⟨(R Z2874 u120 120),(R (R Z6782 u4 4) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z609,(R Z4134 u84 84),Z609,Z609⟩,⟨Z1475,(R (R Z5058 u84 84) u91 91),Z1475,Z1475⟩,⟨Z2339,(R (R Z5699 u56 56) u120 120),Z2339,Z2339⟩,⟨(R u126 Z3204 126),(R (R (R Z6856 u4 4) u68 68) u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4356 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5210 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,(R (R Z5847 u56 56) u120 120),Z2502,Z2502⟩,⟨Z3445,Z7084,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,Z7584,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),(R Z4616 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R Z5468 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2694,(R (R (R Z6723 u4 4) u68 68) u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z4958 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u98 98),(R Z5608 u107 107),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u121 Z2955 121),(R (R Z6799 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,(R Z4168 u84 84),Z652,Z652⟩,⟨(R u126 Z1542 126),(R (R Z5097 u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5768,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u127 Z3257 127),(R (R Z6878 u4 4) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z795 76),Z4399,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1765,(R Z5238 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R (R Z5970 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3752,(R Z7690 u28 28),(R Z271 u38 38)⟩,⟨Z1064,(R (R Z4663 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z5488 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2744,(R (R Z6743 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R Z462 u12 12),(R Z4063 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4993 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2247,Z5636,Z2247,Z2247⟩,⟨(R u57 Z3034 57),(R (R Z6817 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z686,(R Z4218 u107 107),Z686,Z686⟩,⟨(R u127 Z1583 127),(R Z5123 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2427 u63 63),(R Z5794 u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z827 1),Z4446,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z5269,Z1818,Z1818⟩,⟨Z2579,(R (R Z6022 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3534,(R Z7333 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R Z7424 u28 28),(R u65 Z22 65)⟩,⟨Z887,(R Z4554 u107 107),Z887,Z887⟩,⟨(R (R Z1870 u68 68) u98 98),Z5299,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2634,Z6519,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),Z4716,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),Z5544,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),(R (R Z6766 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4102,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),Z5034,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2302,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2302,Z2302⟩,⟨Z3123,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4336 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R Z5172 u84 84),Z1646,Z1646⟩,⟨Z2482,Z5826,Z2482,Z2482⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7513,(R u1 Z42 1)⟩,⟨Z940,Z4584,Z940,Z940⟩,⟨(R u102 Z1954 102),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2665,Z6710,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,(R Z4928 u107 107),Z1128,Z1128⟩,⟨Z2149,Z5570,Z2149,Z2149⟩,⟨(R u57 Z2941 57),(R (R Z6786 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,(R Z4151 u84 84),Z628,Z628⟩,⟨Z1485,(R (R Z5064 u84 84) u107 107),Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R Z5753 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3208 126),(R (R (R Z6860 u4 4) u68 68) u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z768,(R Z4362 u91 91),Z768,Z768⟩,⟨(R u1 Z1675 1),(R Z5215 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2506,(R (R Z5857 u56 56) u120 120),Z2506,Z2506⟩,⟨Z3452,Z7155,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3713,(R Z7596 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4627,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5473 u91 91) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2713 u120 120),(R (R Z6727 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3915 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨(R u121 Z2962 121),(R (R Z6804 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,(R (R (R Z4177 u56 56) u84 84) u120 120),Z657,Z657⟩,⟨Z1554,(R Z5105 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2390 126),Z5772,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6889,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z799,(R (R Z4411 u56 56) u120 120),Z799,Z799⟩,⟨Z1782,Z5242,Z1782,Z1782⟩,⟨(R u121 Z2551 121),(R (R Z5982 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3512,Z7294,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3758,(R Z7739 u28 28),(R u102 Z289 102)⟩,⟨Z1073,Z4674,Z1073,Z1073⟩,⟨Z2035,(R Z5492 u91 91),Z2035,Z2035⟩,⟨Z2758,(R (R Z6748 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z477 76),Z4070,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4998,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2254,Z5641,Z2254,Z2254⟩,⟨Z3071,(R (R (R Z6821 u4 4) u68 68) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z692,Z4236,Z692,Z692⟩,⟨(R u127 Z1595 127),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3327,Z6937,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z847 65),Z4462,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5274 u56 56) u120 120),Z1823,Z1823⟩,⟨(R Z2585 u58 58),Z6219,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3563,Z7340,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7469,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4559,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5307 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2639,Z6587,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z327 71),Z3810,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,(R Z4904 u84 84),Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z5549,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2838,(R (R (R Z6771 u4 4) u68 68) u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4111 u56 56) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1439 76),Z5040,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2319,Z5685,Z2319,Z2319⟩,⟨(R u62 Z3181 62),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4342 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1652,Z1652⟩,⟨Z2487,Z5833,Z2487,Z2487⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4596 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u102 Z1966 102),(R Z5446 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2670,(R (R Z6715 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z364 71),Z3864,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z4932,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u58 58),(R (R Z5578 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z2945 57),(R (R Z6790 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,(R Z4158 u84 84),Z635,Z635⟩,⟨(R Z1496 u125 125),(R Z5069 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2354 62),(R Z5757 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 Z3243 127),(R (R Z6866 u4 4) u68 68),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z780 u12 12),Z4374,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5220 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3465,Z7204,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3719,Z7627,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z4636,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5477 u91 91) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6732 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3963 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z4972,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6809 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4182 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1559,(R Z5109 u84 84),Z1559,Z1559⟩,⟨Z2401,(R (R Z5780 u56 56) u120 120),Z2401,Z2401⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6901,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z803 76),Z4422,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1792,Z5248,Z1792,Z1792⟩,⟨Z2563,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2563,Z2563⟩,⟨Z3521,Z7301,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3763,(R Z7753 u28 28),(R u102 Z293 102)⟩,⟨Z1077,(R (R Z4682 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u102 Z2057 102),(R Z5497 u91 91),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2769 u125 125),(R (R Z6752 u4 4) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),Z4082,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5013,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2280,Z5648,Z2280,Z2280⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6825 u4 4) u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z700,(R (R Z4244 u56 56) u120 120),Z700,Z700⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R Z5805 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),(R Z4480 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5279 u107 107),Z1830,Z1830⟩,⟨Z2599,Z6286,Z2599,Z2599⟩,⟨Z3569,(R Z7355 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,Z7489,(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4566,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),(R (R Z5422 u91 91) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2645,Z6646,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R Z4914 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2865 127),(R (R Z6775 u4 4) u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4122 u84 84),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1464,(R (R Z5048 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2325,Z5691,Z2325,Z2325⟩,⟨(R u126 Z3200 126),(R (R Z6850 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4347 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z5188 u84 84),Z1656,Z1656⟩,⟨Z2495,(R (R Z5840 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3428,Z7070,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,Z7557,(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R Z4608 u107 107),Z974,Z974⟩,⟨(R u102 Z1974 102),(R (R Z5464 u91 91) u107 107),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2680,(R (R Z6719 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R Z386 u68 68),Z3874,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1145 7),(R Z4953 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u98 98),Z5588,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2949 121),(R (R Z6795 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z647,(R Z4163 u84 84),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5092 u84 84) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2367 62),Z5762,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u127 Z3247 127),(R (R Z6874 u4 4) u68 68),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z788,(R Z4386 u107 107),Z788,Z788⟩,⟨Z1720,Z5229,Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R (R Z5958 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,(R Z7238 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z261,Z3737,(R Z7646 u28 28),Z261⟩,⟨Z1056,Z4652,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z5482 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2738,(R (R Z6737 u4 4) u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u26 Z446 26),Z4054,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1205 u56 56),Z4981,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨(R u57 Z3021 57),(R (R Z6813 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,Z4206,Z680,Z680⟩,⟨(R Z1577 u63 63),(R Z5117 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,(R Z5789 u107 107),Z2412,Z2412⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4438,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5254,Z1814,Z1814⟩,⟨Z2570,(R (R Z6010 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3528,Z7314,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3776,Z7792,(R u7 Z306 7)⟩,⟨Z1086,(R (R Z4698 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u102 Z2069 102),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 Z2777 62),(R (R (R Z6756 u4 4) u68 68) u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4087 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5019,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2284 76),Z5665,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3107,(R (R Z6832 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z704,(R Z4318 u91 91),Z704,Z704⟩,⟨Z1634,(R Z5155 u84 84),Z1634,Z1634⟩,⟨Z2461,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2461,Z2461⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z869 26),Z4490,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1849,Z5285,Z1849,Z1849⟩,⟨(R Z2611 u98 98),Z6359,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3575,Z7379,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z7399,(R u65 Z19 65)⟩,⟨(R u26 Z881 26),(R (R Z4502 u56 56) u120 120),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5294,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2623,Z6443,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3784,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),(R (R Z4710 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z5529 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6761 u4 4) u68 68),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4096,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1355,Z5029,Z1355,Z1355⟩,⟨(R Z2289 u107 107),(R Z5672 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3118,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z714 7),(R Z4332 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5165 u84 84),Z1640,Z1640⟩,⟨(R Z2478 u64 64),Z5821,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7503,Z35⟩,⟨Z932,(R (R Z4579 u56 56) u120 120),Z932,Z932⟩,⟨Z1923,(R Z5429 u91 91),Z1923,Z1923⟩,⟨Z2662,Z6694,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,Z4923,Z1125,Z1125⟩,⟨Z2143,(R (R Z5563 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u57 Z2938 57),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z620,(R Z4139 u84 84),Z620,Z620⟩,⟨Z1476,(R Z5059 u84 84),Z1476,Z1476⟩,⟨(R Z2342 u125 125),(R (R Z5702 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3205 126),(R (R (R Z6857 u4 4) u68 68) u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5212 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z5848,Z2503,Z2503⟩,⟨Z3446,Z7114,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u4 4) u28 28),Z4623,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5469 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2695,(R (R Z6724 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z4959 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2191,Z5610,Z2191,Z2191⟩,⟨(R u121 Z2956 121),(R (R Z6800 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R Z4170 u84 84),Z653,Z653⟩,⟨(R u126 Z1546 126),(R (R Z5098 u84 84) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z5769,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z6879 u4 4) u68 68),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z796 76),Z4402,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,Z5239,Z1770,Z1770⟩,⟨(R u121 Z2547 121),(R (R Z5974 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,(R Z7255 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3754,(R Z7694 u28 28),(R Z272 u38 38)⟩,⟨Z1067,(R (R Z4664 u56 56) u120 120),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z5489 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2748,(R (R Z6744 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z467 76),(R Z4064 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4994,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,Z5638,Z2248,Z2248⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6818 u4 4) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z687,Z4222,Z687,Z687⟩,⟨(R u127 Z1588 127),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2429,(R Z5796 u107 107),Z2429,Z2429⟩,⟨Z3324,Z6928,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z840 65),Z4450,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z5270,Z1819,Z1819⟩,⟨(R Z2581 u58 58),(R (R Z6026 u4 4) u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3545,Z7334,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R Z7434 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R Z4555 u107 107),Z897,Z897⟩,⟨Z1871,(R (R Z5300 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2635,(R Z6555 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3805,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z4722 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u57 Z2097 57),Z5545,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6767 u4 4) u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4106,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1364 u28 28),Z5036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z5678 u107 107),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4338 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1649,Z1649⟩,⟨Z2484,(R (R Z5829 u56 56) u120 120),Z2484,Z2484⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7514 u98 98),(R u1 Z43 1)⟩,⟨Z942,(R Z4591 u107 107),Z942,Z942⟩,⟨(R u102 Z1959 102),(R Z5441 u91 91),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2666,Z6711,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨Z2151,Z5573,Z2151,Z2151⟩,⟨(R u57 Z2942 57),(R (R Z6787 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z629,(R Z4152 u84 84),Z629,Z629⟩,⟨Z1487,(R Z5066 u84 84),Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z5754 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3209 126),(R (R (R Z6861 u4 4) u68 68) u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z774,(R Z4364 u91 91),Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5216 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5858,Z2507,Z2507⟩,⟨Z3454,Z7173,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3715,Z7598,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R (R Z5474 u91 91) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6728 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3919,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z4964 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R Z5617 u107 107),Z2200,Z2200⟩,⟨(R u121 Z2963 121),(R (R Z6806 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z663,(R (R (R Z4178 u56 56) u84 84) u120 120),Z663,Z663⟩,⟨Z1555,(R (R Z5106 u84 84) u107 107),Z1555,Z1555⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5775,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6891 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z800,(R (R Z4412 u56 56) u120 120),Z800,Z800⟩,⟨Z1787,Z5243,Z1787,Z1787⟩,⟨Z2556,(R (R Z5986 u4 4) u68 68),Z2556,Z2556⟩,⟨Z3515,Z7295,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z290,Z3759,(R (R Z7744 u28 28) u98 98),Z290⟩,⟨Z1074,Z4676,Z1074,Z1074⟩,⟨Z2048,(R Z5494 u91 91),Z2048,Z2048⟩,⟨Z2761,(R (R Z6749 u4 4) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z479 76),Z4071,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R (R Z4999 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2256,Z5643,Z2256,Z2256⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6822 u4 4) u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z693,Z4239,Z693,Z693⟩,⟨(R Z1600 u91 91),(R Z5136 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2437 127),(R Z5800 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3328,Z6942,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),Z4464,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5275,Z1824,Z1824⟩,⟨(R Z2586 u58 58),Z6226,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3564,(R Z7343 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7470,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4560,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1898 102),Z5308,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2640,Z6594,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z3823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R Z4906 u84 84) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5552 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2862 127),(R (R Z6772 u4 4) u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4112 u56 56) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5043,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2320,Z5687,Z2320,Z2320⟩,⟨(R u62 Z3182 62),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4343 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,(R Z5181 u84 84),Z1653,Z1653⟩,⟨Z2488,(R (R Z5835 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3424,(R Z7058 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R Z7529 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4598 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R Z5447 u91 91),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2674,(R (R Z6716 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z4933,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u58 58),(R (R Z5581 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z2946 57),(R (R Z6791 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,(R Z4159 u84 84),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2358 62),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 Z3244 127),(R (R Z6867 u4 4) u68 68),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z783 u12 12),Z4375,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3469,Z7216,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3722,Z7628,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R Z4640 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,(R (R Z6733 u4 4) u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z3967,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z4973,Z1177,Z1177⟩,⟨Z2210,(R Z5623 u107 107),Z2210,Z2210⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6810 u4 4) u68 68) u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4194 u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1564,(R Z5111 u84 84),Z1564,Z1564⟩,⟨Z2402,(R (R Z5783 u56 56) u120 120),Z2402,Z2402⟩,⟨(R u126 Z3302 126),Z6911,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z804,Z4430,Z804,Z804⟩,⟨Z1794,(R Z5249 u107 107),Z1794,Z1794⟩,⟨Z2564,(R (R Z6002 u4 4) u68 68),Z2564,Z2564⟩,⟨Z3522,Z7303,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z294,Z3764,(R Z7764 u28 28),Z294⟩,⟨Z1079,(R (R Z4683 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u102 Z2058 102),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2770 u125 125),(R (R Z6753 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,⟨(R u57 Z1248 57),Z5014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),(R (R Z5650 u56 56) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3102,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨Z701,Z4248,Z701,Z701⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5151 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2454,Z2454⟩,⟨Z3341,(R Z6972 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z856 65),Z4482,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5281 u107 107),Z1832,Z1832⟩,⟨(R Z2607 u98 98),Z6307,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3570,(R Z7356 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7490,(R u65 Z31 65)⟩,⟨Z917,Z4567,Z917,Z917⟩,⟨(R u102 Z1903 102),(R Z5423 u91 91),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2646,Z6647,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R Z4915 u84 84),Z1119,Z1119⟩,⟨(R Z2131 u107 107),(R Z5557 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 Z2866 127),(R (R Z6779 u4 4) u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4124 u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1469 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z5693,Z2332,Z2332⟩,⟨(R u126 Z3201 126),(R (R Z6851 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4348 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1657,Z1657⟩,⟨Z2497,Z5841,Z2497,Z2497⟩,⟨Z3430,(R Z7072 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,Z7558,(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R (R (R Z4610 u56 56) u107 107) u120 120),Z977,Z977⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5465 u91 91),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2681,(R (R Z6720 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z4954 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R Z5589 u107 107),Z2185,Z2185⟩,⟨(R u121 Z2951 121),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z649,(R Z4164 u84 84),Z649,Z649⟩,⟨(R u126 Z1535 126),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2370 u38 38),Z5764,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),(R (R Z6875 u4 4) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4387 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,Z5231,Z1726,Z1726⟩,⟨(R u121 Z2538 121),(R (R Z5962 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,Z7241,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z268,Z3739,Z7678,Z268⟩,⟨Z1058,Z4654,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z5484 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2740,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u26 Z450 26),Z4055,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1210,Z4984,Z1210,Z1210⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨(R u57 Z3022 57),(R (R Z6814 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z681,Z4208,Z681,Z681⟩,⟨(R Z1578 u63 63),(R Z5120 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2423,(R Z5790 u107 107),Z2423,Z2423⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4439,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R (R Z5255 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2572,(R (R Z6011 u4 4) u68 68),Z2572,Z2572⟩,⟨Z3530,(R Z7322 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3778,Z7828,(R u7 Z309 7)⟩,⟨Z1088,(R (R Z4699 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u102 Z2071 102),Z5514,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2781 62),(R (R Z6757 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4090,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5021 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z5666,Z2285,Z2285⟩,⟨Z3114,(R (R Z6833 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z705,(R Z4319 u91 91),Z705,Z705⟩,⟨Z1635,(R (R Z5158 u84 84) u107 107),Z1635,Z1635⟩,⟨Z2463,Z5817,Z2463,Z2463⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z873 26),Z4494,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1850,Z5288,Z1850,Z1850⟩,⟨(R Z2612 u98 98),Z6394,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3579,Z7384,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7406,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R (R Z4504 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5295 u56 56) u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2629,Z6486,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),(R (R Z4711 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5542 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2807 126),(R (R Z6762 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4099,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,Z5030,Z1358,Z1358⟩,⟨Z2295,(R Z5674 u107 107),Z2295,Z2295⟩,⟨Z3119,(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4334 u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨(R Z2479 u64 64),Z5824,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3386,Z7018,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7510,(R u1 Z40 1)⟩,⟨Z935,(R (R Z4580 u56 56) u120 120),Z935,Z935⟩,⟨(R u102 Z1952 102),(R Z5436 u91 91),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2663,Z6695,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z3858,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,Z4925,Z1126,Z1126⟩,⟨Z2145,Z5566,Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R (R Z6784 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4142 u84 84),Z621,Z621⟩,⟨Z1481,(R Z5060 u84 84),Z1481,Z1481⟩,⟨(R Z2344 u125 125),Z5703,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3206 126),(R (R (R Z6858 u4 4) u68 68) u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z754,(R (R (R Z4359 u56 56) u91 91) u120 120),Z754,Z754⟩,⟨(R u1 Z1668 1),(R (R Z5213 u91 91) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2504,(R (R Z5850 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3449,(R Z7135 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z194,Z3710,(R Z7591 u28 28),Z194⟩,⟨Z1023,Z4624,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2700,(R (R Z6725 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z4960 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5611,Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R (R Z6801 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R Z4172 u84 84),Z654,Z654⟩,⟨(R Z1547 u90 90),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2386 126),Z5770,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z6881 u4 4) u68 68),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z797 76),Z4406,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1773,Z5240,Z1773,Z1773⟩,⟨(R u121 Z2548 121),(R (R Z5975 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,Z7287,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z287,Z3756,Z7714,Z287⟩,⟨Z1070,Z4666,Z1070,Z1070⟩,⟨Z2024,(R Z5490 u91 91),Z2024,Z2024⟩,⟨Z2749,(R (R Z6745 u4 4) u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z470 76),Z4066,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1232 u120 120),Z4995,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,Z5639,Z2250,Z2250⟩,⟨(R u121 Z3046 121),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,Z4223,Z689,Z689⟩,⟨(R u127 Z1589 127),(R Z5125 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2430 127),(R Z5797 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3325,Z6934,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4458 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z5271,Z1820,Z1820⟩,⟨(R Z2582 u58 58),Z6038,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3611,(R Z7446 u28 28),(R u65 Z24 65)⟩,⟨Z909,(R Z4556 u107 107),Z909,Z909⟩,⟨(R Z1893 u38 38),Z5301,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2637,(R Z6562 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R (R Z4723 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z5547,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2825,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z588 76),Z4108,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1365 u28 28),Z5037,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,Z5680,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4339 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R Z5176 u84 84),Z1650,Z1650⟩,⟨Z2485,Z5830,Z2485,Z2485⟩,⟨Z3415,Z7037,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7515,(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4592 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1960 102),(R Z5444 u91 91),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2668,(R (R Z6713 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z3862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z4930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2154,(R (R Z5574 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z2943 57),(R (R Z6788 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z631,(R (R Z4154 u84 84) u107 107),Z631,Z631⟩,⟨Z1490,(R Z5067 u84 84),Z1490,Z1490⟩,⟨Z2348,(R Z5755 u107 107),Z2348,Z2348⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6864 u4 4) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z778,Z4370,Z778,Z778⟩,⟨(R u65 Z1700 65),(R Z5218 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R Z7178 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3716,Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z4630,Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R (R Z5475 u91 91) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6729 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3923,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z4969,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,(R Z5618 u107 107),Z2202,Z2202⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6807 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z665,(R (R (R Z4179 u56 56) u84 84) u120 120),Z665,Z665⟩,⟨Z1556,(R Z5107 u84 84),Z1556,Z1556⟩,⟨(R u126 Z2393 126),(R (R Z5776 u56 56) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6892,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z801 76),Z4414,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,(R (R Z5244 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2560,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2560,Z2560⟩,⟨Z3517,(R Z7297 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z3760,(R Z7749 u28 28),(R u102 Z291 102)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5495 u91 91),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z2766 u125 125),(R (R Z6750 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4074,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5000,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,(R (R Z5644 u56 56) u120 120),Z2259,Z2259⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6823 u4 4) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4242 u56 56) u120 120),Z695,Z695⟩,⟨Z1606,(R (R Z5148 u84 84) u107 107),Z1606,Z1606⟩,⟨(R u127 Z2441 127),(R Z5803 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3333,Z6947,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4474,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5277 u107 107),Z1826,Z1826⟩,⟨Z2587,Z6227,Z2587,Z2587⟩,⟨Z3566,Z7347,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7472,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4562,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R (R Z5310 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2643,Z6595,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z329 71),Z3830,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z4911 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5553 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,(R (R Z6773 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z595 76),Z4114,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,(R (R Z5044 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2321,Z5689,Z2321,Z2321⟩,⟨(R u62 Z3191 62),(R (R (R Z6848 u4 4) u68 68) u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4344 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1654,Z1654⟩,⟨Z2489,Z5838,Z2489,Z2489⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7544 u98 98),(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R Z4600 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z5450 u91 91),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2675,(R (R Z6717 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R Z4934 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u58 58),Z5582,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2947 57),(R (R Z6793 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4160 u84 84),Z644,Z644⟩,⟨(R Z1498 u125 125),(R Z5071 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2360 62),(R Z5759 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u127 Z3245 127),(R (R Z6868 u4 4) u68 68),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z785 76),Z4382,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1706 u98 98),Z5225,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u57 Z2522 57),(R (R Z5875 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3470,(R Z7217 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R Z7633 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z4642,Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R (R Z5479 u91 91) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2726,(R (R Z6734 u4 4) u68 68),Z2726,Z2726⟩⟩,⟨⟨Z436,(R Z4050 u84 84),Z436,Z436⟩,⟨Z1182,Z4975,Z1182,Z1182⟩,⟨Z2212,Z5626,Z2212,Z2212⟩,⟨Z3018,(R (R Z6811 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z678 u30 30),(R Z4195 u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1565,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1565,Z1565⟩,⟨Z2406,Z5784,Z2406,Z2406⟩,⟨(R u126 Z3303 126),Z6918,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z808,Z4431,Z808,Z808⟩,⟨Z1797,Z5250,Z1797,Z1797⟩,⟨Z2566,(R (R Z6003 u4 4) u68 68),Z2566,Z2566⟩,⟨Z3524,Z7308,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3767,(R Z7768 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R (R Z4684 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2061,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2061,Z2061⟩,⟨(R Z2771 u125 125),(R (R (R Z6754 u4 4) u28 28) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z509,Z4084,Z509,Z509⟩,⟨(R u121 Z1279 121),Z5015,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,(R Z5663 u107 107),Z2282,Z2282⟩,⟨Z3105,(R (R Z6830 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z702,(R Z4314 u91 91),Z702,Z702⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5153 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2456,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2456,Z2456⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z859,Z4483,Z859,Z859⟩,⟨Z1835,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1835,Z1835⟩,⟨Z2608,Z6342,Z2608,Z2608⟩,⟨Z3572,Z7364,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,Z7497,(R u65 Z32 65)⟩,⟨Z919,Z4570,Z919,Z919⟩,⟨(R u102 Z1905 102),(R Z5424 u91 91),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2649,Z6666,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z3839,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z4917 u84 84),Z1121,Z1121⟩,⟨Z2136,Z5559,Z2136,Z2136⟩,⟨(R u127 Z2868 127),(R (R Z6780 u4 4) u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z599,(R (R Z4131 u84 84) u91 91),Z599,Z599⟩,⟨(R Z1470 u30 30),Z5052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,(R (R Z5695 u56 56) u120 120),Z2334,Z2334⟩,⟨(R u126 Z3202 126),(R (R Z6852 u4 4) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4350 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,(R Z5208 u91 91),Z1658,Z1658⟩,⟨Z2498,(R (R Z5844 u56 56) u120 120),Z2498,Z2498⟩,⟨Z3441,Z7073,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R (R Z4612 u56 56) u107 107) u120 120),Z983,Z983⟩,⟨(R u102 (R Z1976 u98 98) 102),(R Z5466 u91 91),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨Z2682,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z4956 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u98 98),Z5591,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2952 121),(R (R Z6797 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z650,(R Z4166 u84 84),Z650,Z650⟩,⟨(R u126 Z1536 126),(R (R Z5095 u84 84) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),(R (R Z5765 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3255 127),(R (R Z6876 u4 4) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z791 76),Z4390,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1734 u38 38),(R (R Z5232 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2541 121),(R (R Z5963 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3493,Z7244,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3741,(R Z7688 u28 28),(R Z269 u38 38)⟩,⟨Z1060,Z4660,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2741,(R (R (R Z6740 u4 4) u68 68) u98 98),Z2741,Z2741⟩⟩,⟨⟨(R u26 Z459 26),(R Z4061 u91 91),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1222,Z4985,Z1222,Z1222⟩,⟨Z2244,Z5634,Z2244,Z2244⟩,⟨(R u57 Z3032 57),(R (R Z6815 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,Z4214,Z683,Z683⟩,⟨Z1581,(R Z5121 u84 84),Z1581,Z1581⟩,⟨(R Z2425 u63 63),(R Z5792 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4440,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z5256,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2573,(R (R Z6014 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3531,Z7326,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3780,Z7830,(R u7 Z316 7)⟩,⟨Z1089,(R (R Z4700 u56 56) u120 120),Z1089,Z1089⟩,⟨Z2074,Z5517,Z2074,Z2074⟩,⟨(R u62 Z2790 62),(R (R Z6758 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4091,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5023 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),Z5668,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3115,(R (R Z6834 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z707 7),(R Z4322 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5159 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2469,Z5818,Z2469,Z2469⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z875 26),Z4496,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1852,(R (R Z5289 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2613,Z6395,Z2613,Z2613⟩,⟨Z3589,Z7385,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38802 ok38802)
