import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470088780) (lf 8191237164420267802660) (lf 57349)) (node (lf 11745468587) (lf 1144034160575987736) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 139649520484438) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 1103492969715548186) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 86321394720901) (lf 1144014369970962486) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499315) (lf 119857237147720) (lf 1499315) (lf 1499315)) (node (lf 1558297154224275482) (lf 126456722931784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140203706269886) (lf 765703205245239334) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 116558232961156) (lf 126452897726550) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 1144014369366392872) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 126450683002952) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 12885229592) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 1117021358502264872) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 8265123246295321624660) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 6125039690877872898070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 100064618266664) (lf 999900283486847014) (lf 1597579)) (node (lf 130303739076749) (lf 11544002600) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 136350985551972) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023603) (lf 675621317093015572) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 131954281152523) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 116558702346324) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 1053958873923010644) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 891809492369981488) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 1080983766396960858) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624713411) (lf 126450682888232) (lf 13624713411) (lf 13624713411)) (node (lf 6778560549) (lf 1144037459110920264) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 7453250294686092181516) (lf 3244369) (lf 3244369))) (node (node (lf 1008894837821505680) (lf 11543543832) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 1144014372453990454) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 1117015860944044118) (lf 15906726061) (lf 15906726061)) (node (lf 3359103) (lf 936849887629803542) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 131948911853579) (lf 7453367408067613327408) (lf 13221601413)) (node (lf 7449600047) (lf 11544002636) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215052822) (lf 1008906378532159542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 101165137199126) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 128651921014856) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 126454307012708) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 1035951072483262560) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 909834885995774020) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 128649974808587) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 1008922871206674472) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108016365720846534) (lf 981901273039798348) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 7969669061156398088212) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 136352327729176) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 119858310889544) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 9371981937213971415130) (lf 140203907735787) (lf 140203907735787)) (node (lf 9328721944) (lf 7453250302382673575962) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 9195012228) (lf 136350985551883) (lf 7674737355146901635140) (lf 9195012228)) (node (lf 11216124826914795094032) (lf 1053942378832674870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972287513) (lf 8486511180285328752694) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007277) (lf 101165808287776) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 136348770959436) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 123156845821992) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 1144050657679884408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 5682263784414951669772) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 1117024657037197323) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 1080983764853276712) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098341) (lf 1144037459110920268) (lf 8121098341) (lf 8121098341)) (node (lf 3424613) (lf 891813891221798932) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 136347495530520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353743) (lf 116559775973460) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 1080992560946430052) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 136348502523928) (lf 7969786161343779700768) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 548899) (lf 10470088790) (lf 8191291207615796346916) (lf 548899)) (node (lf 11745452195) (lf 1117015860944044056) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 1053962171115716698) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 134702523793446) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 12885524491) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 417829) (lf 128653330301000) (lf 417829) (lf 417829)) (node (lf 122610379350219) (lf 139650862661704) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 891803994811842598) (lf 3293443) (lf 3293443))) (node (node (lf 47830433718291) (lf 128649974693899) (lf 47830433718291) (lf 47830433718291)) (node (lf 869299194036617376) (lf 12885606440) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013430876934635680) (lf 139646433149000) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591))) (node (node (lf 53328528744465) (lf 119852807553048) (lf 53328528744465) (lf 53328528744465)) (node (lf 1053962173196812426) (lf 105565331488822) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407546245291) (lf 9150593983432754987092) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424627) (lf 7969732112650693017622) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 9060286504) (lf 7453376409769309945894) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 10469605416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1144040760733057126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019663920054450) (lf 792714907404861460) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695879) (lf 116557292929096) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 123155772080214) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 123158187999318) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 104465953783870) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1144034160575987723) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 139646433034280) (lf 14161600707) (lf 14161600707)) (node (lf 7449927751) (lf 136347495727176) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 828759097855049740) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880453062800) (lf 139649520484376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449747535) (lf 12886310998) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 139646433263702) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 7453367393773962166294) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7231862348606289805445) (lf 100067101294603) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 126455381196902) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 1080963973643829302) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 936831194992607254) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 136348502523976) (lf 10805715081) (lf 10805715081)) (node (lf 12819194011) (lf 139648446742628) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862815) (lf 1144037463540351072) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 909835985507401798) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 139646433263627) (lf 121506572230797) (lf 121506572230797)) (node (lf 14228693124) (lf 1080980466318344232) (lf 14228693124) (lf 14228693124)) (node (lf 1108016365720617126) (lf 123151745466444) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 7010501419716539875348) (lf 3162463) (lf 3162463))) (node (node (lf 6778298403) (lf 123151745351704) (lf 6778298403) (lf 6778298403)) (node (lf 1712209) (lf 128654404042824) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 1035951066443448416) (lf 132507192058063) (lf 132507192058063)) (node (lf 116553869885451) (lf 972878684917268506) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 106507) (lf 100064618446902) (lf 8191291225207982391364) (lf 106507)) (node (lf 106114751766673) (lf 116561118724180) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1144014369366769718) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 972865489569775648) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 981901276059746388) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 131952938975272) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738332016672) (lf 131948912148552) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506485) (lf 6272559594774731063308) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 11544002584) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 1035951066443415592) (lf 5436416071) (lf 5436416071)) (node (lf 8120999977) (lf 136347495727180) (lf 8120999977) (lf 8120999977)) (node (lf 3359083) (lf 7969849205141493235732) (lf 3359083) (lf 3359083))) (node (node (lf 819750800901554310) (lf 116554944118808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131955422773392) (lf 1035944474071318612) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372022478413690945710) (lf 9150666050922397696102) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 10469310471) (lf 8191327234213792120864) (lf 10469310471) (lf 10469310471))))) (node (node (node (node (lf 1204357) (lf 123155772080139) (lf 828755801064947750) (lf 1204357)) (node (lf 97318390292645) (lf 131948912345112) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 123156845854816) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 747674513084563468) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 119859653066763) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 10469687372) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 12885721164) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 999890385868931110) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 139647037456470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115221553312) (lf 131954281152552) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 1053962166686400584) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7674539165976971395084) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 136347495235608) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 100067101556790) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 9371999948313946046548) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 7305658333195195957270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 116557561364520) (lf 8781559997477323096102) (lf 4630618117)) (node (lf 3288719399) (lf 123155772080168) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1144050656337707128) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 936830095480979476) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 119855827861576) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 139648446742614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 136352327729238) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 114361558433872) (lf 3522841) (lf 3522841))) (node (node (lf 120407194837147) (lf 1053965465221333003) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 123151745384488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 1117019159478976584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7674755338759085572108) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 12885491736) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 126456723505254) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 1008926170010091610) (lf 69826572574767) (lf 69826572574767)) (node (lf 10470088728) (lf 7674755344256643710998) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 581639) (lf 116559775957003) (lf 972885284000301124) (lf 581639)) (node (lf 12819226791) (lf 105565331357750) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348761) (lf 100062269636662) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 747682209665957914) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 139646433034251) (lf 14027071633) (lf 14027071633)) (node (lf 12752076954) (lf 1144042958682570858) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708908190) (lf 136352327729252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 1071965572093034566) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 1080990363735162982) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 6711590952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040457) (lf 139646433149004) (lf 6913040457) (lf 6913040457)) (node (lf 3375457) (lf 7969732111551181389844) (lf 3375457) (lf 3375457))) (node (node (lf 11544076450) (lf 131948912115736) (lf 11544076450) (lf 11544076450)) (node (lf 53331750395977) (lf 11543429196) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485287) (lf 9371981940512506298464) (lf 140203773485287) (lf 140203773485287)) (node (lf 123154362794008) (lf 7969732118148251156512) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1155211) (lf 981884780365135883) (lf 8781587036667273412678) (lf 1155211)) (node (lf 864788446912544912) (lf 12886179940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007636) (lf 9371999931821271629878) (lf 136354476007636) (lf 136354476007636)) (node (lf 1720444884563509310) (lf 101166076723236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1677893651) (lf 1035944471588290644) (lf 1677893651) (lf 1677893651)) (node (lf 12819292335) (lf 100060658843688) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212065) (lf 116554944118856) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424567) (lf 7231790286609372577804) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 10469687320) (lf 10805829787) (lf 10805829787)) (node (lf 5973286981) (lf 128649974808616) (lf 5973286981) (lf 5973286981)) (node (lf 7583899689) (lf 1144046255204073548) (lf 7583899689) (lf 7583899689)) (node (lf 3506539) (lf 8191237155624174780436) (lf 3506539) (lf 3506539))) (node (node (lf 8486322024707295297670) (lf 123151745466392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1144030865128407124) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 134701181370404) (lf 62129856716849) (lf 62129856716849)) (node (lf 11544002699) (lf 855785095276511268) (lf 11544002699) (lf 11544002699))))) (node (node (node (node (lf 1335431) (lf 128653330300939) (lf 891813892429758502) (lf 1335431)) (node (lf 130303739125925) (lf 1144040757645852696) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 1144037462198173792) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007251) (lf 891789701160681484) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 12886040676) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 128653330301004) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 136352327729228) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 936842190108885034) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 1035947770123173978) (lf 100066162565254) (lf 100066162565254)) (node (lf 5033746499) (lf 116553870278696) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 123152013983816) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 8191093036038052151308) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 11543314456) (lf 123705863938193) (lf 123705863938193)) (node (lf 12248998395249496195084) (lf 1035927981396901942) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071986469458493610) (lf 1117012562409111638) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3539321) (lf 7231916392896497319958) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 123151745089547) (lf 8781650069469870669862) (lf 11074084997)) (node (lf 4228243499) (lf 131951865233448) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1116998272918945846) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 738672811387944982) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 6711476235) (lf 5435957261) (lf 5435957261)) (node (lf 12886417590) (lf 123155772112992) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451415) (lf 1053962172457893978) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 882809989696618558) (lf 3293467) (lf 3293467))) (node (node (lf 14698143899) (lf 1144037459715145824) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 131948912148520) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 1144042956669141064) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 6051207677487115059220) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 119859653066776) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 139650863038590) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 1053962166686482522) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 100064618266648) (lf 8191327228716233981974) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1630343) (lf 126455380754443) (lf 999910180299456586) (lf 1630343)) (node (lf 62125695639569) (lf 100066027814966) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287332425) (lf 1008906378532274230) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437688) (lf 936833394015862810) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812127763) (lf 126450682920971) (lf 1812127763) (lf 1812127763)) (node (lf 1432179319744348190) (lf 11543347240) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1144036915530023070) (lf 1144040762075234406) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 999913475613114448) (lf 3211569) (lf 3211569))) (node (node (lf 990878240020267148) (lf 1117021358502264839) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177349128326) (lf 1008926169741606952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584145449) (lf 1117012562409111628) (lf 7584145449) (lf 7584145449)) (node (lf 3490145) (lf 828755799856988180) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 119852807847960) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 126455380754508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485231) (lf 1053968763756265572) (lf 140203773485231) (lf 140203773485231)) (node (lf 9328951320) (lf 828759099197227040) (lf 9328951320) (lf 9328951320)))) (node (node (node (lf 1155085) (lf 1035927979182309430) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 139650862907518) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794139) (lf 12885606472) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 936838891574001700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670533) (lf 119855827861590) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325151) (lf 100062269456424) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961617) (lf 1144030862041055304) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244351) (lf 8191020978444014092300) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 128653330300952) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 1080990361923141672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 116554944135252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7969930269934786052116) (lf 3285391) (lf 3285391))) (node (node (lf 3288670245) (lf 1008926169741606936) (lf 3288670245) (lf 3288670245)) (node (lf 5704933395) (lf 126455380754518) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 1103463281961631756) (lf 132507192107185) (lf 132507192107185)) (node (lf 12886179851) (lf 1071957877390688292) (lf 12886179851) (lf 12886179851)))))) (node (node (node (node (node (lf 155653) (lf 10469605387) (lf 7969885242734605287460) (lf 155653)) (node (lf 11611234467) (lf 123152013983768) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1008926174841929818) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 134702523777060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95118293082253) (lf 12886007880) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 123155772080200) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 128655746220104) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 792724803009511462) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 126450683002891) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 12885491752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 128649974693960) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 7453160222693544607756) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 4832165912) (lf 14966841503) (lf 14966841503)) (node (lf 981897982089117834) (lf 1144042956669141032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630361895557480490) (lf 981901273710936148) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506545) (lf 7969714098252183502870) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1335443) (lf 100059182333963) (lf 1071957877524906022) (lf 1335443)) (node (lf 792728653582860428) (lf 100066027552808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 139649520484452) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 720657313366802452) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 136352327852152) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1035944472997576788) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1080980471687282772) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 936845488643768368) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233365) (lf 1117012562409111563) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 128649974579240) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 126450683117640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 7674611223571009454092) (lf 3260753) (lf 3260753))) (node (node (lf 1008911880453079196) (lf 128654404042776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465227) (lf 12886310984) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 126450683117654) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 972878684648833046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 131950724382760) (lf 8191246178216592326704) (lf 11074183301)) (node (lf 11879702699) (lf 116559776546900) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 100062269603894) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 882787999464062998) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 128649974579211) (lf 10805715085) (lf 10805715085)) (node (lf 16644571321) (lf 128653330301028) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 1053965470992777312) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 936856483760046148) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682651) (lf 131948912345099) (lf 121506840682651) (lf 121506840682651)) (node (lf 13222035588) (lf 116554944118824) (lf 13222035588) (lf 13222035588)) (node (lf 1108016365720846502) (lf 1080980466318344268) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 8191029990041315360788) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 5100863512) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 123156845822024) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 9150639022727563657306) (lf 132507192090831) (lf 132507192090831)) (node (lf 9060319256) (lf 7674611231267590848538) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 9664798854) (lf 139649520484363) (lf 7969885260326791331908) (lf 9664798854)) (node (lf 106114751783085) (lf 1080963976596946998) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 8855446061760190873654) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 882793497022201888) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 139646433067019) (lf 10403111059) (lf 10403111059)) (node (lf 12953575583) (lf 11543543848) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 119852807848008) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 5903624713299868942348) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 1144046255204073483) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1117012562409111592) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584129097) (lf 126450683117644) (lf 7584129097) (lf 7584129097)) (node (lf 3457381) (lf 936849887495585812) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952352403462) (lf 116554004594712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353681) (lf 981901278542774356) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 1117021358502264932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 136347495104523) (lf 8781442900588476366880) (lf 136347495104523) (lf 136347495104523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469687307) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1144037459110920216) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369429) (lf 1080983768879988826) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 134703329247300) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 116561118134283) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 303125) (lf 131951865233480) (lf 303125) (lf 303125)) (node (lf 122610379350171) (lf 116561118134348) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 909818393321357350) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 131950455947350) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115624272048) (lf 119859653066792) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 1008926169741606984) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7231817308207136849932) (lf 3227975) (lf 3227975))) (node (node (lf 1297054836638023696) (lf 123151745089560) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8634058124478159274122) (lf 100067101442102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 1035944469373681748) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506547) (lf 8191093041535610290198) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1089541) (lf 9328721960) (lf 7674737338654227218470) (lf 1089541)) (node (lf 1062946280693858444) (lf 116558702215208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1080992564973011050) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 101165002981396) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 116553870278667) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 10469802070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 12885721174) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227927) (lf 107764488667204) (lf 3227927) (lf 3227927))) (node (node (lf 1270031589404983306) (lf 123152013983755) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15235342531) (lf 116553870311464) (lf 15235342531) (lf 15235342531)) (node (lf 7449927719) (lf 139646433263688) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 936849886958714892) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 981884780365135896) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 119859653738586) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 1144040757645852758) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506559) (lf 7674728322658879438870) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 12886310923) (lf 972881985465417790) (lf 1105927)) (node (lf 11745452199) (lf 128654404452458) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 1116992771199664182) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783927) (lf 972859992011636758) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456905) (lf 136347495497739) (lf 11879456905) (lf 11879456905)) (node (lf 12013887643) (lf 1053968767111741542) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612367) (lf 126456722931812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 936857583271673926) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 1053968763756265483) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1144030862041055272) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6711590988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244383) (lf 7231862348601457147924) (lf 3244383) (lf 3244383))) (node (node (lf 6778331173) (lf 6711476248) (lf 6778331173) (lf 6778331173)) (node (lf 53331750412365) (lf 131952938975304) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 1117015860944076896) (lf 132507192058031) (lf 132507192058031)) (node (lf 9060401176) (lf 999900282681540634) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 8781587035567761784900) (lf 221195)) (node (lf 132504104607917) (lf 12886179926) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426767385) (lf 8855473083357955145782) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826438225983) (lf 747687707224096804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 981901273039798283) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 136350985551912) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401054597152) (lf 136347495530568) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 6493920523659648335884) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 100066027552792) (lf 4228112407) (lf 4228112407)) (node (lf 5973286983) (lf 1053965465221333032) (lf 5973286983) (lf 5973286983)) (node (lf 6778593321) (lf 1080990361923141708) (lf 6778593321) (lf 6778593321)) (node (lf 3391851) (lf 7453367392674450538516) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 1053958868151468056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670224) (lf 1053958872580833364) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 9150666053121420951658) (lf 1974385) (lf 1974385)) (node (lf 10469310475) (lf 828753601907441700) (lf 10469310475) (lf 10469310475))))) (node (node (node (node (lf 1335429) (lf 10469801995) (lf 828759099599880230) (lf 1335429)) (node (lf 97318390292621) (lf 136347495727128) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1035951071141085280) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 792710509358350348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 123158187999243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 123155772080204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 126456722931788) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 1071947979906990118) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 139646433148939) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 136352327729192) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1080983764853276744) (lf 15772475619) (lf 15772475619)) (node (lf 3375437) (lf 6272613637970259607564) (lf 3375437) (lf 3375437))) (node (node (lf 123705863954589) (lf 139646432772120) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 981884785868357686) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 9372062998708729348180) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 7674593214670058078230) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 7969930279830390702118) (lf 4630814725)) (node (lf 4228259887) (lf 10469802024) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 105565330669622) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 972858892500008980) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 123154362794056) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1008926173768187994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 139650862661718) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 118759604944984) (lf 3162395) (lf 3162395))) (node (node (lf 10537361555) (lf 1080987064931844192) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 6711509032) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1144040757645852744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 8191264172823892541452) (lf 3539285) (lf 3539285))) (node (node (lf 6644097059) (lf 12885524504) (lf 6644097059) (lf 6644097059)) (node (lf 7449862223) (lf 128655746760810) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 8486511200076538052698) (lf 69826438324327) (lf 69826438324327)) (node (lf 10469179403) (lf 7969930271034297679894) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 1122439) (lf 119858310889483) (lf 999906881764573252) (lf 1122439)) (node (lf 16040452263) (lf 100066027700278) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 1035927976699068470) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307161176) (lf 101165405634586) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 9060401228) (lf 14027202705) (lf 14027202705)) (node (lf 11946770586) (lf 100067101294632) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621479582) (lf 139650862661732) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 936859782294929482) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 1117019159478976523) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 126450683002920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040425) (lf 1008926169741606988) (lf 6913040425) (lf 6913040425)) (node (lf 3408225) (lf 8781388850795878055956) (lf 3408225) (lf 3408225))) (node (node (lf 11074289796) (lf 136347495497752) (lf 11074289796) (lf 11074289796)) (node (lf 62127843418185) (lf 119858310889548) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994831) (lf 9150639026026098540640) (lf 131407411994831) (lf 131407411994831)) (node (lf 123151744958475) (lf 8191093047033168429088) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 1269899) (lf 1008906378532012043) (lf 8191327255104513048646) (lf 1269899)) (node (lf 1080969475564880044) (lf 126456723374182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16644776148) (lf 9372062982216054931510) (lf 16644776148) (lf 16644776148)) (node (lf 140204310388959) (lf 882795696045457444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1677893637) (lf 1035944469373550603) (lf 1677893637) (lf 1677893637)) (node (lf 12819292319) (lf 100061329932328) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179345) (lf 1035944469373550664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506487) (lf 7305577262904345001996) (lf 3506487) (lf 3506487))) (node (node (lf 10805829783) (lf 123155772080152) (lf 10805829783) (lf 10805829783)) (node (lf 5973352521) (lf 131948912345128) (lf 5973352521) (lf 5973352521)) (node (lf 8120770601) (lf 1144050653250650188) (lf 8120770601) (lf 8120770601)) (node (lf 3162479) (lf 7674737328758622568468) (lf 3162479) (lf 3162479))) (node (node (lf 26940786663461) (lf 126450683002904) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 119858310889558) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 16443179144) (lf 7583965233) (lf 7583965233)) (node (lf 100066028216374) (lf 936849888569327652) (lf 100066028216374) (lf 100066028216374))))) (node (node (node (node (lf 1597575) (lf 136349911810059) (lf 909828290939273254) (lf 1597575)) (node (lf 130303739125901) (lf 1117021358502264856) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 126455380754532) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 909804099670196236) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 126456723202150) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 131951865233484) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 139650862661708) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 972870987127914538) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 1035947767908483083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6644359235) (lf 5771952168) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 1035951066443415624) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 828753600296828940) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 11543347224) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104460) (lf 1053942379906416694) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1062978719843958954) (lf 123152013983830) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 9328951336) (lf 972878685991010346) (lf 13221568645)) (node (lf 7449468971) (lf 100067102130230) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 100060658991158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 747680010642702358) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 9328951368) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 1035951070067343456) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 1080983770222166106) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 891817188951375934) (lf 3178785) (lf 3178785))) (node (node (lf 14698111123) (lf 1144037459110920203) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 139646433067048) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 1117024657037197384) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 6124994653782087483412) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 12885721112) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 11543347272) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 1080983764853358682) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 12886007832) (lf 6125039693076896153626) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 79174032212100) (lf 128654404042763) (lf 972891881070067792) (lf 79174032212100)) (node (lf 1369121227842846736) (lf 1008906382558887990) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769429) (lf 100062269718582) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 738678308946083872) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570224147) (lf 128649974611979) (lf 5570224147) (lf 5570224147)) (node (lf 1432213954964602910) (lf 116559775957032) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1843297) (lf 1117021363334217834) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 999917873659625560) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489035404) (lf 1117021358502264843) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126457193447558) (lf 119853479051304) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121016393) (lf 123152013983820) (lf 8121016393) (lf 8121016393)) (node (lf 3514795) (lf 828759098391920660) (lf 3514795) (lf 3514795))) (node (node (lf 56627600613411) (lf 123151745384472) (lf 56627600613411) (lf 56627600613411)) (node (lf 101553901283135817486237712) (lf 128654404042828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452495) (lf 1080990361923141732) (lf 140203773452495) (lf 140203773452495)) (node (lf 126450682494987) (lf 7231916398394055458848) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 1206973497100812292) (lf 1080963975187660854) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080969475564863632) (lf 10469605448) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909840411) (lf 119859653066824) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 972867688593031204) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85771907383428) (lf 119852807929867) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551833775) (lf 1035927976698888232) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961569) (lf 119852807929928) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277119) (lf 8781316788803793485836) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 131951865233432) (lf 12819095707) (lf 12819095707)) (node (lf 120410416439491) (lf 1117019159478976552) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 1035944469373567060) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 8191327227616722354196) (lf 3309935) (lf 3309935))) (node (node (lf 1400875) (lf 119853479051288) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 128654404042838) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1103466580496564236) (lf 132507191877809) (lf 132507191877809)) (node (lf 12886179979) (lf 7674701308757696561188) (lf 12886179979) (lf 12886179979)))))) (node (node (node (node (node (lf 286731) (lf 116558702633044) (lf 8191246171619522560036) (lf 286731)) (node (lf 129204227498147) (lf 1035951066443415576) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 119858310971482) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 1103486373316771876) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 95118293049477) (lf 12885491723) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 10469802056) (lf 1466531) (lf 1466531)) (node (lf 1558295504352788506) (lf 131954281152584) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 101166210940966) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747780) (lf 126453166162006) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691323553) (lf 12885524520) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 131948912230472) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 7674521151578461880332) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 5100601368) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 1117024657037197352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164155175485482) (lf 9150566961834990714964) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 7010501420816051503126) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 12886007848) (lf 7969849215037097885734) (lf 1597587)) (node (lf 1062946280693907620) (lf 12886179880) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 1053968768185483366) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 738671711876317204) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 136352327729163) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 1080980469271363668) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1117009268706312276) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 972874285662797872) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454868) (lf 1117012563684425818) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235326147) (lf 131948912115752) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 128649974808648) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 8191120057635816423436) (lf 3293521) (lf 3293521))) (node (node (lf 8265006124671624773776) (lf 131952938975256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465223) (lf 12886310988) (lf 5436465223) (lf 5436465223)) (node (lf 131957302050988) (lf 128649974808662) (lf 131957302050988) (lf 131957302050988)) (node (lf 3408255) (lf 999900282413105174) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 136347495235595) (lf 8191327243009885143088) (lf 13221666949)) (node (lf 11879702695) (lf 11544002646) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1035927976699035702) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 891795198718820374) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 131948912115723) (lf 11879456909) (lf 11879456909)) (node (lf 12819259563) (lf 131951865233508) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195679) (lf 1080987068757049440) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 972885280779075652) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 136347495727115) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 1035944469373550632) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071983720075411622) (lf 1117009263874179148) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 7231844334202947633172) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 116553870278680) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 11543543880) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 9150666044325327929434) (lf 132507192090799) (lf 132507192090799)) (node (lf 5100470283) (lf 8191120065332397817882) (lf 5100470283) (lf 5100470283)))) (node (node (node (lf 9664798852) (lf 105565331185718) (lf 8191246189211708604484) (lf 9664798852)) (node (lf 132503030849709) (lf 12886179912) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 1035927976699265078) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 891800696276959264) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 116557292945492) (lf 12013723795) (lf 12013723795)) (node (lf 17114341567) (lf 126455380754472) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315872) (lf 6711509064) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1144050653250650123) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 1144034160575987752) (lf 4899528773) (lf 4899528773)) (node (lf 7584129065) (lf 128649974808652) (lf 7584129065) (lf 7584129065)) (node (lf 3506533) (lf 999900282278887444) (lf 3506533) (lf 3506533))) (node (node (lf 127005875298467) (lf 981901273039798296) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430990) (lf 1008922876307046484) (lf 131956429430990) (lf 131956429430990)) (node (lf 9372026984762365821102) (lf 1117024657037197412) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 136348770959384) (lf 936849888300892192) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 1106053) (lf 119857237516378) (lf 8191327236412815376420) (lf 1106053)) (node (lf 15771984035) (lf 126450683117592) (lf 15771984035) (lf 15771984035)) (node (lf 46734814781461) (lf 1117012565899018330) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 666609719791747084) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 12886007894) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 169328146415636) (lf 136349911810120) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510733373595) (lf 12885606476) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 936839991085629478) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 136348502523990) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624272032) (lf 123158187999272) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 119853479051336) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7305604284502109274124) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884619280) (lf 6711214104) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921925) (lf 100067101474870) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 1117009263874310228) (lf 131407411962059) (lf 131407411962059)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 5100601355) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 1433647) (lf 10469687336) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1117021361992040554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 882786899952435220) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 9060401224) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 126454307012694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 128655746220118) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 108864000294982) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 5771984936) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 1053968763756265544) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 7453340366678639755276) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 1008906378532012056) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 123158188621920) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 1117021358502264918) (lf 69826572574823) (lf 69826572574823)) (node (lf 9060401163) (lf 7969876227838769135638) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 11543314443) (lf 909834889216999492) (lf 188423)) (node (lf 12819226795) (lf 136350985846904) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 981884780365316150) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 999881589775908886) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 136348770959432) (lf 14026940553) (lf 14026940553)) (node (lf 12752142506) (lf 1080990364876013670) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612319) (lf 128655746220132) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 972886380290703430) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682645) (lf 1053968765970890854) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 119852807929896) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145509) (lf 126450683002956) (lf 7584145509) (lf 7584145509)) (node (lf 3277151) (lf 7305649324896429572116) (lf 3277151) (lf 3277151))) (node (node (lf 6778298373) (lf 126450682888216) (lf 6778298373) (lf 6778298373)) (node (lf 53331750412361) (lf 136350985551944) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 1144037459110953056) (lf 140203907735759) (lf 140203907735759)) (node (lf 119855827861528) (lf 828752502127362080) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 352267) (lf 100064618528822) (lf 8781560015069509140550) (lf 352267)) (node (lf 132503030833297) (lf 119859653607514) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 9371981917422762115126) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640414) (lf 765702105733611556) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 1008922873824018516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 139649520484392) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212121) (lf 116554004594760) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 828743704692031500) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 10469572632) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1080987063388209192) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098313) (lf 1117021358502264908) (lf 8121098313) (lf 8121098313)) (node (lf 3441003) (lf 7674728321559367811092) (lf 3441003) (lf 3441003))) (node (node (lf 1035927981061849222) (lf 1117009263874179096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080987069898670224) (lf 1080980470345105492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211025) (lf 9372063010803357253738) (lf 7584211025) (lf 7584211025)) (node (lf 10470121512) (lf 8191102056431446442020) (lf 10470121512) (lf 10470121512))))) (node (node (node (node (lf 1597573) (lf 10470121572) (lf 855785095410728998) (lf 1597573)) (node (lf 130304007577771) (lf 139646433263640) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522401300) (lf 1053965469650600032) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 101164466110476) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 12886007908) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 10469802060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 128655746220108) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 101166479376426) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 1008926169741606923) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 139650862661672) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1117012562409111624) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 6493974566855176880140) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454623) (lf 100067101294616) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920104516) (lf 1008906383632629814) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 119853479051350) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3449251) (lf 7969741119849947774998) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 119855827861544) (lf 8781587019075087368230) (lf 9463472261)) (node (lf 7449485359) (lf 126454307012648) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 954868686333313078) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 999880490264281108) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 123151745351691) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 119857237229658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 119859653148762) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 122058139828318) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 126450682921000) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 1080992560946430024) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 8781559983183671934988) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 116561118134296) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 131954281644144) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324271) (lf 9150593986731289870426) (lf 69826438324271) (lf 69826438324271)) (node (lf 9060024344) (lf 8191291199919214952470) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1237127) (lf 123156845821963) (lf 936857586492899398) (lf 1237127)) (node (lf 16040583343) (lf 100066027733046) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 1080963973643862070) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775325369) (lf 882790198487318554) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7674638256168252833928) (lf 119852807847947) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465551409306) (lf 12886310952) (lf 104465551409306) (lf 104465551409306)) (node (lf 9371954918371161129118) (lf 1053968769527660646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 972888579313958986) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489084564) (lf 1144040757645852683) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486173379) (lf 128649974693928) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098343) (lf 119853479051340) (lf 8121098343) (lf 8121098343)) (node (lf 3440993) (lf 828753600833699860) (lf 3440993) (lf 3440993))) (node (node (lf 94569074278532) (lf 139646433034264) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192781) (lf 123156845822028) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 9150666047623862812768) (lf 131407411994799) (lf 131407411994799)) (node (lf 9060515864) (lf 8781388857392947822624) (lf 9060515864) (lf 9060515864)))) (node (node (node (lf 1400971) (lf 1035927978913873974) (lf 8781650087062056714310) (lf 1400971)) (node (lf 1080961229026328720) (lf 128655746629738) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644833497) (lf 12885524552) (lf 16644833497) (lf 16644833497)) (node (lf 140204310388927) (lf 891802895300214820) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704458261) (lf 1053958868151468043) (lf 5704458261) (lf 5704458261)) (node (lf 17114325175) (lf 981884780365135912) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179297) (lf 1080980466318344264) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 7453151215494289850380) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 10469802008) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 136347495727144) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 981901273039814740) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 7969885233938512265236) (lf 3244399) (lf 3244399))) (node (node (lf 2751782949) (lf 136347495612440) (lf 2751782949) (lf 2751782949)) (node (lf 6107603027) (lf 123156845822038) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792661942320) (lf 134703463071814) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 100066027552779) (lf 972878685588357156) (lf 100066027552779) (lf 100066027552779))))) (node (node (node (node (lf 1204363) (lf 139648446816382) (lf 936849888703545382) (lf 1204363)) (node (lf 130304007577765) (lf 1117024657037197336) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 128654404042852) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 936825697434468364) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 126456722931723) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 136349911810124) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 116561118150740) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 101166882029616) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 1053962168632688730) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644392003) (lf 123151745351720) (lf 6644392003) (lf 6644392003)) (node (lf 1053968771877191842) (lf 1080987063388209224) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3178833) (lf 8191102043237306908684) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454609) (lf 11543429144) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495237412451287052) (lf 1080963977670688822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 1035951066443415638) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3219847) (lf 7674638250666331865110) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 936849889374634032) (lf 10000375941)) (node (lf 4228243495) (lf 12886311068) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 954863182198407222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 765694409152217110) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 126450682888203) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 1080987066341130336) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424664121374) (lf 1117012567241195610) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 936853185225162814) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 126450683117579) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 116554004594728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1144046255204073544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 828744804740546580) (lf 3539287) (lf 3539287))) (node (node (lf 11476983971) (lf 126456722931736) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 116559775957064) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 1117012562409193562) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 9060286488) (lf 6272613645666841002010) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 79174032212100) (lf 131952938975243) (lf 999913478834339920) (lf 79174032212100)) (node (lf 11216124826914795094032) (lf 100066027929654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287332377) (lf 1116992771199778870) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521802424) (lf 747685508200841248) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 131948912148491) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070564040734) (lf 11543429160) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690018337) (lf 1144042961098489962) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 1071975467697684568) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 2214846491) (lf 2214846491)) (node (lf 126457663250566) (lf 1035947767908483112) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121016361) (lf 1035951066443415628) (lf 8121016361) (lf 8121016361)) (node (lf 3375461) (lf 7969786154746709934100) (lf 3375461) (lf 3375461))) (node (node (lf 56628003282983) (lf 6711509016) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553901350691461298487312) (lf 136350985551948) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773452463) (lf 1117019159478976612) (lf 140203773452463) (lf 140203773452463)) (node (lf 126453166161944) (lf 7305703374689027883040) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 9887797105876965343236) (lf 1116992772206690358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 116558702215240) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 123158187999304) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243271870) (lf 999889286357303332) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954848892909928580) (lf 123154362794070) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551833759) (lf 1053942375476805672) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890896033) (lf 123151745466440) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309887) (lf 6124994649384040972300) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 136349911810072) (lf 14966579355) (lf 14966579355)) (node (lf 129206509461699) (lf 1144040757645852712) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 1053958868151484500) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 6125012669280108625942) (lf 3342703) (lf 3342703))) (node (node (lf 1342097980609806346) (lf 1053962166686400536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698586323) (lf 131952938975318) (lf 14698586323) (lf 14698586323)) (node (lf 132507057660081) (lf 1103472078591655956) (lf 132507057660081) (lf 132507057660081)) (node (lf 10470088776) (lf 8191210142822503530532) (lf 10470088776) (lf 10470088776)))))) (node (node (node (node (node (lf 548875) (lf 116558702215179) (lf 8191264186018032074788) (lf 548875)) (node (lf 15772000427) (lf 1080987063388209176) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 1035947772606201946) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132506990543024) (lf 1103503965503078436) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6346382602072256233604) (lf 12886040648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 126454307012680) (lf 1466515) (lf 1466515)) (node (lf 12765570287405265141786) (lf 136352327729224) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260675) (lf 882796795557085222) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 128651921014870) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 116561118134312) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976446263456) (lf 136347495612488) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162439) (lf 7969669056758351577100) (lf 3162439) (lf 3162439))) (node (node (lf 53328528793625) (lf 116553870016536) (lf 53328528793625) (lf 53328528793625)) (node (lf 1053962173398212746) (lf 1144046255204073512) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407546245323) (lf 1008922871475208276) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391859) (lf 7674584207470803320854) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 12886040616) (lf 7969876236634862157862) (lf 1597603)) (node (lf 1062946280693907596) (lf 10469572648) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 1117019162968784998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 747678911131074580) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 139650862661643) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 1117009266290393172) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 1144030866470584404) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 999895883427070000) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262868) (lf 1144034161180262490) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13624729795) (lf 136347495497768) (lf 13624729795) (lf 13624729795)) (node (lf 6913024039) (lf 131948912345160) (lf 6913024039) (lf 6913024039)) (node (lf 3342673) (lf 8781415867995595816972) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453079184) (lf 136350985551896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6376005711) (lf 116561118855252) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 136347495727190) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 7969849206241004863510) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 100067101958198) (lf 882809992917844030) (lf 13221798021)) (node (lf 12819243183) (lf 11544002660) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 1053942375476953142) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 909809597228335126) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 131950724382792) (lf 14026940557) (lf 14026940557)) (node (lf 12819259547) (lf 136349911810148) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862863) (lf 1117015865776078944) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 999906878543347780) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 136348770959460) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 1053958868151468072) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108012517094375590) (lf 119852807929932) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 6125057704176870785044) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 5771952152) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 126455380754504) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 9372063002007264231514) (lf 140203907735783) (lf 140203907735783)) (node (lf 116557292929048) (lf 882806692369694746) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1138699) (lf 100064618414134) (lf 7969930296323065118788) (lf 1138699)) (node (lf 132504104607919) (lf 12886179916) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287234073) (lf 1116992771199893558) (lf 53332287234073) (lf 53332287234073)) (node (lf 16376496348) (lf 936836692550746144) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161207443) (lf 116554004594699) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372719) (lf 128654404042792) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457250336) (lf 128649974612040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 6124985642184786214924) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 10469310488) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 123152013983784) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121000009) (lf 131948912345164) (lf 8121000009) (lf 8121000009)) (node (lf 3539301) (lf 1071957876316946452) (lf 3539301) (lf 3539301))) (node (node (lf 127005875364007) (lf 1008922871206674456) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329751184) (lf 116559776088148) (lf 123159329751184) (lf 123159329751184)) (node (lf 9372026984762097385646) (lf 1144050653250650212) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 139647037456408) (lf 8781587015776552484896) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1138821) (lf 119857237147659) (lf 8781650068370359042084) (lf 1138821)) (node (lf 8633859947400709554314) (lf 128649974808600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522516036) (lf 1144034163663290458) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 738667313829806092) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 12885606411) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 139648446742600) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 123158187999308) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 972868788104658982) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 136347495612427) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115624206496) (lf 12885721128) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 1035947767908483144) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 7453178237092054122508) (lf 3293511) (lf 3293511))) (node (node (lf 1297089471455674384) (lf 131948911853592) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921869) (lf 954863188104085558) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 9150639019429028773972) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375481) (lf 7231871356900223533078) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 8191246172719034187814) (lf 2483134469)) (node (lf 3288719403) (lf 119857237147688) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1144042959756312682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 891794099207192596) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 9328836680) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 128653330301014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 131954281152598) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 111063023550538) (lf 3408153) (lf 3408153))) (node (node (lf 10671595675) (lf 1035951066443415563) (lf 10671595675) (lf 10671595675)) (node (lf 15235375299) (lf 119852807847976) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1080990361923141704) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 8191246158425383026700) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 1116992771199516696) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 12886311012) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 1144050653250650198) (lf 69826572574799) (lf 69826572574799)) (node (lf 126452897726475) (lf 7969885235038023893014) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 319495) (lf 11543347211) (lf 936856486981271620) (lf 319495)) (node (lf 16040452267) (lf 139649520730238) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 1008906378532192310) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723958) (lf 1071939183813967894) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 11879587985) (lf 139647037456456) (lf 11879587985) (lf 11879587985)) (node (lf 12752142490) (lf 1117021360918298730) (lf 12752142490) (lf 12752142490)) (node (lf 1144037465621479630) (lf 131954281152612) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162411) (lf 999907978054975558) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 1080990361923141643) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 123151745466408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016421) (lf 136347495612492) (lf 8121016421) (lf 8121016421)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 128649974579224) (lf 94569074278532) (lf 94569074278532)) (node (lf 62127843434569) (lf 139649520484424) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735727) (lf 8855473106447699329120) (lf 140203907735727) (lf 140203907735727)) (node (lf 119852807421963) (lf 7010501426313609642016) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 614411) (lf 981884783385329718) (lf 7969930297422576746566) (lf 614411)) (node (lf 132504104607889) (lf 123158188490848) (lf 132504104607889) (lf 132504104607889)) (node (lf 15034163412) (lf 9150639002936354357302) (lf 15034163412) (lf 15034163412)) (node (lf 1720444884563640382) (lf 792723703497883684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1008922871206674443) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 100060390408232) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025212113) (lf 1008922871206674504) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 7010429357724455305228) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 10469605400) (lf 6375858207) (lf 6375858207)) (node (lf 5436416069) (lf 126450683117608) (lf 5436416069) (lf 5436416069)) (node (lf 8121098281) (lf 1117024657037197388) (lf 8121098281) (lf 8121098281)) (node (lf 3457387) (lf 7969876226739257507860) (lf 3457387) (lf 3457387))) (node (node (lf 1035927981531652230) (lf 119852807929880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131956429430928) (lf 1117009267364134996) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584210993) (lf 134700107628564) (lf 7584210993) (lf 7584210993)) (node (lf 11544002571) (lf 7305703376888051138596) (lf 11544002571) (lf 11544002571))))) (node (node (node (node (lf 1204359) (lf 126454307012619) (lf 882806693175001126) (lf 1204359)) (node (lf 95119232770189) (lf 1080990361923141656) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1117015864433901664) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007267) (lf 882782501905924108) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 12885721099) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 126454307012684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 131954281152588) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 891806193835098154) (lf 3178765) (lf 3178765))) (node (node (lf 100065692762246) (lf 119853479051275) (lf 100065692762246) (lf 100065692762246)) (node (lf 5033730115) (lf 5100863528) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1144034160575987784) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 7453205258689818394636) (lf 3440973) (lf 3440973))) (node (node (lf 106113677893777) (lf 12886310936) (lf 106113677893777) (lf 106113677893777)) (node (lf 12248998395249496195084) (lf 100067101671478) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071986469458690218) (lf 1035947767908483158) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3506553) (lf 7969759134248457289750) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 119852807553035) (lf 8191327237512327004198) (lf 10000343173)) (node (lf 3154468903) (lf 128653330300968) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 105565330898998) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 720658412878430230) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 9060515912) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1144034162589548634) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001951) (lf 1035947773948379226) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 130854232850542) (lf 3277083) (lf 3277083))) (node (node (lf 14698127515) (lf 1117015860944044043) (lf 14698127515) (lf 14698127515)) (node (lf 55530505183301) (lf 128649974612008) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 1117021358502264904) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 8781650055176219508748) (lf 3408215) (lf 3408215))) (node (node (lf 11476967587) (lf 12885606424) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 136352328155256) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 1035947767908565082) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 11542921227) (lf 8781587010278994346006) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 1368199) (lf 11543543819) (lf 972888582535184458) (lf 1368199)) (node (lf 1450033) (lf 954863187030343734) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 8634031089679745056822) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905708437720) (lf 891797397742075930) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 6711509003) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 11543314472) (lf 1564735) (lf 1564735)) (node (lf 1144037465621381278) (lf 1117019164310962278) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178801) (lf 972891877848842320) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084556) (lf 1080992560946429963) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113263053914246) (lf 131948912230440) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584145481) (lf 1080983764853276748) (lf 7584145481) (lf 7584145481)) (node (lf 3473761) (lf 7969741118750436147220) (lf 3473761) (lf 3473761))) (node (node (lf 11544076420) (lf 116553870311448) (lf 11544076420) (lf 11544076420)) (node (lf 62128917192777) (lf 11543543884) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 9372063005305799114848) (lf 140203773485263) (lf 140203773485263)) (node (lf 6711083019) (lf 828753601639006240) (lf 6711083019) (lf 6711083019)))) (node (node (node (lf 1663115) (lf 1035927976698888203) (lf 8781623070961850581072) (lf 1663115)) (node (lf 8855301943827497320592) (lf 136352328024184) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354476007636) (lf 116561118134344) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310257855) (lf 909817293809729572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525670547) (lf 1117009263874179083) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325167) (lf 1008906378532012072) (lf 17114325167) (lf 17114325167)) (node (lf 123710025113761) (lf 1117009263874179144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162431) (lf 7674512144379207122956) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 126454307012632) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 139646433263656) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 1008922871206690900) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260783) (lf 7674755343157132083220) (lf 3260783) (lf 3260783))) (node (node (lf 3288670247) (lf 139646433148952) (lf 3288670247) (lf 3288670247)) (node (lf 5704933443) (lf 11543543894) (lf 5704933443) (lf 5704933443)) (node (lf 132507192107217) (lf 134704671031384) (lf 132507192107217) (lf 132507192107217)) (node (lf 12886179975) (lf 999900283352629284) (lf 12886179975) (lf 12886179975))))) (node (node (node (node (lf 1335435) (lf 11543863336) (lf 972878685722574886) (lf 1335435)) (node (lf 130304007577741) (lf 1144050653250650136) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 131952938975332) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 972854494453497868) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 128655746220043) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 139648446742604) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 116561118265428) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 882802293115224112) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 1053962166686400523) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 6711476264) (lf 13356277955) (lf 13356277955)) (node (lf 6778806309) (lf 1117015860944044104) (lf 6778806309) (lf 6778806309)) (node (lf 3211601) (lf 7010528436916257636364) (lf 3211601) (lf 3211601))) (node (node (lf 864779649745649808) (lf 119858310889496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495239061920055308) (lf 1116992774689718326) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177963) (lf 1080987063388209238) (lf 16175177963) (lf 16175177963)) (node (lf 3416479) (lf 7969786155846221561878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 131948911853575) (lf 999900284157935664) (lf 11074117765)) (node (lf 7449468967) (lf 11544002632) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 100061330079798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 792716006916489238) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 126453166161992) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 1144037461124431968) (lf 16644513974) (lf 16644513974)) (node (lf 105785658223678075989245982) (lf 123158188032096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 891820487486259268) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 126453166162020) (lf 88521223397525) (lf 88521223397525)) (node (lf 14228693186) (lf 981901273039798312) (lf 14228693186) (lf 14228693186)) (node (lf 135805189808295) (lf 1144050653250650184) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7305586274501646270484) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 131954281152536) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 11543429192) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 1144034160576069722) (lf 132507192090855) (lf 132507192090855)) (node (lf 4832034827) (lf 828753601236353050) (lf 4832034827) (lf 4832034827)))) (node (node (node (lf 79174032212100) (lf 136350985674872) (lf 1071975470918910040) (lf 79174032212100)) (node (lf 1369155862660497424) (lf 1035927980323160118) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426865737) (lf 981884781036519478) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905573990584) (lf 792721504474628128) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 136347495530507) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 119858310889512) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 1144046259633373296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326257) (lf 5534689831825006821388) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 1144042956669141003) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 1053962166686400552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912811049) (lf 1117015860944044108) (lf 6912811049) (lf 6912811049)) (node (lf 3391845) (lf 882806691967041556) (lf 3391845) (lf 3391845))) (node (node (lf 56628540153895) (lf 131948912148504) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553901350691461298454544) (lf 139649520484428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762366017742) (lf 1144040757645852772) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 128649974185995) (lf 7674638256163890004000) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 1207006482650996746) (lf 1116992771199516683) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 450611) (lf 10469687368) (lf 450611) (lf 450611)) (node (lf 1558297154224275530) (lf 12885721160) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243140798) (lf 1071946880395362340) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 116558702747794) (lf 123151745466379) (lf 116558702747794) (lf 116558702747794)) (node (lf 9371810785588483047582) (lf 1080963973643681832) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709622460577) (lf 6711590984) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326271) (lf 6493929530858903093260) (lf 3326271) (lf 3326271))) (node (node (lf 12819095703) (lf 11543052312) (lf 12819095703) (lf 12819095703)) (node (lf 129207314800843) (lf 1080992560946429992) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 1117009263874195540) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408241) (lf 828747003898052630) (lf 3408241) (lf 3408241))) (node (node (lf 10994736874783047434250) (lf 1117012562409111576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916739) (lf 136350985551958) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990160) (lf 1103486372645683226) (lf 132507124990160) (lf 132507124990160)) (node (lf 10469572619) (lf 7453367401470543560740) (lf 10469572619) (lf 10469572619)))))))
set_option maxRecDepth 524288 in
private def p29424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac09541ff80da07fa096c06b02590d46028835080f701a403d434f80a20d3a1a9c05106a5078e02781e283c3013c0f04111809a0442087c04d021d0de6037837880fb01a403e407f80d201fa3b0c7950f111ce63ca87388de31e54378475b8f2a1d8238ac79f0e291a163c686848d3f1e6c34f47038f361dca375c7030dd51ac638186b08eb31d6c3ac47478eb61d1a39dc75b0e751cc63ad87308e371d6c38d476f8f021dba38cc7810e311d8e3c087628d131e8c34447698f461da2380c7010ef91c9e38087268e9f1d3c3bd474d8ef21d3235fc7790d7d1c163ce87048c271e2c30946898f0a184a005c68900151a1e343800a8d0b1a14005514180ae4502869c07521a5433603a90cc8cbb18ac32e509580b242521c1c0770705023e038808e811701c404541e980ae07a21c2c07707090e2603b838883e3015c0f841ed80ae07b20f5c05703d507be02b81ee841f01d410744298c5a10a208cc0550231046e02a811a811b01c4046411780aa045a08ac055022910be316842e885718b421544278c5a109a216c62d0859196631586588cb718ac32d508580e6421209ec07302790d6e02c835a86bb01641ae51838c8a195a855c327215541fe02b907e8d9f1b3c0ff51818a3200a28bfc59f0c0d022603880888db308cc05d825a8da31b64368517d82ee13d40d0435f80b20d7a8bdc5a1044d1bf62e086808df31d3c37e46c78d8e1e3437c46b38f361aca8bcc07302fa45b28bbc24f0bd11a961e1854a81271a940495109806a014c884517580721d228b9c307057145c601c909e80c702640528062a2df034c1db80b0a2db034c1dc80b080b70064009805aa2d7032c8b4c05300c5019601d8064a2cf17c41ed47118f3a1c428b2c075048602c21c3c077070d458e13680b0a2c3033c0d0438b80ee0e2a8afcb7916fe16cc5c3515b80ae0914058416782ce01ac8ad515d877213628adc0d905221b728acc09d04f1455e21184768d3f1a7c04941d783ae07823c3c79f0f0e184a8aac4df07bd445633582dc8df71de437d46838016024c88a8682a2a702bc1f6515180aa060408a46b982ce01ac35c514f836e089a35cc2d902561bf43a786b88d431a840495117836a445a8a6c651057d044e02a817f0225452e1fd84af090145262578dcca28f0fd420741fd80da07f28a2c26b039d450e39387010d391a363468726a28309140f4513f87ea118c88243ef87de139289ec7a50e831e7c3a047938f2a1e4a353c6a7012542ce39d875b0f551cae3cf872a8d9f1b3c859825aa277066c18751398c7212d433840878186021a3d0c7a30f42440a89bc00f217944d61dd80b0a26707fc04991150da144c601c90bca25f014c0668062a25b1e34363406180a600dc03046dd809a024c36e8110a25700dc3a446998f3a1a62894d10d04b9444e30991130eb9448e036804f0362448c0ff86c58d8a449e3ce86d0a24b066c18846a9809e448a346c0930d1a1aa2351c6a301251c2e3c6870aa24706c40f051218072427288fc07b04b6447634c86d98f3a1b6288dc07722330ed405846ab8f1a1aaa36ec6ab0f1a1a8a345c68b0db9021e038814b010d445e1288057053e07a235bc7790d6d1ad63ce86b48e0f1e6c38351158f3a1a82889c7a30f091b2e34586caa2231e943b5c79f0ed5075e36580930d161a9a0e8c1d10026075a887c25b221b024c36b879b0d3d021e01e8086a21700ec02e51098182017a883c0cb04e91bd62e3867c8d271a4c37a41c1837e0704314510588221a4639886530d221e5a34ac6950f41440e31886708dc71e7c37146958d2a1e3c329443b8c7a0d3421d5101815e135a83bc5ab20ed43fe323862b056e196a32bc62b0cad43f63188652a1f71cb420850f98c7619c2376c7a30dd943de27190f58e561e7c3a950f387ea1042878c10d05291e263c486128e5b1e5439650ef8c8619f2876c4c721ad43ae22a8e4aa1d30c0430250e78e521cfe3d1873ea1cb066c284468f8d1e1bc414a50e38c261d0c3ca8788a1c310ec86fc7290e6b1e8c39a50dd859e0b44142820ea1b7435431446e58f2a1b9286cc30f21af09bc13380b0a1ab008c012851ca1a70714127820ea1a3190422890cf821a10f2866c24b041d432e27183ef8f261e543aa43e587ca02741f750c9888e431e1f9840ea18b00440128340a18706e40db82d2a1830b3c1698075036e093410750bf85ca0b3a85dc4a5217542f60298060a177068c0d081750615425e1939096a17301dc1de8327071542de85b8ed706d23b3285bc37306d63b2a85ac0fb0046074a361c6c321671e6c36b46f78f361bda858c09d015a06821abc05906ad42be05180a9005142b60dc81bb0c5142ae02c83bd06ad42a632184cea14f17fc3038249214b0f1c05850a382ee134232ec6450cb91d26064909c83531e6c3a441a3835202640d1465f8c56197a850c62b0c86196a84fc0530196017a84ec05300bd426e383879b0e39426612485e6a12f01dc1de838289a713f433344cf89a602b4267435980a60edc1ac405d80a6033402e5095876e0d5a849c63508d2194a848c3770b011d7e3cf875ea11f0ddc242508d8cde422e3c790898f461e82843c63308ae194a842c0eb0279420e311861f0a8e150412981e8a1030ffc2008028a0ff06f412581f0a0fb12bc83dc3fb08fd41e61e983d71abd) (ReplayFast.packedGroup 6 0x4842915c047069137fe45e8dff11e601bc03488d9066a48961ce87170e5a4324481520fa476483c9158816a41f01bc03487450e3223641e88335072d37fe243895500d601bc0348715123637fc25288d9125e47ee1e8924b0e8a1c641cd4dff8852187c1cc865712a537ee38c839c8f5f12c4272471589420ff4214439987321e446ff43998ed60e648fd874100d601bc38a892f245a199c30c862d0f5e489238ac715241d0e663a08715073248b4907892e873324f44a787151bf601bc03488d9073223cc19d839c87331d0438a806f00d248bc216833324660e62926c3fd085948e609b8158a43b1c543a95105a4aa496a6ffc48712aa18c445e865308a6240a6fdc8171bfe37ec48d924d125e03bc25386670c5a23cc924845f117937ee6fd8dffa47248726fdd105249a24bc24f86670f5f127c3d7806700d601a444e881710b2496409b8dff092e37ec17182e10982020c058525d840e0b4a882c0ef090e255431883f107fa23cc48184492209496e2d58580a4b30b5c24f8137059e495e30d8666a49f066c186524da49a01bc034924f0f221c541cd88d8a49f121c4aa924f11e6116c87e52558ed21c4a929c72b096a4942927d24d090e255492783fd245e246c48187410962113c928c75309c5493e40b924d090e255431884a90fb611a432987970eb2138c25684b12432246a926c8bd07a22362925c4b1090548be035806f07e20ff4917524980d601bc351924787ea43ee87d8742a48b1c1438f52438f22194a914c4a3243304dc24b521387fa1252901c61f0929121e24387450ede480c90992292432252a909c4870e8a1dbc9095203a40648ee49784a7102d458e1329162a4631854333448780d601bc91883f1090e48be242891a890f48bc901892f090e48c430f867b0b82173491687af00ce01bc034806d080648ec1c28498a477187c33d85cd0b9e19fc249817b01620f8c164850523ea3c82918c06b00de48ec47986a31236205c9179203125e121c91687af00ce125c09892410cf6185491852418b9e17340589235247f0f8c282523d8b9e02c291dc62d246148d60cc8193016148c69179203125e48b490dd21b0ccd121e035806f095a130c48d890307f6121a917c94f240624bc916806f00d201b4917891b098623649188499092a187c33f867b0b4e48ec4a585810ee21c6c91a523b82f60954901892f0f5e019c037806900da175c05892290b123c8406391f50a0948c646c923111e6480c49784c3247648f433d8587245148f603780690c5e190c48189530892194c3c88715073a0cec49e523b80de01b44a5923b0b4e0f042c085e30eda09543c9867f0c5e190c48189530892194a91dc67b0c5e190c48189530892194c3c8876b243148c64a792310c86254c91cc56d117948de0378069246b0e6c919c3d3117948c6901892f09860ff424a862d0cfe19ec12a83c10bc6161c333522f80d601bc24283fb120548b6035806f093e1294912522b80d601bc25484a3244b246c35188f2a44709ac1875215840e165a901d2030ee21c6c907c06f00d2488c46c5203a41e252c901806f00da16042d392150cf9483e912920f24534854333861b10b2489e10382cca44b01ac0378069102e12a425188f31236236435187450e32488e1cd83d11179488638c8744a43f09ac301520fa41e48764a7921b8b462162907d20f24254866908893ca42f01bc034920ca427484c49e521585ca2272909d2111296168442c521180de01b48fc520f80de01a43b8871b11b248361ea839aa417061418752098cee0b3a901c89d1206190c4a9844f0c5e188403592031236481e8a59205a4021d0a901d0bf026e205a900c7930ca547fe172867ca3fb0ee41f180b0a3f701bc036859f127a252c8fcc50f0b051a8e1fa8484800b013c387870b0d961a8c00281e0a3ef01bc1d7869ea3eb01c406180b0a3e70c7c1ab51f18086074a8f7c5130b2947b637c82d8a3d7129c0ad51e9806a02228f3c2490bf647961dd85e2a3c7123c84251e18a2617928efc5ed0a5216da8eec0cb00c9476e18f9194a3b309d405783e8a3af13e433351818a3646028eac62d0ccd474e0388158a3a312a433351cf86560ca431451cd876e0d7a8e5c76123931d0c23f51c78b9a19ea8e2c3a70d3d470e18f9094a38300fc04551bf802242728dec59f237717042cc51b98bfa199a8dbc0af07cd134e06783e707d217f426951b585fe46ce14082d2a36309e48d7c5a3045146b617180b0a357091c0c1916ca353060c85251a78bce17948d2c5130b35468e2e180b0a343011c1a0519f822a00941ab519d83c200241a850a584aa42928cdc3c306b946662898546a32f167c2cd519587860d5a8c9c39300f9464601381d2a31f0edc1f3518d804e0d0a8c5c62b0ccd4626110866683ab42b40ea5187862a0d428c2c67904aa0bfa8b7c73b0c25455606c815d0d2e1acc0955123818e022a88fc31f06891b3e03681af0d9d42ee06881a0864b053c3334323864a0c8c31450b582d21a7a3d1c03721391e7e3ac84e28f3b08c40f9878c8f3704043cac4a902ad1e3605b802f0f150ace06883e685570aac31082b28d9f08bc367478b80d2447a0ebc04f03ad1e261d391548f0b08cc1304167847a059a3c0c4a921751df602190b480bf016402f477b80b245ba3bcc23722451dce02181ce8257)) (q (ReplayFast.packedGroup 6 0x4cb602c80531c5e0d84716482fa65a20ba45bc8b7268b191c15b8658916f4c2c45b8369267f016402b8053001a0064744933f268707d49a0c1d31ce94cfe029805900aa1ed4722533d80b2014c1b48ece916f219c99e805500a6003400c8829116e074c0e58e38a67b0434456533b81ea105299cd339088a116445653399166111c47e533783e63a9299ace3f023e38a2999c05700aa014c71d805700a6047c7135331a6624ccc47e846711594cce228845511654cc63e887bd089a1f2a997c4590f794cb647881df10d54c8e05480a52645393602c805500a63b6c72684351d9d47862a391e10a914cae480886d03be20ca991c64309ad4c8675981211c814c2e985932326414ca608e8e40a64f392408e8e30a64b005c0068100a64702a405284d6a643014c9848ed8a0734c84817852920714c86296852b20e923ce4798750a63f191c32c531d8ce21e7e3cf87aaa637168c300530d85ae4c3298cc4a3026e0552982d30521a14c5e02c80570b8e1522985c821112a0adc985930900aa014c3da8e48a617003400c930903a64c2a44ac825110615ac44a53159cba07dc72f531385ca0c3a96fd2df0f614c462518666a61f015c02a82f5261b0a0415a530b80a639e402b805303ea3a32410c6430cb11ed63da8833021a2082984c0a9012e0f9a983c00d0032074a31ec63d22de10ea982c7350ea1437e1f9887721be434243bc0f510ed4c0e2468382a60316442c98540a5ff0a0416752fd82f2045297dc4a302b54be618a8363069d4bde0d6823f03c14bd62548426a5e700ec85e52f1878a0d7a977c0ad013a069a976c5d30a261502975c3210705449e325867ca22b07040f4416f82de090488a477986060b3236ac32f0c51096604b80950642011401441ff80de15e40d8877903fe1b5489387010d4209642db52e9878216341978384a5cf48d496952e58ede1d12971c11505694b864ba80f515414b7e07a88049e733d347a884351e714b763218656a5b7171c96cc6490cf54b5e3238656a5ab0ce420a872f0e661d8c37585230c1e0a32969c4a70a094b4632582eb0cfd4b360ba92628c1712c4966860d0c164b3e2be91110cd94b36258894b25911036306840d0a454b2e332815702aa00f404552c9896211fa8d2c07700ea469237ac6490de94b1e25181569e0b01dc03984a309313c069638f05071a3c02963c38f07223eaa962c6450cb14b0e0868fa4a58317f413a51bb8b3e46ea95fc33b257b184c398840ea57704040ac52b98e62184a95bc59b0b3a167c2f352af893e4aba95ac071001e01d400f929aa56701c403a826b25314ac63328226a55b01c403992aca55f01dc03984c309314ab6253819b02ad4aae1bb847ea553117487952a780ee01cc250929ea1e3190487852a587e6112c20852a386ee160a950c6eb0e651e6e038801d001e01cc3cd8152a53f0ff424d529d8cca055a94dc1d304514a662d18226a52f003c00f81d2a37701dc03a91ba8f3318d43cc468f8d1e1e9a3ccc2950ca61a4c3cc529589621202949c7610f4d4a4612b85f4a51f092c0de81eaa51b010404541c596862cac19b8b188387070c0e28628a51718a40e282d2a51312bc3a0875309c94a1e0da81eaa50b13d426b528381a60faa270c0cf060e09c226ec4dd09c23b62940c03d24ff0314109808aa4fb033c93dc175016149e6067927782ee02c293ac3c506b91e863d0878ea4e70fd424052718a1e148a937d263016201cc169526d871e0e34778513da27a1202935c2b90cb549a61e2867aa4cf11ec1bc526580860402095c16501b204aa931c075049a02c2930c25103d1497e04585a307d5496602381d2a477011c0145237835e07f2363c5150c9a18a20f1c23903620a440f186c705b91b46117825b0da207f2919c3b10a520d4288ed11d04b947ee057809d00b607aa4aac5f104c1254e0bc80e3023522f61de88bc929f0b5c0fd82cc92971d1c3d587450ede16ac2be86098c1219b2497c2c72369246e10f80c5011509ee332815509ea125a139c27b013609ca481c2df05020b3244ec89d062123ce844866c913b46ac284487787e61114208448787e6121a42cc445096a44e440bc4e50fb71d643d54487888a44e4208872d0f4d0416252842681ff041400880fe86930d2440b43998b5619ba1a4c34910b2246c1cc8953090e2554035806f08862274479892f0962492c3a187470e821ce43d5875309ca061448187db07f644e486882d710ee0adc18648f38732254c42c891b088611b43ed88f301ea492242cc39912a6128c31588590ccd236612682fe90b347ec4a7848712aa01bc03688590b42252c46c925b0ee21c6c91b521b89820e12907c3fd084d47ee251839912a618ac90d4dff8b3e199a49ec0c707d522f6193835e869322f4243895500d601bc0348dff125e0d2490788f3094223648fd891a86930d241cc8953127a23cc213922d8c3e195a49ecdff125e21641a488bd0732254c31584590cce168c46c83e5127a253c19b83d320cd37fe42c893d117a48b41cc89530c5601bc03486670b46168446c894f12960cdc6ff522d894a483c4794dff87a648b21a4cdff11b20d2421283330732254c315806f00d20e743898769127a48444a58859245f16843335225808a0d0a1a4c8d9066622f40378069244a23ca19fc33f002a0d22916c39724aa) (ReplayFast.packedGroup 6 0xcec19c8b1691db014c06090a4910703048f447d587fa125a3e8c62906461f1e28b802886f30c5c1c683788f8716441c247ad837a4332384c13f21091c1606491688df30efc24884d48dbb288435ec1cb148d1ab6067819f034e09c413c85e1894e24d22efc1b503e115262ef80af0bc1134e1038224867b0db41c9803101720e9418a84d325f21c2438587050e420cf422e83d889a70db41c980310172112c228833d248a0f62212c44b08a2115c6c442dda2d242f404e801506ad06360c688ed089e23920c6c45b089223f2081d32f0fa1012e02581031136134a025c04b02060b7444d818d023a014c2a4842506ca398a0c6c2dd02061ab40c684748d5b226c16e810300a615243e584f308720d94763418d831a2092346c6950cd913be23c84d089bb056c09e4489892204f2218c0a7012e09d21e7c8250fc10b76025930f0206047c9aa41ff852221b20c6c4390f95059e09e82ce82070164029804b00aa37d47568e4501ae10c42778ecd0206399408e815f021e1aac35e84dd02ce3b2c27c818d016a07fa0c6c4db00a6016402a8e4502be04740c6416789b6014c02c80551c8a057c06b811d021e1aac35e80bd0319044605a807c8207016402984ef1d9a015472280d70152025c081811107ce3b2a088d35300a6016402a8e4506063aec0b580571d120c1c75082310522044435686f905ba19a434680bf079e1b740b380691cae050470c43cf80a601646fa80a9014a0e9c1e683a3079e3b3c764893309aa1224991410380b2014c2778ecd09fe0154722810301ae1a340cd82c28d1b015c02c80531d12015472280a5012e45f40cf81a11d9e0c1c18184ff02da3a8475d8ecb046202fc14883a70f5a1b72277c05300b20154722811f0f9510c62778430820711b49a7810289df1374029805900aa391402580ef0d1a399408e84ef0faa1f8423687c700b2014c00d800d0f860d0419a8ebe89df014c02c80551c8a3b342198453088e3b3c3f087c709de195c30f84288d1b014c02c80551c8a13dc27f8ecf08663b3226ec05300b2012c756805300b2015472280a5012e4cc47668475104a4c2476584dd1cca069c15b933e89bb047426f87d08097012c98484319136040e02c805301fb15242188ebe8097226c081805900a6012c07e8ebf1cca13fc218c36f1d9503f602983651cc613fc2a4404b8862226c081888300b2014c26e80fd0d1a012c75f41ffa2ae3862025c05300b20dbc76581630cce029c02c8053009600649ac85fd0b3e168c2fb888d1d42083c7688ec904623a5c1d9852b03fd1a36081889b01fa220c0c28431095a016402b8def0a0a1a3423684d30a5a10e4480890d0a8a15b42fb890aa2af02a404b915707d11a3644d8053264a0d9471640fd802e003427c84a5094e03f43464def89ba199a2a4c3690a911a36029932d1c6113760298017001a18b40808dee89a7015402983651c8510c644d805900ae014c74483651d0d109627f930887bb1a341ee410389a6006c00b800d084a129c252834109ba040c21853398c66194a26ec017001a040c02c80531c5e0d8c7164425a6121092218c0531c6510962698883268e4d7c9b084dd26be4d84029935d26720d9c218836311ca10947615361814a025c0a681a0a6bf005c00684a7094a03f2269c88300b2014c9af8ecd00aa392c21c80571d1e134c75281f710654d7e44d805900a64d261b583711d7d134e02c805309a638bc7198363113638b29a3c05900a64d1c71744d380b2014c2698ead1d660d8c44d8eaa89a7220c9a484ad09a6140c984805900a642da9aec05500a639a476b8e4b09be10e447e44dd895a016402a80531cca3b3426e8e45086623f2269c0a9014a025c18381a709a614029adc1b103ad48de11b92368d5308dc35453598152025c1f4508ba11643e2441c88300b2014c987836b06e2226c75f535786863a1a987c05300b23b3444d83651d89455e0069123126b168c333492d8ba219f2441c92d11060164029915709e63b3c1b289351d8d455e441930f22ad4d2600b800d0c5a040270eced30722387299ec13725fd4c3e029836906ca24d47615157910601640298ecb06de24d475f4e358c964c3a49ac423269d24b699e9157104a24d471a855b125938d605480a5012e016402988fd1c9a135c98b83ed216d220e441805300b238ba441c0531c6a220c412933108ea38ca441c05300aa38849a48e2326ae38cc27988831c614d5e0909355886a1f2a9a4c4f509ee4d1e71983671c61455e02984db268e455c9848e30a2af136c9a3805900a6455c9848eca8fab159c3ea5157a6124d1c412805322ae4d2476b515780a64d1c41291570a930d9476145458a9218742a25353814a025c0d3535182be3b7a7ddc15f1f754d3e00d800d06894d36318866ca68f20949a3934988ca119c3f0534780b24d1c029933d1d994c5e3249316a68f0d841b3805311363b1499ec82508e94c8e333888d8152006c446530b86320de245bc4a10ccd226e00d800d068522362cf838485630a04158488380b2014c1b48e2e904b22dc44180a5116e4d1c98580a900b2015c02a933d2646135c446889b021a219441285470a92189433c82b49137016402a805306d23912412c8250abe226a9a3d30b26921ef245bc8b70f7a22dc3e8934726154d2e1358310a6931f449a3c3d10f85))) (q (q (ReplayFast.packedGroup 6 0x9fc28890e292130b94484534782524cfe16f92fea65f0b5c09482cea48f491c92f503f897240fa996c6370b5a19b297ed34503d21512948c0d304f14a163228540a07f0d3483a4fd9a07a3f6426f903e9a5f16ac2d98d2ea1d70434875527d896212d46ba48d188ba234292fc3f52591496e32191c6a433067c28251e987ea47a435152178ad228928f4d0e7081d477e91891c69b3b12e46ce51939ba612c46e15185802a074a8abc3c10c05434e22d84149a5b09a4115495f8156069a4a0c9410b091e863d086528b0b14442d9858492af151c8bb49559a5a34d24a4c4970c32199a34ac6952271250e92d85ab0f531dbc3d4866e92831d843b6493182e202c2495d2310cfd247e19c9270922f1cac3b5840f0c1a160a487c04b11512426340867f0c92429247ac2bf061923be321867e91db116422d84451a0d234622c8445138d232e12785e48ffb012c3fe48c5808e0d0a3c5c0b70f151f0e1e087c2918702fc4aa41e382d6078a45cc3b123bd22ae0679156911f01c447644d38b42134a431c02f00f9182e2d5860a90bb02e48c9485b848e49f242bc17725091e2605e87888f0b02ec3c247ef89461fba42ac4a1265906fe0df91e886f30e8c1bc46f982fa1be2244c17d09110446016811090a7038c97e48518306461202fc0cb00bd213e0be91e28b1f163c869458b8b16086c241484d8b46167c241884d013a023404587d7002a0e22426c5a30b3e120c1c383850fae005404744838e2e20b40454087810e120c2cf85a110b921261c3838507fa20e6190842c906f0e1c1c2832d243120b600980151033083c05783849027199433d86810c3e0b2424b47ef826e12623ebc6650f6f04dc24b87578c4e0b4a38bc09b013a083c01383848907021c2414709878e160612780b08907120c416806f00d2160442b92110ee21c6c1ce833710991606416806f00d2168c4a192110ee21c6c1ce83371189120e4ab85a310b5021e416866500d601bc03685810e2e12b43eb80870f6e120c48f87090e261c6484487570fde216c09b881910260f54273818502ae086c04180851f823f0c1df925e903312b433284c30336257c48481570c72087c33882d722751f7e1ea84e28e13160403787d7105a199403487088f6f1604416866500de01a43a287190e13485c1cd881307921f7c40c8508810f021c38b433385920c3a043c5a10fae12b42c0866500d601bc3f780870e261c64844873f0eae120c4298137066621441fe849b0b16240c168884905ae0b9487c886286671604455882d111e0ccc40983d509c611743db43338cca066c2848157018e4b2a043c58111561684416806f00d20e74043833b10a1021e0378069105a0e6c1e4839d0666160490b88130b421994035806d109e1424217810502ee021c1fe87091e1e162c78447178e2e1f5a3efc581105a213c3ef88f48faf1f5c2d0884a8faf160444f478380de242483e891e8e2f160441687d71026485c38b87130e5a422439f88b90f0620e442a88c305ca20dc33f48558cca04dc24b84990c4e42fc16782d305ae162c484913912bd20e6332806b00de168441c88f506761a8c48f8137092e24241f88445081d1e0e2c0882d242e1c6445c871b0f061d5c389873f07aa1994035806f10aa4cb446185a112be492c48f48c380d601bc431924b10a5215633282e510aa19fc0c2861f0c4213ac85f8443027e10a245cc5810fdd22d631082cc90ab0b94340830f0b4e4a423ebc5810cca1f5c281881983361fbe40c85a10fdd1f5e2c0882d109e215444787d68fbf230c221806f00d20f4c19a839b0e2e1cb420a80f50fbd1f5e221806f00d222e41e9833507361c5c396841501ea1f5a455c83910ad223e221882d00de01a419d839d0e2e1d6c3968415081e0a2c206485591ea1684428484f88da213c2b185611195213e45c856d128920e62d08940902724c42d088548b0320b4332806b00de01a42c088d10ee21c6c3a39217073a0e6c19983c910720f4c409833b110a213c477888f084e0fc41fe84851229223e45a8561126d213e33285050a02066c455884e90731604468876f0f5212b441c88a70b5619b431c888e91a301bc036921124b6252241cc82d0b0201bc03487710ede1c6c3d49217073a0e6c1e483d3107216ac4684839921e24ac2b28838921f12b433288d10cda4d3431d8639121e22d487f850903361fd241bc6490c860d242aa88608b0320b4035806f00d201b42c085830ee21c6c3a39217073a0e6c1e483d3106e204c48b932f090a0fec47f48139026225c495933183364b4a997c6650676245c408891511de4cb609b87d4922f19942828501115622140cd884f8ac2206a41bc06b00de12b4241884f0aca20e426188368b0301ac037806d0c1a14442878349112e1924172867d0cfe169c2c087710e361d1c90b8485109f213c49548d7836a07a245ac8b5115711b445c833b115520b641688d6909f130c48b482d905a213c2d188dc905b159441652a581ea4a92991d20520f94c3e1759126a61309140f752f9804600440e95245802200941a151e9853607b28abc307034943360da81ec89d3061427450a58782093c2c885e29c330f1c0c1867909a937d619d92709bdf1294214490b8ac6242a2d4cd2d1a6616a469c4d2d8b5a16ac6964933921634a42b78b1e921715c42b68b7491fb) (ReplayFast.packedGroup 6 0x161460d466f8b460e241978387078242e494286371845102e00d87170b460dd42058c2f0cde3022205c37500361c5c2d1884d070e0f041c48027015e083c332906b015a1984902881312064e7431890d307ea253c2878bd5172a0cec13f868908161ca420950d39806116c3188bd317260cec13f865308161e4439590d29027009c107832f065a42e44099395a7060bfc166862126f707a42a55205a72a3082835c375070e02bc1c48027041e2ee44818c0f183230c4527845b174218d49af4ce786760ce4673506987a241a2614c0f5082119be60a9205185918de5e78551185116161fa85110b6618dc55785850eda1e943b0937b0cdd36de6d88d0d20d636da6b1cd551ab6358c25886370b0a1e949d04cd7876a0e1a409c375102632f466b8cc690270dd49d18c130aba2b822c2c51107ea1d043b587870d46204c2c253a3a40a2eaa66bd25f09621d1c3d58cd7274316cc31b866ca0d716cc19a83d120d54e7e22f844919f94e7660683f51522143c3a287470ede47e40fd8903173e09fc31d8612a73709fc9ccc78724854e5e2b38bc0a72b30149028c10929f0fd4287863124be12c43a187450e8e1d843b787ab04fa47e44a79102a6f70b5c13e82cca577009c107481383f6204a8c8c01521392a765d08c01021a26a2548cc0d24be305a41bc6150c2e150238bc01b0e2d204e094827d05a51c5e1c383b5078217fa0e1c13d26f60b4200dc01b0b4646440e185a31485070e00d81c30cca455c38b82e50cc228ec54847d78cca1f5c41b83c110252a462d18bb725b6168c548854f17612a462d18bae8e2f22342d180770d0222d41e085cf0e2e02c251dc64311de496c33d838525d20cb424b82c70c5120b60fd91f889270b9445a41c38036168c8c88a4b0036168c8c88493105a4aec527801b0b4619844468665122e28f40e18a3b0c7609fc2878a910eba1a241f98a449523006c2d18a9088170cec287828b153a37d42059112a577006c2d19191148120b600d85a32322291a249c5a306ea20b495d8a490926293a9c7c28112060b7c32382b70f5a0ab29c6c1cb15d94aee2d18a40905b168c5234493955e1db43ad8a908387193403b933f1206124c41681c3270600a294dc4b50cd9464633288190fad079e9c085a30a8a079c3d6890283cf19349c085a30a82151419781e7070a02741da82710c09455e09c82f9092e2b2e30f867e9593072c56d4a958156067a495c0f512d91d7e321867a8037006c3af892b147a128c8ef88368ebf2a543db801b14862a543db801b1496006c54a87b715924e045208a47149a293c8c58a3d091a240c3af82d305a228ec3d2862505ae18ec33785a70b664a145244ac98f6e29045238a4f0c621d7c3c88653089229123afc75f15211ede25187b68dab0cb436a4ac38892116c6cd4aaf8a2216cc2be4819903220b42418aae952b006c54a937d14852abe09b92ba952b006c0fd837526fa292c9be8a4723f21db43ad8a4115231b746fa48198046009440c471b807e022200dc07726fa1c6c557918b091a0b44169828505022b0c548925b070a006c00a916303a60892548ca9515220bfa561c099015a0e1400a808925352abe9be871b15222a8653b8a99a42e29c254ac09b015e09941c28227002a0222548c26b128208941138385007e4642534c0c70111255e24f866692830ed48ab4917880a04ec24b471b84060804534826b12561c6c8c5848d267e255c9c6471b8e36245c9be8aa70ace29f238dc91714d224ac1358203040207ec9be8375152a462c246933f12ae1c6c565855115111c6e8fc876d0ee21d6c38d938f153e295454b827f12820fcc5484a95922e29a4495826b03f64df41ba8a9515320cec5678ad10c622a8432987910e5610541458a9c954311245574a9d8ca61e443af872b081a103a54ad1f90eda1dc43ad871b271e1e4c54e8a9f0c62194c231896e922f4df4561937d154229a44958203040207ec9be8375122e462c246933f12ae2b2452e8ac104fe25041f98aaa92af4e044ab491794d224ac0fd937d06ea2a545638ac90c624e543298791122e0cd4542539588be2a12495c2e5125619fc24693938c4242fa97ec5a70c01255e322895725f94e461da8384a71f0cec6fa839d038e01e4115495787824ba40f48956a71b181c30083b522ed33562a78cd4a7170bd49c4c64b0cfd29a69be8a6903f64df41ba8a7514e2299c8fc876d0eb637d40e58a24a70f372c2228da6a70b0cec863538385021b1a9c0c327077a0e129bfc627059d4df62518949826e25229bdc13d23694de631082d2916b22d433f537782e205d416850e3a1c6497a9bac2cd02f604f2459c04b11654dce322854a8ab715cc2ad8b6ea6e301dc840842708520c8407b8028a07f16cc81f483980ee00a407d8838a6df119423489caa6db02b417f4cb9997241f4656536b896a36529b4c01506424da2900c63124014da6216936781be03ea9a6c04b119d232602588c89183012c4604c39997a335c6638cb118720fd49a652518e8249429b2c27f05194d7600d935ca6bf0fd49af513f81ea44fa9b1c02526c30054080535f8ca61e44395874108221a8c077812902b14d76054838aa6b303440ab5355a4be12c43a387ab0cd92506288863712814d4e3988764a40b18c422d920524bd4d3e157817982f2038c09e534da0fa)) (q (ReplayFast.packedGroup 6 0xcb403b84a9085a444416b8c2f1812268c5cd84b12116424a288c0db1765079e00d80db0c5a128433385a310aa292a06dc01b01b6079c252846d0a020ed466b838507fa0c8408241e781b6006c0f390b9070e0e241e0832d065e4a145f48a3b09520ed41e0925b06ea144431b83b50782297c31e8a4f14ca1544539463d86ea291c52446378c6e293c53c45118a2218f441c8717158114466d48d2b1b9a11342884a3b83ce006c06d838707120cb41908427076a0f0431686670b46110c19790b9250a2fa492d8375147618dc5228a47180e12c45ec8bc7066e41a2523c717096212d45f94a45948a304a51dc5110c7a20e438b8c1a8c7b34646cd8dc9207e36c2288cdbf1b52377c6958c691b9a12bc1fd851104fe18f241cc4b126d5079e06d801b0c5a128451d801b0942215406d83fd092e4da43169381070a02bc1e0866710724a142a281e70a2e07a241cc01b07fa128424b80db10aa4da41c283b50c5a199c2d183751ac64e3c41c4a458aa22f0a41cc855148e0ff425084970272245c08a88550c6e297c41c8a45152e2ab45438977096a0f440868fb4948b1c5c25a8a4494bf2aec2a88a8294b3072c570483994be296425a871681b7006c31680771bb24d7406d81c9894a335c2828387071202bc0568027004a00541968321039220e4216813f0cce168c10785b521ba46d431091c681b737641c48015004e4d7400d8aaf1bb20e1c1e083b501b6293c86940db9bb2006c06d83890952009c9ae801514d9444686e813f11e9036e06d8a4ca1c7145c31450d381b629da6c5c1cb15d52e6625c84b11b412abe2548a6d88ea4dc2426c7ad059916d616982cf049a083a06dcdd926ba006c426838707120ed41e08027004a00541968a4f03920e2c06d41c9894a4cc441c40db8712009c1c380af076a0f04527820f12060c84197832d062600549ae90b90c5a0dd453684a926e210b4333844301de021c5278aaf0a1e293c6c586310a9e194c2b487910f1e1e4c371876b0dda47e42be85b5173209fc3c3828d039207340fe86d3225a1aa414b804d01b61a125cccb9917262e549bd86210815362e5278aec955f308c31886530f221e4c6028c110ed6102c557862126f6306a536c3870712009c1968015004a4d741da83c1107219942ff484d9bb24d7400d8387071202bc1da8027002a0cb419090d3238e188442684a50a0a362c216813f05a6477c2d1820e909b471c3178375109a12a49b891df0886168c32987910e822eb45d5907d175121361ba8a6f14da213453550d39bb20e24197832d002a009c1c383c1015a02bc9ae90b900360dd4869921709524dc422190e30c62153c92180270c5a1dac8fc81fb272a159c64050e38ad22c52869c01b0c5a29c42548935175d41ae1e884e2a0c3159c5814d8b815a12946c5436b86e60dc41b59060a0cb12e46cd4f718c4a0b326eccdd90036128431686670b4621545264dd9803618b425086670b4621546dcca470ad228826dbc56915a52bb62b48aec9b4b12841fe84270e2a0c849124d639ac6006c42a8a3c9b1702741da92189acb422487c4d638036335631685a3116d309625083fd090b011c021842c881712c43a187a72496070e9979102803712140e1801b081642e41c3838907820cbc94283b5149e30946c58b450ad633ca612cbe70aa22ef25f4c62b0502191c31444858816070c00d90b9070e0e2405783b50782009c1978a4f041e12145278bee890b0ed41e08903149e2e3c31a827f076a0f045278903015e0dd45f4937b0c420b3416982d7025230943a08be3090a30e61fd8be0984b1bbc14981d90a892fa65278be70a9e2fa2527c5a3243d102e00d81c319ae0e1c1e0840b174d0b5614082d4909b113c9914717955e44449d041c38386006c52787168e9f09fc95f47178e2e070c96d884d19b6335466647178386213438b801b149d1c5e00d871719ae070c1c38389015e02740138025002a3094045820f0e9d253e1f98d988e9f471c3178621015a4b6c1ba8c390cca14041698443025204f43a7894f181a47a419d8c98987328f425391de984b070c00d8387238e185438b85a30cce129c5504a4fa4b60e1a426c01b05ca1a041e083869027072c56a438b85ca1a0445a83c10b9e4aec1c5471783864e2c96d801b06ea0e1c1c480af015a0f048e3925b004e009434086210c5e0b9438b86650b46213410782d3027a204c61c894f08b611245fa494f8a9e4d7c65b48138e9e2b0c9c3474f98424d7c6024585829208a2205c5a30bfd070e00d90b90e2e168c1c383890782009400a832f06421d3c9428101038630bc2058ce71812268c5fd80f509723dc2205cdb91aca36946ec8d25066a12e41a6906483870dd400d90b90e2e19942d1884d070e02bc05683b50712009400a802708160cbc1e0874f250a161428084430a0a083c03b881303864cc409e90dd060a1812409c81318091d3e00d87170cca102c1c383b508e614020e1c1c3020205640948bab23d20cec5d2458597724cc4527440b8e2e168c00d838707120cbc1e090b908164a142c2870f983a30942a88bc88cdf1d3c387458580361c5c1c4832f070e0f0485c840b250a168c0578027041e0c841da83750cde253c2878d63271e36dc1fa85851732304c13f863b21c536de60385511781358e5d585851761253e6b18db71027) (ReplayFast.packedGroup 6 0x2e5c4d083fb04fe0434868873d0d260744571829703ea3e2a40bd3a9271e316c5ec940d0c3e189c1fe8405026e16d400982cf05ae0b4c25193fd283604040c2865b1476110c3f784ad102d0a269d4938f17b2505c267938513520a24258938f173a2fec5cd89a3021a074457381cb1f150a269c789a90a1e4e3c5ce89a50036266c0e5828915ba12c431c83fb0f0e25fc569873721a1266e258899b17a20ddc0e89006933712c40e88f8b200e0ddc5c6810d133526969c78b9d0c5616948e889a4902f205c3384b9d92a6045c01182870b6926a6617850f283230045d089a907f609fc320916f21a12696258938f134a072c4bf8add15a6437c56d49a589624e3c4d281d1283e3e2a4d2cbfd173a269486f8beca83f507c2b28adca83f15944bf941d821a2b4aa0dc2cf0b6a0c0c01193fca83312bc6005385a82e2f042b58ade888b11149c2541797b2505609b84a3281a189c1fe9413a78a16d2304c6090afd4ea65ec93a9177212c45d28ba917660ddc38b907d17621d048c187530886138c1e88ba2a7534ea45d548f38c7216ac47984e498b718e431d8c5aa82312c425a89ee8f531ea4a07c50f0afd4ea65ec93a8a5174a2c2da53a9a752503625181372452126c52f9392a7530ff49d4540b8ac6159456b54098192056aa03c24f21dd501687783c711dd500e249843ca6c30efc26852e5a5ca15f260dc027080d2f665ec8dc9026e377a5eccbaf17664d8460d8bd917454a7e2548137253d2f665d384a917562e9409b83fd10aa0f4419b8ba9093612b41ba844d17b1306e60d8ba2872b0ddc1ca4c1b974a265c1e8837708ce306c5d4536188124d845d58bb3174a4eec5d1482d86ee0cec8a391e90e5e04a43b7882d05a55006321926aa6c304dc25193a9278a48a424d85b509961334143838526c240fa31bc3fb095e18dc8a553ff8e7e1d729e2c01300464f126fdcdfb0e894ff60aa815727f700f408053f984a644529fbc3f32579494e9298ced08a227129e4d3c919fa112c4e453f59862121c5ff508da11a194a9f9c633240d4fc605683e68737137c1cd53ef8b4e12b43af53ed815e093c9f453eb825e0f1c26853e989a21a029f3c0e7022d4c1698284e2a7cb03440d380ad07d54f8e249907ca4a3494423f53e1877e0e1a9e4c44708c227c2929c44d08ce278a864c45924a643229b5c46f0cbd18f609b84a30c7a4f242da936b0026008c08053c9894604dc9e453df866a0f4422c93dda1ee451a9edc7430e5a451a9ecc4b526594f5e23792dca75304dc25193a8a7ab0f541e88c84a7a74ed49e8c04102b14f3e1fd84af21a14f363d693cb853e0b329e4c627050e126c1df93c7870a00549e2c1012769236616988d9059d4ea631384050b6a004c9d453c385ea291a9e0c09d09ad4efe2d5863b0cd937261728dc8a5530efc1c246d3866a432231ec137094618f424c468581ea4aa20fec1af0d0a1b4c0fe53bda27e265a9ddc3f506ee116419a83d1081e0e549dcc7190e5d1ade2568cb88d231a448a346878d6e1a1a865d0cb0ca54ede9108394a76b05540ac80c301154ece1fa908ea7631734268529587ea4a529d7c28505994ea60809368a73f44e487c8c5c94bf027c52f4d8980961ef2476d1d3059910966c488ed248627b42128d7e9b1336249cf93a8a75b12d486f4d899aee36242298ceea75701cc00f85b4a753347c2238da0a74f0efc6384ddf8c860b9465c90ef078e134404f8ddea74b0f4460d53a3a29612bc928539d870e4e561df83c10ebd4e4e1df84d6a6d716d40aa81590026065c0455369a07e0b3c0ba8154a6bf0b34187935d84864cbe0628274a6470b3c168807523a54b8e039807505a14aee1e390a2a48711a42278465138d487e04a809f034e1e6a90ec1330b69213640c81331099486690c845708d633f290cc9c908a627c2426c819109a04bc08a5205813a13428efcc0d22962ffa8e9c285050e00a28dac07323a5120e86e82d10136120c0d381569b930b4416780750c423722888c0af013a09d2869d3931971422e163867ea0d30b94186503f82aa056406181a69f6b0ddc60d4de18486083a6efc17d14bd37663218cb89b930b9486e82d11b37093c33e484d85020bd4325884d0569358e2688cd7878e19f22c7c2cd0b1e18a265cc2e50cfd31c6190838498d30ddc3054c1b895e494483e4c1387aa0f446894bd9872a48742714bc388d211944e74aaf832e0c3a54bc61f0832195a53cc2df05024b8a53ac5470a8629b61e2835694bf02ac0c190dc949712e43364a478c8e0a04522c2cd059e1eb4097813325c528ee251848302b124260c2815490330a0417a82ce8e1f0a0417a82cc8c7b128c40c87b68c6f1d0c39c90d08a230c841c444938e721d0a1c5c38b0ac215b4692438b9bc2159c69a41e79212124a0e4c6310c6a31c200dc077003618b40f3935d0392079c1c383c1076a036c00d838b0b46293c288863d0c6e462a31ec38707820ed45278cda8a23079c1c383c1076a0e2c52785a301b6006c661851123be18de2548a748a23036c0f3838707820ed45278cdd03ce0e1c1e083b5149e0e2400a802726ba036c00d83750c6229d425493710886194c3c8874119710e2e0f38389065e0e1c1e090b901b60e2c61692850e1d0e2e06d81e7003614441c58c1514960e240138387015e083c48186510642)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c2fc90ee95870be409782ce933b0ce467548178a1e205c5c749959916328461a8c9d211e252628791c8918312043a1872d228e0ce461d8bd5138515ee19d857a8faf0bdc2e7867c8e9f070c6a484a70e9e066c172830f059a090c107801324fe04040ad4787898e1a023a7c74f17662e9c4168ba48e9f2edc14493c318122e4c5f18bf317a6143c13f864107e64afa304d2350a1115ee19c8ce28aef0fd461c448387ea0fec6bf440b85ee366c16642898386129c26187ef0fae25220e1c28918220a2460e84830386188413e862708160a24903938526de30146118bf70c6220e432983fb0f221e3c3a0876b0f0e422483e857b0aee182234ad20b09c9070e0e184832806102c1448995180a2fdc3198c27095e0fec8498c2283870a2434a840b0e9e23046118839180a18c43298be717ee0fcc0e146958512102c460874f026e0b3c16b8c230c621a545fb499588d22682460cac3089e35e2241c289175d102e14493c487170b946e4867d025e505a144c289071642ca144c289182e0e2e144848307162f0c50d84671a6d0e2e2058483132a26741408289071607245d98c091aea30ba1c5c40b090626543108bb305ca372465c867d00e604bc1e388c11ffe0e2a4cec627026e50346e48bb2932b120c1448c2c8ec315a456d473797262e3c89f899489071cdc20582810c4209f43138483240e4e149cb899d0a1e2424318856917e22e441fd8b8d0ec20ddc3a1907c97e34e6c1fd8adc921330041fd890897132a445f8499787ea4e62241c4830e6e143c205828117562674900448388164ffc3138137281a48a4251849b05021334953873704fa2ea45c48997089e043424182d70f3148762f991288e6f143c205828104fa189c144921d240e2e7c5ff8c0d0c8212bc1fd87870e6e43444d3538585ca372465c93eb0cf9481e09b8dc92819102e903840b27094d1e31183ff14e91f1e28a87c6a40f102c859c56915c12e8609b82ce90b342cc21e440b90b2102c4cec469089e2672205c8590816160e2b48ae688172e8442c85830ad218c4329879308160ddc56c4d758ca612c46ba50938386194a2c1c50f17422164903858318020fec484934727e5160e172884d184e0b344ce8b9103f6424c3c8876b0b060ddc5e852078a1e48044268bb8a4032ea41fd939b1711070e3c8878f0e8242240e18480984f18cc61390bea3bf18b4881c5a50ccd35d63c7879721121d6488184e505ae061447a4c278252481a3d0c6310f41301e16b82cf02524fca5d0c85923be309c42c8d49174235d4481933f0f5a04bc53c864d0a9e301a6bacc091aea143c5f18b9317e60fcc9cd4ba190b22e8409b82cf273e1d3ca0682d707e24ea45fd913924021e9a9d4c137267e143c9cd8db6984f216461391dfa8064e5a613cc2723be2eaa6bac44f08b635d28efc859026e0b3c16b91df273f113c22d8be0a3bf18c434a8ba8984f2e84a018baa90b3216423c82891a9248749cf884d12064cfc3d68129025e29e43268c310962309c3a391de984f1eac61693a1184d4e7e42c8289282a4ea425882cf05ae4e7c3d38c2d173e2ffc28783fb27e9505690e8859051250549d4c12917fe11e41fd93a8a82b42fc618485990b20a246069403826e0b3c31683fd10aa503433b928aa7e7113c9f94bad808e07525d0c8590e9e2bb2548cc0f07ea24269cd8ba090b34f141448c1705122eb43a7921d186230b428788590c4e0a045cf940d181a0fd49fa874315220ddc5ee4859851230c442c8c0d07ea12c44848129252a1d0c3968685134d4fd613f863b0ec1242699f82cf173e0b5c13f863b252643e242cc289026e128c16782d718624fd45ff80ef121221624cdc137133616d29ffc74f0c4e50326b2c4b11aca1ca23a7c74f18224ffc3a794031b9204a409b9415109a116c6028b970c6a481c5fb54178b9a3ffaa0ac74f17cd500e3a78baea7ff1d3c9e2c28918414ec68a183d8982b2ecc5d58b8917eb143c1fa939a97cb171c96d8601235617fa5cac12924e51d3e3a78bf5109a1d3c5f2938508920fcc5ca939b0a1e30529c2c289182d2f965f2874f8e9e21346e48137270a4ec422d93c517f6143c5f983f517224e6e31a939aa78b116c6e48137025218cc9038c0907e618cc287939b17254ec69c2874f109a372409b812905122ffc1f993a9a752143c61653a9a3be47245cf53858e9e21346e4813702522f845f5850f17c62e3c1fd914b2393205c3a14bad85122fba3a7cbad270a2e9c90e845b275247243a753a98ac22ed29c2c13710322e9c90e845b0e9f2ea45d98b89174a18cc1f9850f0e9d48761448bb6a3930bd43258819271619f409793b097ab19045ea505986ee4162889d3ff24e141068898df497ab04345ea50078c8209fc3094fff8b9e435c6efcaaf0161306619d833919d1300e19b8fff208245c47604bd5a806120251dd35324e10a261448c11051228ec60a4adf85ae35823a6c3fb09721202049c0930e9a12ea51dcadf051228ec6ef8c1918062fd49c7850f09720fec5ea8b9506ee205c8e44d618c720fec25c913d0ce13526011921c98b7352425c8d6097fb23bca0284d097b30ce495e4adf826e28ec6e4941494770a245d649a9857220824d2c1cb15bd266e25193c4902f09fc320876085134ea45ec82891846205c2678839180a4e3c62d8b9d17ee) (ReplayFast.packedGroup 6 0x194c3c790890b064e84343425984b20e2c14486310ca61e3c39a831718122e6c3188908862f159c5c58bbb13322f042498bbe851330bc28788c084b30e2c0e184a70c5a199c0cd83fd026e215418b857b02aa4b2c0ab84ad14be0a14143888d04b203e4060811526e20a2416b87a117be2a745e783371c8524265fd8481134523064848c0e84f7070c25381c90c5a00cc333819b0b4a09ec140890305be4e3c18b830f04ae099c1078013004e0d0c1c48c0d17ba2f3457581cb18060ddc616427b8066070c25381c90c5a199c2d2838b033609ec28483e3259604dc460427b8716070c23689970c4e26540e1819b08da2e74253862d0cce04dc13d92cb02ae108c0608bff17ba269c5e683371c8604345cf4997862e26566168c0d18622ffc5ee8b9f134e124e32083fb06ee12e4240849308fd217e63c8c33021a26c206dd3e101b500ce019856717451a1e2b38bc6881f159c2b08bca806707240e184a7081e00cc3138621050a0a0421480f924d60af442f8bdd26e2415c2bd8c2d06ee30322bdc137093500ce5db81c30066103c2bd81c9094e1a1c6f78a97085d1a1e0e1831711824b5c34348c18386129c281850914be0f8426c457b8af62eda18bc1c307fa04dc2da8027062d1a1e0c9813f11b118262f883dc8af7070c25385a523151076889908e862f129c42a921b093509ee09b827a8513070c09b92a710aa13d40e184a702ae15ec86e412b8136026417f4033839218b40e184a70cce103c4cb80330256189c310828508521f5c33e820f0bee2654168412b8386129c316866700664b741678a450256187c2148427027e0af4284910b1d6504ae16693ab0386129c3eb867f0cfa083c26385f700321822019c62d0386129c33382f505f2500401986270c420a1c16288c11336046c2638851070e0c5a019c2f905ee070c253862d275600cc0958429051204fc2818509113647f2144c2f905ee070c25385b52516006433b857d0a0104ae01981c3094e0bd417c8d4902360a2431694010cce187c1ff841d13360e24428812b05920c5e15e8fa320be415c81d857918de36b40868a1a8257070c25385b500264ed2019c1c3094e0bd417c8d4902360a249d582f70c5a199c213842f0c3e0ffc1c4899b24d60af47d1905720a201bc18b8033027e142446491fc8067013486085b51f923fd40d5812b01b200cc343499b8a0217dc33d49978386129c8ef81c8932b04fc28447378a02142426392348d230cc48e9463d863e0d6a2bec3e107c649ba2bbc50f0af9103e0e181c908da2eda121c5670ad2158459241c98aee26540e482810e6d07262bb8995071618f4121840f03922fac6048ce70d212656121840f0ac230aa240c4b909010e2e0e1819b094e0e2c30d86210ec3269433342438a1e070c2bb819b081e129c121827d0c36188414382810cce26544d28a470ec22e243188997272d26560e184a70486186c88142438aee103c4cd82430e6e1d849cb8bf51b6d2136287939a8e6f35240e1819b094e240c16f830f04ce09bc10780130202022c0ad438b83864ab40cd82e5171a0b34187861504ce0e2c00c820e848715dc4cd850f081e21341218ba71522265431883f527361cda5d3c56117d9090e6a481c30336240c16f830f0486083c9af88f5802604048f5484d838615dc0cd840f0ca20b9442688f4971f0fcc5a64b8d83864ab40cd84a715860b94166830f04ce46e41079331003243b24cac561181515de5d385770502103c4ca8c14969704347d145778aee103c5d3899b17722eac31893bc95bf091c17f4577881e15dc5228289182915de6508289081e143c2bb8be2948b192c17a8a448aef15dc9cd884d171d205e326854289030fec867440f8386129c207827d0c36188414382810902205c3338bb7033626945f78a47185a143c60683f5133a4af4618863b173d267619d899c948f066c2538a3b826e4ff24d2c2e5061e17e433e4817881e186c0e184a7220515ee04d808a8903070c253918b0b4a0a04143861b134a28ec0cd93fd02520b1c09b857b061e46e440b933107ea12b424087430e5a451c208833b067203d44e14a3b850218844f5c2b90cb126960e184a7231616945c682811351265614386270386129c09b9229093613049e348c1898648a2416c0f525a91d3e51d9146881f1d3c4608995133620b46d68d6d1bda370c1f9833b0972103c394873f090204a4600482d934a300409489eb105a30324f5cd591a9e120c25c84810e861cb495289e0934b371c4168d72932b1d3c5f788c1932a4e3c6008129026e15ec40b83f51182339c6178bd3228e1ca439f8481097215ac5aa48c1905a2f7c5e883f50972230240bc9eb17c2269425c83fb102d269667c856b1695205e24088170e8515ee5f1857b16be15ac688457b97e615ec1f9840f0e5e1d8c4d29270932b30040948137132a30246508c2f195a0fd425c84810e861cb48a3833b17b527ae4f58d90932b300409b8bab132a32744168c8c932b300409483fb183a12e44ca882d09021d0c3969147067231d24cac99515be291a4cac3fb13293076653882d193530060e184a72825297e0978a5e97e318e431d8c5c97ab15ac5b04bd39a06311c5ea89ce93d735f462b8bd313d52f5625c8bd497a712e45e1c3fb17a92ece31c84b907f644f43364ba5813a13625c6c19b05ca)) (q (ReplayFast.packedGroup 6 0x1f9c1fd908727e61e3c094873521a24cfc4404431886219dc29780a9014a063426b831b1166415c328843d08ea1e6221ec6510c5e1ec484387a10d1a1e3c12087350b5a19342d98481087916ce02a869510dd16b63d0868d0482194431786150c9e0a3c21e8919101a16b42d984a9124237fc48e443da10e1e3c39a83fb27e610f408486b88f6318843e68c070f4110c633b84308f33016402b903720e614b4480864d10da1dac3d046778876415a297c8b320ae14bc33b476b80ae015481b82911f711a5615f92c28cef02a4052818d09ae187c21884a120ae194400b800d245203ec23a8428886302a4052818d09ae0c6c82b865100a611c476d418d8c2a188405480a5031a134421890bf0916199a218c18d0cee22cc31790570876194c3cb8759063613940c2830f0d2a16842cf84308d2b22cc31080a700320b3410782150d2910fe42385a310d21f7c43d443b8a5e22ca0c6c6490636415c31786150c4222cc052801721a60b9445a81290d0210fc09e843b0ed612a40c688e9184e23923b5c0a9014e199c2c485e3096724d40e1443b88b6194c3c8878f0e821cd493988f912320fcc21d88b0887f434c18d88b320ae18bc30f876b24521284246818d0ca61e443cb872b0eb2138c4028809001a025c04490c710020e4c1c68f32863722cc82b831b096610fa3b5c6150c3e2232386c04b115912ce259852f889e12de23487ca8967192c25988090fe604343d844b38c9612b425984b710da12bc43744b7895a18bc329879109661dac30a84b70f9623e489f88e505ca22d425486670d0207ec2c485a7120e424446944b7895e04343e644b38c3e48a221fc43f116612d449c84ad0c3e12da18dc4ad1166187c18d8939096612d425bd229103912ce18d843f927212b430f8437a452202218dd0570c920c6c480855d10650c6e32586490cd212b445990570c5e113c25b84af096610dc43a891904fe4ce43cc878f0dda0a5c18d83f3215e23c218dc23d0e6a012c21f868906360d4438686fb05b510de4599057089e18bc21b86530f1e1bb439a843f106a09fc14b852f273520d6317844f0c96194c3c78735087e0d344334437916612bc3258649095a016402b805507e610dc7c88835215e20ba41ac05900aa015c7c8864b10de077c41a50af8c2a187c250888d892a199c44681e6a1270434846c0f51e8124e64598939096a12c447c48cf8096233a82fc7e7096a1f2a82bc8b3009623244128643119f22b425a88cea0a3192c15f503b851e0afa7ffce850a623ab27fac05500a638827e4c5a304d61802753ce69040e3dc2734c5a12429370e29e8bb8918708d446140d7823a035a61ac59f186915ee251857a911f060c4474863816e218a09ac4a3026936de250920e81af057c06b4d9b84d2098c0584cf9893e33e26ccc2e5061e09a46e44d938a2a0d5a6c8c6430cf609544774b89a18a2e226c0c6490bba19f26bfc045068135f626485049af3034489a4d758cfa093c20582d101d204f26b8c5cd2479356612492789a930bbc17680b09a5b0bb433e8249227534460ce830e99f3130c282421192060b7c108830e99cf020c6964ce3813602742f24cc780e601dc24d4beb97d63b1265ed1b9216d329e060808a9943047471f4c9d8a7618a2645c19b23d531761fa841297c3474c2548be10051257e04d895e974f056c0ab80df24c92e665cc8ba71b69315e0ba8152988f00a4099932298774f6c92f4c399cc24ca47154c358b7e165a618c07300ea0b4a605c077181530be0c182ce985712644cac3b909ad09c604a80a104e104d609a8994983b135c24c4c0f815e303a60ac09927e1303e04e827090bb00c442e4c0b864200a25fdcd9317f6375a601cc031c65043e2dc87010dfd035e06b810e981309ac1154c039c96300608e8e6897f737b469f8d732776371a348c6270c4a1a425d2c09917492fd612881ea97e34e4c24d4bed84aa17a25f5c3651d9926d62518405026a26d45f1d2a9093526d625189b5092e0e1409a90ae929f120c4a78d84826304c424b4be181ee04cc9b44bab9756181a5cfcb9f1ce12f7e921921881cf039c3144bdb86d23ab25e9c04122452e7e5cf8e9c97a30ee41f34bcf8bd218125e0ce9103ee3a9a414c04b10512ee612981ea97570f9c1dd86008c6318c4846468d8c621a324f1c9e3207d2e9e25a8d98973749f45cd4b9f83e63a125cec647057124e649c8927095e2442576c4a9210200a407b84289347331c57689a2973735dc25c8d8093f350444fc84b913e12e364689252940328044fbc4af13ed2e26022810095db32f42588cc6953b34f41e88d708f4f1bc43d34a91894e462a52fc5a12315291e3188bf0855b0a0c1564a4582ee135a484c9091d39278e0bb8154936b128c24a49a581be055a4d1cc99197a32949ef8c86933712c49ef49978106055a4cac405092d24260fb8e8491830f5c6098ce28d0f0b848d64583825e0b42235c5a108bf129c3334447810609a4113438b88be0e2c2308447136d117e64e8c7708aa26d21c5c9b1089631e218bd2290fde09662018384839309640e484610896341a144c45f08d6278a13dc12f09b109666bf89ed08aa33da0e4c9d3088e27d2019c1c3094e072431680330336199c13d85a5071609641408903267e0b7c6a487ad025e0c3c53c91b90c5e193499884ad15da) (ReplayFast.packedGroup 6 0x20ea1a7c0a1003e07c403b8e8b00e601d440e8e930a522534362859c846f028400f81f100ee01d4334834f046e3a04745881d1d260eac18c8529047616f449f894d0eea46f438589510ac60d4211bc669013e01dc00e80750a5a24fc43c881f023612fc3ee810d1c7a391c727823707560c642bc85bd0cde48ca40fc52d12090d3e1a7852d127e22fc25fc56b10790d3e050801f03e2027c00e834f023638ea1a7c0a1003e07c4334834f103e3a421a7c0731ca2059403b8e8b06320eac010800f087211ec25f874b0e160d3c1b293569077028c050807700ea4ada40ece810af23a4a3abc07500e64de403a80730d8a4b8c050801f0a8e247461846c58c4a0b4a1a3c70b06a109c641d82710d8a19948d2834712b91b1640e87570c921b1440fc67925c51d5e40e8757198e028c04f84d88eaf01d40398756903b01cc72b807710391b1603a8e9700ee3b2476885410af2144c4ae434780ee3b244a388e1068e233419b8ebe84e301c40508095001e01d400f86c5268a074c73a82712362088a138c271103e07e475046c58a4a028400f81e91d12003c9a080751d2e07d449286c50d51249603a92371d2d20ee80f883b0aa61544415483b8142003c00f8fa310750d1e010800f11c20d1c1bb92a71249207624c881d1249407e41e80a1001e007c7d1c1eb26863a227b4c5a32315393632490e286670ccc1134de9840e134c11480c50111377e1658628982328241ea89e094b329646084d59826e4cfa6a4ca4f0385329e6cd8dde93af0cdc4eb4ca1818e30d61da83e8985f066c2814aa7840e240a500c0f5154d27e64fc8a0114151b4605f86d0984f193415a4c078b3e17042ff88590c012e5e0bb817121a52b36165884f0b1d2aee041822a94f318b48e8494185ca0c2a461c34b118524e6153811a924f080c16949218026463248ec2a503d1246606392b09223094414f9114921b03240d04907878e3562480c3c7077e47ba47cc17d185d23c602680511c89063e26f818e91d306d48f848b78c5a22da42cc75f235643ba338c63910b219c2469c49f094e04f22d9c4a90b6500d601a8ca6919f00fc89148cb808a109a461d0c707e64382459c3fb255512262d0820705a20b3431280e90912166a458c5131869038606f80e1092d228e254842c911b16fc8f7488180ea093c6bc487d8a92178c1e3867e90f70edc1ae48779a9219fa437c46d0cad21b643690290a5240c2436c52d0a5641b2434c5e52332179a2aac55510d22dd45c2854d16f51556436886f16e615545b7487583962e5a437c54f0ac22de2436c55d0ad215bc6ed486990d237942ac8ddc90d3154c2b28de890cb15ac6f248479c7e048475248359cf6048471c42a383de07ac15181c09067008c07d4181894a475206ec18101ba045240ececf08f63b22406c4790279202604c80ad07d120161da8c709003459448182be8fef060408c47f3994238a23f3c06d00d63c22368c235221a230a0d7c1af0da11f8688585088fab00e40e947cd950e158c56647cb94b628c40ef8aba8f7706f412581e88f7340fc3d8c17302a900de01b810083af03240d340098232045c04c91be800b00141a880070012075a3d0c3b30b791e662d182248f1f127c26184968ed7037408b473584a607ba0bfc17f02311ae639592a48d2b171c2a043db87460f6a347c623092e126c19792a88d1b4a4c33846778946462a327c3bf070516ce84084268b5b25042e185948a5f0b4418781711af113461058201038510fe0b8807301a2446221ec0bf22cd10ee0e081ec886f0324284443180ea092c05844118b22232a14ac5c10c0107fe2e08596831b12843ea41038e1a040c0c692dd1166104414a843103fe04343dd4431916607fc2088295031a040c02b82e52076407c148904a8823113c2184295831a07fc1478055057e3e8a0c6c1ff020611d46c4810d031a2094256867f05ae22cc2578641009609fc14a86ef0e5621dc45488b1197221543fb41ff83fe12b441280a50152134408188b31c6a1ee443e8451210e1e443cb872b0eb221dc435862d094210fc33341ff8206063465c81031c6a2192081c10303fe194423a42b18a2639a20ffc70d1166233c0ff80a9014a135c0c68825056240ec43e80a500ae005c53c88a2879f18e434791388563015415892c310f90ac602b8055056107fe21b88b2820706344598053020607fc1e78411086f1f8482f88248823114475943cf8cb624320ffc05303fe1f2c2348eb283ff014c2278eb2820702a405284d711664d342978103269a07fc87e87910e5610f405480a509ae0f3c49c871511ca1f2c07a841107e210da1e7c0531db507fe21d810391664d340ff8103096a11441e7410383fe22cc21e890d104a24e438a88e508ba040a0ffd34d087a02a405284d700aa014c2d6890d104a24e438a88e50f9603d47a08c03014a025c02b87cb034e03d418182b71ed207fc7ab45ad916614be25a8e4c887b005c006843d264a03ec48880a9014a135c42a89391c9912de09b937e887b005c00681010152029426b818d116610f449c88250a5e24342d685b310da12dc3b545b380ae015498685ad896e1e82297c43d127202a405284d71c9910f605480a509ae0ff400b800d245203ea218c4510fc10c6e310861f026e4824914418d912a22cc82b831b031a14bc2188911124e))) (q (q (ReplayFast.packedGroup 6 0x16ec0d583af016106ae0fb805b1de614b400f8efb0e0a3b8c12782551dd23bbc35486c30f09024602d8ef300ba3b9c296805f1dd617cc768405f80b63bcc00f8efb003a1c1477180530b7640a412490731dee02c477a8e97074a0da41e383191df20d4426f870b0e42391a02ec01f1df61c1477182530e6a4a3c5dc928705523ba40098ee5213a01b402d8ef300a202cc06580cd1dd63bdc11781f9074a487202dc01f1df649d400f8efb00be3bac02d80cd1dee17cc7bb801d00a6415c292853d1dce08c40fb805d0db61b7c896872703c206ac0d68ee5007200a418f83271de23bd41b783da80bb007c77d805f1dd614f477381f70462016c0668ef70be63ddc12e405b803e3bec02f8eeb078a00743828ee300a616ec058822d04a6093c12a8ee71dd23bbc0fb81b100b614940f0912d0db61b6202dc7051dc6007c77d82551dde05841278ee900da017c77582531dce07dc027822d1eee017477b85f30f0a1b5c34f83a31dea0c9c978401f803e14a4779852b1dce149402d809b06b1016e00f85250a523bcc2958ee7213a47ec470401f9da2097c00f809d076e0ef477b8ef500b63bac8b880651de249b416a836f19c9016e00f83bd1dea01bc3828ee307863be40b183b71dee137c2f68e97074202742d38257046a181402d883f1c7a0f7202dc09d1d15007e00f805b1dd607dc0fc8ee71dca06d43ea405b803e00742dd80cb22b63e8c773401f803a16ec00f8ee700b63bac065915a80b7007c773805b0e0a3b8c6638eef02c244bc77b83a90bde095c2d38ef70c0a210441f86d0803f007480f87051dc6007c77c816301223bbc3648eeb1eee17bc81887848d93007c77c80911dde19ac3828ee302c60ecc00e901f00a616ec06591651dd21aa460e86cd1d2e1c0477b87a10af239ac77a4091876600743828ee30b76301c77582471d05007e00e901f0e0a3b8c2dd801f012205840ae8eef1dc22a8c45c401f803a407c3828ee30d923bac7bb85ef20621e14777801f0e0540c6027801d00a6415c36d86d7225a47dc0f092f71dea06ac7728327007200a2364c01d203e014c2dd80cb22ca3a0c77482471dde1b2414890308d931aa436486fb05b1420611883a506d214b46f987210e1644b48ce507387820924741506f8e0a3b8c82b84df22a23be2836c3a506c2461a727c7051dc60e941e38ef91c9e137c6f943af813a0eba818cedf20ae40c2814c0d32051097e779916b04be3baa663c251198e07a282fc6791749415e70680112179412e2dd81f720963baa29fc0e5059d14de29b853f0c51327629a8c9ca0973a0c706503b8cf618742ca50318b76045202fc3c50b760924741800f00bd40a61249134a03f16ec11682351d063baa7d1c1f503ee3b948b88eea9d2f02f474b4f7781763a5e77187051c193a2e0fc8e8a8b77018c70643afa2d238320dec4a50859007e1d883af0b763bca00cc1bd1dd2009c00f801904763bec74b91a91df210e4779853d25e13a5e1178e971dd53b468978ef68553057c0b08edf05523bba764c2a90236039e07280e69d2f032c706435983d6009c04e835e80bb01741ac4e8ba2423b92741c053019602c2740c16104661a7a737d1cf212939ae19390949caf0c8c91d4e51817e0d8439085f307b5393e1b092f31de1391e1ec8e3d80ca49b202dc05b013a009c1ab4e1382ea1ab26f9c0bf0be60f7a6e1c24f078216448528385070e009c2468935041d331e14f8eec983b01b49ad4c078176058c38148b985923ba435486cd0e0216dc2ba85791dea124485c47038bde07dc381806d00d63ba41648ee08e0708c402791288b7742ac77a425f8b7617c405f823504bd16ee2948369046a17c405f83a50db61b5c36f870b0e061c9c9198353117216ec1ef8313063212d42ba8ef525523be202ec01500b92a8e00e85ed0bde3bdc77582470ef5290e041815a92d302c46b891c70772180a4a8cec506c23b5a234c46308d2361a4a6c96901ea290a098c4a3026124fe9368f6c924b24947bb83911ded24961c9838d1de9247607a89dc920b0f146e1853d004e0d7a470c01506bd22fe26391c687b70e341ed489984d6226431582c31be52266136916890f33a140fa8e70907b0b4c0bd82cc907725dc07a8aa29057384c0fb8e10904f44bc3fd482583ea39fa40fce5b03ea397240ec3f521f611fa337c4d50cde02c240ace2903ee389a3fdc8150ff639bc40ac1f903ea3a0a3fdc1f71cd51fc6276918a8fdb45ac30347dd86de41ba3cac59f25ba46ec2e08c070ebe17fc25684f310491d5e2d192b48d2b188c30f8694814301c40398794803b02843ab807100e600740a987dc803b1d5c00e800f0fd91f763fd92b30fe102863ee80a08fdb1e6c07d475781421d5c3eec7dd118e15cc42147dd814215bc2b6882a8eaf027c04a8757034e0684959807518624b8c0e182e50c4a22c441d477580e201d48d747578eae209c050856911311d5e0cd80a10fda15a440a46c586ee4b9423f466f8146027c03b80731839028605080a300420d5a2f4c6210c4a15022dec07100ea4a6225fd1a70b310d3e8eb860685ab3b942908ef0814344dc050427180ea01cc17a82d48143028411bc07500e646ca050c75704e2027c00e800f003e08dc050852d10f21f7408d883d03a6207c08681f51c71028605080a300ea01cc1a785e90d8a) (ReplayFast.packedGroup 6 0x3eec7be4ef7840e45ea384c0750e113bd603590b49b9b41946e64ef3896212bc6844ef185ca0b32777d1510569368600d8e8a868f0d1c4bd49078cfa241c33f4bdf97be347c22889d288cf2f7c4fa8d0708ce3682776c6210c4a150a775c35110913ba632584c30cfd3b9e1e083829c4304847104ee580e2088a771cee30ad215cc63f4ee3a0c22c3a770c0c3033d2806500897c81db03b43e34edf9dbe3f7c2f78fe69dbf17cc2f68fe29da349142164239847a08e48084ec9a5d21252089c0e502250a9631286210a860a9433e4c73948e190463941b1895e0f440d84dc79732371a4e3c0d1138d1b0e2ab86c28db312a436c40e38506038a74bc639253510f61d4843c8b5b167c2d649b5804626d25f2cbe50de939ae0558e6a87570eac9854cc7894a331a723c6171c8d210602988409d27084c9ae403981a600e23ccc26b0f3124f61da893c88230f0420841ff8b3e07fa218c057086130262d18c089d171284909470b827e1c2a446c59f11191f9e03487e69aeb0bdc6ba4e83894e49025eac56317a926d600889b4890318e42404be5a62e2f92735c2ed27d9300608f8c00839311240e44e5d899a455a2adc5670ab5394618f83290859342e1db86e099f733ec68b84b51a1516062ca859b078a160213bc49104ed393e07d80ff008a36da4a8c321068500660be80df028e00621b3c0b7223a01ea12ec25d12a20d9c1b18ec284bb097475f836d1d95391e30e86250e0d38f607c80f70f8d386612881ee9c1b2d941154df9895a2152259c4a30965375e25a931c9b67168c53c4d978c4e187c65c848f217d0fbe1f793389aef132c8e34a4f8b4609ac5b28c0889d3293c91183c909d133b615b924e998f11b4214489d894e22749274c5785ee0b42617c4a721c930961e385e4983b01145cec35106852e362538c2e9697197c5ce8656938f0eec02e445788ae2d2a0eac3fd184a0752229c4c30ebd1126224828988a60a22224c44908ae118c6764449938a11244e349e7971a4f2467789e708aa35da5ddc06d22651b8627f82b2834f033c0d3462f95ae315c37086ed183a2e2c13f89991776195c8c1862f178e2efc0ef8bbd821a0a5a5ddccc718ae1ba439880ef088628fc5dd8bc50066167c53c8bbd067610526abc6210f76350e0f782510599331e5e585651789315e60e8b8b04fe03bc14681cb17890d160228423068930769a28ba2983309440f84c1388da197a605c2e5152b2a5465c4c07889e4ce25dcc4a902b52d960e881d30b46453a568d181232d2a8e60c8cf5066e350a33cc1830cf22a8c0ab83c7156304dc26c4aa38946129c70c45f98bf2199a54fc649098e176c33d4a95861a0c2c483867c94d33b0c1c78ec091833c047d441c5918207145994345a6c60d1247ed1cf06ad238604d8a94838b07144608335163d230647e81c4811b030c04648b98b824c3a420c0c925992096324867e875b0eb493347d582ae00f40aa47a1808600fc0ac41a5812a027c0d24785a2ee2fb4166472581be04f2390c03d14d11c2e06f817102791c1e8e7835a8e0736fc2b58b648dbf2ca42b48d2a8db715cc2b38b768db32b4454f84a1156e0ddc2528abf08862a3c9d28ab08da323046098d568d9b2e646eb46c98d9215342ab8b1e8d932c842b18b6e8d8715442af8b72898b131409846a99cb6397c0f98e5c8d17060c37a45c58b42081c11445bb865e0e2229dc8251d2514d6172940487bb170433e40e3a67e240c16f80e3251e0ad21edc59f111a22c484b9300875f16fc15843598b4609ac30343538b8a468a1a8c025002a03ea1a3c0f515490c4e03b83bf24ed0b5602680511e7d0abe0d080cf06150aa66cb84b51b6509de0be936084c33acc720811f1c55097e135830a84bb254476641eb90a60aba0dac5a307d106c61bb93b7116506ae9908e608123060c26b405f8b42081c2cd405d84aa49ea02dc17b18ad00e612485fb04ed007e05e91c48033122c09e4005800a3832003c1c103d5001602e8525000a001c02f8eea800f3b44002805d0a4a016c779801f1df6007402985bb074a0da42f981ab04a602c41e08e4f1dea1c8418c8346800b0174292805b1de6007c77d801d00a6415c6fc809b019603347758ef7074a0da40028ee70a76001c0fc8ee51dda00e446b81b5053600a464e8e5706260cb477883511dea1c2c728400780ba007c77d80051dce14ec29a80cb1dd6033477b85f300b63bcc1b483a50e0a3b8c2dd8df9000e3b7c8378df30e4a1a2c3c28ec91ddd001e0028ee701963bac0668ef70be6016c7798369074a02cc02e852500a21c14771805320ae057c0488df30e421c9438e870b0d160d4483683530f0a001c18c8ef11dde1a7c77a803b0032302a048c05d003e3bec0668ef701963bac059809d0a4a016c77987051dc616ec26d84df1df202441198eef0cf2135a048c15f06d20e9402880910e0e1a7c0038350812317cc36b8260800b016c77980cd1dee0da41d280cb1dd602cc04e809b00ba149400e87051dc6412c11880052101017602d8ef3003a1c14771805d1dce14b4048809b013a02cc06580cd20963bac77b908104620e941b48005a0de4d44002409180b63bcc02e8ee70a5a007c77d801d0e0a3b8c02985bb012206ac7759029049241cc77b80b11dea0e941b483c706323be41a8909b0f1106ae773801d00a6)) (q (ReplayFast.packedGroup 6 0x9bc83647378716090c3c382e50dea09dc39b82be8f0f0b94971894120d209bc13381951ae21e1c058473781ce192c99f92d101c6132409e427785ca1cdc6a4826b03860f7441786fd0c4209dc85f4d4985ca4b8c1878aaf1a92064418d8d710cf9352617292e3061e2abc0c88d711ac64fa4340861d077216b46a4473785ca4b8c0cd830f04ce1cda836ce131ae21e1a6b1c2e51ac632e260dcd9703ce1252384c4a7171a1c2428484c701360fa23cac84f027a0a1c2c741e59d26031477882750c42079239bc4730e132e3438484c91c69039e26180e68e13129c39b438b98ee41b41c58c7f18362994315870918ea31ec40b8795190541b660d838b18fe321c443854f19022f942cf85a320cb070c51e47098cee167c259400d801a1c22498c00d12613c0e0068f02880b003420240ed801a03b2605c00d18153df60068f7c920f00344834581801a160271ec00d1c79271e00689c6913b003444e4a95801a2a52568c00d15a10c4e00683128f8f00343e35061801a43621a9c00d06a5415e006911a9caf003472b5029801a40a202ec00d00b925a60068968994f0034653466f801a19ba400c00d100121de006887690b3003442c45b3801a16ca440c00d110123b600688ec9b3700346cd4d79801a35e221fc00d087d35c60068d708a5f00342974c47801a311a348c00d0d212f860068be08d0f00343434aed801a2bb22bec00d0af940ee00691d28fa300343e84ff7801a498a7fac00d24dd216e006885a9fe700348b14fe7801a47d27f1c00d24693a0e0068e829f9b00348d44fbb801a46aa7b8c00d22f138d6006916c9c27003486b4dc3801a429a058c00d016100a600680289b13003484141ab8b82081c0d5499d8b462f921c5cc1b18fe2674315838b006629924cecc1b18fe29944438c87133a153c64041ab835619ea019c4a70bc237fc019499d801a129c32492db0fae13248fe899c9837321463f856516050c5e261831697bf0bd4387858921dd2c8619d89c294d3118c73443ef895e0fba4cec4730e6f003439b425989861e3c12c8498925b0cec53d490f8b821bf433d861f0c3a125c16481fe9203480c13042a1854205fa464c00d266240a489248a9801a02b440492e68ddf1bbc878489b990a158464341aba37a06ac0ff482981f620a42ff48678b3e144c4468901212e219c1c148958ad2153c5904867804e4dea417c00d0b3e17042ff80fb237640ec2ca91ab0c3a0f72414c00d0c96449c8d5867a902f0ddc19d83f525ba110c8a3872f0e521dbc39f857727de11fa3fec02318351ef661489ca8f6f192449647b5840e3dc402f44b7896e15ea386c6270af5196e09b82d08c9f43bc2c482d08c2b33dc4ce8d288b1b127c26186230c3a12542c6826088cf127c2e0859f24620982204c643094211b42044463801a4602204c00d09864abc7be8260812710e404942958ba20ac2130c4c30cf5079617b85d90cf906ae28c864e820b2f7c233410381921fea07dc59f0529039e65c86150c3e0b944128681116a434c24f8dc3092902a62618502814b00343db92290406101204bc5d125b101660b8813f033d015e14f87ba80ab0c14709405383ca205a025c0e70229005e5348e16801b36240258895012e016415b8017001a195c3228055020220bc029932b01ea418202ac0970096195c30f810311360412029c04b112a025c02c82b702064c1c02b805500a6005c00684090896040460180a503361fec96f87b51e81012e02c804b112a025c15b8103002e003423687bd11521c34433810101ea04347fa40a7a5424d9202cc059112a025c00b800d02063eec32d80a70c3e066c07d8dee80b3012c02c87bc814f015402981ab1b11029644a805500a609841838c02812f20a4464809700ae014c15f930710f1025e71a8d8908c6040c05480a5121e025c26c933d0ff9025e252862d0ffa225405480a7012e066c9698667061e06d4960490f85be2252231c90f08c6225423987fd1f9a066c0814fcd80aa014c00b800d0202300a472cfcd1fee137c7f948ad9bfe070a435c5a10b2d0166487804b115a225404b805900aa014c00b800d0202040c7f1826101ea066c8be8fe6905f20bc472905710d5418602b93331ead415e02b805500a6043471d504b89424932423ce3b03e638e2354c6a9108e048441a81f31c7540f616b8ba081b3036423c812ca063022c0a9501f88723e527f3cf3d1ec210e47b24fe380aa014c61c8d889f7711b40814fb1894a14024cbc197132d3cae10682d2808b01149e84f298b42495c92e4ddd87fa4212605c2e525c6302a698c4cb03192dee5bd8f291bba15ac6984f298abe154c6944b7b964e2dd42a88b7a8bd3189431086270a8e4fe42f44ab3895210ba554c2f507b924ce5598aa909722afa498c073126121964328f2b017e3ca2432c0b7017240f2121c865048624cc693890b8ae62dca432c90b1a7621945c2490b921624cc2b28b268fbb0d943ee4f0f80d201bc78743a387460e3c1ec914300f93ea6252842e9f47372c6f38de51bc6182c6de4f038c521016202840300513c0622d8b4881db188c07648c19e02230478183931f6117c633e84d887bf0ea42f883de9f034a4405792829efb19fc28189c70a013dde02f83c11cd13cfe01f81d29df739a4773805e9df30f8c301415d9df205740b28f809df3) (q (ReplayFast.packedGroup 6 0xa2415a44498c3a3b22144c28908922f4c254862d0ca224d4121444983aa15cc5e98651048611245324bd38ae641bc5e2490b8986422a461cba50a09213615f924e8ae715cc2b68567121515ce144903f0ae61e5e25285a323a915ce2b98ee28db72f6c7584631818e1c6a2b9d03f06b20f241448cd5133a159c2b9908316ce1b6c5ad863508ca396a2e5c0ff000913ae6178bd31915112615f825e851319441218449003a2f9433080e30512159c2b981d521062d0c31a86f525b619242e38d9304a212b45a881c5222a230c34a44498ca2090c2249087109a3b8c36d90fd0f2e1d641ac83c91f92172c12f85a3003a18c491181851af213ac0ca8191157121362b48567163242440ea85670ad22bbc2b38d2319060fcc4265091a10e097c0ea914ca10f41bc81f8bc4933b00744ce508383aa2be42b98c42a103066c0e150738f8e150a81fc5730ace2b8a764c62309863b241304d119b363442780c03f0086056a17dc2fb0b9e449a6e6cf0116d936e6055809904e9091612280d304e9271e04d9152912b0da47184829813602223cac71b044d18c616b830125fa18c22fcc4af1ba1097e9a5801d1f920d644e3825e8abb192c38787ad0bf1156e32582fd0f29116e2cf85c1105110c61dc85fe87b7280c22d89e883ab075415a42e99b9a36c215ac55b112a156c2ae8b1e83ab3b8c326889d20e60a0416f933f120607541f183e105d20f6c15a41d5a0e63b8c44e864d207e30540ea81c31b71075600e859f03aa16fc709860087b710c43d6813907b50ba600e8fc90b9602c41748195244540fe60a903ea0e73b8c44e83591f0e0a0416f933f12061eb44298c26a0df159c2b48ad6a0db02649e050698082056a81fc01d1f92172c6bc82df24453eae2df85131cd228f27c3c59f0b7e17fa7bec2fb01610bc617882f301613cfe7dd85fe9ddf135c0be849a9dd7214c16741eb850207aa768c0b111a648fa6c9c5450a860f0c6c946df844a3cfc11346db8db61b7a465c8cb0851396e25890ca9c3719943004d239956159c63c4cfd830602c2653c3750af529fe96883c7261d250614082df269e4cfa44ec651048507ae0f582ce8e4b0a0415a82ce8bf30a0440c82f5056b214c15a45dd878e329a2eac5dd0bb602c22e9c2e90161160e15885d30baa1a1c2c180b087df33ec25884b919f90f3e08683ce83cb066c956889d171907562e992ed077a47ba071c3ef12824d1407141039dd64aa2071c0e303ca0fbc4a086430c5a1c9417292e30a6a1f5c87786f503de29fc2508e5d19aa07543b085f90162040c5134a7f8c8614d470d82e507ba32e46b190a302fa488c6e4472592820794071862d095236cc6ff8725038522b6140817d059d0fbe1f788ad17991e1e172864b25a21e1c98748ad87de07940718db315191e1e566890287df25040f280e307de1c942278a3e8e4b0b94971862d094a039c6ff8dc9115a1e1c89d9085027a1c9476848ad85ca13245cb86810bf20c3a1f7c1e501c622b407181e512820b9491185a3030236cc0c28a8307de29fa456ccd51b662a02227cdb30c5a12a445643ef889e0fba2aec55d1a45368623384c31b4138762e085fe9283299407181e51b662e8a0f2c1e512822a2a70dc46d25b9369643e867c928307944a08565144d2f7e3ae8769281d25060f28a8491d3199411548a99efa19ea3f8c0e11c9d1c260b981188a430274056819e83cb079496e80e30a420794454931320d20b9497184a90c5a199c3f8870911d203e448d8157025e41446b148e9895210bc460c15b0082246a454c7f10c9f0b94254819b032e0644327813f21a642fc1688621001a19f2327c4290c3e358a0f2c52105ca038c254862d0cce079429a90ef11de11b42e89313113609242d282750c9e026409b8bfc91374c4c17292e3110e055c32dc12f1b3517460cb81912146003432d41e58a420b9497180e3095218b4333889b0b4a0794454906902b603dc07c84230836118c82882e525c632e433e86290ba2161c8cd869083cb22a40f293129137148407184a90c5a199c46090692626085444d48c18a4222a60cd847491371c3c15f488785ca087c10d931302820b4242fc19703220c0ca028d81016120d641a8e5a860b0c144834017802e38741c683931c351e56264867e8e6f19fc95d867c8d8b0afc89245218e6e1b141f28c8518fa31d49ea8ba301c61ee463a8c7d18f2487c53c89b10f2a217c228876b0a423eca3dcc28105ea2b0c5d08bfc8a43038c2118c7f0c8612a4316885f0ed63eac2a6852119023e1c71e88e92312151c85588c08f2b31f44d8845109521e543dc8c7b02524e8a3f8cda5253d1ee60ac903f02aa086c9bb46c58e6e038c2368a7918fe1b142d28bdf28011b162048c7b095231d423688870c5e12b463c83fb14f21684641850f0d8a169ca0082f521dd1e562548137253e34c479488488e6f226c63f462f8c863df43af438b90a61ee213bc0ab1151038e13b93d701c509de1c582e501c623bc87785350c8618ac97180e7099209dc6ba80b1033a0c3c6cd87951b32193c3f892dc84ef0e2c17280e311de132497185350c8634b489d8ca7016203143178c8a81c70e2c12182e50dea09dc5cb80e320d109de1c582430e6e09dc17286f525c6038c4a090692162384a071c2e5057e192c140890325a2038c9478eee8f0f) (ReplayFast.packedGroup 6 0x111c34341fd994e07f2318c631188d29268c48ba684ef05f413b48ed83a2134a318c20d11d9158610080b08a9f0a244f4854f0ac215a451c86311f5629ca318c6310b7e3f240e84631949209ac1ac86311ded3b461ba92c893d3134c4f48a7088270cec20944498c5a0ff42248f0493d3134c90b49d793ba27a419a89ca938b275c4e247b785ca1eda5cec42911962e742134dd780e63b422e8c3c70ba1040e1df810290cf16fc4334d11812a344244dc66511351e1e3c3933e80ab091c02a48c9a55a232243ec6391bad1fc625087f10e290bbe41780fb0b82167c133826f0bfe415c177867d0dfa18847b890be846f29fc968930f0c960bac553823712060a0499f86330402213c6cd90ed10fa08ac3309087993a1c926f4c207091222d2269d08705121944269826b0485339e2518a3a88c7168426985c519ce01c4042865b0d0e3ddc31284630266497201ec2071bd2438c01e8011002a412c77d862526ea497288dc2c92539446653c90b585be42d4481465b840e1ed41688ea70782196a60fc2bf062115be2d38ea6881f103c571856f183d43462cf88b721a1182611a860886170afc18551138b3e070a886c255061d442e1bf801a8fc31f840064aa98c962aa2857c67b23ca4b4a1d1c0b907452f8e85785088277128409d8be28557240c99f928f02f20aaa881c4731719230e25288c2a1fb4e9c6db50fb89ae26541e38602855b0ab48a882aa952b0bac3258a94966f2dac1ea8b369a5b188469650ed85ca0c3c8588b971fcd2a6e1e88a9aa1cb132405850e39bd201042e250e1899a02c286ec17d0161436694793caa1af378418082cc9d2339f40fa8e90a1a316fc458888d0f76425c2a250cf81064d62865c0fd01c5431e6d38dbd1bc622cc6b44ef99df202c27bec7fd03810bf617e8f7c8fc30264902474980761d243f050c193fe0ddc4f050b987760ee434050b5842a44ea84dce8903e63a820ffcd691b7a0ddc6f141ab840e07fc0d547a18f424ed22ebc5d90bae02c2833c7bb1f29360632090668477168c11d42ed85da360283cc3011b4903b631280ec971f0fd45c7417382fe04640b992229b1b4e1c6c65067a2de4f3a831c0d307cd40c667d830e9b8f36442f146db8db6038a639c3d318e518566e3861498330f0433d4a9387ae0f4c54941f183e23064818441d867610720ffc61d03fd397e6c6845d1b95277e0ba867e82631334098403d9bd200f42e247f38fe6397a4edc11d1c85270e4ed89c291b32fac071483d93be0b3a00cc8f90032236217fc2cd107a0bfa74dce471d353f2e05781f09d733a2c4fc492d94fa24b45424b219d720d9475d49c5938a2c844e54ef392a61fdc0c64403826e128c201838109353746057936c9733187c30e83308fbb189c84d45e7813602742f342a985522e621b5c36b0fba419c1b490629b8f371c6c68335067235a26e3c337067235126e0d0791de526b622689ac9b7f45246df4dab82da3f2a5f8cbf1092d0aa61548dc1095e36aa5ccc2a91ba11b365cc86cd1b8e12bc6d74d51895e35421b6c36d1d1d140e284850301a646e41dc83e8a04f46e41f24f6ba16e447c1b8d02706e20dcc7614beba6922faa49fc1df12ed2496492893f1ed542ce71281f31c4d41de83b83d107ae2ce283bcb6d07a62cc2819ca1b143a41dc50f50279d8a0dbc76b4ef39a7633ac1ea8d1e9dbb12a419f4a0795d615ac61049c393a2270c1ea89c893bf214c15549db93be281c1e989da9d3742ac74d4ed5848e09d24aac9f513fe12e450f45a98b5225524efc3d107ae277a74dd2750b390db6746836d1d0d39fe816902706c240ca73bc5970b3201dc2314e6da28249841874d219d1e4cdc73d4cfb813602ac0d045799cee39fc2bc8e6c87df0fbc67d8ef31a4134be74d8edd0af23b522d4c5a91a5d42be1dc8502a14f034c8ec50a39b4e36f425c8de6a1073ab48418eb0a13718941985091a33649d43af508b82fe1fdc33f4259893e0962697cd2f1a7935be1e88d6e97b3143c5ec508386c23aaa69cc2490bc525564aa8d389dd30bd47744be387fa2f8c190849aa063094c33e40a9893e02a2306c60d08252aee25181370d1d1dd603a8071045108ee3ba8ff3157602c20fed2110aee47e411d81fc9e0b242c3144be387fa2f8c0c64a3b936a28ea759d16922120184a044d5b83da004c85e4c7387ae356a29fc11712a605fc29f48e191c23f9a5bdc08301611ec608c89530ed61ec222bceb30012115a456c11912a61dac04c8173206118ce17988ac814b3c1405242b5856a2dea1efc0bf07bd063e3198c72817b02f40c7490b8c42242a029c51700a53c3e2519238936b00944da4d2b81c634aa153c06b1e1d044e1538112959b0b24566452fa5c614ba6bac0ab1ae93a0605d8e80803f058c00f4de98b4237a20c7c163031d23b697188ec9217189c485878ea0df0c8c6bf49d78672275a7fac2f905ee3fd281fc2e51b4926960cd84a7134a322a776c68722751e9e3d383989dc716ac74b4ec9848e4cba6f7c1170ed610046f7482585ca209272dc0c70ae520e63138621222a3bb2174c83905d136760218152977715e45dd4d498272352424c862711f1352609c849a9a47006c24c45e98c3617a2154c2a9096236725edc3f525550f6e23483da97a74ee41ce479584d63522224c49f089115ce3ca82248513)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399a155c88f0cf108367e680710cf1082e23c84ce82f3043c0e1416fa0520f1c282410f954e07442698ad10556240c105933f05be167c1a9859105b20a046188e13027222e40b786e1154e07442f5820d268a2a8c0bc810f201e0dfc0c086cc86ff03fc5008f5282f338147f88667091a05e41838fcf1ffa0e0c1a88e5312a90b66301843f061d043e2ba828f021e0b620b7cc3111f21be47098ef8821f09041d9816f0cd6043a16cc2410aea0a3c7038667091a05e47c5816b05b21bfc380837f0762425c802437f84820a042db85b90a4a22f2155c6e112060d4c2c88593154e2b440e888b90b3e17ac106933f05be0a049a28575051e027405683a10b5a0ef41df837f09a60aac09e8aa3060e004484e8b1b0d9a403c37d8ffc8dc3240c1a985910b262a9c56881d10b3e17ac105820d050230c499f82df268a15d4147812f0dc20e842d683bd077e0ed42699331154620f444686fb201e402c3bb8fd4911b3f3c7fe8ffb0eef137c60b46fb848216e43bb86fb05b205bc0b08fd28b7309042dc85b70cd614948028bf50a623fb241ec4e10286380c33346e1a0c2170e0cb80b086a72b441408c31267e0b7c54a812f0dc2170c1a98e13155d1b86481820d05022b444468bf505be20f42cf85950c3a1b8258dc1d1030203fc2698a011546389241ec2df050220f2568d34504852a8e6c58c20952b2a9c9a281d113d22932545c7fb1441274624584ce918f0b240ab465b8cb6227469d46898972094a32dc9d10d12347432d80e31a7a32149a28c4904fe0f3c129468995163214253934518921a2452f8bca915f066c253862b185e2e3428183b9101245741878687026e031c0ab46899a4e34d428780e31a7a18ec13f8bcb1a4e038c46382530d12110c2368cf515464fda344c19b094e18ac6178b8d0a060ee4404915d061e1a1c09b89968cb72f2c64282d7118e2a2c34482d1115e34d452f81490cb522be0718d3d115e312454582d70d120b4409b8d131a4e33a413f863b0a1e0ddc129891987f612e48e546899a4e038c69e88af189232145458ce905ae2c940e5827f0c7607ec3dd82071a6a1a2467a8a79042a086455791690ff51a262878df50eba1da434491f907ea0dd425b8d12915f4d1464247a9a2b234e23d3c2b71529094e1298cfe8dc30a0486c872484a7094c6808553163516262cf820704d61e6477b86df25f2329c01f81bb21862b447bb93028a83329c77d425399fe094c68285651635094e12985bf0a820a24683454198f2038c6849345187e18ec67f8bbf06b209ac8c1862b04a616fc68185a30b92169c45786e124460b5c3d486670d0e07ec48c42938a262234855928484a72c6c1298c791f922efa129cd050aca33fa0d2c63b0f4e0a4a04fc61f0cae187c43781a309524bbc04f83ff0c4e188c316841914ea23f42a0918b04a6187c43792ef0c4e18b447e81a3095219640ac81711262113c6bc81d701fa038c6718589059a0a7c17f409f813e487c0d2409f813e025425291b5033d3a8615c86470585327675081f71d1110ce81684331f211c6e061871a8547094c1518c9d053617a2377c6b90ddd2de62f7852b03ee2de27a4c15b02ae037c01b481390262eba729cf49023a3e125e7d17f179d36fe71e88a29b533abc75a847b1ca50ba66df82e91b513e661b891cd17d53bfe73183651cc937a6172865b1bd138fe92e862500bd38de19d8df5038e0d647e4879918120f242d381fb00f2503c92a839e9c4704dc988861b05a5388649092588f4346243d04dbf85d236fa601ce3f180607cc84d84351c75300e73a84351c7130060ba817711dd09e605582788247300c7108c01024638da710ce211c4504860908f9b1f3a3bfc19e8f989e2b403482281f3206d04860908f149c7f3fbc21a8e3e9e2b3f7c78a8fdb067a3f7213cc09904f11aa63548d209cdf23f47378fa29f4b045c9f38011004a3e928acc0af22b1455e1b48ebaa2a717ec42c51518aa228d2159d2ef056524fe49f896aa293168c884916904da08aa88ec15b223a05620d3c1a701564522747c8151d1e047c71f81f71c753a3e74781f71d4945363dd930904451b5636a83828d8745342b886c30ad6376a8a6c6c30d922de257bcaf7021a2d3a8a4c0cf04f1450e916842a886f45a40668436a27f026c8db513d848e43ba7f7d09b1fdd44d670c873521dd1fce3f98815262a07dc08e8e3aa267005c53d4f3b83be043479d512d86ba0d6c04e9190a23f466c93a867aa1b70eec3af42838506436a3c0c78106211a961e386a49f470f0c28241ff83fe3e8a608cc111439371e6e3875ea1ef3f9c1154bf5a51e2fd416642af855e0c3287ac4b121ee43ca3d7d0f50f5d44760b881a6a1eb43d48794c7398e60f5467247db89c61f6c99650ed89622cc24a0d28922950aae155864d1281438e0e5897ea1930d447284fab8daa0e22022c4a901f201144514fa5868610aa6eac33f01f937061e890c897e312845f84d6f9b8237546b78d3a97e30ff45f84f7f81a602c41f08274932b05f44ca4f059cee166c1e0805c9dcb080c9d74dab80e601d4038929d0451306603a8ee4958704cc16948ed85121944476889d1f9216fc15a45dd86ae42541e1933088170c4c60c416985ca2b0c2058cb90bba19f20b2c1651b563dfa0b2c16502d23e9232dc65b1ded329e0139184988f) (ReplayFast.packedGroup 6 0x95607381108127095450080691ec63d647ad8f3d1eca3d847b383a9012505b607385e31dee0442049c22f02da024a0cfc17501ce4abc261838500ba0f043f7819e870b05d427e80e70986127c130861f0c3a12543c782c90a5a02bc29c854910d6088c65383848a93130c073875f022114b6130861f0f1e039c957852d016113f607392af09fa456442d44fd819e130c24f867f0d02187c1248495078213f229cc14111c114b609b852089fb4abc261893100ba2b2c3c744f78b560ef2278c1cb16c513ae2eb8a68897b4f8c9e744bb878649a2248d0a1060623ba21ecab309d6070a149c5bf052505fe384817f061d0a7614e8116881f16a441d834d12e10f7e73283d9823a39121e3d0c114350eb60fa8e10875713f42788592874f0b8c18743a390ea2b4a1bcd38d18450d9e87189a086431a1c16643198b4604dc251893510320c6c30d88991aee4df45d08ff510a2433c30143098e1a0b4a156c8c7044d0aae22884b511e5095650085ca84730dbc716423582ae1f54025c0c7009507e60c18ab0837344247a441a9a2ae3af20c5c6fd0035057e10082e105a105767ff8eb6825b33bc6c3856b1681044e251879e8223103c5db40dd9fc60366261826104aa19fa06bc1ef0c924452060c8790a76179c2a4824920f102f61888ed5061901fe81a852d20e101f627b8bd080a30edc025918f08be0222025c1b5224500ee77784ce806b220c2f08034805b07e411a85ef06cd000e1e380b080033a148b48941005a40841d18fd7107a407426f83a7111a02cc00083d90e461afc05e4001907a40741c99017000220f480e809d071e4bac80d400188f222e44958f1b107a40740169021074e000c44680b30132137c0b18001202a00ec7c6804b202e014425d874b0d56035c7aa80611d0901460169021013a10e4447404b87264ec442e4001805a408441e901d12563c6c05e802d2042058c41e901d09be01a41d3888d01661aec36081a90e4e12f43c483d90cd219ac2f5838f2046338c80d85910472000434f8051203100ee0728938805b3a140169017107a40740608f1b0726032c809800307463f5c01d888d10ba1a5c34e86b30e4e10f4811804b02260b1c82f8f8d01b23efa025c83d203a030478d802d202e217434d86bf019601f400183a31fae00ec312862101660264704830914d6062c02582ad1f1a0434528407d805a405c1d1888d107a407474280cb0182404c78d839310ba1a74393843d20460aac1848c74805b000c1d18fd70076223441e901d01663a1406580c120263c6c03491db203201441d2807d00c23d54016807b0d2e01fc34f9015046a19e4811407d87463f5c74280c11e36032c8098003111a20f480e807d02260b1c7c68fbf22aa218a03ec30914c900ee0b0815f202a044c7c6401f8372074a001c01f007640644958f1b1d0a01f480b883d203a0e4c44680e3000501f69798e84800703247eb883d203a0e9444680b320da2e9426d847907b21c7c35a87110d3201f41d581110006406c7aa849101ba3efc0ae812c80fb02cc03e407f85ae3a0418488848077293c00f883d203a382404e888d04ae17cc8cd88fd0cb614e4302401f907a4074810801f09be22e200fd02106f240644958f1b117201a4028883d203a0e9c44680b300fe007c38e83d91d0a0e3c1c9901b202e00ec4a8407f87be20f480e83a71d0a032c8098233045e405480887a90e3e1c4434c807f20360c641c783ad106501fe41e901d016601fc1c987c30642405a3d4c88d107a37cc80e43dfa046293c0348051107a40741d3888d016608d41ef871d0d3e3bd40b687a886f34084524837920360c9c74280cb202608d411790230f8640421bcc83d203a0e9c525871f0e220de4527d01301963a121bcc83d203a08cc117901520220de4527901686f30de423d8832949f02748f94a4b911a20f480e80b307b20e3c78d80c51be6404a524c00112833c6c495c0c11d09000600088b99fae0e8e0648e84800301a441e901d20420e9c44688b9003e000485583a3203522e6446883d203a02cc38e83d9071e42ac80d488fa3e64062446c83d203a0274446836f23e6405a446c83d203a3a1480c836125e6405a431c03b10c60e3c4a8901a90c7218c8988fea907b0334742483385923efa3d4cfbf10a63e323cfc1371e511dde32284728be30afc15745e78a761ea43fd45739fee00342f8448985ca09ac1ac8fc907761a1c5f680c71ded079e2d082071d4e1ed424481e70782179c84c85728c1b148c398860c8e033f9c60446ff8386488c0a189348df7066c2538c091e02293a370c451128116e65198b6716a216e45b98b6716a21b843a987550ea21d043c990891dc63a5c9ec8b710b4e2dbc2d091ef06ea41f45ad84a314be4ce45ba46e196e62d9c5a884b50fbe2cca2dcc451131916de31c85ab149516b652481d08b27140425385070b2627a438d85b70b5a16e437d80050dc23dbc7bc839314f51bee28084a71f6203fa370c5930ca23ec40e445b99f620cfa2dbcfb1067e141c28084a70b2627a48ba83708b5b3ec428084a714fa129c49545a9925629f22c9c5930a02129c332860714ee09ac52645938a02199428386070cae197c3239172891b300c69043bd896a1e7c74b43b3877233f21d8d12d06b6009408b8e4a86ff16a43364353802620ca16cce6506d2)) (q (ReplayFast.packedGroup 6 0x2d841fe81cc83fb0af4574862b036e2d24254922f16fe263c59c8b6d06ee12f45ab41cd970e2dcc574862b162206dc5a484a9245e2dfc287863b051e4a7c91481370d1e0dd41df9381095a4aa40af85e5259e009c0f4937322bd06de5c380d901de0af45888ae90c7609fc5b98b3916da20fc19d898f08ba105439787330e621dbc3759365038e07342318b7f0a1e184c1c283f107ee0fe40fe8b6081b32c4451c8469095218b415e84d3170a06dc32182e5197219f406c84531ac604bc0aa41b796ae06dc57f84691472263c08682bd16da12a43d8827f0c5a2e1c25a83cf05ae03645b084cf0c6e3d0c145812904aa3e2a269c8ed162106de2348a39057a2db459c84e316ae06dc82588a316c2188c1ff84af1df62dfc45987430f26301c5c28317a68a2c420dbc317008e074c0db890316210c5e58884d3062d138e15e8a3902f22ed2234c469170a138c0ea8afe89c72d2415e8469170a37345ab86350ca61e44395865b0da62ce2234cb4916ae196c15e8b6d09c62e1c2348b3889c72c445ab8b49057a2db432d84591086190c3d38aff131e422c2379092898b05c429c432198620c82261c57505111226866914c88d30cd46e0429d877e442a072c0e5053901f6068807c88cf167c70e445383361742224c29b21b110fe2348e5e8817026468842bd857a2c42104c19b1ab20b7c481933f021e446489d8de1041204bc2ae8f7f118609d215ec43f057a11b42058b48857b28e42058b4925ba0af2205cb57147211245c284a708162dfc1f9934515fe2ce45b9827f0c820cec28792bd0896263a224ca39094e0a24205c40b087f23b45c2440b94be2ba218bd345170906f64c180e304a60c5c577810d037a2c6407a844b08131ae43578126837b06f45138409057a2c0a204c31715de094c51381bd163a11440718b29275a2c64254844f0cb62c5c1ea84f715ae297c591438587ea4ae462e4317837a4d14581430b9aca1a12130d16b155e45a212ac7a102b106f658188ed164d03065e28c7f04c234a454280c11176168c8c585891a4a18ac33b8a79152206f46868cf11a321d0c1fa82550e5a1ef2130c0c118fe22ec12c8288837b03042d18a7919e24c440de8d0d17b633920dec45f037a346212cc26b0b46081c12c82850dbd09661d78489244d091697c813c81830304621824503aa34a2122c0c118864d1463f40c19a56096412280c1150a37e412c42458d123432060c0c119e209fc4e586ef04a5030612c84ad051e31fc69588bb05ae19ac54281bd1a32066c253913b01824cc40dc82451b720744814853b163d06f60de8d2a84b32a1444e8d2918fe038c12c8d1904c20af62368b8d185e0ee4253819b0c56199c11a8137025e4572130c2591a320a3c13082d7178a030663f889d1a5218ac0cd84a7249e16b458f8667227645ac32d8d2b08d6087c10a8d250a06322c16693af0b5619549b18e6d018217742f4426199e2096468c84a718fe066c69590f90f4a1b8c3a0826101de4d940e38bc508c634946728bdb14763432130d31902aa2e54686425989b6196c63982591396114412942599a5618ec32d931d09c60b5c3a88bc521124efc336856f1a49095622e89ca837b12d4129419fa26245220c5d0cd20fe1e62088c41f067d039e16b830a81c3252c45940dd85ea0a042c791e31031036698884b7026e3c3c2c582d0814f4f34392409781ea029c99d40938986024c04b828901ba03640738a7681bb024c54f84c3012e0c5a06cc0d91041024e04980d981ce3ba415c40939042024a054c0a90f9a2b02054c5510aae2b12049cee901261cd40884093812633e406e80a90986036404c8473031a3a2c825817b100a1bf461a40d981ce0af4088809319f2038406e80a9255e40a406c80b108e60f8c0668ef3187224244c889830ada263a06cc11101ba024c67c80a90986127c06c85d90c3e125440281bd08e50446261875f05690386261849f076a0eec48040dd81ba03841fe80fe81c303842c6890b022218ac32186288223127c0c580e1098603740498cf90e424abc72e90291dee039c48781108317127c26180e701c2243c2c6875f04c21a0430f878f059221ac08840e181ba127c26180e1012633e40cf82610776062c12c419f99f2130c24f861f092a0d449c8418b8126130c33f80d904c205ec6eb85e281bb0c6c0498cf9093e130c07080d904c20eec06e84950f1e13146eb90af0b0e462c2aa40dd826e18640498cf904c20eec06c84c3093e126406e90af0b0e117a06ec46704b1024e95784c3093e024c0c58199027e1e3c24c861f01b2102c06e418b893e130c1c2861f092a1e3c0cf8501087e0bdc340818b214a22d20cfc49f09860e1430f8495117a024c77482552256039c27f819e870b024c22480fe84ab102407f409389864e2c95784c3093e024c12a862f0812496c22988ef212213fc02e80e30192375212ac09304aa0e140ba80e70126119c14492af09863a0c6b880c9057a36845008e2a84ab119c261849f04aa09821c2c09308ce130c24f867f04ab187c00d84948127024c26188ef0aa9067e15e86da82db28042a792e0812713f4261849f02ea067c04d809d0166066406880c90186245c08d8093081242446ea80e28127039c261849f09b611e415e816d04c2187c30e84950f1e22f416488f104aa39a414488490125) (ReplayFast.packedGroup 6 0x1960db81fd00ca02de22a81bc80cb197c87f850d00ca2ccc05b80d90a9a195c3228b34816f0aac0328ad9016e08b46d981b702024234595422d80ca460c59a822d036e07f487f822f165603d42c581bc845f18ac2548db301f237fc21e406580ca08bc19f90ff03fa460c11681b70c5612a46d98dff087a03bc0de858b15c908be03282ab21fe02ec7d681c5035f48b497a40b7a1fe02ec15580b70f36008c008802515da43141c240bb822e05cc1e54065816e197c87f80d900ca0a844a9876b022e04643d887f7001205fc0a98025026a02ac0568665094e23bc7498383250612fc8d38ed71a5e2cda032c2ab016e197c87f8f8300ca0c047cf80bb045e08c47c483912212179c10d81af1f2d08c687f865f05560c0411891211c9508c67cf809b01063c1c1c88f8911ae3e54118878b005600c40e989211f590e467838f9f038e1e748338222845f0aac32f806506023e7c06c90ff03a20e447c483eb018e3c1c3c6879d045e3e543dd8f9687d70aac06c8391079207447c4806505ae02dc3cd81b703fa17bc4e383eb14b20ecc1dd854f0ebe0de22f7c2ab0cbe07447c480b71f060c047cf80bb0c56129c5c68be308be060c7fb85a51f2e15d43674065855602dc18780d900ca429c1c8c1d11f1230bc7d983d514b1019605b830f055609a41c88e4b036e01943d18ab31e8203d45a14391816e0c3c134822d055606dc0fe85ef221201943d18f0715663eb497d8c8b06760e4459f84bd025917be1558e4a8bcf02dc0db8123055629e49b18d7f07091436150849192a6039416743cb802222b2155c1fd036e0434116d0ff045a2be2130c10d020e0e8c73d8fd10f460474130422da1fe460c57d8551037902de32f81b703fa43fc18183070e12065c0cd850d0bce04340858af7016e08b40a781412316086c168422d83fa43fc32f81b703360c0c18387090bce2bdc08692e3032206141158c090b42036457e82ab1602190c42f81a1092102de5788823009a18ac8ba85ef045a02dc70f422da2ea3a9205bc0b7045a08c411988d7204902de05b878b221e00ac1d083cb16ca0fac76b45e79f4e3e7c2f38f8922ea392a2f7c2210649179e119878d1e0e4424725450d8e1206dc0e8941d1f123e9c7cf82330f1a3c1c0a7814b251a10bc1c2c1c51f5909860e88f411ea204341d141fd84c22d441308b2d036e07f459e90ff15e618ac2868b550bce09fc19d80f515ba143c31f854d070a2d5c5a685a30be514361308b2d03fa2cf419d81b701ea43fc579827f0c5617bc5ab91830b3e2d4c31f850d070a2d342f9d311145917be130854d0bcf460c5a941fd84c206f45a8826103fa179c25482611ed22b722f3c261145900f601e8a368bb31eec3bc4261a306098208fc123060e047a269c1cb17ad122626981ed03de122400988288ba300140e886dd1e8e3d447a78f4b1e9a0cf449f45b392d603d452b45258cbe43fc0df426184a6157c55682610a4a460c5fc819f1b6616ca2e5c3c921e916e60e5833b051a1b9c37487630c1916ce1298d4d13e635ec07a8461066a38cc5c48ec4823f047c6904593839620b2292c2530cae19142c9450383962fda11ac503046a0c3c17281f884c3149413082530b274b741b583e5255a22ba1b5c58f25e644b41b5458fa16e18f41b8458d8456446c11142618a4a09842c68261002a42f429280270042094c31e887b0b663daa2c6c015217a094c315858f1bfe3da4840858c8b1f005485e859284c316e4292825306b6163c25484a713ce43fc979819f04c245a40668e191cfe077c5c845b98a4a094c1ad858f0b273b745f5458f8c5637fc7598f6917d60cfc912843c8b1b18ac65e8f6903a20c3c32f90ff060238643fd41bfa0fe06fc6a1458b821a0d3422a83b11f5e1dac7ba4589a5f249922c3c5b916ed16161ad835d004e3f2a2b7c3fb07ed062e87f918304d630240c591091a41153e228887c8a9343241ab453990b6241a296cea110dd1406325881905ea1c3c9c5817d0fc219f227ec4af156d11f631b84bd08fa3602271c4c913be35f208fc4d3266a047c42344d3a16638a2262c0a30f8e1a92261c249227911a60ef8c4e824304847f08f9f023a3d721fcd32706de276c71641a185ca40fc989867d0136114c0d043f788a24c121d5c6650b090c2609b8308862f13140a0852085170a2c4ba42bd89f60eaa147c99913620a3c47689d2851f26c414789cf057a196c2cf87c10b12462a147c28f0cb60af60db856501810a3e14785a713323f244d8428f936226642d1828f0c560af44e4845f12d90af607189d51332030414781b70aa627348c1835908860f241de8252851f130c4e9428b839606da12ac0f51455073623684a5173a187c43741b79302259c4bf81cd037a06dc4c5898504aa113c2d187950cee261c4c9899b131109560fe898c839b259c253897f131a06f40e68f6903fb158c06c41cd930206de476899082d31cc480340d994722c440db80d910860b940b481cd26c618c4574804308c507360e681690c5612a49178ae882d307340db82e521de210c29a86431972036415e81c302d20a148f881fd14f2226c44381970322241c006822283fb03640db81cd10860af40e1864302d22dcc3138b7f19722ce45a49363102e4aa42bd8b60836f06dc0e6c4d3170906de0db831715fd06de0db8b4903fa))) (q (q (ReplayFast.packedGroup 6 0x59c04388b682cf021c9888806826309540db403f807e256c40d84a3126e04c4035806f038604dc0af899702ce258449a8d230c36380447c83bf0cdd059e4b2813b11bd00fe40d8067080604dc430820708c649743f3803f207504ee037806900da441490641318276059c1728d97103604dc2bd831b245204c4168867d001a114c2c88d9882cf021c315806726221e9c45b87f5100e1ecc3218cb9095a437c405413b926e204431580872621048e2b485670379048625690d312a9047e170903082170b9c2e94109a64e399a083cdcf03be318a079d14f0455019601385a10a360192078c5a103a606ec032c20500c902e6014903b124d02de6cd8310811b12140e940658b2e3b9c2cd40319dca070a001c1770005008e523818f1b5d002e15f8009a306008c03081fd004603cc16e912f25e643fc89a808d00ca02dc07880092212002c083822f000a3d047bc8f571ede3dd416a80690216043408480b9072600c41d2831518a6076c0ee8682820f008c079808d020e1c14321910925f6054c0be8d62820f3764079c1fd011a019405b80f121fe008c005800922124bcc85e806122d244c48b5912f0e0a0b74009906d024206cc0f6816703e6407c21940bb8176154c2ac8a10817728342b28a16816f008c897836b051d008e0118065011a002c19f83e506e2023e060803d8aca196a011c065067e019404690ff0046023c89f81ef007a4be493280f310f62fac147403da1fe197c0fe808d0046023c43d913f03de02dc03289e70016062c246830704de00f47cc813b051d02de32f806500164d8c6538beb023e0a3a047cc150231008e032800b21fe02dc3b58117017605cc1b880230022009404785a903da0d6c2e840b780ca023400581fd21fe0dc41ac81d113ce0a3c06081cb1f1204345c5406580ca02dc0d7403d90ea29641b38451007902de97990ff0016023403280b70cae1914254862b1242041c0f6858f204e1fea083d0ff0cbe002c03280b70cae191425487b112420a3c06081ed0ff60c1c0e58834816f38840d7806580ca388405b40f38016197c09183071d1d02de032877d2285019608387f1011a002c0fe90ff0462019405b89f902fe01840798e7c82ff1fc44fc842b27ce03cc7c5900d1cfa10d416e900481e7072c4ba40b780ca08c432f81070fe2023400590ff016e10bc215866527ce03cc08f812319f6460c0f740f3811a002c0fe865f221244bc16e80f303961b74174822b060e05fc0d940f381e64024802900d1e320cf480040b780c202dc0fe90ff0ed6002c08387f1046220d40e5808d05d23b6c0bfc451157102de1a9835121fe1dac04680b681e724cc25a84fc80cb460c87f817f046a4bcc11881070fe218f460e8fa5011a002c0fe865f21fe047c07989f9051e01942268a05069a077c8174235924245020bfc17f230614920bfc17f25e608c408387f1011a002c0fe90ff04ba08d435489f91cf905fe87f817e84bb1c2485891f3091908d6979800b1a4202340fe90ff046a072c12e86a9140509763b58fa4846b1134228828e8463041c6ec41679e2a3e2421c9002820f023408384a12152195a09dc2611f11041e0468107173a189c1fe90bf099d041e42788cb26ce10a2046c08d094a041c9168b9c811b0234083c4a703362f8c6178b8d0c5608d422f408d8cbe43fc07f808d0542045c08c87090fee00240118011004a431404c80ad0a0e0d5c1f4830f02e645145f586dd0b523892046d183001607f487f808d05ba42ac1ae85850c7a0d6c43d809d002a022409d8107051e0db40ef896a820f03fc899810721d616ca09dc0ff107625dc0838a86811b03fc00581fd21fe023441d8977150e11540839109086e44c48b586651e7208ac0b3410788aa38ca046c1070cbe023489780ff001643fc09183070462433409d42318cbe03fc046912f001643fc15541078016157c147408d8cbe03fc00590ff020e442419f825d051e16a409183070e3612240464107867e197c07f800b21fe0aa40838231086e0aaa083c0ff001607f487f9131219a09741178f3b187a112c08342318cbe03fc154800b21fe08c4155c1bf023d0aa6147825d086e08c6382916922d6127c283830f05ca2e92117c5b31076077c0868f951f223e3c77e833d1f2508b61d68e0e83c3389c0fa8e24839b05dc48641b39ef63ee408e8fe882cf25347ae81f31c66356c7ab413b993a2054747840e820f16a471940f3801607f432f90ff1a420c1c76d89f905520fbc091834d020e0ec476640f18896114409640b7801607f432f90ff060e33ec85881e906ae1232032c06508aa26b2032c28f08a2310201ec10d1c95002e0fe81b7016e01940db81fd21fe288c086800b0ed60d4c01e87730dba3e2201ec06501e228c40fe81b721fe288c005827f045a03cc517847d14661df4287803c81e70194116862b0942393c6db922f027503c603281cd0459002e32f806521fe288c13f81fd036e08b438a8a2f045e03cc078800b146237bc2528cc71f52189c200874902460c0c0ca81668017043432087eb0fd24f3c23e84bd0e7a0c7434990f1052e08f40d9800b0d96149c0f0422f8e2a28bc0db8a23021a3d043fb8def1ef612bc518422da1fe197c0fe8065045a28ac0db825501fe4a9439486ed1446043413f90f11e820b5c248422d836e01940fe844b1455) (ReplayFast.packedGroup 6 0x152a096c25f258a1b0c092c08f0379048657d8b7d16a62da408683cf096a184433840f190f2038636480d8810f1eec166406f89961334709406d8c8601ae32482b480cf0ee486e405b85c604bc1d3815502ae4a04168400d8ab64c3c17592d114fe240c087800d0816157201bc067006e016c03583fd12fa21542bd847521f901ae0338a1b13c201ac50e8037141227fc6348a1f078e14044fa8a13135e0fec4a4907c80d7016c01b844f12f9016e4be89a7006e01ac4e0805b06ea019c60883c7094615ec09b8d490fde365c0af8c2b184a11c4212903280d7284c03587650e6227b401b8a0913c211144fa406b938227b40338a1b1c6e278202dc05b03f627b40338a1b036e284c8fc81cb0eda1d6c48f89d280b7269c50989c1036e25f448182bf00b6159450e405b8b461e64135934b0dbe089c0a090c2806f25f44f08a1300d6016c01b8a13051e158c4d38cd51439016e03389c10336129c4f089ff078e016c0ab8079073a1c4c39f89f5024241ea02dc067078e27fc02d8a13138227840368a1b0252051403787450e321dbc1ca8577134e17b46048a1c80df019c4ff89e11436423c1fd89f4806f016c0778a131382066c25389e100ce286c4f6833b006e01e40ab812900de27fc62e90e7276501be4e0819b094e00dc03c813702ad00de02d93631afe284c4f089ed067603bc033806f136a4fec01b8e1680df278403389ff078e2f4c62e405b9426269c4e084a7033605540948c8b00f227840338a1b263227fc1e3806f13da29e46d9888700b62872037c33b1bf64eca036c97d00da1d7439f89e100de03bc0e889c100ce286c253819b1916055498c8221025227fc53c93b313d901be0e881c7138201b43b386eb12fa066c1089365135d01b650980671436071c93889e100d70cdc4e9406985ca37a410388b51d4e020c168817d0bad019e03385a1134d019e4e087e5134e25f41038447056a0196103858280b727d450d8a1f13c227fc1e3895501c1001602d88ed0009016e0028123112d00fe40c848b27150016002803f0ff1001601f88a5007e059c4258067027618ac03780050c864e549ce86d5040e021c16387e6800b01bc0328067027618ac034806d00d603c402d81250fce3c941638005070e1b5477b864715bd001609d8069000a01b41da92ef1e46056c78984df095204b407a87d2824b0b24103815325de0e1a078c13b00ce01bc035909700d20194002862b010e16ec2888389070e05fc19683c125de229c5f4815301e20b2c7d58645069241fc09289f901ea2e6a078c06900da3c9c792866b1e3d021e2e28ea725d21502035c06b00d201b49f086f9040e3c22037c13b00d20194033806f00da3c8415382c9025e3cb45fe808725de056c78b88a701e2274479940f180de01a43358f3507763cc426f8892810f04ec034806f054e04bc03384d51e66229c44884b111250196032813b054e051c0c5406580ce04ec0438065272a03c41c4813502ae12a49b1413580ce051c7b488930366063a078c5c506fa010c0784065870e171403291f0810f01ac034806d0e164bbc7848207070d019e09d806b00d2128c7b4813702260a9c0ab93811e1a4bbc9f28c711e22019c785814906c2038a033c0671e1e04dc153808726c64aa4251813702ae3c3c09a849724ca189c115885b059d05262518157031a05dc5f8413b80ce18ac0a4813b037606bc44b41bb810602142518e5d2622029410d84cb05a20bdc05841af80ce021404181bb00d601bc036939d1f82086c53c81ae83774974103828705a20be427541af911222444458817113d04ee09d85a31b6619dc4538889112e01ac0378069035e245409686a3067637ea0d7c89100d601bc034924b0e8a1c641ce833b111504ee09d81af127606ec47141af829204ec4508083010a224c033806b00da06bc92e85a11c7e081c3128287127a39dc7e182d11e0a3f347de84df1f8906be03781af11aa182c46d413b912622840898889113e04ec45341bb80d601bc03489631252244c9069221229506ce45388a1035f01bc034920d02761c4c39f8782831f01bc46e88e311b6182c09b88d4829305240c5c62b010e199a0bfc8a320960ffc1c4417399424b4a092cf1d1e6e14c4797403f807e04940b3803f024a05cc00484430c56021c4ab87b301ea49244074173807e0494004846d100d059e0438a90824b206c01f8067024a21840b3895b08d6185c7bb85a1040e311a0b3c861024a0b5c01f84a7033601bc03682e505c60b7c170896510fe18ec4a18961126a168c135861b055a15f404192d3041a180a092c03f033621849118961108a15944a2403f807e059c09287e302ce00fc0928923010e05cc47b8a79103505ce07a845d24910496092808702e605fc3e48a790f6505fe0b9808702fe239c53c880a82ff002403784bd08de4d1453c87f482e701bc03586a30e861cb4004844323d21a143e283350f7d049647d87cf024a23ac407808714f10496004844300de01a407a92a50e5e1ccc38c86b1268a21c408690df024a0e6c46a4167807e24dc48a88ff0012110c035934502e621cc3218cb9095a059a0b9c93b268a21cc47f8009088601ac25c816797861f4a01fc03f02ce18ac04393110f65059e00484430c56059c0439311102201bc03487ff100603d41e88335082a4ee41cb41678c56)) (q (ReplayFast.packedGroup 6 0x304331862b0c5a19848989109037208ac50081bd00bd07ae38280e28393038c38280e30cc618b489881b913d106f631680fe81c718ac31680e30c5618b40e440e7994e0d5a060c0c1007a18ac15a8243113216fc1448a06818318ac06082b481c711cc6fb40c18c2e18ac3308837215616548b58243051222640e88aa31be1023e1ed8d8c80bf2a8c6fe403d80be039c0478009051e11b4221803d268a06f40608a5314fa24b404b403d80be039c01e8a90811f023c02f40c183960302047c2a7046d017e02f803d14f2038a02fc05f01ce023c9a28c76811f023c060805f01ce4b140de82b7051e03d41068c74811f023c02f80e7268a3202071ca6503d6017e0738235051e0024237825301ce08d4004844301c600f48c58a7909422a0c529827f151e2a0453d8493097a11f454483750a16017c51f423594ca08d415684a9046f00f48c580e6846b30cc63e80e31912092c0608ba304fe18ec11a86e5048908d612d87430eda08dc63d823524be4a5416b837502520b443da81fb19064a8c63a42458c762e8c12d875b27ea0914206936484b7142c2878c8302260ac402f8c7b0b4e0dd49aa4235896208d2125c08f1902023c62280e30496023c543808f19e6039c00484431a66346c31d803d0c564c4468784b1051e03d41858685103a1ebc16b872906ea06148448bc70f6a488c1bf424b807a29e40478a86846f00f433b80e6846b0fd4346408f837a154c060403d818200f40478ba2824b14b4609408f81ce19947b482370cb500f60738665007a3da4092403d837a03040478bc90b3e00f2047c1bd011e039c2ba8009088619943158f69018208d407386651ed228fa119c19b08dd07ae9a280e783d6039a0ced0ab0b02144c72340e78486039c643933f10a6039c6438903021e4cfc16f8281119a04161258c270569039e5e685a301ce33dc53c8a8c81cf038c69f81051a2a067468f84b1179a321c1358c4b04fe18ec06083f5056a0ebc69b850f01ce1a320cec0c1037a072c625827f179a168c0718d3f0c76041468a818119ee0ad41d78d3719d6143c1fa9040820b2f3464385a3020a4df454641058466186c08285a304d6255c07190fb02ee0e9a082c25304660a046258641050a1894310861b0c4e2334256865b04b6347c5468137094615ec082815f132e0efc18980b10faa04e46b7819d1a7e13dc69b425b8cb6024c24f922f1a7e030469b85ab0a1e4b3c1ba857b151908de2b281bc8467090c64385a311f223341358cd501c643ec30a833f093e13044ab8e0b04661a1c18183e308e61422119c2cd081615820f5c1230181073644a8e2e83570024315826b0b460d3a0d4c46f001106861428f2a833b100c81d8f028293044c0d5410380064c4a053c1c3149900367be81f080070b94971800d0126066c0ce806d197219f46ba8002801b01f4053800d06360b9465c84530cf9003617780a70c5a0b945cb807d22c20abc08186f5029219f46b1832d001905261729051055d040e5cb82e5055e33ec85882ef014e01f40818d9700da18b433e8da5057e0a04843410385ca052439b40a7814e02ce0368cb8814f01f423882e5172e0bbc059864b261e07ac140870f0e4a029c2298881089214f41ac8237039a48ac46c40b380fa0b940598453018701b433e40b385ca2e5c2f8407d8c8632e40049345181613d418382e521de4b8c29a8c010c560bbc03e870527ae358c2298d97094245f467d8549020602cc06180d7093606842e3829506e20d24566836c8343190c65c93450fee0b9433481a10a8e145486580e3118a06a43fd90771d4608cc12d86d70dee0b6c0b58e4886e320849a28349060e44d438287fa86db088c51042ef8f6e0bba18dc31b08ea193a177c36d05de15521b6c64318024d1417292e3226a19f41ee83050bae01a4064819703a22a2a006c00d057d0dae66b867e869345d465392f1118a432a124c24922190cf61ac826b1f92168c0b3817985ca14bc989817911010cbe54f82ed05ca2094971840b21c909a66cd8269099221da102c2051b3504e6266813921a50cb60bc80930942335460d867303410aa60db82a903790c763038e5b044d01fe03f852b0a5240aa18ac7850c09019e033817d1b850b9e300867d1e7e19ea171c46508b23612170c2bf0f010b6660a90ba85ab368c129856b16a5097e8f6825e855b31dc583856b193d0aae15580b11ae21804123867c8557173421891c68553042416c836907b238ba153c4a714c9092e12587ad244605c414ac3591af23f22002c0050c11098600286a084bf0014353425d800a44a212bcc39006d09160e581bc846b00cc0e1423191620ad2117c4c70ae5083619d81cb0b72183c308852326a6104a102d2971b5502466e88090837735cc6a78d45090e357a0bfc4b1097231620a0c66902fe06ec0a081fd8dea4b140ed829f1351079e34592da828319a40ee8140837719a40a081dd0cd205fc0dd86f483bb15ac2a88b5c82f705ec0be88ee83b7190c96d85c71b2506ee172813a83670ae496241afa05221620c7c17f1b75062e236800882ff2f540a04179972e4c4a0b3c5cf04ca18020a4c6211de239ac32482e50bc61a0447c93e8828f091499f41458ea61dfc27381850bea095c989406985ca01a414a81e68283038c09d400d801a05e43c3413b8e06345a09ac327065e) (q (ReplayFast.packedGroup 6 0x4b842b58130819f4e2c3218cb913d500e696e800f0c8613cc33f875f007236440bc938b13d500e617280388197024c0bd88d309b9003e00792dc8153395423d8ec0801f003c898846d001e02a427f84f9054e2e9c05484f308da00f406592e10ac615441a392db1075032e05484f30c8619fc3af83bb003a032c0d583e305f9032e32180a909e619fc007846d1042445c07f801d007a20240d78815078102a600780a921222a7c07340a988da01566ea803c801f4b7423680d5001e034c06780cb04da027402a91f306ae4d8c05484a7148502a601e846d04720d1c2b192e080ab4b7401e80d5001e11b406980cb1ba9003e96e80d50c86003c276867f00aa22fc29a915880ab19943ba84c305f202c2007c00f0146131c02a400f807a11b4054800f004244dc1ab834101fa13cc1f485fb0ebd02a62618643016214e41348d7d22a609e202ec0a9007901566c8875f0c8619fc0c78055016201740da8d7c80ab1d7c321867f015a01540b740d58c86306409d822311d203540cc88a90cfe1d7c01e846d039a0eec1e2850519720b242908159067e1e8c07e41cd983204ec321822301aa066433f82f90549066604984c9045d035696e83b908da027409d82230c86035403e84ff09ea066433f882101fe00f4321805705721fec14c81b704aa0d3c0e640d5877204ec47482230c86035427983e30cfe0b24867803d0446208402b87fb078303642b18a328773024c85e813b11d21c1403080991486004409e9313103226a209dc13b25b90a960588ff7280d04ee09d84a5094e13e4152803d1106190c88f8dd4854b04ec27686430cfe13e427d84a7110612940498a9f067e0be41524239847238c21d8c03d002a465407e413ba5ba00f4884846d1832190c09d81ab117e168c19f8be5223e03f427980c70cfe0bf617e89ea8277306496e813b221211b404986430762138c1dc8505098e0cfc152c03d0c8603f48cf8d75007a03f48488643069e0f041528388878303fc01e89050ff607140db825507f23d121dcc07d1dc10ec627980c721b60fa209dd10908da190c09d8083072e0cfc1d884f309fe0fa46c88a9f215d0ec632184e303aa2a7c2ea80b105ee43ba0eac03d223e03f20a4c149195a07541d88cab1752168c6468a6b06fe08ac6d980c119520ab41bb833b102e32cc2588c3b0e2e110c8c182d482930ec45d485a3191a29ac1bf822b029236cc0608ca919660ab44cd803c876332ac657856516110756658812383aa048a02fc45d01ea43d2006c05f00190ebe02f8bac81bb017c06e40d780be035a01ac05f0069014602f80508547017c15143ad80be1bfa1d2c05f0b590e7602f8e6e8507017c141400780be001a1cdc05f245d0e5e02f846a8727017c837439180be1c1a1c4c05f10710e1602f84b286ff017c988405580be01521bec05f0ec100ce02f803286e3017c6ef436d80be3c0a1a7c05f11f90d2e02f8dfe8693017c29b433980be395a196c05f1c990c9602f89108647017c192431b80be10ea185c05f12690bbe02f938285db017c3e842e380be1ab20e0c05f03810b6e02f91148583017c8e742b180be1b1a157c05f23710a9e02f9188852f017c191428f80be42b2130c05f0c51096e3208bbc841f3bc4176820e84a72b245f3423596620ddc5b541eb807a2a4c54d8abc831f017c3334123824623b465588ed186e00f40c78cbf08ca26ec32882c108ea115a0c7c8ed175e017c4768a99007a17842b68cce8283170433d413b80be1782060c253046a07ac09d81411b620a3c01e83d1018207ac09d8669054e0a5c0c7814104b63654086857115e903060f5813b052e08d41f280c104b6002423784a90f62098214bc05f03d605040608009046a11bc25489351809077622783e4827708d409d8db1046a00f42b58b58827707746ca828f03d6002409d803d096a0f4411a846f0182113c06081eb001208d423784a91d66133c1f28ed883bb00f42b58b4d051e00f41e881eb0012110c2b5813b04b618e425a83bd20d6169c3aa86f10e722bd401e82a703d60024221827f021a0a5c22081d9069615140ee42a7807a06dc2b589fa846b017c0f580090886030412d803d08da08d44d589e513de09fc32083f3133e11ac4fe8bd913f508d60f5800908da00f411a8b3f0ad6360a11ac05f03d60304004828f0886096c01e833501ea4cec39986b1046a11ac1538af5169a2d7c5c7827f0c822f645ad42a7851e00f419a81eb01ea0024221933b0e661ac412d8593024e36540868c5e846b096c11a8126851f07ac004844304b60a3c2368c4d1a82351c4ec80f5021a102214ad08300790a3e1478d4103d635540048443007a27642c98b2e851f030412d84a90f62113c6268d5313b2351c1f2810d0da209867598e4884b707ac9a2825384a62c2c01e855f196d094e65a803d03d603041228cbb23062c2c22189b90b260ab4092844e82d30fcc0b492a4849715ac01e42458ac600f211bc557007908d65c9899f021a2fca0f5c235024607aa11accb511da07aa115c05f08bd082634c826083d736f42788dbd007a07ac2b18dc483d7017c6de803d181a03042f08db31b6a3614171882d006d07262b8803c837b0b7c0e1924f227642041408903267e435c7498133041223d20dcc3390079038e1e9803c818328bc01e856b1569017e0f581c901c6) (ReplayFast.packedGroup 6 0x2a8406082070056023c287824d03f6089c0ba85a303b60be46d98195040a0274041823b00a2071c07792710eba1d943b48731254631740d641db889e076a021c21703a6010c028419585f20652113c5a3045606220bac175028e0b0a0bac1750313051c5504175831205d42278205067e3aaa0bac18902ea051c0eb419f8b4638320cac5bd0b460bdc036896883130af418541478b46051c0b6c021256609ac1ac8fc9063a0f841f1824f016206541d34147828e11dc212819f031205b407f8e328313168c0a3842508ee067c0c78edd040a3b120a3cdb303121e5c0a3418984d6168c303826b0312034460f418984d60b8418541478616240c99f82df0402488c0a390b102e21c02091c855018100ae0158188811f048c047421d82462c4a053c123014d06ee09181ba8423048c12b4037824600da011c123004508260918ca4840b048c30a41ff8246253a0fbc1230d99076e0918bfa839f048c24141cd8246268a0dac123176d06b60918d448357048c5ee41a5824632620c4c12319b5061e0918bee819f048c60b40b382463382052c12317fd00c60918aea8057048c6b68031018206ac0d280211ba602cc6f69193005600dc0528deb07aa15bc6d640a5824600dc6b681ab034a00842278d8f011e03d41068b808057048c567812318de00dc99f812905be06ac01083ad1ba6048c01880c11bd602cc6f689591b5a00ac3708bb30312061c2d785b104bd00c60918acf024606ac0598ded004235646e98c6f0062021478780f9006e363c9d68dac8063048c0d5895d00620c242bd8203080900c609181ab026e033c05980a50946265c0108d5912ba0efc3438031056906960918ace8333154401e40b3824602cc567403f8c960bd49c486330dea0a04167830b109e00fc141813c816706640d284a703560c2c05941ab824630b20d2c1990166048c0e1879519b5066609180930386128c09b837f19b6000c44381568167048c059822b19b600842d240b3824637ac6e980b31ada0f540608dad07f612b42808c6f07ee00da059c1230166336a0c6c3fd018105ee140826082e71eec0f68e19275d05be2e091bb05cd04d61eb803c806304dc0af8ba1096e00c416886270c4210440f49229026a4aa20b1d03d0181051e99f84a1042205c40a34161a09603020a2cdbf04c104e61bf80c0822712540604105831a0302080c17510b643da07ec3651d0e07dc74f40e7a15629b4745875f05d102de03e8856816b190c96281db0dea4b6c2e38251053e0c941c4869507860d3a03dc3350079014611382c902a500ae6f68d611b590086253802b016a008410f918a804344ec05a80090336129c759803d03160cfc01084f3005601ec15b8655010a020c1cb92ad23160c2c02883e9043605cc1dd8ce70d220b4c09980b71cda1ff419240b7a0e61b0a05ac4a70616090a03dc4a7224a087c0c7402b8df600ac0c582428057066c64589a50202004c073802b1cda0b7c676402b894e3acc645936301ce00242ee92ad0df6066c0ab8277134a04544788397007a0cfc010939109e60e940c7802b224a39c470a80b71192398475a8eb70002085405a83a102c608fc0d68e9517763aba015c0fd038a129c7598c8b26c6039c00485dd255a1bec0cd815704ee269408a88f1007a0cfc010810100560e9477f8827045a08148148301016a0e8429d8b2100f609040b0820881fb4ab437d84a70336055c13b89a501ce002464593630bba3acc01e833f0042040400983a51d560adc73680fd0b1a44ea07ed0290a8a1b0a073c6fb0485023e610811301fa039c8518da7020a372c6688de703fe431c3a387410f561d4c56391391d2e36cc16b85a7011e13a2082c10519a103f66d38cd1021e319c13f811301fa04160828ac681fb03042d0820701ce379c31c8dcb01fa169c2cc83751cd2142c48c40fd87f63a5c5d987a502521d047688e3e81cf3344610894705ca03f409c800301ce4c4a07ec0fd1b9605bc4a3806905ca37946b483d5056a1924412867d095a169c0a28741218d05be19e8c2082770b941684113958e334461081051b96033c01b811307fa10fc6cb813a822700dc0b784a3026e48a42bd811302be265c1898ce682df04146e584a3128e33546d38451026e48a40af813b132e34c48704105894e066c1cb818f00b60c2c6f28de301fa379c2d58105109a319c13f82d7034a1b144a38d9b060208740b78b7503ea3fe2082ccd102f6129c0c78cd1094e251c0cc8de506964cfc16f89030502214c08241998bd6043c2d2417b894e42d40c74179a632030209dcde51ad20f546f381131bc613dc6d340fd865e0ad2073cd9b01ab01b41b540cf8b460dfa065c0cb05123792065d345199d00e6829904d08f63f1a010c02125a611b406a402188da003c27680fd215646541e1832901aa15ec9b1827b02a9003e01e803901ce04ec07e80210276039c96e80cf09ea131c264803908da003c8ca919f004e005419493631042190c0e780cb120a0c9487740cb807a1fec0db81c507f2398a010c13b01ce033c01c803d01fa032c01091948197130c06784c9098e02c4062813b01ce4b7427a8039007a11b407e9195004a4d8c065815301a904ee96e910901ce033c27a84c7007211b40078093217a0184008801501960e0c0a9894d124a2902073d2dd08da0cfa06ac0ff0472))))) (q (q (q (ReplayFast.packedGroup 6 0x51e0778c8b0042066c25381550282022c04e817d00062ac201ac2670336129c0aa8f7104de00846458035251a0ec40454141894e066c28282af0336129c28283e107c64ab477640bd8622063c062821f017904960c5803081fb399c06d8e6481db036c1ef40479dba056a020cfa1023a3f9200ec03101fa191443781dd238600c402080fd0c8a00740238009268a10642f4924505d9011e01880fd0c8a21bc1f2803101fa191443780030cae0a4c54b841f100a011c04a89950225011e01880fd0c8a21bc0238c15248a2032023c03101fa19144378c15006203f4322886f0006195c14991c30846110c54b804107920074023811901da151c0ec8124808f0bbc1a14041806203f4322886f07ca195c149841f00824d141859064808300c407e864510de0f948e192c5227e0104023801303d20ae42a28c090bf617dc4138a7914410496092897912e225cc7da896e824b05240928a5b14aa3ed4530412584fe096c379873b279e120455f40318062090a089c06d0225023e38c83948063023c125821d011e092c0a3803081fb049407e813d827604f40cc844f146904f62278a328277034c125844f158104de1258dda824b03f41f2411b823606640698af882372bec1258c648223043c57d81c918d5043e11b80d301b103f615a80fb83160492079c4730eee196206ec17709dd00f61b0803c81b70da401e40d7879a00f2069c55f007903461b7803c819f0d9401e40cd88c200f2064c363007903061a6803c817f11e426c40b988f2101a05ac47909a902ce23c8386814f125c06040a58932030204ac49b0181024e1c080c081230dec060408d899a0302041c4cb018101d609b80c080df128c060406d89420302034c7b7041d019e08781bc800b02fc002405b80063692021c00300d100be0c8805a805b00bc016403f8006371a015c00f0f71008e7b48146800b0ea4002401b80062f3a00cd10922d201840648bb8800f207c0f0811d1c7207d471d4003800e000c2d187570bfe181c2e68ff305f20064266801e8033000c0038023003614041ac89a9056900362c7803c8007000c00d80070c86119c05340038046003400c802b0cca000c1be402b8572196415a40198036001c2339065000e181c3eb846705ca372465c826f25c6019a006c01b000e119c0e1864b05ea4e2c893863301b9001e011801b00320034015864b05f609c417a828108b64e2c16781c30c6601bc247800680570064011802b0fae07ba015c0190046355a006c0190b46059c006861f0c96035a006c00d0b46059c3ab8019004605bc173803f0bf641fc2ef8224801b0c2c00c80230036128c227806d0a02003200cc0190036305200cc01b227e008c00d8075011a024404185a30616024c5d580cd00320ad401e80230c86195c477919b00860444015404380360e145fe40198616168c00d8bab018e23a494c80f30c020334068803d004619d400c82c521220254021802a812b491419c402b805629c2049c0231c6a479c8a980190d01024607d882f01a6415a046c2e500064c4c85c8e128107006c832406f827a4214074806e80eb006c0398075237604ec3ab906480df4354130406b904e288202bc1c103e100e6147808c8057454407e8c9c80471bd417285c700464c6c02b402383ce4b6c011802b00de132c7f980568057008c0f380390b4600ac7098057816a06d2015d2db0072167c2d18023007a19242e3801b0786364c34a81c100d607f4060802b00ae0692035c6490dea0bac1828e6c80af023c19b80cf0362029201cc6f525b6008c7dd85c70bfd008e2e3801b012a028c1f385ff2376006c37a85a305ca419200dc00f003606ac0078226803f01b433f401b801e006c00f806d001e024c060802b06ee07fc011867b095a11fc3a187450e5a1c6401e8205072a0ad41b9899d228e061a011c00f0045007e007801f0047171c15a401f801e06042d181b523fe003c035401b8b82024c554806d028219f417b88670569006600c8227028e113c5504019803208c401c81470b46006400f822504ca09b43ba82270046015c17f80910c4e0b1c00d849c80af0bc4550829d0611008e0a38aa1044e00e400c814705ae00ac047850f00460b4c00f83ab0615008e13e8281004602ca01cc5a30032007c112826d04521dd41138175028e0c2c17c82f500da35c415d8ff30cf635dc9f083c3095600e41d5808502a2046c169821123ba1a42028c3d10079007e00c8231028e2a8400c85a31c46051c0e3802b011e030400f8129041206941fa841c803f051c550801902ea0b4c00f80851b3900e61438ac2804703040fb81cf00461a3200cc2b502ea014410982c90312054c103815709520b140a382d7044e00ac25180db0b4601d4136808301720e4c060824d00320bcc17885c90bfe3eec3bd82050a8a015c01c401982ea014410982c90312054c103815709520b140a382d7044e00ac25180db0b4601d4136808301720e4c06082bb0032081401c40b9818203bc15a864d057600640fb90590375020e17c806d055501460a38aa100a2030416481750946020c0ab4051844e051c02884791542113c0e6405180a20b240ba8147032a2a84041c207058a080c164824d00ea089c0a38abb0632128c4da8083010a113c69180b906da0cfc0c1866f077e0f0c5cc4195828e4b1c5504051828e) (ReplayFast.packedGroup 6 0xc49a2818b07ca0ed405990d10279022607c8031023a0024210806d0cb2062c01d90ab06ae0d3c013801501ca074c0ce84ef041602640018089035e04241458e78835f270c003801714510676018811d00120d5c01380150cca074c32c818b069e039419590ab084201b465c80a90596166c36c81cf02ff069425884b9000e2d3a08ec031001210840368665268a00ec0c580a3013a02b408c80f9215612ec1e283c3033a02a436c85ff101a004404492f90236270c003801721da073a08dc109034a3b62088c031268a00ec08d811101f242ac2a483c3022602b408e80a9011610b20a3c8690a8a01fc0da81b105aa04347ce8f9316f23eda088c0312316051c018803b0a924d140c583e5227e17dc08881778a8a04f20a3c031268a062c05783b7077604442a28141827a0f9208ec0310012062c01d90b1015a0ffc0c6841b1bba04748ca80f8823b00c405490ab272a011c08181090349046e3b593e70859044601881ef05b6188c94241059ce6033c73a403b895200bc01d40f9808e02867618087819e3b2a023c0d101b63afa01dc031039a12a475993450f62011c0c5803b1d86390c227810f1386021c088810d05a9021e018804700124d1425487b102363acc04381cd00763b0c7318e430316195405080db1d7e113c4e1811d1c5a03dc07c841b028200a409f8a79020a0d5483984d7049217940e785a109be329c52c8e728283009c142814506b504fe0e08e6c807700c400480470952046c75981cd020a021c0508655268a1ec40c580cf01a2392476590ab089e043c09f8027004a005416083ff1cda3a340a3919b028200ea0a3ced9022602a416382cb1d7a3a64148817f03c504fe855919506b60d5c5368ed9022602bc0d283890212106c0a241058062021c0508105035e4c4a082c03114f20024254811b1d661954023818b03aa432c25d889b0f6e070a043c03100fa00c408d934506064b8c0048655008e05dc08285e9028a188c0438546820b00c40bb818b020a082c00484a91d66011c855813f1a1602a209fc0310012046c32a9345008e12a409f842d1ca2188c31385d914e902a60e780a9028e3962054c0d10151073e76c80d11d8d05de018818b020a082c08d830709523acc9a281cf10f649d42c286050222043c16a8177178206dc06c8b69026a15ba0e7c031031604140e781da820b00c4023818b020a05820edc03109523acc023818b0416040c0ecc177089e043a08dc031039a12a402386590c3e10b407c9231258a062c08d830d0622427c48d8157059204b414a8e9b0385046e01881cd0952011c32c861f085a20840c5912b020a082c08d41cd8062062c0e7411b852a42ac09f8da882073b1c76c803d1d9d011e01884a9231600c408d8009039a19549a28423083212a402385a10a264f4c13085e921560c7c53682cb0b39011e0188009248a062c0ec84a90832073432a803903b63acc9a285a50206011c05782db0ff6059c06c410b826a038c5984047806200242548419039a195401c811b03b64d1421191b523e617a41768085008e088c100810a823700c40c5811b039f07641f2411b839e046a0edc031039a002421184a9060e23020ecc0310316113a0e7c0310012073432a8419268a0c6c31e84a91d661ec4211830106060aa471087fa823700c400481cd0caa10649a2863d09523acc3d8831b039e046c06d8e8d1d7a0a4472441cf9c8a3a2475d82910235073601892c50c7a12a47598ead003a05d20dec075059d06ee962803082430b545b48451024106d65028a19096a0b520d2c1a513ee282a0d2c4b9034906c616a8c61096a31b20d6c51d1bc214cc10a85fe835704fc0d141a5896227c20d0c03100122d2a098c0730261065e8558112820b0634036813f032e041404a81950625044e0c68112832b02ac8804191867606261bb839524aa15da047c08f0e5d061e03d88d1228d010e2d092b50085060e277836b04150606858854882ef0b5425c85f882eb036c758416f9d5600f47564167839209142c340a7812a4aa4053415380ea029a0a8c171101902d60bb80b4828f3b4c23d8ed8828302bc16d84c4826301dc04a41258b4a08aa085c1910b85024e2688c56808b487c2548075031a02540d0804501262f82038c07116f5037e10d929c818b0b4c1688183125d02f603a806f0149022e06f880c810327144eb40678b4605b2005c00b024a00de098803584964b82005c0ef006a002c010819b094e322c28280c7024a02f4884808b119e004c00a8037056e429c1f490951cda1fec1dd8545021e06dc07a8b44806f002c0929102801703bc0cd84a702aa322c005809d018a2abc01b800f03f100de0cd80ef1916002c0628311057e008401a92ad00cd002e077819b094e055401a8c8b0102002c4299109006e30e401092ad00ce0afa005c19b1916129c05e84a7001613cc759819b02aa214c9568fcd0042322c18082b70caa47040858d930ff6466c154410b9c320c9412883890c460e74942408181de00d40cd84a702aa0084645830f1d26444413a817d00ea0c8469680be8017066c005830f191630bc0cd84a702aa05f45f180c703ca0024400400b991630bc06384a703362f8c956810b0016079201ac0ef255a050401a913b01020f8c1f08686810303bc645819b028200d4188913b255a051c0408fcd21d1)) (q (ReplayFast.packedGroup 6 0x364048c75704b102260188065036e03d401780d9000600242218b8316e228dc573803306160d645b5807f8b9601ba032c00715b6001c01780d900ca2d1c5a183591f92168c1e485a7145604e40e2818880cb001c56d8007005e03644188258805f07240174043800e094a017c02f000e09145a1402f805e022407a81b7000e1594970402f8122022400580f5140627741ea807f01de00bc02183f5014e283a021c0310fb2002422185a1040e010c2238a1500ca12c43ed8a0c805f00bc09c40a780620f5400480130caa110c1bb8c6924a21adc50a402f8cca004c03a802f02aa0564313821b0ef1024604480f50aca06da03fc08901ea01fc0db4089806201f4048801b0012110c0448c2903921cac3a98245006200842f58009002619542218b6716661f7c2568cb90b0d02460188013056e024413f8a230aca2972048c0310012110c00d807d011230a439986eb0d620a340188013056e02440538a231466147c0b440a78062004c15b80090886159452e810d024d02261f98089012328b42b28aaa81130fd41f8802f80de04c409c85a100ea00bc0af8997012a029c04880b080ff15944d0407d8392502c571401b839206da009c031000e006c009406b9c564bcc8979169217a3d7c7b1809d002a00f41af8f6080d312b4258803b80de054a00dc0310076006a02dc031000e06a200dc031000e002400d802108dd006e1868311048e006c8838031000e0cfc188801b214e44441868ec900120a54237835726c647aa02bc35f052900fe040904e803700c4003801b007e066c9b5403fa6960c440e8916b1ce1006e0188007067e4b1400181c700360de401f830d06221e6c8b5824704de015c02d8eb50962296425382af2661016e8cd83b30529015e018803f062245ac0e3801b000e0cfc962813900de17f4889850523360a5201fc0310077001c11980088037168c9a583231811004e07f800908de002c0098f5f1c560b748978f61007a3d8a009c33f000f00c400d8009007e195415b8013083200ec0c58007015e33ec8f98249027e1512003c031001200fc15b805b0026491408b841f0caa106401c806906b24bcc21182db00d6015c15480070392092c50840578062016c0048013083200fc15b865505b601ac211841f248a045c01c806906b24bcc01d818b00ae059c06c8007049625d2035c031001200fc02d806906b2006c32a8013083e00ec0c590b1030201f48f040698062016c0c5806a80b7004c00e8031007e0adc29f80310026002401f92f30caa0adc20c803b0316016c1838cfb075e0b6c545405b8062016c00d8013001200fc9798655056e108c20c803b031601a415491f3063e476c0e8807f0dba39f203fc03103a202bc15483c5071242ac08980e7048a03647c3860505b609840bf8517035a0de42bc8b8280d300c49798423083201a48f9831f23b602bc03f824b01cd01fe1d782db1d2101a697981d10dba01a412589a080d304240768e2480b700c400d8013001200fc15b841900ae17a4196806880af00c4004803f0caa004c25d91f28037004c00e80310026002420c803f0caa006c02d83af056e015c845863d25e6108c01d818b01121fec1548cfb180201fa044c05b0036000c6dc808880b700c40048013083200fc32a82b70036015c84580030c7a4bcc20f84230316297c1f2807d1c420aa43fd830104c6016a00dc0310316006c055806b80d60f92055c03100360024009803f25e6195415b841906b20c6c71080ab0ff60382055c031001200fc15b801b00264bcc31e9245022e0d64211818b060e02dc154401b80620024009863d007e4bcc15b8423031602ec063801b060e36e4922811702760aa200dc0310012004c20c803f0caa02ec97982b7015607bc06383af015a1fec00d40c78062062c60a40bb80260074044c0310012004c01f81d1056e06fc08c863d25e6108c01d818b011222ac1548007027602ea044c031007e074415b81bf0076062c08f807f806200fc15b80090232004c31e92f3084600ec0c587fb055242c400dc01b01c101ae01880090026107c185403f8026007400992f30062004c96281750c7a3ab2012cbe90061004e01893450076062c0128061217a44bc8b4916b0e0a0b740b080130136026404e84ef03d202242168d89003601ac52f830f0166178c01f82d700fe02de0878167026d01fe0db80d902423b7c81c886d00fe137c11a4089804a00ec898916b225e442433288e90c0e01ae51080478392092c5624025806200249a2803b0316009430f86430c8a1954096804700da082c0e88e711d6a0de42588a58808f10b41a98773027a07b40784025806219640c5800900764d140888665082e01b4035830705b242c467d8709016e01f430382db004a011c0a38102804b42ac1ab80a9004a0542035c0310012044420b818b00764d1409f808907ca047484a83b7231e00546539063018e067c035411d80624d1400481110316105c01d813f01123054036866502ee418c1f3811d018e203419992f900d505de018818b07ca0eec0bb411d806204440368009268a105c0c5813f0112047460a811907ca000c1e4906307ce386c06385a7033a04f40d78a750a261b620d7c0310012108401d81af04961fcc4ba41af806200ec0c58009088628c41de8a2c833b009c00a83310fba14640cf85b4823b) (ReplayFast.packedGroup 6 0x1bc18540018376005400880050002008c0208db3067e07147554023800a0044000802303a236cc0c84023800a005443c81ef03da02bc89f80271242015a000c3e5007e008c0b980008047008c01e8091026a11a46ae403d81b235ac0ef8c5480470144071810701b10056002801100c2051c97980c90c3e228c2374011800a00f408181bb00960b74884916b22d24bcc89890bd225e008c05188650136026404e8011007e203427785eb000607bc0b2812b00021f2c00a804f01ae3f64472823d03e60972025c1bb007a0014025809b013a07bc03580bf009a01ae0dd804b000a000c836809d06ba02b2025c1bb007a001409e81bb000a00f4081804b028e0d44211806b06b60a541f683bb014102fe051814706a2108c3be8357052a06b45cf80a6814744bc0f5803e80d7051c1a98423084207a404d80af0a920fb414a404d800a040c025cc3907ca270c01f403d832200160a38005015603ca002c1470156001407f803700d50056823803d209100162538eb3000a051c055833e800b051c0558015007e0a54051804b032603a405f8295215600fc26d80af078a054c7558e411d3a3abc75b804d02d60e3400240e9801e03a40d48ea881d3051c05580bf81e60d72025c4a7001e4b4c0bc8155078605f405f40158456051c25380ab09e613fc0569095076e00549b1804b02b502b67208eb51d5a10e404b40a3828e02ac9b180a302de03cc1ad40a3868a051a050c15d0245024608583e5007d019e07580e904c100be033802e811712bc25c802e810f00fc0df813f007e00c40048087037e024403084230836028414090ab05620d3c1309195014602b40898e3d011602a2018c03108de062a0d9c29b0691062e01f81bf027d021e0d0803f0122021c1ad832b06520094004408780c2021c1a28ec28063068404880ab01fe129c030834500620c2c2c4818b1cf100c60d080910156018401880891d8606e403d81c91acd00c60d080ab038a02440308ec2801f003c0184007800e06cc01841d5800e0aca0e9c00712bd0736003911c8383001c18b409f8062001c04f41bf800e3a820dbc2930061069e00381a6836b001c8ac41b1800e09e20d7d31f006106b60038f808357001c1c541a9800e37420d1d0910061067e00389be833b001c832419b800e328a0cbc007176106560038520805700ac0184059800e01620c8d36b0061062e0038812831321bc0184181800e075a0bfc007181d04ae003812a82ef00c400389ea82eb001c977416d800e278a0b4c00726d1059e003921e82c32a5c018415f8ebe00c20a9c00705c5054696e80308293460c01841478cbe00c209fc657006104ee3238030827319140184137800e326a098c00714dd04b60038cc0824f001c6664123800e29ca090c007161d047e0038c8e823b001c64a4119800e2c1208bc007192504560038c968223001c648410f800e29c2086c007199d04160038cbe8207001c0d140fb800e26ca078c0071375039e0038cc281c3001c4de40df800e332a068c00704e5033e0038b0c8193196401840c7800e2eba062c007198903060038cde8177001c66940b7800e3372058c00719b102ae2368030810b056c0c780851235029e0038a24812f001c0a4409589622d3a048c0911ee638c406792f31ed9024616e8e308113001c156407f800e06aa020c00715a900fe01f905b00fe010482a407f80fe44b4758407f806200fc32e404181923ac4979904e807f01fc020803e80ff001c0dd807f20aa010404480c1137902260038041136d01fe01890ab08da01048cd90911d724172020ceb10e0a018485e91691ec6004404c8115008100fe19f803e80cf04d454e4065800e00c42548645044200e420d809f02b5016e8ed8196808b001c02281c28087001c58a4035800e12a40c68075024602540ca80c5077e291406f402f800e3322011d2f300c20582010c0071479004e07d80308017001c53340098572001e01880070042002c01a80130011002e0188021000e0024005801380ce11ba005c031001600bc009802300120adc221897b14c62b140e581b9012d00d6003800b005e2a92010c00b00461af401081d1000e002c07f8023006a0344712912f1e9d00860e8802100b64bcc021405b800e002c07f8023006a3d2a021c007001603fc01180351c49008636e800b8062008c00982b7000e016c01084a70f623acc021833f03a2002c7218e7307460434281400b8062004c02d802103a2008c021800b094e3acc15b87b100f606e42698c511a96043471c404380b6129c7598021000e0cfc0e88367010239ca005c05b0042010c0e88007067e129c759800b020a38949b185dc804700c401780090886001c0db80d9000601940448b2b167603d40538b3115b20d6403f8022811328a4032c02f01b201940488089015628847e485a304d60c742d381fb01622f7c71b40b1946602ae01880a7012202240db806501ea00bc06c80030012110c05583591f92008c1e485a700de0ddc0c8881d16ce12c45bb40ab814e02440e140a7806200bc06c80090886019c510803315c5024601780d90b3e0244115816d1441024601780d9014e024451040a78062004c01780d90b3e06dc03280f50006002415b8443027243cc39986eb014e2b84055837926ca2c02055c0310012110c0db806501ea014487a40a7805e))) (q (q (ReplayFast.packedGroup 5 0x9a015c02b22d6000c313802d22fe0c52016c61f027e442420d8bb900b900ae04e9168801f003c16740118022047c07180c48053007c087402580563b3a011c023008e0422011c0fd01da4c9a00fc24b014d007606981990241000e0018026802b005462d400181ca000200bc2a10001003e14f8000801b0074004912b001900260a4800909fe0752004c001001200040078023002e074c270810303a2050c0ba8281059e0b4c14f8841003d005e000800f020600940138139002e00a414d82c1052e03e2014c515004e000c0a4800f02ea04e42a38a4523e60ca4193846f085a00fc0894017802e000401181d1001e074c2708103003e0096884912b030205c40ac40178002009c14d829f0046003c0818139004a070c16682cf002e06f428983710266027c05c402580020a6c14f800f00fe0b3a011c0010292003c081817503a6110c09c81850012000c140802301de053403f912b010e0e6c185818f25fe0b4c0d385e5053e07ec10c85430ff6188c285804301b22cdc2d5857f0ee2033c3ac806909c9008e000800f02060024140800302ce05d40e980230cca12a40378143007a4bfc92e82d3020202cc4208ca7234202a2011c149001e11bc0008149001e040c1cd817500120a040b48075000600f40e9817103020c2c2f28017039a063c09c8065069e008c0e4824b0195008e021802d0072025200bc14b0382053c0b4401589623542007c001029204e427a84fb009642ac3828013009a0cfc00a81c1025201040bb800f08860a0418582c1069e29b404e8195036a014c02c813300ea00a405c8049004a06cc0e3850b0e4a0b5c00b80230392066a00bc0431ac2005c5964023902a20ac0118ec3228e47a4397838f0ec6148c48e404d809a04e4025817705020b041a78a6d032a05fc3028124809b052409c804b21561c1427d84f502ee004c289833f002a019c140817b05820d3c05c80bd0329012e382801300a9011e06d8e2e808301cc03b9137002900fe03f912b015100e6045802d9cfa00ac7979043005a41d2015c0db1db1007e3fd804080070544007846f0072012c979802b001e000c20c8423083e007c02d803f0ff603440d38085008d007e000804b083200e4979802b000604ec17a80d50186007c8f982a303621fea01cc04b0276013420c841f00710136007846e8097003c00183e5009a003c23780f90346012c1ab83ff05dd0136007846f0056000c00c80468097176c1e1815e803f003c00f402b8056029a01fc001053e0a8c061403d82ea02d2013c0090001007e0c1801e804703d40404001835e000200ac0a90149000629f8000802304d40288114800b) (ReplayFast.packedGroup 4 0x4f72004c0090036067c004c001001203d404440098012036408680010112083408a40098002003c013813b027e022404b800d254a1cbc394871921121cfc008800900f900460538565021d002604b8001072e18e40448009023a0a042db81630731002600084a701c601ec018839f09fe01e40c7929d02521d34004400f800200441f28030801b000c06081c90085002603a806f02ad00060148009095200340aa80f700010036099800180020a040134001800204e409f818902ce12a4004800f028a108c83482ec8003004c00a8019001a00040d1887b0c7a466c0e7808b012d00060d0800d0012050407c84230006082c01281a50046005c0008eea801b003400ac01d024500360368009001e29e401d804500ea00d40ab8093011a020c0384009801e0024382801509520034055817503ba0d7407c8423005600ec03a816c8057000c00a800d01560774382800902ea0d7406e81d90049003600a84a9001e003200ac00f002a00ac006c427001a10a2015c0ab020500562528102801f187c3138161031204fc20d8417001e0024081839102d20774097818101f1003e014800f031a187c0c48003041604fc20b841b02c2113c0ee81ab023600bc0e784b1002a022c0718d9e801f018c897861f027e442420d8bb91bba189c0159347001e)) (q (ReplayFast.packedGroup 3 0xa0400785c9069e03e2001c001002602240dc801d0012000c00688d100a2045c0db811d001606740008089000a04640e5874e801b092c06740038002004c04481b9003a000c096811f029206dc22180e7033a04c4002808f228d000e0098003002e06dc0068001002e06dc0448137001603ec02f8005033900360ce8001011206e400b81b7001a001400f400d8002022446881870e5e1c641ca800d016d005e0008089003a02c409180e100be00140cb40138026000c05d401381e2002408880c70002007406f81b7024e022406680f5021e00042d18089000a0ddc923822b0209004627c830a801f44bc3f6400d8962) (q (ReplayFast.packedGroup 1 0xdc0088030800f004c01980010112007400340058002022400e8005000f110c066814901c1001600083c9067e004c01980210b46005409c80070bfe) (ReplayFast.packedGroup 0 0xc0048001000a001c01080150292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29424 : (runProg 6 (evenMask 217) (s29424,get4 s29424 0) p29424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h107 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4078 u14 14) u102 102),Z7543,(R u1 Z3 1)⟩,⟨(R u93 Z1051 93),(R Z4882 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2119 121),(R (R Z5284 u22 22) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6270,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z284,Z4366,Z284,Z284⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z4994 u14 14) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5593 u32 32) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6806 u4 4),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4602 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1637,(R Z5101 u84 84),Z1637,Z1637⟩,⟨(R Z2501 u128 128),(R (R Z5675 u100 100) u107 107),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3613,Z6909,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z5188 u84 84),Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z5761,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7189,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4130 u84 84),(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨Z1121,(R (R (R Z4904 u14 14) u22 22) u84 84),Z1121,Z1121⟩,⟨Z2175,(R (R Z5301 u22 22) u114 114),Z2175,Z2175⟩,⟨(R u121 Z2957 121),(R Z6731 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4459 u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R (R Z5015 u14 14) u114 114),Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R Z5613 u32 32),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z6832 u4 4),Z3384,Z3384⟩⟩,⟨⟨Z553,Z4638,Z553,Z553⟩,⟨(R u65 Z1692 65),(R (R Z5133 u84 84) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2576 52),(R Z5692 u100 100),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3691,Z6976,Z3691,Z3691⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4778 u22 22) u76 76) u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1977,(R Z5221 u22 22),Z1977,Z1977⟩,⟨(R u126 Z2807 126),(R Z5800 u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3880,(R Z7252 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4179 u84 84),Z7706,(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2214,(R Z5447 u100 100),Z2214,Z2214⟩,⟨(R u57 Z3034 57),(R (R Z6754 u4 4) u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4498 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5042 u14 14) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2429,(R Z5633 u32 32),Z2429,Z2429⟩,⟨Z3475,(R Z6857 u4 4),Z3475,Z3475⟩⟩,⟨⟨Z680,(R Z4679 u114 114),Z680,Z680⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5150 u84 84),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2660 u116 116),(R Z5709 u102 102),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,Z7049,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4836 u32 32) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R (R Z5250 u22 22) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,Z5831,Z2853,Z2853⟩,⟨(R (R Z4004 u76 76) u100 100),Z7337,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4247 u22 22),Z7798,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1207 u32 32),(R Z4962 u14 14),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2257,Z5489,Z2257,Z2257⟩,⟨(R u126 Z3204 126),(R (R Z6783 u4 4) u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4548 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1581 93),(R (R Z5066 u22 22) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R Z5652 u32 32),Z2472,Z2472⟩,⟨Z3563,Z6885,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),Z4723,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5169 u84 84),Z1819,Z1819⟩,⟨(R u52 Z2677 52),(R Z5737 u102 102),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3778,(R Z7130 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z940,(R (R Z4857 u76 76) u102 102),Z940,Z940⟩,⟨Z2064,(R (R Z5268 u22 22) u107 107),Z2064,Z2064⟩,⟨Z2873,(R Z5857 u114 114),Z2873,Z2873⟩,⟨(R Z4042 u76 76),Z7440,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4086 u14 14) u107 107),Z7558,(R u1 Z17 1)⟩,⟨(R u93 Z1060 93),(R Z4887 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,(R Z5288 u22 22),Z2136,Z2136⟩,⟨(R u57 Z2939 57),(R Z6410 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4427 u32 32) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z4998 u14 14) u100 100),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2323,(R (R Z5597 u32 32) u100 100),Z2323,Z2323⟩,⟨Z3325,(R Z6811 u4 4),Z3325,Z3325⟩⟩,⟨⟨Z497,(R Z4607 u107 107),Z497,Z497⟩,⟨(R Z1653 u94 94),(R (R (R Z5118 u32 32) u84 84) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2506 u128 128),(R (R Z5679 u100 100) u107 107),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩,⟨⟨Z776,(R (R Z4760 u76 76) u84 84),Z776,Z776⟩,⟨(R Z1922 u102 102),(R (R Z5209 u22 22) u32 32),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2749,Z5772,Z2749,Z2749⟩,⟨Z3837,Z7211,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4142 u84 84) u100 100),Z7612,(R u65 Z34 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z4910 u14 14) u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,(R Z5306 u22 22),Z2185,Z2185⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6737 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4474 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R (R Z5022 u14 14) u107 107),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R (R Z5618 u32 32) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R (R Z6839 u4 4) u28 28),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4647,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5137 u84 84) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2619 52),(R (R Z5696 u100 100) u114 114),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3707,(R Z6982 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4783 u22 22) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1987 7),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,(R (R Z5806 u107 107) u114 114),Z2826,Z2826⟩,⟨Z3884,Z7266,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z87,(R Z4195 u22 22),(R Z7734 u28 28),Z87⟩,⟨(R u71 Z1165 71),(R (R Z4932 u14 14) u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z5451 u100 100),Z2245,Z2245⟩,⟨(R u121 Z3055 121),(R Z6759 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1487 93),(R (R Z5046 u14 14) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2437,(R Z5637 u32 32),Z2437,Z2437⟩,⟨Z3503,(R Z6863 u4 4),Z3503,Z3503⟩⟩,⟨⟨Z687,(R Z4691 u114 114),Z687,Z687⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5154 u84 84),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R Z2664 u116 116),(R (R Z5718 u102 102) u107 107),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3750,Z7086,Z3750,Z3750⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4842 u76 76) u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2030,(R (R Z5254 u22 22) u100 100),Z2030,Z2030⟩,⟨Z2857,(R Z5838 u114 114),Z2857,Z2857⟩,⟨(R Z4011 u76 76),(R Z7358 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4326 u102 102),Z7809,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R (R Z4981 u14 14) u32 32),Z1222,Z1222⟩,⟨Z2261,(R Z5498 u114 114),Z2261,Z2261⟩,⟨Z3211,(R Z6789 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),Z4558,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,(R (R Z5070 u22 22) u84 84),Z1585,Z1585⟩,⟨(R Z2479 u64 64),(R (R Z5660 u100 100) u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3569,Z6889,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1824 52),(R Z5173 u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2681 52),(R (R Z5741 u102 102) u114 114),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3801,Z7141,Z3801,Z3801⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4862 u76 76) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5272 u22 22),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2877,Z5866,Z2877,Z2877⟩,⟨(R (R Z4049 u14 14) u84 84),Z7483,(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4095 u14 14),(R Z7568 u28 28),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z4891 u76 76) u114 114),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5292 u22 22) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),(R Z6718 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4439 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R (R (R Z5003 u14 14) u102 102) u107 107),Z1358,Z1358⟩,⟨Z2336,(R (R (R Z5602 u32 32) u102 102) u114 114),Z2336,Z2336⟩,⟨Z3337,(R Z6815 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z519,(R Z4618 u107 107),Z519,Z519⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5124 u32 32) u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5683 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6927,Z3663,Z3663⟩⟩,⟨⟨Z787,(R (R Z4766 u76 76) u84 84),Z787,Z787⟩,⟨Z1931,(R (R Z5213 u22 22) u107 107),Z1931,Z1931⟩,⟨Z2761,Z5785,Z2761,Z2761⟩,⟨Z3859,Z7220,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4152 u84 84),Z7622,(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z4914 u14 14) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5312 u22 22),Z2194,Z2194⟩,⟨(R u57 Z3019 57),(R Z6743 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4482 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R (R Z5028 u14 14) u107 107),Z1391,Z1391⟩,⟨Z2404,(R (R Z5623 u32 32) u107 107),Z2404,Z2404⟩,⟨Z3439,(R (R Z6843 u4 4) u28 28),Z3439,Z3439⟩⟩,⟨⟨Z629,Z4659,Z629,Z629⟩,⟨Z1706,(R (R Z5141 u84 84) u102 102),Z1706,Z1706⟩,⟨Z2632,(R Z5700 u100 100),Z2632,Z2632⟩,⟨Z3713,Z7022,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R (R Z5242 u22 22) u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2834,(R Z5817 u114 114),Z2834,Z2834⟩,⟨(R (R Z3974 u14 14) u76 76),Z7278,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4215 u22 22),(R Z7744 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4953 u14 14) u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2249,(R (R Z5458 u102 102) u114 114),Z2249,Z2249⟩,⟨Z3071,(R Z6766 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R Z4511 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5053 u14 14),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R (R Z5641 u32 32) u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,(R Z6868 u4 4),Z3519,Z3519⟩⟩,⟨⟨Z696,Z4700,Z696,Z696⟩,⟨Z1788,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1788,Z1788⟩,⟨(R u52 Z2669 52),(R (R Z5724 u102 102) u107 107),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3758,Z7091,Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4846 u76 76) u100 100),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2041,(R (R (R Z5259 u22 22) u102 102) u107 107),Z2041,Z2041⟩,⟨Z2862,Z5846,Z2862,Z2862⟩,⟨(R Z4022 u76 76),Z7407,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4339,Z7826,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4985 u14 14) u32 32) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5505,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6796 u4 4) u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z443 26),Z4570,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u93 Z1590 93),(R (R Z5091 u84 84) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2484,(R (R Z5666 u100 100) u114 114),Z2484,Z2484⟩,⟨Z3575,Z6893,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1832 52),(R (R Z5179 u84 84) u114 114),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2685 52),(R Z5751 u102 102),(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3808,Z7149,Z3808,Z3808⟩⟩,⟨⟨Z969,(R (R Z4869 u76 76) u107 107),Z969,Z969⟩,⟨Z2083,(R Z5276 u22 22),Z2083,Z2083⟩,⟨Z2888,(R Z5974 u4 4),Z2888,Z2888⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7522 u28 28),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4107 u14 14),(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨Z1109,(R Z4897 u76 76),Z1109,Z1109⟩,⟨Z2164,(R Z5297 u22 22),Z2164,Z2164⟩,⟨(R u121 Z2952 121),(R Z6724 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4448 u32 32) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R (R Z5008 u14 14) u102 102),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R (R Z5606 u32 32) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,(R Z6824 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4630,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5128 u84 84) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R (R Z5687 u100 100) u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,Z6956,Z3675,Z3675⟩⟩,⟨⟨Z799,(R (R (R Z4772 u22 22) u76 76) u100 100),Z799,Z799⟩,⟨(R Z1947 u54 54),(R Z5217 u22 22),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2769 u125 125),(R Z5794 u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3864,Z7240,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4163 u84 84),Z7631,(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z4918 u14 14) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R Z5441 u32 32),Z2207,Z2207⟩,⟨(R u57 Z3030 57),(R Z6750 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4491 u100 100) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5036 u14 14) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2413,(R Z5628 u32 32),Z2413,Z2413⟩,⟨Z3447,(R Z6848 u4 4),Z3447,Z3447⟩⟩,⟨⟨(R u93 Z641 93),Z4670,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1726,(R (R Z5145 u84 84) u102 102),Z1726,Z1726⟩,⟨Z2656,(R Z5704 u100 100),Z2656,Z2656⟩,⟨Z3719,Z7039,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4830 u32 32) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),(R (R Z5246 u22 22) u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2849,(R Z5824 u114 114),Z2849,Z2849⟩,⟨(R Z3990 u76 76),Z7287,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4235 u22 22),(R Z7756 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1201,(R (R Z4957 u14 14) u107 107),Z1201,Z1201⟩,⟨Z2253,(R Z5474 u107 107),Z2253,Z2253⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6774 u4 4),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4535 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5062 u22 22) u84 84) u102 102),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R Z2453 u107 107),(R Z5646 u32 32),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3546,(R Z6875 u4 4),Z3546,Z3546⟩⟩,⟨⟨(R Z703 u94 94),Z4713,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5165 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2673 52),(R Z5730 u102 102),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3762,(R Z7108 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z917,(R (R Z4851 u76 76) u102 102),Z917,Z917⟩,⟨Z2052,(R (R Z5263 u22 22) u102 102),Z2052,Z2052⟩,⟨Z2866,(R Z5853 u114 114),Z2866,Z2866⟩,⟨(R (R Z4028 u76 76) u114 114),(R Z7434 u28 28),(R (R Z4028 u76 76) u114 114),(R (R Z4028 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨Z247,Z4352,Z247,Z247⟩,⟨(R Z1233 u84 84),(R (R Z4990 u14 14) u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2295,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2295,Z2295⟩,⟨Z3257,(R Z6801 u4 4),Z3257,Z3257⟩⟩,⟨⟨Z484,(R Z4590 u107 107),Z484,Z484⟩,⟨(R u93 Z1595 93),(R (R Z5096 u84 84) u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2491,(R Z5671 u100 100),Z2491,Z2491⟩,⟨Z3609,Z6898,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4747 u14 14) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R Z5184 u84 84),Z1893,Z1893⟩,⟨Z2735,(R (R Z5755 u107 107) u114 114),Z2735,Z2735⟩,⟨Z3823,Z7163,Z3823,Z3823⟩⟩,⟨⟨(R u52 Z983 52),(R Z4876 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u57 Z2093 57),(R (R Z5280 u22 22) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,Z6030,Z2908,Z2908⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7530 u28 28),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4079 u14 14) u102 102),Z7548,(R u1 Z5 1)⟩,⟨(R u93 Z1054 93),(R (R Z4883 u76 76) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z5285 u22 22),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),(R Z6362 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z287,(R (R Z4422 u32 32) u100 100),Z287,Z287⟩,⟨(R u121 Z1277 121),(R (R Z4995 u14 14) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5594 u32 32) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,(R Z6807 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4603 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1638,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1638,Z1638⟩,⟨(R Z2503 u128 128),(R (R Z5676 u100 100) u107 107),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z6911,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1919 u102 102),(R Z5189 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5762 u114 114),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3831,Z7198,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4131 u84 84),(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),(R (R Z4906 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,(R (R Z5302 u22 22) u114 114),Z2177,Z2177⟩,⟨(R u121 Z2961 121),(R Z6733 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4462 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5016 u14 14),Z1376,Z1376⟩,⟨(R u126 Z2384 126),(R Z5614 u32 32),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z6834 u4 4),Z3385,Z3385⟩⟩,⟨⟨Z559,Z4643,Z559,Z559⟩,⟨(R u65 Z1694 65),(R (R Z5134 u84 84) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5693 u100 100) u114 114),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3692,Z6977,Z3692,Z3692⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4780 u22 22) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1981 7),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),(R (R Z5802 u107 107) u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,(R Z7253 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4180 u84 84),Z7715,(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R (R Z4927 u14 14) u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R (R Z5448 u100 100) u114 114),Z2242,Z2242⟩,⟨(R u121 Z3045 121),(R Z6756 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4499 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5043 u14 14) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R Z5634 u32 32),Z2430,Z2430⟩,⟨Z3498,(R Z6858 u4 4),Z3498,Z3498⟩⟩,⟨⟨Z682,(R Z4683 u114 114),Z682,Z682⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5151 u84 84) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2661 u116 116),(R Z5714 u102 102),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7050,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),(R (R Z5251 u22 22) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z5833,Z2854,Z2854⟩,⟨(R (R Z4006 u76 76) u102 102),Z7338,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4251 u22 22),Z7799,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1210,(R Z4963 u14 14),Z1210,Z1210⟩,⟨Z2258,Z5491,Z2258,Z2258⟩,⟨(R u126 Z3205 126),(R Z6785 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4551 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1582 93),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5655 u100 100) u102 102),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,Z6886,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),Z4727,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5170 u84 84),Z1820,Z1820⟩,⟨(R u52 Z2678 52),(R (R Z5738 u102 102) u114 114),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3780,(R Z7132 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z943,(R (R Z4859 u76 76) u107 107),Z943,Z943⟩,⟨Z2076,(R Z5269 u22 22),Z2076,Z2076⟩,⟨Z2874,(R Z5858 u114 114),Z2874,Z2874⟩,⟨(R Z4043 u76 76),Z7443,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4087 u14 14) u107 107),Z7560,(R u1 Z18 1)⟩,⟨(R u93 Z1064 93),(R Z4888 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2140,(R Z5289 u22 22),Z2140,Z2140⟩,⟨(R u57 Z2940 57),(R Z6538 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4431 u32 32),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z4999 u14 14) u100 100),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2325,(R (R Z5598 u32 32) u102 102),Z2325,Z2325⟩,⟨Z3326,(R Z6812 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4610 u107 107),Z500,Z500⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5119 u32 32) u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,(R Z5680 u100 100),Z2507,Z2507⟩,⟨Z3645,Z6924,Z3645,Z3645⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4761 u76 76) u84 84),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1923,(R (R Z5210 u22 22) u100 100),Z1923,Z1923⟩,⟨Z2755,(R Z5774 u114 114),Z2755,Z2755⟩,⟨Z3840,Z7212,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4144 u84 84) u100 100),Z7613,Z35⟩,⟨(R Z1128 u94 94),(R (R Z4911 u14 14) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,(R Z5307 u22 22),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6738 u4 4) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4475 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R (R (R Z5023 u14 14) u107 107) u114 114),Z1388,Z1388⟩,⟨(R Z2396 u102 102),(R (R (R Z5619 u32 32) u107 107) u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3425,(R (R Z6840 u4 4) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4651 u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1701 65),(R (R Z5138 u84 84) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2620 52),(R (R Z5697 u100 100) u114 114),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3708,(R Z6996 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z811,(R Z4805 u76 76),Z811,Z811⟩,⟨(R u7 Z1990 7),(R (R Z5239 u22 22) u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,(R Z5810 u107 107),Z2827,Z2827⟩,⟨Z3885,Z7267,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4203 u22 22) u32 32),(R Z7737 u28 28),Z88⟩,⟨(R u71 Z1167 71),(R (R Z4933 u14 14) u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,(R Z5452 u100 100),Z2246,Z2246⟩,⟨(R u121 Z3057 121),(R Z6760 u4 4),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4507 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1490 93),(R Z5047 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2441,(R (R Z5638 u32 32) u114 114),Z2441,Z2441⟩,⟨Z3505,(R Z6864 u4 4),Z3505,Z3505⟩⟩,⟨⟨Z689,Z4695,Z689,Z689⟩,⟨Z1765,(R Z5156 u84 84),Z1765,Z1765⟩,⟨Z2665,(R (R (R Z5719 u102 102) u107 107) u114 114),Z2665,Z2665⟩,⟨Z3753,Z7087,Z3753,Z3753⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2032,(R (R Z5255 u22 22) u100 100),Z2032,Z2032⟩,⟨Z2858,(R Z5841 u114 114),Z2858,Z2858⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7359 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,Z7811,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,(R (R (R Z4982 u14 14) u32 32) u107 107),Z1223,Z1223⟩,⟨Z2262,Z5500,Z2262,Z2262⟩,⟨Z3231,(R Z6793 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),Z4559,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,(R (R Z5071 u22 22) u84 84),Z1586,Z1586⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5661 u100 100) u102 102),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z6890,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4736 u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1826 52),(R Z5174 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2682 52),(R Z5744 u102 102),(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3803,Z7146,Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),(R Z4864 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2080 u102 102),(R Z5273 u22 22),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2878,Z5869,Z2878,Z2878⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z7491 u28 28),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4099 u14 14) u114 114),(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z4892 u76 76) u114 114),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5293 u22 22),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6720 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4443 u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R Z5005 u14 14) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R (R Z5603 u32 32) u102 102),Z2339,Z2339⟩,⟨Z3339,(R Z6817 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R Z540 u76 76),(R Z4619 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,(R (R Z5125 u32 32) u84 84),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z5684 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3671,Z6934,Z3671,Z3671⟩⟩,⟨⟨Z788,(R (R Z4767 u76 76) u84 84),Z788,Z788⟩,⟨Z1937,(R Z5214 u22 22),Z1937,Z1937⟩,⟨Z2764,Z5788,Z2764,Z2764⟩,⟨Z3860,Z7222,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),Z7623,(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R (R Z5431 u32 32) u100 100),Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R Z6744 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4486 u100 100),Z334,Z334⟩,⟨Z1392,(R Z5029 u14 14),Z1392,Z1392⟩,⟨Z2406,(R (R Z5624 u32 32) u107 107),Z2406,Z2406⟩,⟨Z3441,(R (R Z6844 u4 4) u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z631 93),Z4662,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1712,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1712,Z1712⟩,⟨Z2651,(R Z5701 u100 100),Z2651,Z2651⟩,⟨Z3715,Z7024,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1997 7),(R (R Z5243 u22 22) u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z5818,Z2836,Z2836⟩,⟨(R (R Z3975 u14 14) u76 76),Z7283,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u22 22),(R Z7745 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z4954 u14 14) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,(R Z5459 u102 102),Z2250,Z2250⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6769 u4 4) u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4518 u102 102) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5058 u22 22) u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R (R Z5642 u32 32) u114 114),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3521,(R Z6869 u4 4),Z3521,Z3521⟩⟩,⟨⟨(R Z699 u94 94),Z4703,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1790,(R (R Z5160 u84 84) u107 107),Z1790,Z1790⟩,⟨(R u52 Z2670 52),(R Z5725 u102 102),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3759,Z7094,Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4847 u76 76) u100 100),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2042,(R (R Z5260 u22 22) u102 102),Z2042,Z2042⟩,⟨Z2863,Z5848,Z2863,Z2863⟩,⟨(R Z4023 u76 76),Z7408,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4343,Z7827,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1230 u84 84),(R (R Z4986 u14 14) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5508,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3254,(R Z6798 u4 4),Z3254,Z3254⟩⟩,⟨⟨(R u26 Z454 26),Z4571,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u93 Z1591 93),(R (R Z5093 u84 84) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2485,(R Z5667 u100 100),Z2485,Z2485⟩,⟨Z3578,Z6894,Z3578,Z3578⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4744 u14 14) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u52 Z1835 52),(R (R Z5180 u84 84) u114 114),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2686 52),(R Z5752 u102 102),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3818,Z7153,Z3818,Z3818⟩⟩,⟨⟨Z971,(R (R Z4871 u76 76) u107 107),Z971,Z971⟩,⟨(R u57 Z2086 57),(R (R Z5277 u22 22) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u52 Z2897 52),(R (R Z5990 u4 4) u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R Z4062 u14 14),(R Z7526 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4115 u14 14),(R Z7591 u28 28),(R u65 Z27 65)⟩,⟨Z1112,(R Z4899 u76 76),Z1112,Z1112⟩,⟨Z2166,(R (R Z5298 u22 22) u114 114),Z2166,Z2166⟩,⟨(R u121 Z2953 121),(R Z6725 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4450 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R (R Z5009 u14 14) u102 102),Z1369,Z1369⟩,⟨(R Z2346 u125 125),(R (R Z5607 u32 32) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z6825 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),Z4631,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1675 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),(R Z5688 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,(R Z6961 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z800,(R (R (R Z4773 u22 22) u76 76) u102 102),Z800,Z800⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5218 u22 22),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),(R (R Z5796 u107 107) u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3866,Z7241,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4168 u84 84) u114 114),(R Z7648 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z4922 u14 14) u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R (R Z5443 u100 100) u102 102),Z2210,Z2210⟩,⟨(R u57 Z3031 57),(R Z6751 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4492 u100 100) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5037 u14 14),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2423,(R Z5629 u32 32),Z2423,Z2423⟩,⟨Z3469,(R Z6849 u4 4),Z3469,Z3469⟩⟩,⟨⟨(R u93 Z644 93),Z4671,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R (R Z5147 u84 84) u102 102),Z1729,Z1729⟩,⟨Z2657,(R Z5705 u100 100),Z2657,Z2657⟩,⟨Z3722,Z7040,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R (R (R Z5247 u22 22) u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2850,(R Z5825 u114 114),Z2850,Z2850⟩,⟨(R (R Z3998 u32 32) u76 76),Z7294,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4239 u22 22),(R Z7759 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4959 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2254,(R (R Z5475 u107 107) u114 114),Z2254,Z2254⟩,⟨(R Z3120 u128 128),(R Z6779 u4 4),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4539 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5063 u22 22) u84 84),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2454,(R Z5648 u32 32),Z2454,Z2454⟩,⟨Z3547,(R Z6878 u4 4),Z3547,Z3547⟩⟩,⟨⟨(R Z704 u94 94),Z4715,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5166 u84 84) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u52 Z2674 52),(R (R Z5732 u102 102) u114 114),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3763,(R Z7118 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z921,(R (R Z4852 u76 76) u102 102),Z921,Z921⟩,⟨Z2053,(R (R Z5264 u22 22) u102 102),Z2053,Z2053⟩,⟨Z2868,(R Z5854 u114 114),Z2868,Z2868⟩,⟨(R Z4031 u76 76),Z7436,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4358,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1234 u84 84),(R (R (R Z4991 u14 14) u100 100) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2310,(R (R Z5590 u32 32) u100 100),Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6802 u4 4),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4591 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1597,(R Z5097 u84 84),Z1597,Z1597⟩,⟨Z2493,(R (R Z5672 u100 100) u107 107),Z2493,Z2493⟩,⟨Z3610,Z6900,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4748 u14 14) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1908,(R Z5185 u84 84),Z1908,Z1908⟩,⟨Z2738,(R Z5756 u107 107),Z2738,Z2738⟩,⟨Z3824,Z7167,Z3824,Z3824⟩⟩,⟨⟨Z1023,(R (R Z4877 u76 76) u114 114),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R (R Z5281 u22 22) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z6038,Z2914,Z2914⟩,⟨(R (R Z4072 u14 14) u32 32),Z7534,(R (R Z4072 u14 14) u32 32),(R (R Z4072 u14 14) u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4082 u14 14),Z7549,(R u1 Z13 1)⟩,⟨Z1056,(R Z4884 u76 76),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R (R Z5286 u22 22) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6366,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4423 u32 32) u100 100),Z290,Z290⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z4996 u14 14) u100 100) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5595 u32 32) u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R (R Z6808 u4 4) u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4604 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1640,(R (R (R Z5116 u32 32) u84 84) u102 102),Z1640,Z1640⟩,⟨(R Z2504 u128 128),(R (R Z5677 u100 100) u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3633,Z6912,Z3633,Z3633⟩⟩,⟨⟨Z758,(R (R (R Z4757 u76 76) u84 84) u102 102),Z758,Z758⟩,⟨(R Z1920 u102 102),(R Z5190 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2745 u61 61),Z5766,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z7206,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u32 32) u84 84),Z7601,(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,(R Z5303 u22 22),Z2180,Z2180⟩,⟨(R u121 Z2962 121),(R Z6734 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4463 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R Z5018 u14 14),Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z5615 u32 32),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z6835 u4 4),Z3386,Z3386⟩⟩,⟨⟨(R Z569 u28 28),Z4644,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5135 u84 84) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z5694 u100 100) u114 114),Z2613,Z2613⟩,⟨Z3694,Z6979,Z3694,Z3694⟩⟩,⟨⟨Z808,(R (R Z4781 u22 22) u76 76),Z808,Z808⟩,⟨(R u7 Z1984 7),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z5803 u107 107) u114 114),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3882,(R Z7254 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4183 u84 84),Z7727,(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5449 u100 100),Z2243,Z2243⟩,⟨(R u121 Z3046 121),(R Z6757 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4503 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1484 93),(R (R Z5044 u14 14) u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2431,(R Z5635 u32 32),Z2431,Z2431⟩,⟨Z3500,(R Z6859 u4 4),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z4687 u114 114),Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5152 u84 84),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2662 u116 116),(R Z5715 u102 102),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,Z7074,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4839 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R (R (R Z5252 u22 22) u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z5835,Z2855,Z2855⟩,⟨(R (R Z4007 u76 76) u102 102),Z7340,(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4318 u32 32),Z7800,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1212,(R (R (R Z4979 u14 14) u32 32) u100 100),Z1212,Z1212⟩,⟨Z2259,(R Z5494 u114 114),Z2259,Z2259⟩,⟨(R u126 Z3207 126),(R Z6786 u4 4),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4554 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1583 93),(R (R Z5068 u22 22) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5657 u100 100) u102 102) u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),Z4731,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1821 52),(R Z5171 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2679 52),(R (R Z5739 u102 102) u114 114),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3782,(R Z7134 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z958,(R Z4860 u76 76),Z958,Z958⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5270 u22 22),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,(R Z5860 u114 114),Z2875,Z2875⟩,⟨(R Z4044 u76 76),(R Z7448 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4090 u14 14),Z7561,(R u65 Z19 65)⟩,⟨(R u93 Z1067 93),(R (R Z4889 u76 76) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2145,(R Z5290 u22 22),Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R Z6713 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4434 u32 32) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5000 u14 14) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2330,(R (R (R Z5599 u32 32) u102 102) u107 107),Z2330,Z2330⟩,⟨Z3328,(R Z6813 u4 4),Z3328,Z3328⟩⟩,⟨⟨Z503,(R Z4614 u107 107),Z503,Z503⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5120 u32 32) u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R (R Z5681 u100 100) u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6925,Z3647,Z3647⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4762 u76 76) u84 84) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1925,(R (R Z5211 u22 22) u102 102),Z1925,Z1925⟩,⟨Z2757,(R Z5777 u114 114),Z2757,Z2757⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4147 u84 84) u102 102),Z7614,(R u1 Z40 1)⟩,⟨Z1129,(R (R (R Z4912 u14 14) u84 84) u107 107),Z1129,Z1129⟩,⟨Z2187,(R Z5308 u22 22),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6740 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4478 u100 100) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5024 u14 14) u107 107),Z1389,Z1389⟩,⟨Z2401,(R (R Z5621 u32 32) u107 107),Z2401,Z2401⟩,⟨Z3428,(R (R Z6841 u4 4) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z621 u14 14),Z4654,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2623 52),(R Z5698 u100 100),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3710,Z7003,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),(R Z4806 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R (R Z5240 u22 22) u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,(R Z5812 u107 107),Z2830,Z2830⟩,⟨(R Z3939 u107 107),Z7268,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4207 u22 22) u100 100),(R Z7742 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4935 u14 14) u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2247,(R Z5456 u102 102),Z2247,Z2247⟩,⟨(R u121 Z3059 121),(R Z6761 u4 4),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4508 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5048 u14 14),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2443,(R (R Z5639 u32 32) u114 114),Z2443,Z2443⟩,⟨Z3506,(R Z6865 u4 4),Z3506,Z3506⟩⟩,⟨⟨Z691,Z4696,Z691,Z691⟩,⟨Z1773,(R (R Z5157 u84 84) u107 107),Z1773,Z1773⟩,⟨(R u52 Z2667 52),(R (R Z5720 u102 102) u107 107),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3754,Z7088,Z3754,Z3754⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4844 u76 76) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2035,(R (R Z5256 u22 22) u100 100),Z2035,Z2035⟩,⟨Z2859,(R Z5842 u114 114),Z2859,Z2859⟩,⟨(R Z4018 u76 76),(R Z7401 u28 28),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4334 u107 107),Z7822,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R (R Z4983 u14 14) u32 32),Z1224,Z1224⟩,⟨Z2280,Z5502,Z2280,Z2280⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6794 u4 4),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4562,Z436,Z436⟩,⟨Z1588,(R (R Z5072 u22 22) u84 84),Z1588,Z1588⟩,⟨Z2481,(R (R Z5663 u100 100) u107 107),Z2481,Z2481⟩,⟨Z3572,(R Z6891 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R Z5175 u84 84),Z1829,Z1829⟩,⟨(R u52 Z2683 52),(R Z5748 u102 102),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3805,Z7147,Z3805,Z3805⟩⟩,⟨⟨(R Z967 u84 84),(R Z4866 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2081 u100 100),(R Z5274 u22 22),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u52 Z2884 52),Z5871,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R (R Z4052 u14 14) u84 84),Z7498,(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4100 u14 14) u114 114),(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z4893 u76 76) u114 114),Z1106,Z1106⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5294 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),(R (R Z6721 u4 4) u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4446 u32 32) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z5604 u32 32) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,(R (R Z6819 u4 4) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4623,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5126 u32 32) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5685 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z6935,Z3672,Z3672⟩⟩,⟨⟨Z794,(R (R Z4769 u22 22) u76 76),Z794,Z794⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5215 u22 22),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R (R Z5790 u107 107) u114 114),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3861,Z7223,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4158 u84 84),Z7626,(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z4916 u14 14) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5433 u32 32),Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R Z6745 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4487 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R (R Z5030 u14 14) u114 114),Z1393,Z1393⟩,⟨Z2407,(R (R Z5626 u32 32) u114 114),Z2407,Z2407⟩,⟨Z3443,(R (R Z6845 u4 4) u28 28),Z3443,Z3443⟩⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨Z1723,(R (R Z5143 u84 84) u102 102),Z1723,Z1723⟩,⟨Z2652,(R Z5702 u100 100),Z2652,Z2652⟩,⟨Z3716,Z7026,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4828 u32 32) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R (R Z5244 u22 22) u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2840,Z5821,Z2840,Z2840⟩,⟨(R (R Z3978 u76 76) u84 84),Z7284,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4227 u22 22),(R Z7749 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z4955 u14 14) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,(R Z5461 u102 102),Z2251,Z2251⟩,⟨Z3107,(R Z6771 u4 4),Z3107,Z3107⟩⟩,⟨⟨Z386,(R Z4523 u102 102),Z386,Z386⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2451,(R Z5643 u32 32),Z2451,Z2451⟩,⟨Z3525,(R Z6870 u4 4),Z3525,Z3525⟩⟩,⟨⟨(R Z701 u94 94),Z4707,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1803,(R (R Z5161 u84 84) u107 107),Z1803,Z1803⟩,⟨(R u52 Z2671 52),(R (R Z5726 u102 102) u114 114),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3760,(R Z7097 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4848 u76 76) u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2044,(R (R Z5261 u22 22) u102 102),Z2044,Z2044⟩,⟨Z2864,Z5850,Z2864,Z2864⟩,⟨(R (R Z4026 u76 76) u114 114),Z7410,(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,Z7831,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),(R (R Z4987 u14 14) u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z5587 u32 32) u100 100) u102 102),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3255,(R Z6799 u4 4),Z3255,Z3255⟩⟩,⟨⟨(R u26 Z456 26),Z4575,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 Z1592 93),(R Z5094 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2487,(R Z5669 u100 100),Z2487,Z2487⟩,⟨Z3579,Z6895,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R (R Z5181 u84 84) u114 114),Z1871,Z1871⟩,⟨Z2719,(R Z5753 u107 107),Z2719,Z2719⟩,⟨Z3821,Z7154,Z3821,Z3821⟩⟩,⟨⟨(R u52 Z974 52),(R (R Z4874 u76 76) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u57 Z2089 57),(R (R Z5278 u22 22) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6002 u4 4),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4063 u14 14),(R Z7527 u28 28),(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4118 u14 14),(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨Z1115,(R Z4901 u76 76),Z1115,Z1115⟩,⟨Z2171,(R (R Z5299 u22 22) u114 114),Z2171,Z2171⟩,⟨(R u121 Z2955 121),(R Z6726 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4451 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5010 u14 14) u102 102),Z1370,Z1370⟩,⟨(R Z2347 u125 125),(R (R Z5608 u32 32) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,(R (R Z6829 u4 4) u28 28),Z3380,Z3380⟩⟩,⟨⟨Z547,Z4634,Z547,Z547⟩,⟨(R u1 Z1678 1),(R (R Z5131 u84 84) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u114 114),(R Z5690 u100 100),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3689,Z6968,Z3689,Z3689⟩⟩,⟨⟨Z804,(R (R (R Z4775 u22 22) u76 76) u107 107),Z804,Z804⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5219 u22 22),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R Z5797 u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3868,Z7243,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z5444 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R Z6752 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4495 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5039 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2425,(R Z5630 u32 32),Z2425,Z2425⟩,⟨Z3471,(R Z6851 u4 4),Z3471,Z3471⟩⟩,⟨⟨Z647,(R Z4675 u114 114),Z647,Z647⟩,⟨Z1734,(R (R Z5148 u84 84) u107 107),Z1734,Z1734⟩,⟨Z2658,(R Z5706 u100 100),Z2658,Z2658⟩,⟨Z3724,(R Z7043 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4833 u32 32) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R (R Z5248 u22 22) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,(R Z5826 u114 114),Z2851,Z2851⟩,⟨(R (R Z4002 u76 76) u100 100),Z7295,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4243 u22 22),(R Z7760 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R (R Z4960 u14 14) u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2255,(R Z5479 u107 107),Z2255,Z2255⟩,⟨(R Z3121 u116 116),(R Z6780 u4 4),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4543 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1578 u32 32),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2461,(R Z5649 u32 32),Z2461,Z2461⟩,⟨Z3550,(R Z6880 u4 4),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z4716,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5167 u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u52 Z2675 52),(R Z5733 u102 102),(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3775,Z7124,Z3775,Z3775⟩⟩,⟨⟨Z924,(R (R (R Z4853 u76 76) u102 102) u114 114),Z924,Z924⟩,⟨Z2054,(R (R Z5266 u22 22) u102 102),Z2054,Z2054⟩,⟨Z2869,(R Z5855 u114 114),Z2869,Z2869⟩,⟨(R Z4032 u76 76),Z7437,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4362,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R (R Z4992 u14 14) u100 100),Z1235,Z1235⟩,⟨Z2313,(R (R Z5591 u32 32) u100 100),Z2313,Z2313⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6803 u4 4),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4594 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1598,(R Z5098 u84 84),Z1598,Z1598⟩,⟨Z2495,(R (R Z5673 u100 100) u107 107),Z2495,Z2495⟩,⟨Z3611,Z6904,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4749 u14 14) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1909,(R Z5186 u84 84),Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5757 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,Z7175,Z3825,Z3825⟩⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z4879 u76 76),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2115 121),(R (R Z5282 u22 22) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2920,Z6114,Z2920,Z2920⟩,⟨(R (R Z4074 u14 14) u100 100),Z7536,(R (R Z4074 u14 14) u100 100),(R (R Z4074 u14 14) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4083 u14 14),Z7554,(R u1 Z14 1)⟩,⟨(R u93 Z1058 93),(R Z4886 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R Z5287 u22 22),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6390,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4424 u32 32) u100 100),Z294,Z294⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4997 u14 14) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2321 u61 61),(R (R Z5596 u32 32) u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3323,(R Z6810 u4 4),Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4606 u107 107),Z493,Z493⟩,⟨Z1649,(R (R Z5117 u32 32) u84 84),Z1649,Z1649⟩,⟨(R Z2505 u128 128),(R (R Z5678 u100 100) u107 107),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3642,Z6913,Z3642,Z3642⟩⟩,⟨⟨Z765,(R (R Z4758 u76 76) u84 84),Z765,Z765⟩,⟨(R Z1921 u102 102),(R Z5191 u84 84),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2748,(R Z5768 u114 114),Z2748,Z2748⟩,⟨Z3835,Z7210,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u32 32) u84 84),Z7608,(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,(R Z5305 u22 22),Z2183,Z2183⟩,⟨(R u121 Z2963 121),(R Z6735 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4467 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R Z5019 u14 14),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R Z5616 u32 32),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z6836 u4 4),Z3388,Z3388⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4646,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5136 u84 84) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2617 52),(R (R Z5695 u100 100) u114 114),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3696,Z6981,Z3696,Z3696⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4782 u22 22) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1986 7),(R (R Z5237 u22 22) u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R (R Z5805 u107 107) u114 114),Z2825,Z2825⟩,⟨Z3883,Z7261,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4194 u22 22),(R Z7733 u28 28),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z5450 u100 100),Z2244,Z2244⟩,⟨(R u121 Z3048 121),(R Z6758 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4504 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1485 93),(R (R Z5045 u14 14) u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z5636 u32 32),Z2435,Z2435⟩,⟨Z3501,(R Z6860 u4 4),Z3501,Z3501⟩⟩,⟨⟨Z685,(R Z4688 u114 114),Z685,Z685⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5153 u84 84),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2663 u116 116),(R (R Z5717 u102 102) u107 107),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z7082,Z3739,Z3739⟩⟩,⟨⟨Z864,(R (R (R Z4840 u76 76) u100 100) u107 107),Z864,Z864⟩,⟨(R u71 Z2023 71),(R (R Z5253 u22 22) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2856,Z5837,Z2856,Z2856⟩,⟨(R Z4010 u76 76),(R Z7354 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4322 u100 100),Z7808,Z194⟩,⟨Z1217,(R (R (R Z4980 u14 14) u32 32) u102 102),Z1217,Z1217⟩,⟨Z2260,(R Z5497 u114 114),Z2260,Z2260⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6788 u4 4),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4555 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1584,(R (R Z5069 u22 22) u84 84),Z1584,Z1584⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5659 u100 100) u102 102),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z6888,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z5172 u84 84) u114 114),Z1823,Z1823⟩,⟨(R u52 Z2680 52),(R (R Z5740 u102 102) u114 114),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3783,(R Z7136 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z961,(R Z4861 u76 76),Z961,Z961⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5271 u22 22) u114 114),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2876,(R Z5862 u114 114),Z2876,Z2876⟩,⟨(R Z4046 u76 76),Z7482,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4091 u14 14),Z7565,(R u65 Z20 65)⟩,⟨Z1072,(R (R Z4890 u76 76) u114 114),Z1072,Z1072⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5291 u22 22),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),(R Z6717 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4435 u32 32) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,(R (R Z5001 u14 14) u100 100),Z1341,Z1341⟩,⟨Z2334,(R (R Z5601 u32 32) u102 102),Z2334,Z2334⟩,⟨Z3333,(R Z6814 u4 4),Z3333,Z3333⟩⟩,⟨⟨Z515,(R Z4615 u107 107),Z515,Z515⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5121 u32 32) u84 84) u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z5682 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6926,Z3649,Z3649⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4765 u76 76) u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1928,(R Z5212 u22 22),Z1928,Z1928⟩,⟨Z2758,Z5784,Z2758,Z2758⟩,⟨Z3858,Z7219,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),Z7615,(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R (R Z4913 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R Z5309 u22 22),Z2188,Z2188⟩,⟨Z3018,(R Z6741 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4480 u100 100) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R (R Z5025 u14 14) u107 107),Z1390,Z1390⟩,⟨Z2402,(R (R Z5622 u32 32) u107 107),Z2402,Z2402⟩,⟨Z3433,(R (R Z6842 u4 4) u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u93 Z628 93),Z4655,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1704 65),(R (R Z5140 u84 84) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z5699 u100 100),Z2629,Z2629⟩,⟨Z3712,Z7019,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),(R Z4811 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,(R Z5816 u107 107),Z2833,Z2833⟩,⟨Z3955,Z7274,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4211 u22 22) u102 102),(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4936 u14 14) u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2248,(R Z5457 u102 102),Z2248,Z2248⟩,⟨(R Z3069 u107 107),(R Z6763 u4 4),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4510 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5052 u14 14),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z5640 u32 32) u114 114),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3517,(R Z6866 u4 4),Z3517,Z3517⟩⟩,⟨⟨Z693,Z4699,Z693,Z693⟩,⟨Z1787,(R (R Z5158 u84 84) u107 107),Z1787,Z1787⟩,⟨(R u52 Z2668 52),(R (R Z5723 u102 102) u107 107),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3756,Z7090,Z3756,Z3756⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4845 u76 76) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2036,(R (R Z5257 u22 22) u100 100),Z2036,Z2036⟩,⟨Z2860,Z5844,Z2860,Z2860⟩,⟨(R Z4019 u76 76),Z7402,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4338,Z7823,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,(R (R Z4984 u14 14) u32 32),Z1228,Z1228⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5504,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6795 u4 4),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4563,Z440,Z440⟩,⟨Z1589,(R (R Z5090 u84 84) u100 100),Z1589,Z1589⟩,⟨Z2482,(R Z5665 u100 100),Z2482,Z2482⟩,⟨Z3574,Z6892,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1830 52),(R (R Z5178 u84 84) u114 114),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2684 52),(R Z5750 u102 102),(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3806,Z7148,Z3806,Z3806⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4868 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5275 u22 22),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u52 Z2885 52),(R Z5958 u4 4),(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R (R Z4055 u14 14) u22 22),Z7515,(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4103 u14 14),(R Z7589 u28 28),(R u65 Z25 65)⟩,⟨Z1108,(R Z4895 u76 76),Z1108,Z1108⟩,⟨Z2163,(R Z5296 u22 22),Z2163,Z2163⟩,⟨(R u121 Z2951 121),(R Z6723 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4447 u32 32) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R (R Z5007 u14 14) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5605 u32 32) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z6822 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4627 u114 114),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5686 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,Z6940,Z3674,Z3674⟩⟩,⟨⟨Z798,(R (R (R Z4771 u22 22) u32 32) u76 76),Z798,Z798⟩,⟨(R Z1946 u46 46),(R (R Z5216 u22 22) u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2767 u125 125),(R Z5791 u107 107),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3863,Z7234,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4159 u84 84),Z7627,(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z4917 u14 14) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R (R Z5437 u32 32) u114 114),Z2200,Z2200⟩,⟨(R u57 Z3029 57),(R Z6749 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4490 u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z5035 u14 14),Z1427,Z1427⟩,⟨Z2408,(R Z5627 u32 32),Z2408,Z2408⟩,⟨Z3446,(R (R Z6847 u4 4) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u93 Z635 93),Z4667,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1724,(R (R Z5144 u84 84) u102 102),Z1724,Z1724⟩,⟨Z2655,(R Z5703 u100 100),Z2655,Z2655⟩,⟨Z3718,Z7035,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R (R Z5245 u22 22) u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2848,(R Z5823 u114 114),Z2848,Z2848⟩,⟨(R (R Z3983 u22 22) u76 76),Z7286,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4231 u22 22) u114 114),(R Z7755 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z4956 u14 14),Z1182,Z1182⟩,⟨Z2252,Z5469,Z2252,Z2252⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6772 u4 4),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4531 u102 102) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1553,Z1553⟩,⟨(R Z2452 u107 107),(R Z5645 u32 32),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3545,(R Z6874 u4 4),Z3545,Z3545⟩⟩,⟨⟨(R Z702 u94 94),Z4711,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5162 u84 84) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u52 Z2672 52),(R Z5729 u102 102),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3761,Z7103,Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4849 u76 76) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2047,(R (R (R Z5262 u22 22) u102 102) u114 114),Z2047,Z2047⟩,⟨Z2865,Z5852,Z2865,Z2865⟩,⟨(R (R Z4027 u76 76) u114 114),(R Z7413 u28 28),(R (R Z4027 u76 76) u114 114),(R (R Z4027 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,Z7845,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,(R (R Z4989 u14 14) u32 32),Z1232,Z1232⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5588 u32 32) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3256,(R Z6800 u4 4),Z3256,Z3256⟩⟩,⟨⟨Z473,Z4583,Z473,Z473⟩,⟨(R u93 Z1594 93),(R Z5095 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2489,(R Z5670 u100 100),Z2489,Z2489⟩,⟨Z3606,Z6896,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4746 u14 14) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,(R (R Z5182 u84 84) u114 114),Z1879,Z1879⟩,⟨Z2731,(R Z5754 u107 107),Z2731,Z2731⟩,⟨Z3822,Z7158,Z3822,Z3822⟩⟩,⟨⟨(R u52 Z977 52),(R (R Z4875 u76 76) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u57 Z2091 57),(R (R (R Z5279 u22 22) u107 107) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2907,(R Z6014 u4 4),Z2907,Z2907⟩,⟨(R (R Z4070 u14 14) u32 32),(R Z7528 u28 28),(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4124 u22 22) u84 84),(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨Z1118,(R Z4903 u76 76),Z1118,Z1118⟩,⟨Z2173,(R (R Z5300 u22 22) u114 114),Z2173,Z2173⟩,⟨(R u121 Z2956 121),(R Z6727 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4455 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5011 u14 14) u102 102),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R (R Z5611 u32 32) u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z6831 u4 4),Z3382,Z3382⟩⟩,⟨⟨Z550,Z4635,Z550,Z550⟩,⟨(R u65 Z1689 65),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2564 52),(R Z5691 u100 100),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3690,Z6973,Z3690,Z3690⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4776 u22 22) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5220 u22 22),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),(R Z5799 u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3875,Z7244,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4177 u84 84),(R Z7694 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R (R Z5445 u100 100) u107 107),Z2213,Z2213⟩,⟨(R u57 Z3033 57),(R Z6753 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4496 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5041 u14 14),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2427,(R (R Z5632 u32 32) u114 114),Z2427,Z2427⟩,⟨Z3472,(R Z6856 u4 4),Z3472,Z3472⟩⟩,⟨⟨Z679,(R Z4676 u114 114),Z679,Z679⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5149 u84 84),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2659,(R Z5707 u100 100),Z2659,Z2659⟩,⟨Z3733,Z7046,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4835 u32 32) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R Z5827 u114 114),Z2852,Z2852⟩,⟨(R (R Z4003 u76 76) u100 100),(R Z7322 u28 28),(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4246 u22 22),(R Z7765 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4961 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2256,(R Z5482 u114 114),Z2256,Z2256⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6782 u4 4),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4547 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1580 93),(R (R Z5065 u22 22) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2463,(R Z5651 u32 32),Z2463,Z2463⟩,⟨Z3551,Z6884,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),Z4719,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u107 107),(R Z5168 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 Z2676 52),(R Z5736 u102 102),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3776,(R Z7129 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z926,(R (R Z4856 u76 76) u102 102),Z926,Z926⟩,⟨Z2055,(R (R Z5267 u22 22) u102 102),Z2055,Z2055⟩,⟨Z2872,(R Z5856 u114 114),Z2872,Z2872⟩,⟨(R Z4035 u76 76),Z7439,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z4363,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4993 u14 14) u100 100) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5592 u32 32) u100 100) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6805 u4 4),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4595 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1604,(R Z5099 u84 84),Z1604,Z1604⟩,⟨Z2498,(R (R (R Z5674 u100 100) u107 107) u114 114),Z2498,Z2498⟩,⟨Z3612,Z6906,Z3612,Z3612⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1911,(R Z5187 u84 84),Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5759 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3827,(R Z7178 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4881 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2117 121),(R (R Z5283 u22 22) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6258,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨(R (R Z4075 u14 14) u100 100),Z7540,(R (R Z4075 u14 14) u100 100),(R (R Z4075 u14 14) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29424 ok29424)
