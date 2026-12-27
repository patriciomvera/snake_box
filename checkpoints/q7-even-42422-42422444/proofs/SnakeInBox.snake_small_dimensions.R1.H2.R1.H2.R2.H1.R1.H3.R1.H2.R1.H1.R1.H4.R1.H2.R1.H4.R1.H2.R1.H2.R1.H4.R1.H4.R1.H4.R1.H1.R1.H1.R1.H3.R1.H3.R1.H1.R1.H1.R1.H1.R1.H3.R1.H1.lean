import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29524 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950724382748) (lf 909809594007109654) (lf 155653)) (node (lf 10847144912193109417990) (lf 1053947873035026460) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448837) (lf 8412724206189379584058) (lf 5436448837) (lf 5436448837)) (node (lf 132507124990160) (lf 16442884116) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1663115) (lf 125353654517844) (lf 114360350015526) (lf 1663115)) (node (lf 11745452199) (lf 819749695819005996) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1026930672914825288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105533) (lf 1130525563669954602) (lf 2105533) (lf 2105533))) (node (node (lf 810731505810817156) (lf 7379517368183718068248) (lf 999903577189843006) (lf 810731505810817156)) (node (lf 1414164371814629418) (lf 9150485879449511854132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 1053968763756265548) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 666607517547266056) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8855464059666025971736) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 100064014467126) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 8855491117547673960538) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457381) (lf 7453178241490100633620) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1035926879670681652) (lf 111061009776666) (lf 1597587)) (node (lf 1343624) (lf 123151745384476) (lf 1343624) (lf 1343624)) (node (lf 16040714443) (lf 7896107289032050409536) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130514567211335702) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 1080987065200279648) (lf 7231979454286396899370) (lf 1695889)) (node (lf 11216124835161333661712) (lf 864785694911365164) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106505241) (lf 8412724213885960978504) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 16443277380) (lf 3187075) (lf 3187075))) (node (node (lf 117657945956498) (lf 9150422813661565763608) (lf 117657945956498) (lf 117657945956498)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 1053962166686400596) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 9127657480) (lf 3309873) (lf 3309873))) (node (node (lf 87045020344130017658339344) (lf 963864884028997660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503794371) (lf 9150593966940080570422) (lf 15503794371) (lf 15503794371)) (node (lf 131407411962027) (lf 9150621013826612281444) (lf 131407411962027) (lf 131407411962027)) (node (lf 3482023) (lf 93468420816916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 981886979388424199) (lf 765699903489130528) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 981902372551442460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595529) (lf 1080969471202066496) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 137999447097376) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 83567984214040) (lf 107758045659184) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 8634103141776224976940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586587) (lf 1080973870188331080) (lf 6107586587) (lf 6107586587)) (node (lf 3293449) (lf 138001460822078) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 83568521478168) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105565935583414) (lf 9150666023434607001652) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772442819) (lf 1117019159478976596) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 675616913140924428) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 1035926877187244060) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 8412580091001303466042) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 1130491476527284232) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 130851816718356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 109960491597896) (lf 882795691481890852) (lf 9740205143287027277830)) (node (lf 1062952877763674276) (lf 1053967664244621340) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102157552558725185994768402) (lf 1035933475868033088) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 206716307161192) (lf 137999849750566) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 114362765934666) (lf 12013723795)) (node (lf 34638307581975) (lf 837768492375031860) (lf 34638307581975) (lf 34638307581975)) (node (lf 696349) (lf 117656200593484) (lf 696349) (lf 696349)) (node (lf 3227927) (lf 134704133898320) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 8412679151501408124952) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750441906336) (lf 8486367065097252634678) (lf 140750441906336) (lf 140750441906336)) (node (lf 1892455) (lf 9150611998930776129622) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 104463000387596) (lf 3293521) (lf 3293521))) (node (node (lf 10773132750418740527108) (lf 102259682131996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 1053944574500241466) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 1130491476795719692) (lf 131407411994799) (lf 131407411994799)) (node (lf 105562444922908) (lf 720658409657204758) (lf 105562444922908) (lf 105562444922908))))) (node (node (node (node (lf 286739) (lf 94563637493767) (lf 7453205266386399789082) (lf 286739)) (node (lf 12282355879) (lf 109956263641116) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 8855464078357723643962) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130517865612050452) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 1008923973604081750) (lf 8781505954281794551846) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 8855256905078282829868) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 1117002666804412488) (lf 14430134423) (lf 14430134423)) (node (lf 1153058959936815292) (lf 2056240) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 98966248267908) (lf 8264961083723387158552) (lf 107759119564868) (lf 98966248267908)) (node (lf 9224227824150620029098) (lf 1008905279020564532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610177982670) (lf 1117024657037197388) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 7453178234893030866952) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 9150620972045170425880) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1026920777310175286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 8486529217773582450784) (lf 66527500738633) (lf 66527500738633)) (node (lf 3228009) (lf 7010483405318030360596) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 981884783653765174) (lf 855768597501820954) (lf 872488965)) (node (lf 58827831894059) (lf 131948912148508) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 105558754033728) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1130534358420930582) (lf 1859795) (lf 1859795))) (node (node (lf 113261375783050) (lf 1117018061242564708) (lf 909820589123387434) (lf 113261375783050)) (node (lf 3557187603) (lf 94563637755948) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332377) (lf 1008916276150272072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 2007128) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 8855301930079440338968) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 8412697181293080428596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 1026943867054456916) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7453367386077380771848) (lf 3424565) (lf 3424565))) (node (node (lf 123705863905425) (lf 1053936877918584860) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430101699) (lf 9150611981338590085174) (lf 14430101699) (lf 14430101699)) (node (lf 9224444023324234498218) (lf 1053967665586847844) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3252619) (lf 765693306419363860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 1026922976333217803) (lf 10738139168) (lf 13221601413)) (node (lf 1417261) (lf 1080981565829988380) (lf 1417261) (lf 1417261)) (node (lf 132505178546321) (lf 8634040102376557953088) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 137999447425056) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1008889885857382424) (lf 122052099637296) (lf 14027071633)) (node (lf 169328347856916) (lf 8855473077860397006892) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331868874) (lf 123151745450060) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244301) (lf 1103496271069052996) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 1080947480969445400) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 128651317035092) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375425) (lf 693631314334793740) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 837769590141796380) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 9150449853951027707962) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574799) (lf 16845438984) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506559) (lf 882786896731209748) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13490004101) (lf 5637767179) (lf 111061680865316) (lf 13490004101)) (node (lf 1062952877763625100) (lf 1080990361923141660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569923) (lf 109956800544840) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477940) (lf 1130517866820010022) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7748434236364146507923) (lf 6862999526919656341528) (lf 13959364688) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 7379562419573154644020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1080983764853276748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 16442523736) (lf 3490073) (lf 3490073))) (node (node (lf 119857170497674) (lf 9150548914451132366872) (lf 119857170497674) (lf 119857170497674)) (node (lf 1614019) (lf 900819986669961270) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 9150639020528540401750) (lf 16040911075) (lf 16040911075)) (node (lf 3359063) (lf 9396092940) (lf 3359063) (lf 3359063))) (node (node (lf 15369281699) (lf 1026922976333217820) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 137998104920076) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 5637373959) (lf 7453232285785140805654) (lf 5637373959) (lf 5637373959))))) (node (node (node (node (lf 1138821) (lf 1080958476085460999) (lf 747682206444732442) (lf 1138821)) (node (lf 127005875364007) (lf 1026930672914726940) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 8855473085556978401338) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 774698310208405636) (lf 1053962166686400519) (lf 909820588183650346) (lf 774698310208405636)) (node (lf 35737416605713) (lf 837764094328520748) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 8634040106774604464200) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 138002668585008) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 819738703521300504) (lf 999910174259609674) (lf 84023517438318590189256710)) (node (lf 9224227823600260169882) (lf 98964502839348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 1035945568885194836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 7453232278088559411208) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 125357748953282) (lf 100064014532662) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925227) (lf 8634112177562782056544) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 90169885884436) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 1053942377691824182) (lf 7674755346455666966554) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 119852807913500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 1035933474257207360) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 1130496975293464602) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1117024658312331376) (lf 12751192112) (lf 3288473613)) (node (lf 12550840499) (lf 1026915279752036396) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 9150611991234194735176) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 2056296) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 900803493995544600) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 8486511179185817124916) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 123153758814292) (lf 6913024067) (lf 6913024067)) (node (lf 3408183) (lf 8781559980984648679432) (lf 3408183) (lf 3408183))) (node (node (lf 123156108083344) (lf 837768490630152220) (lf 123156108083344) (lf 123156108083344)) (node (lf 117661570236610) (lf 1035927978309894198) (lf 117661570236610) (lf 117661570236610)) (node (lf 16175177963) (lf 9150639029324633423974) (lf 16175177963) (lf 16175177963)) (node (lf 3449251) (lf 882786895388868628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 855771897110446112) (lf 73735)) (node (lf 26941055082509) (lf 1117012562409111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360086160) (lf 8855419045659984740416) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130743) (lf 137999715532836) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1080947480969052184) (lf 111063425695806) (lf 1812111379)) (node (lf 99517816152213) (lf 9150666019036560490540) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 131948912214092) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 1130517869235929162) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 1026904284635758616) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926222913568) (lf 8633913996089433210934) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603336999258325028) (lf 8634058128869695373398) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 720652912099065868) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1008906378532012060) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098123517960) (lf 8412616119798322495546) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 110620845065368920025317422) (lf 1130514566271811592) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83572212531224) (lf 936830093333495828) (lf 83572212531224) (lf 83572212531224)))) (node (node (node (lf 900803498022609028) (lf 125351037075463) (lf 7453340379872779288612) (lf 900803498022609028)) (node (lf 4228259887) (lf 128651317035036) (lf 4228259887) (lf 4228259887)) (node (lf 5973385285) (lf 1026930672914759752) (lf 5973385285) (lf 5973385285)) (node (lf 2056427) (lf 137999850209318) (lf 2056427) (lf 2056427))) (node (node (lf 29139004497941) (lf 8043591147639215128600) (lf 852056) (lf 29139004497941)) (node (lf 855784546461073558) (lf 900818886621462580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418639) (lf 1035951066443415628) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 138004682096744) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 981868290106933272) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 900819989488533558) (lf 1663171) (lf 1663171)) (node (lf 135805726941351) (lf 9150593986731289870426) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244383) (lf 936825695286984716) (lf 3244383) (lf 3244383))) (node (node (lf 12148056197) (lf 102263037575196) (lf 12148056197) (lf 12148056197)) (node (lf 129207314768067) (lf 1080966172667183162) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913457) (lf 1103489670241091596) (lf 62129856913457) (lf 62129856913457)) (node (lf 119856096296988) (lf 909809593067372566) (lf 119856096296988) (lf 119856096296988))))) (node (node (node (node (lf 1204363) (lf 981883684142137396) (lf 765696604954247194) (lf 1204363)) (node (lf 1360036) (lf 109959619084316) (lf 1360036) (lf 1360036)) (node (lf 14966989007) (lf 1053944575842664506) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 1130496975025029142) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 119856096591962) (lf 114360618450986) (lf 647215)) (node (lf 11215908654132681342992) (lf 864785692092792876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 8412697192288196706376) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 16845176880) (lf 17249018049) (lf 17249018049))) (node (node (lf 118207768879251) (lf 7896044216647034552344) (lf 130849266532440) (lf 118207768879251)) (node (lf 12953559221) (lf 1026919677798547508) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 117656200593492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 107761266884616) (lf 3178801) (lf 3178801))) (node (node (lf 53328528777241) (lf 819749693805658140) (lf 53328528777241) (lf 53328528777241)) (node (lf 125357547602052) (lf 981884782781349942) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630361895557480490) (lf 1053965466563592288) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375473) (lf 91269397528596) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 864793392365174842) (lf 738678305724858400) (lf 4630683653)) (node (lf 129204361715875) (lf 128649974677532) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192777) (lf 1008911876090396736) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523817079) (lf 1130525562596212762) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 819738698689249304) (lf 852016) (lf 5435957257)) (node (lf 12282388643) (lf 1116987273641623596) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8855491107652069310536) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 1130514569895690302) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 8633977029991542095896) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691405487) (lf 1026919679543509044) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1117018059967332436) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 98961684070428) (lf 1335331) (lf 1335331)) (node (lf 126458200178882) (lf 864793388137316410) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175177901) (lf 9150666053121420951658) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 1008911878976176192) (lf 1071944679627096096) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 1080987063388209180) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 1008911878103760960) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 1130517866685792292) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 7379472332187444281368) (lf 130854635290686) (lf 10403094675)) (node (lf 1098977826827436180) (lf 7084369478396991160372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794709) (lf 1008923970718318668) (lf 794709) (lf 794709)) (node (lf 3195157) (lf 138002266128458) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 1116976278525345816) (lf 50031738724379) (lf 50031738724379)) (node (lf 140750441922748) (lf 864791189114060854) (lf 140750441922748) (lf 140750441922748)) (node (lf 1099008066820260004) (lf 8634085150467459645526) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 7453250294686092181516) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338083) (lf 1080963973643681820) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912455598217) (lf 963872580610654266) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090799) (lf 137997836812296) (lf 132507192090799) (lf 132507192090799)) (node (lf 98965375057948) (lf 1071938082557460500) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 614411) (lf 119856096297044) (lf 90166933520420) (lf 614411)) (node (lf 7449468971) (lf 810742496564248620) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 109959619117128) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056429) (lf 1130507971483648042) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 9150395792063801491480) (lf 7453367415764194721854) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 8265042163909842763828) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424395685918) (lf 1035953265466703948) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 5682263782215928414216) (lf 3244321) (lf 3244321))) (node (node (lf 1946378253) (lf 9150593950447406153752) (lf 1946378253) (lf 1946378253)) (node (lf 15235375299) (lf 1035927976699068470) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 8634112174264247173210) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 675621313871790100) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 981890277923356700) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662138928) (lf 1130534357749841932) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 125353654517788) (lf 10067050518) (lf 125353654517788) (lf 125353654517788)))))) (node (node (node (node (node (lf 286725) (lf 136348770959388) (lf 82470352125974) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1080969471201902620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 8634085135074296856634) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837136) (lf 16845537300) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155085) (lf 126453166162004) (lf 11140792358) (lf 1155085)) (node (lf 12819226795) (lf 7896026213243641315372) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 1035937872303784008) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007277) (lf 138000118644778) (lf 2007277) (lf 2007277))) (node (node (lf 83572884127876) (lf 819738700165857304) (lf 104460584681534) (lf 83572884127876)) (node (lf 1414164371814629402) (lf 900818889976905780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373654) (lf 1080990361923141708) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 82472499068936) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 9150611964845915668504) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 963870381587464246) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1053962168028708954) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506533) (lf 693635712381304852) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 1116991672963498036) (lf 10335485978) (lf 1597603)) (node (lf 1400875) (lf 125351037075484) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 8043681241621995257920) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 1130517865746268182) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 123154631475296) (lf 7453340383171314171946) (lf 1433739)) (node (lf 1466419) (lf 900814489111822380) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 8486511190180933402696) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 16845979722) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198226) (lf 837753102030815256) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35738356244535) (lf 98964502904884) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668512) (lf 1080983764853276756) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326257) (lf 7453340364479616499720) (lf 3326257) (lf 3326257))) (node (node (lf 87046200935750735069642768) (lf 981879282806915100) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430101705) (lf 8486529194683838267446) (lf 14430101705) (lf 14430101705)) (node (lf 131407411765419) (lf 1035953267077333092) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359091) (lf 7231889370199221420052) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 909815090625511456) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 1008923970718318620) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353743) (lf 1116998268757901376) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 1130507970812559392) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 83568521084952) (lf 111056580591664) (lf 14026940557)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 1117002667207360584) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 1103512763341062206) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 963853888912982040) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935583406) (lf 7084387493895012302902) (lf 105565935583406) (lf 105565935583406)) (node (lf 15772442787) (lf 126452293746772) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 84671790792716) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 1080962874132037660) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 8486367067296275890234) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 1130496974085505032) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408255) (lf 7453340371076686266388) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9731907717) (lf 1026930675532202056) (lf 936838887815643172) (lf 9731907717)) (node (lf 1062944631225090188) (lf 1080989262411497500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 1053947874377547840) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 16845684774) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 8855211858086892765208) (lf 13556711498) (lf 14161207443)) (node (lf 65425170161703) (lf 8412553066105004310580) (lf 65425170161703) (lf 65425170161703)) (node (lf 630813) (lf 1008926169741606988) (lf 630813) (lf 630813)) (node (lf 3277079) (lf 138002668781648) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 8486466127796380549144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8633941017687197483062) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1026938371241181270) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 111060070252556) (lf 3342673) (lf 3342673))) (node (node (lf 10773348923200854310916) (lf 102260219002908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1080966172667117626) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796814) (lf 1130493675819008012) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 5100503047) (lf 6272631657866327261206) (lf 5100503047) (lf 5100503047))))) (node (node (node (node (lf 548883) (lf 94567328809004) (lf 720660608680460314) (lf 548883)) (node (lf 15503581351) (lf 109956800512028) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 9150611983537613340730) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 134700107366420) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 1035945571368353878) (lf 909818390100131878) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 819749698637578284) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 109959619182664) (lf 16577716439) (lf 16577716439)) (node (lf 69826438225983) (lf 138001460478000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 8412535036313332006936) (lf 1071964470836527172) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1026919677798481972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 981902372551442516) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 87970057289736) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1035911485635477528) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1035927976699134006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 8634103170363527299168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342697) (lf 7453205263087864905748) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 1008906381418037302) (lf 8191210137324945391642) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 136347495530524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 981890277923455040) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 1130491477735243802) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1080992560946429959) (lf 936842187961401386) (lf 1187857)) (node (lf 3959873587) (lf 981879282807177260) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 8486529204579442917448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 2056280) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 9150449835259330035736) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 9150566944242804670516) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1035951066443415636) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 882780299661443080) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454617) (lf 1080958476085461020) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843523) (lf 1026920779055136822) (lf 15503843523) (lf 15503843523)) (node (lf 9224444023324234301610) (lf 9150666049822886068324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375481) (lf 765693307493105684) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 1053944574500093959) (lf 10738270240) (lf 11074183301)) (node (lf 26941055131685) (lf 1117010363385823260) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 9150548936441364922432) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 1130534359092019232) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155217544) (lf 1026904284635299864) (lf 6980042800) (lf 936836693155217544)) (node (lf 169328347742228) (lf 9150620983040286703660) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868826) (lf 125351037141068) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 134703328460868) (lf 3293453) (lf 3293453))) (node (node (lf 720660063086346376) (lf 963853888913047576) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 1117024657037197396) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 87970325725196) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 864791188308672540) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 864793391492759610) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 1130507969201946632) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539327) (lf 909808494495481876) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10268844169) (lf 9328820300) (lf 11006574628) (lf 10268844169)) (node (lf 1433647) (lf 1117019159478976540) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 963880277192048712) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477940) (lf 134701315194918) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 7379508360984463310872) (lf 13959495760) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8043645206227906461748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1117012562409111628) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 138004682096728) (lf 3162395) (lf 3162395))) (node (node (lf 119859250946186) (lf 963853891597418520) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 9150666042126304673878) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 7453340366678639755276) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565667) (lf 1035930175722176540) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1026922976333430842) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 16442818572) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 5637373963) (lf 765694403246637078) (lf 5637373963) (lf 5637373963))))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 93468823470106) (lf 1204357)) (node (lf 1035927981531652258) (lf 1035937872303685660) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449862223) (lf 9150620990736868098106) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1130488178931875862) (lf 2023669) (lf 2023669))) (node (node (lf 94567664820362) (lf 1053962168901124186) (lf 936842186350526506) (lf 94567664820362)) (node (lf 62126769446957) (lf 8043618180232095678508) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 8855401035659521736776) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 16845045808) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279848181766) (lf 7084387477402337886232) (lf 1071967769371279434) (lf 84023517546408279848181766)) (node (lf 12953559227) (lf 963869282075836468) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018337) (lf 1053959967663112276) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 7453250292487068925960) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1080947481909264408) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 9150548930943806783542) (lf 109964384813188) (lf 109964384813188)) (node (lf 61030076604459) (lf 8855473106447699329120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 7231862348601457147924) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483134469) (lf 1080963975456096310) (lf 909811793030365210) (lf 2483134469)) (node (lf 129204361732267) (lf 123151745450012) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395977) (lf 105561572606016) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 16845586458) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 136348771008632) (lf 13556596784) (lf 5435957261)) (node (lf 12148170915) (lf 1035922479140995116) (lf 12148170915) (lf 12148170915)) (node (lf 53332287234073) (lf 1026930674659786824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 16443621486) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233367) (lf 7896107267041817853976) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 8486529193584326639668) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 1035953265466703956) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 74773770731528) (lf 3424567) (lf 3424567))) (node (node (lf 123158188531864) (lf 864790088797028380) (lf 123158188531864) (lf 123158188531864)) (node (lf 126457663258818) (lf 1053942376819408950) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906726117) (lf 9150666050922397696102) (lf 15906726117) (lf 15906726117)) (node (lf 3473785) (lf 81369766428692) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 102263910547514) (lf 8781505950983259668512) (lf 188423)) (node (lf 1351106279510458404) (lf 119855223881756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8855446076609906933904) (lf 981890280339488832) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781975) (lf 16845668388) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 1116976278524887064) (lf 114361960628286) (lf 5570207763)) (node (lf 103915996881045) (lf 1080958477025542188) (lf 103915996881045) (lf 103915996881045)) (node (lf 745557) (lf 136347495596108) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 134703731114058) (lf 3260687) (lf 3260687))) (node (node (lf 87971199107208) (lf 1035911484024717336) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691421857) (lf 8855274924974350483510) (lf 106115691421857) (lf 106115691421857)) (node (lf 1603338648727093284) (lf 9150566962934502342742) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 7453223273088327909388) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 1026920777309929500) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 8855337977568157040698) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332299202606) (lf 1103496267042521096) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1026904287253135384) (lf 999880487445659668) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 106507) (lf 131950724382796) (lf 8781505953182282924068) (lf 106507)) (node (lf 7449485359) (lf 1117024657037197340) (lf 7449485359) (lf 7449485359)) (node (lf 5973385237) (lf 1035937872303718472) (lf 5973385237) (lf 5973385237)) (node (lf 2056411) (lf 1130534359494672422) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 8412526029114077249560) (lf 15972810840) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 900818887158333492) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418591) (lf 1080987063388209228) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293467) (lf 5682227753418909384712) (lf 3293467) (lf 3293467))) (node (node (lf 2214830107) (lf 8412724187497681911832) (lf 2214830107) (lf 2214830107)) (node (lf 1728707) (lf 100061195894838) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1008926171754922074) (lf 16040911015) (lf 16040911015)) (node (lf 3277151) (lf 76972793987084) (lf 3277151) (lf 3277151))) (node (node (lf 15369412773) (lf 105558217064476) (lf 15369412773) (lf 15369412773)) (node (lf 981897982089117834) (lf 102263037788218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856716849) (lf 1130514566540247052) (lf 62129856716849) (lf 62129856716849)) (node (lf 123154631229468) (lf 82469278056470) (lf 123154631229468) (lf 123154631229468))))) (node (node (node (node (lf 1335435) (lf 1026919677798285319) (lf 909811792090628122) (lf 1335435)) (node (lf 11141415048) (lf 5637767196) (lf 11141415048) (lf 11141415048)) (node (lf 16040730831) (lf 9150666026733141884986) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 137998776008726) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 1026943867054456839) (lf 11409227818) (lf 81605370723245044590002182)) (node (lf 11216124835161333678124) (lf 8412580083304722071596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769431) (lf 8486484168583169130568) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952545) (lf 138004682096688) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782161559) (lf 8264979098121896673304) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 1035926877187506228) (lf 12953559213) (lf 12953559213)) (node (lf 123710025113761) (lf 1008926169741606996) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 111059801817096) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293661) (lf 900814488306286620) (lf 53330676293661) (lf 53330676293661)) (node (lf 125357748953220) (lf 8412724203990356328502) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407546245347) (lf 9150666047623862812768) (lf 131407546245347) (lf 131407546245347)) (node (lf 3408241) (lf 7453232284685629177876) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 900822189384204346) (lf 7453232291282698944544) (lf 4630814725)) (node (lf 129205167055019) (lf 131948912214044) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901283135817486237712) (lf 1026926274868314176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 137999044902938) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 837753097467166744) (lf 15972810800) (lf 3288604689)) (node (lf 12282388627) (lf 94566456393772) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 9150639012831959007304) (lf 6376087627) (lf 6376087627)) (node (lf 3178761) (lf 1130517868430622782) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 8855337958876459368472) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 8855473082258443518004) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772475619) (lf 125352782102612) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 666609716570521612) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 981883680853491740) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 864793388674187322) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1117021358905032810) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 114359142055956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 1053947875249963072) (lf 7231889378995314442276) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 1117015860944044060) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 8634103152771341254720) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 774702704428941336) (lf 111063828348996) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8043600170231632674868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794701) (lf 1026938369496236108) (lf 794701) (lf 794701)) (node (lf 3277077) (lf 1130534361910591562) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 83571340115992) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151776) (lf 864791189650931766) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099004218327990436) (lf 8855446079352376918102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 765688908372852748) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275619) (lf 1116992771199516700) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699776136) (lf 981886979388571706) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192058063) (lf 134699302060040) (lf 132507192058063) (lf 132507192058063)) (node (lf 100064886702108) (lf 7453178242589612261398) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 1155211) (lf 123154631229524) (lf 7453250308979743342630) (lf 1155211)) (node (lf 4228243495) (lf 7896017206044386557996) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 963880277192114248) (lf 1761367) (lf 1761367)) (node (lf 2056381) (lf 1130514568553513002) (lf 2056381) (lf 2056381))) (node (node (lf 83418980732527781374738436) (lf 810731504266543128) (lf 882809986475393086) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8412616116499787612212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 1080989262411497548) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 5903624711100845686792) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 1008889887871205400) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1053942375476985910) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 8855473103149164445786) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 84672327663636) (lf 3375461) (lf 3375461))) (node (node (lf 10846928735012479320070) (lf 1008911876090232860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 8634058113476532584506) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 1130488178797658132) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 126453166161948) (lf 10067181590) (lf 126453166161948) (lf 126453166161948)))))) (node (node (node (node (node (lf 548869) (lf 9329164316) (lf 87971265249306) (lf 548869)) (node (lf 12282290339) (lf 1116998268757737500) (lf 12282290339) (lf 12282290339)) (node (lf 5167947789) (lf 8486529196882861523002) (lf 5167947789) (lf 5167947789)) (node (lf 140753663541456) (lf 1103489670777962516) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 42334217805837) (lf 136348770959444) (lf 7231979452087373643814) (lf 42334217805837)) (node (lf 16040452267) (lf 8412535047308448284716) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315822102) (lf 1053952271081701448) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2007229) (lf 1130534359763107882) (lf 2007229) (lf 2007229))) (node (node (lf 98966248267922) (lf 819738700702728216) (lf 8781650082664010203198) (lf 98966248267922)) (node (lf 1414162721943142426) (lf 98961684267060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373646) (lf 1117019159478976588) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 7453160220494521352200) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 1026904286380720152) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 981884780365381686) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 1080983765792981082) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539301) (lf 693635713455046676) (lf 3539301) (lf 3539301)))) (node (node (node (lf 873787397950750852) (lf 837769595577647158) (lf 10335617050) (lf 873787397950750852)) (node (lf 58827026571307) (lf 126450682920988) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958095) (lf 8265042170506912530496) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 137998776336406) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1080989262411497479) (lf 855777393594843178) (lf 1695883)) (node (lf 3691421747) (lf 7896107278036934131756) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 8855446071655795523656) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 16443375696) (lf 3227907) (lf 3227907))) (node (node (lf 117659959230615) (lf 864774696976515096) (lf 117659959230615) (lf 117659959230615)) (node (lf 69823350956091) (lf 8412679166894570913844) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564843680) (lf 1117012562409111636) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 855758701897170952) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 1026915279751708700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843529) (lf 8634103147273783115830) (lf 15503843529) (lf 15503843529)) (node (lf 129207851638955) (lf 8855491123045232099428) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391859) (lf 7453250299084138692628) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1008908580441292858) (lf 104464342564896) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1026938369496236060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 105561572671552) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 1103489671583268896) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 963853888912588824) (lf 114355115524144) (lf 10805715081)) (node (lf 29140480991253) (lf 9150611975841031946284) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 117653516222540) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 1130534361105285182) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 981868287690899480) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 837769591349788726) (lf 105565935550638) (lf 105565935550638)) (node (lf 8634112179769926238370) (lf 1080992560946430036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309887) (lf 7010456379322219577356) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 1116991671687872540) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 8633941019886220738618) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 137997836484616) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441023) (lf 855765298966937620) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10268778629) (lf 1053952273296474184) (lf 90165859450916) (lf 10268778629)) (node (lf 1062952877763674252) (lf 1117018059967332380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134467) (lf 9150666030031676768320) (lf 14430134467) (lf 14430134467)) (node (lf 206716307046488) (lf 1130507971215212582) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013756563) (lf 9150359763266782461976) (lf 13556842570) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 8855274923874838855732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839366270349736509468) (lf 1026940568519524428) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3293463) (lf 1103512764549021776) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 8634040080386325397528) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 9150621006130030886998) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3277139) (lf 114358605185036) (lf 3277139) (lf 3277139))) (node (node (lf 11611185315) (lf 981886979388424220) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 102263037722682) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 1130494775330652172) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 5100503051) (lf 738672805482364950) (lf 5100503051) (lf 5100503051))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 7453223280784909303834) (lf 548899)) (node (lf 15503646887) (lf 963880277192015900) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1026922978078392378) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 137998642249748) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 117657073336406) (lf 91266445148198) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 7084387488397454164012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14967038103) (lf 8265105225299742343240) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563640414) (lf 138002265882672) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 8633895965198249279512) (lf 936859780147445834) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 1035926877187440692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338137) (lf 1008923970718318676) (lf 6510338137) (lf 6510338137)) (node (lf 3195179) (lf 7453205256490795139080) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 8855491081263790243864) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1053942375477051446) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 8855464099248444571744) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391851) (lf 720657310145576980) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 1026920777309929479) (lf 855768598575562778) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8456339484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 1008911876090331200) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 1130493676758532122) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1117021359777448042) (lf 999892582073565226) (lf 1140957193)) (node (lf 3691405347) (lf 94566456328236) (lf 3691405347) (lf 3691405347)) (node (lf 48933972287513) (lf 8634103157169387765832) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 16846143582) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 864774699795087384) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956079) (lf 981883683269722164) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 1080987063388209236) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7674755336560062316552) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454609) (lf 94566456066076) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503909059) (lf 8855473083357955145782) (lf 15503909059) (lf 15503909059)) (node (lf 9224435015574619766954) (lf 1080989263351119972) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3408249) (lf 8781415872393642328084) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 1053944576715079738) (lf 7453340377673756033056) (lf 13221666949)) (node (lf 26941055131661) (lf 1035947767908483100) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670280) (lf 8412697187890150195264) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130791) (lf 1130494776941264932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1035911484024258584) (lf 130849266401328) (lf 1204243)) (node (lf 103915996995749) (lf 8855491092258906521644) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967331803290) (lf 126450682986572) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 134703328591940) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 981868287690965016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 8412553067204515938358) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727339076) (lf 131949851967572) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440961) (lf 7010483400919983849484) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 100060658843676) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 900822185156345914) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 1103489669972656136) (lf 69826438324303) (lf 69826438324303)) (node (lf 83572212072472) (lf 8781559987581718446100) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 13490069641) (lf 117657073008716) (lf 11006705700) (lf 13490069641)) (node (lf 3288719403) (lf 126452293746716) (lf 3288719403) (lf 3288719403)) (node (lf 5704933445) (lf 981894675969966152) (lf 5704933445) (lf 5704933445)) (node (lf 16712122612) (lf 137999850078246) (lf 16712122612) (lf 16712122612))) (node (node (lf 29138736029715) (lf 810731501447970840) (lf 130855843250256) (lf 29138736029715)) (node (lf 11437512784544503480342) (lf 8412580087702768582708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701911) (lf 119855223881804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 981886983751221386) (lf 8634058094784834912280) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 1080981566769725526) (lf 15504007335) (lf 15504007335)) (node (lf 3178845) (lf 855760900920426508) (lf 3178845) (lf 3178845))) (node (node (lf 12148121765) (lf 1053944574500093980) (lf 12148121765) (lf 12148121765)) (node (lf 129206509461699) (lf 1035930175722389562) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974385) (lf 16845471756) (lf 1974385) (lf 1974385)) (node (lf 9328820252) (lf 7453250300183650320406) (lf 9328820252) (lf 9328820252))))) (node (node (node (node (lf 1335429) (lf 94567329153068) (lf 7010528444612839030810) (lf 1335429)) (node (lf 11208532105) (lf 1080973869248479260) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1035930177333149754) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 1130491477466808342) (lf 2056437) (lf 2056437))) (node (node (lf 94567463469188) (lf 1080983766665396314) (lf 93464394334250) (lf 94567463469188)) (node (lf 62125695672337) (lf 8264979109117012951084) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 9150548940839411433544) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018097) (lf 138003608223792) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546408279781031942) (lf 7379535382582227583000) (lf 114356189331536) (lf 84023517546408279781031942)) (node (lf 12685107381) (lf 981883680853753908) (lf 12685107381) (lf 12685107381)) (node (lf 6510288929) (lf 1080981565829988436) (lf 6510288929) (lf 6510288929)) (node (lf 3391789) (lf 909801896485978120) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749209) (lf 1116976278928293912) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026930679425286276) (lf 963870384271835190) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098570) (lf 9150621011627589025888) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 738671708655091732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 100064887291958) (lf 84669375381530) (lf 4630618117)) (node (lf 129204227498147) (lf 125351037141020) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843418185) (lf 963875879145603136) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007221) (lf 1130514567479771162) (lf 2007221) (lf 2007221))) (node (node (lf 2214731785) (lf 774702701744455704) (lf 13959299120) (lf 2214731785)) (node (lf 12148170899) (lf 1053936877918912556) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 8855473093253559795784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 16846274670) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 8265042148516679974936) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 8855464075059188760628) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772459235) (lf 1053967664244621396) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 81373255860236) (lf 3522871) (lf 3522871))) (node (node (lf 123158188531856) (lf 900818886352863260) (lf 123158188531856) (lf 123158188531856)) (node (lf 126458200129730) (lf 9150666024534118629430) (lf 126458200129730) (lf 126458200129730)) (node (lf 15906726061) (lf 1080990362862747750) (lf 15906726061) (lf 15906726061)) (node (lf 3506553) (lf 81370840170516) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 105562445086784) (lf 882793493800976416) (lf 319495)) (node (lf 103915460059301) (lf 1026943867054456860) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898621072) (lf 8412724209487914467392) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577781943) (lf 1130507971080994852) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 83571339657240) (lf 12751405118) (lf 1812127763)) (node (lf 1098981675319574692) (lf 1116987274044571692) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 745549) (lf 8456405068) (lf 745549) (lf 745549)) (node (lf 3293455) (lf 138002265997386) (lf 3293455) (lf 3293455))) (node (node (lf 87971199090824) (lf 1053925882802634776) (lf 87971199090824) (lf 87971199090824)) (node (lf 141300197744801) (lf 9150422830154240180278) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 981902374967394390) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 738667310608580620) (lf 3342661) (lf 3342661))) (node (node (lf 8338730055520019054755) (lf 1035927976698888220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 9150485882748046737466) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090855) (lf 1130517864806744072) (lf 132507192090855) (lf 132507192090855)) (node (lf 1053925885017407512) (lf 81370840498196) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 221195) (lf 136348770959436) (lf 909817290588504100) (lf 221195)) (node (lf 3154468903) (lf 131949851967516) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1080973869248512072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 138000118186026) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029701) (lf 8486313005409049673752) (lf 130856782774366) (lf 29138736029701)) (node (lf 1107989974220161174) (lf 7896107282434980642868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105784551419033653416149022) (lf 1117015860944044108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 5903588682303826657288) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 8486511163792654336024) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 981884780365316150) (lf 1859779) (lf 1859779)) (node (lf 16577781927) (lf 8634103167064992415834) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 105558753935388) (lf 15369281669) (lf 15369281669)) (node (lf 1053955576127045770) (lf 8412679170193105797178) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 1130517865075179532) (lf 62129454063665) (lf 62129454063665)) (node (lf 125351036682247) (lf 104463671476246) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 1597579) (lf 1026919677798285323) (lf 84668301312026) (lf 1597579)) (node (lf 11141415048) (lf 117653516156956) (lf 11141415048) (lf 11141415048)) (node (lf 1695947) (lf 1116994970625966138) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 16845553686) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1026943867054456843) (lf 11409358890) (lf 1187979)) (node (lf 11216124826914795126800) (lf 8855301941074556616748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348761) (lf 8855419050058031251528) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952513) (lf 16443228222) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782145171) (lf 8412553050711841521688) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1053941275965423668) (lf 12685058221) (lf 12685058221)) (node (lf 141302345375905) (lf 1026940568519524436) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 114358336749576) (lf 3244337) (lf 3244337))) (node (node (lf 35736342700049) (lf 94563100622876) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893181635) (lf 8486511180285328752694) (lf 13893181635) (lf 13893181635)) (node (lf 130307900334283) (lf 1117015861346893920) (lf 130307900334283) (lf 130307900334283)) (node (lf 3441009) (lf 747678907909849108) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 102259682131975) (lf 747685504979615776) (lf 9463472261)) (node (lf 129205167022243) (lf 136347495596060) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901350691461298454544) (lf 1035933474257272896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 1130534358689366042) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 864774695634042904) (lf 882809985133166640) (lf 5436219409)) (node (lf 12550824099) (lf 9150548925446248644652) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 1053952272424058952) (lf 6376087579) (lf 6376087579)) (node (lf 3211529) (lf 138001460691006) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 9150485864056349065240) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911309487) (lf 9150620987438333214772) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 1053968763756265556) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 6051207673089068548108) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 1008905279020367900) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 8043645209526441345082) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994218402152620) (lf 1117024657439916144) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3416479) (lf 9932832788) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 1080969473014235200) (lf 7674611236765148987428) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 123153758814236) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8855464081656258527296) (lf 5839151171) (lf 5839151171)) (node (lf 66528440295513) (lf 1130534359360454692) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 114362363281476) (lf 14161191059)) (node (lf 1098981675319459988) (lf 7084387492795500675124) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794653) (lf 1035945568885194828) (lf 794653) (lf 794653)) (node (lf 3162391) (lf 134704133767248) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 8043744270026546003992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231151776) (lf 8043645207327418089526) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9003074083391570215076) (lf 9150593984532266614870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 909804095509233676) (lf 3342667) (lf 3342667))) (node (node (lf 55528894341157) (lf 100064014286876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1008908577555447866) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1130484879725854732) (lf 132507192058031) (lf 132507192058031)) (node (lf 102258473926663) (lf 693636811892932630) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 1269899) (lf 125351037140999) (lf 909818389160394790) (lf 1269899)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 981894675970031688) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 1130517867088445482) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190675) (lf 6863008534118911098904) (lf 7674755366246876266558) (lf 99516071190675)) (node (lf 1531963) (lf 8486403092794760036404) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 1117018059967332428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 81372987424776) (lf 3195173) (lf 3195173))) (node (node (lf 2214830101) (lf 8486529178191163850776) (lf 2214830101) (lf 2214830101)) (node (lf 42336097181763) (lf 1080963973643862070) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273498697) (lf 9150621008329054142554) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 7010456383720266088468) (lf 3391845) (lf 3391845))) (node (node (lf 10847144907794593103878) (lf 1026926274868150300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 8855419042361449857082) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837136) (lf 1130491477332590612) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 128652189450268) (lf 7453340372176197894166) (lf 128652189450268) (lf 128652189450268)))))) (node (node (node (node (node (lf 286727) (lf 94567328743468) (lf 7010483408616565243930) (lf 286727)) (node (lf 15503515811) (lf 105561572507676) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 8634103149472806371386) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 1103496267847827476) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 80999653353768227677749252) (lf 9329164372) (lf 7453340380972290916390) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8633895976193365557292) (lf 12819226791) (lf 12819226791)) (node (lf 14967038163) (lf 1080973869248577608) (lf 14967038163) (lf 14967038163)) (node (lf 1941693) (lf 2007088) (lf 1941693) (lf 1941693))) (node (node (lf 98966046916740) (lf 7896026202248525037592) (lf 936856480538820676) (lf 98966046916740)) (node (lf 103916399648923) (lf 981883680853688372) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160269340878) (lf 126452293746764) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 5903651732698609958920) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 8855473066865280729112) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1008906378532257846) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 1117012562812010586) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457383) (lf 87970862596116) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 864791193341919286) (lf 7453340374375221149722) (lf 1089541)) (node (lf 58827831877675) (lf 128649974611996) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 900825487046672448) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1130525562327777302) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 8781505956480817807402) (lf 1695919)) (node (lf 3959857203) (lf 900814491930394668) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 9150593976835685220424) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 16846028880) (lf 3252619) (lf 3252619))) (node (node (lf 117659959222418) (lf 7896071238244798824472) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356211759) (lf 8855401024664405458996) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589553824) (lf 119855223881812) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391797) (lf 8781505937789120135176) (lf 3391797) (lf 3391797))) (node (node (lf 106113677861009) (lf 1035922479140667420) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503909065) (lf 8855464076158700388406) (lf 15503909065) (lf 15503909065)) (node (lf 9224444023324234498250) (lf 9150639028225121796196) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539315) (lf 7674611227969055965204) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074117765) (lf 1026922976333217799) (lf 111061412429856) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1053959967663112220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085524113) (lf 8412679173491640680512) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 1130514567882424352) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 981868287690506264) (lf 114356189265968) (lf 14026940553)) (node (lf 169328347856932) (lf 1026915281496997932) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 119852807913548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 1103492972534120516) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 1035911484024651800) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015844192430) (lf 837769591886659638) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 1117021358502264916) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 98964502642716) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 8855301948771138011194) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897103) (lf 16442785800) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473791) (lf 855765300040679444) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110511187370117) (lf 5637767175) (lf 104464611000356) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 125352782102556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1116998269160849472) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477940) (lf 1130514568285077542) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161240211) (lf 774702707247513624) (lf 130855440597066) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 837768495193604148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1035947767908483148) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 1130534362313244752) (lf 3326231) (lf 3326231))) (node (node (lf 102264984453258) (lf 8855401009271242670104) (lf 102264984453258) (lf 102264984453258)) (node (lf 5570601027) (lf 864791192469504054) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 1035945570495938646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 9395961868) (lf 3391829) (lf 3391829))) (node (node (lf 12148056227) (lf 1008908577555300380) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 963872580610719802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913600174) (lf 1130496974353940492) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 9328754716) (lf 738672808166719510) (lf 9328754716) (lf 9328754716))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936880133685292) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 981894675969933340) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 8634112156672061128762) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1103512760522489876) (lf 679987) (lf 679987))) (node (node (lf 79174300680324) (lf 1008926172627337306) (lf 882798990016774186) (lf 79174300680324)) (node (lf 62125695688749) (lf 837764093791649836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 8412679177889687191624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 134704133701680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 9150404799263056248856) (lf 8781587038866296668234) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 1053941275965358132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338081) (lf 1026938369496236116) (lf 6510338081) (lf 6510338081)) (node (lf 3244331) (lf 7453223270889304653832) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 1053925884144992280) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 1116992771199762486) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044872) (lf 1026943868799320160) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3441003) (lf 738671705970737172) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 1026920777309929483) (lf 8781505947684724785178) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 117653516222492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843434569) (lf 1026926274868248640) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056518695862450) (lf 1130494776270176282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 128652189614186) (lf 93465468403754) (lf 2214731789)) (node (lf 12282405043) (lf 963864884029325356) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865689) (lf 8855464086054305038408) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326211) (lf 2007144) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 900803493458673688) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956063) (lf 8412724202890844700724) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 1117015860944044116) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 909801898499457032) (lf 3359031) (lf 3359031))) (node (node (lf 105563922038928) (lf 819754091852234780) (lf 105563922038928) (lf 105563922038928)) (node (lf 15503909071) (lf 9150620988537844842550) (lf 15503909071) (lf 15503909071)) (node (lf 9224444022773874507946) (lf 1117018060370149476) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3424633) (lf 9932505108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 1080966174479351866) (lf 855771896036704288) (lf 13221798021)) (node (lf 24741897609229) (lf 1053962166686400540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 8634058116775067467840) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130775) (lf 1130496975964553252) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1053925882802176024) (lf 107764890763326) (lf 1543675923)) (node (lf 103915996995733) (lf 1053936879261270060) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126020317460381850) (lf 128649974677580) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 1130534361507938372) (lf 3211535) (lf 3211535))) (node (node (lf 87971199107220) (lf 1008889885857841176) (lf 87971199107220) (lf 87971199107220)) (node (lf 175926223028256) (lf 8486340043499488362550) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603338648727339044) (lf 136347898544212) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 7453205258689818394636) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 100061195714588) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 900822185693216826) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324271) (lf 1103492968507588616) (lf 69826438324271) (lf 69826438324271)) (node (lf 810731505138958360) (lf 936830092259754004) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 13490135177) (lf 119856096297036) (lf 7231979450987862016036) (lf 13490135177)) (node (lf 3288719399) (lf 1117021358502264860) (lf 3288719399) (lf 3288719399)) (node (lf 5704933397) (lf 1008916274136842312) (lf 5704933397) (lf 5704933397)) (node (lf 17181909236) (lf 1130525563401519142) (lf 17181909236) (lf 17181909236))) (node (node (lf 29139004465171) (lf 7896017195049270280216) (lf 14898937944) (lf 29139004465171)) (node (lf 105015642742935) (lf 9150449850652492824628) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1026943867054456908) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 134706147213416) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 9150566928849641881624) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 1117010363788755030) (lf 16577847527) (lf 16577847527)) (node (lf 3211615) (lf 855760901994168332) (lf 3211615) (lf 3211615))) (node (node (lf 15369347237) (lf 1080966172666970140) (lf 15369347237) (lf 15369347237)) (node (lf 129207314800843) (lf 1053944574500307002) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856913489) (lf 1130507969470382092) (lf 62129856913489) (lf 62129856913489)) (node (lf 117657073008668) (lf 765694405930991638) (lf 117657073008668) (lf 117657073008668))))) (node (node (node (node (lf 1597573) (lf 98965375320116) (lf 7453250302382673575962) (lf 1597573)) (node (lf 11141415048) (lf 1117002666804314140) (lf 11141415048) (lf 11141415048)) (node (lf 1712335) (lf 8855491099955487916090) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 1130494776001740822) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1117012563684425818) (lf 111062083518506) (lf 647199)) (node (lf 62126769446929) (lf 837764097147093036) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 963880279876485192) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018081) (lf 16442523696) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 837753099212242968) (lf 1071971067906162768) (lf 100615582834835)) (node (lf 12685107373) (lf 1008905279020630068) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 1117010363385823316) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 104462731952136) (lf 3440941) (lf 3440941))) (node (node (lf 35736342732825) (lf 810742494416699420) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026930679425286276) (lf 9150566945342316298294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098538) (lf 1035951068054077536) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 738671709728833556) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 864793387331960839) (lf 1071941381092212762) (lf 2483200005)) (node (lf 129205167038635) (lf 126450682986524) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 981890277923520576) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 1130517866014703642) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 810731499300290584) (lf 720944) (lf 3288473609)) (node (lf 12550856883) (lf 1080958476085788716) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 9150620998433449492552) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 1130511271360757822) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 8412616101106624823320) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 9150611980239078457396) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 1080989262411497556) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453030032) (lf 98961147199516) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 126458200178888) (lf 1116992771602710582) (lf 126458200178888) (lf 126458200178888)) (node (lf 16175177957) (lf 1117019159881777254) (lf 16175177957) (lf 16175177957)) (node (lf 3539321) (lf 104463537258516) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 981890281211904064) (lf 909815091565248544) (lf 1122313)) (node (lf 95119232770189) (lf 1035951066443415580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8634085138372831739968) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1130514568150859812) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 6641602569237720039448) (lf 12751536190) (lf 10134659219)) (node (lf 1098981675319574676) (lf 6863008549512073887796) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 745501) (lf 981902372551442508) (lf 745501) (lf 745501)) (node (lf 3178773) (lf 1130525565817438282) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080947480969510936) (lf 1269787) (lf 1269787)) (node (lf 106115624304800) (lf 837769594705231926) (lf 106115624304800) (lf 106115624304800)) (node (lf 1099008066820260036) (lf 8412724221582542372950) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490121) (lf 7453232280287582666764) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 1053942375476805660) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 102260219150394) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090831) (lf 134699301928968) (lf 132507192090831) (lf 132507192090831)) (node (lf 94567328481308) (lf 1071938082557329428) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 352267) (lf 117657073008724) (lf 999889283538681892) (lf 352267)) (node (lf 4228243499) (lf 136347898544156) (lf 4228243499) (lf 4228243499)) (node (lf 5704818709) (lf 1117002666804346952) (lf 5704818709) (lf 5704818709)) (node (lf 2105595) (lf 16845717546) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 15972810856) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 8043681235024925491252) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658228184424664121374) (lf 123153758814284) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 7453115184498247565320) (lf 3211553) (lf 3211553))) (node (node (lf 1946378261) (lf 8634085116382599184408) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 1026920777310109750) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1026940570264436826) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342687) (lf 82473304375316) (lf 3342687) (lf 3342687))) (node (node (lf 8412526040113556504708) (lf 963875879145439260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173398212746) (lf 8855401027962940342330) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662138960) (lf 1130525561656688652) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 125351036682251) (lf 111060741341206) (lf 125351036682251) (lf 125351036682251))))) (node (node (node (node (lf 1335443) (lf 1026919680415924276) (lf 104463939911706) (lf 1335443)) (node (lf 1360008) (lf 119852807847964) (lf 1360008) (lf 1360008)) (node (lf 14966972619) (lf 900825484228100160) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1130507970141470742) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1053965467436007520) (lf 130853293113386) (lf 1433745)) (node (lf 11216124835161333678096) (lf 9150449846254446313516) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 981894678385999944) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 16845881406) (lf 17248821441) (lf 17248821441))) (node (node (lf 100065759912082) (lf 8633913979596758794264) (lf 100065759912082) (lf 100065759912082)) (node (lf 864795044787683500) (lf 1080962874132299828) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140752589668560) (lf 1035947767908483156) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260721) (lf 9127526408) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293657) (lf 94563637493788) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430052547) (lf 8634085132875273601078) (lf 14430052547) (lf 14430052547)) (node (lf 130307900137643) (lf 8855473108646722584676) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457393) (lf 765693303735009300) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 102263910203450) (lf 7453250305681208459296) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 8456405020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573321) (lf 1053947873035190336) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1130496975696117792) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 900803493189877784) (lf 909831583300042800) (lf 9731940489)) (node (lf 12550824083) (lf 981879285223211052) (lf 12550824083) (lf 12550824083)) (node (lf 6107586635) (lf 9150666034429723279432) (lf 6107586635) (lf 6107586635)) (node (lf 3227913) (lf 1130525565012131902) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454868) (lf 900803496814116888) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864796144299327662) (lf 1035926878798266420) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007331) (lf 1080990361923141716) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 6272568601973985820684) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 1026919677798285340) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 8265006138411358617658) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1130485978969063432) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 9932963860) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143286557491204) (lf 105562445430848) (lf 765702102512386084) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 1035953265466703900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151123) (lf 1026926276613275712) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264484952) (lf 1130496976098770982) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 13154189380) (lf 10403111059)) (node (lf 1499191) (lf 7379535397975390371892) (lf 1499191) (lf 1499191)) (node (lf 696397) (lf 1080981565829988428) (lf 696397) (lf 696397)) (node (lf 3211543) (lf 1130525566220091472) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 8265105198911463276568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441922720) (lf 8412580088802280210486) (lf 140750441922720) (lf 140750441922720)) (node (lf 1099008066820014244) (lf 1008923972731666518) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 76971719917580) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 864793387331960860) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 1026922976333365306) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411994831) (lf 1130488178260787212) (lf 131407411994831) (lf 131407411994831)) (node (lf 102263909990428) (lf 87970996813846) (lf 102263909990428) (lf 102263909990428)))) (node (node (node (lf 1400971) (lf 125351037141003) (lf 111061815083046) (lf 1400971)) (node (lf 7449600047) (lf 7084369473998944649260) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856315822162) (lf 1008916274136907848) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105581) (lf 138000118513706) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190661) (lf 7084369463003828371480) (lf 909831584239665214) (lf 99516071190661)) (node (lf 34638576050203) (lf 8855337974269622157364) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 125352782102604) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 7453151213295266594824) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 8634103130781108699160) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 1116992771199696950) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642343) (lf 1035947769519194202) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424613) (lf 7231817312605183361044) (lf 3424613) (lf 3424613))) (node (node (lf 10847144912192639614982) (lf 1035933474257109020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 981886981804605498) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663541484) (lf 134700106907668) (lf 140753663541484) (lf 140753663541484)) (node (lf 131948911755271) (lf 855766398478565398) (lf 131948911755271) (lf 131948911755271)))))))
set_option maxRecDepth 524288 in
private def p29524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc124824b049a17442f985f1052a224471a8e671dae062c02a8ded0826479a6eacdd50e09224633986710b2637dc716805524662242716c4111bee01dc8e48e2d0d4e1c146f68e709c5b01ec368809b031638b43c98e369bef37dc72d8edf115701ec3c9c04724611746406816d04e6395c20885930ba21e4c3538705115639bc91ac0551bd922ae33c86770bfe19cc33888ab1b0237b4919c4c51c5d395e126824b049201dc40686710ce645bc0b682731be638d47338e571dae01546f680470826062c38286a70da2026c05e8ed100f648c6061808ca45f02041fb51c980ee37946ef8df7239237b2916c6cd0f721b12915c6750ce230542e18c0ea40f020420a83f6a3931c140c586a71dc71b4404d4e998d5a0a726f6c1bf03f902461248090959b19ec33b86750c4e186c17b836106812b262b18e98902b19cc3388411101f45bc746416d80fa05b2406c4230ce61c862468508800f3ad433a82870e42481c915800706860d1c177820d1d1219dc33d83610ce637b4126880d2276478c709480d8cf219dc301880d0be617c4771480d8ce22b249168acc800f3ad49158721240e47c4143867523920d0c1a382ef041a3a246f683490ce609340038407081a104c40680a9019206b42828ede901b19c440a880f0b962032916c5cb15a54726143867b0cee19d48e4400780ee09340588006a4571c8490391f11ced48a602c8001021d489e04382990d8e48763dd871aa43702048f6c415015138e63d486e09c4f1b846eac7a90da11c86143921d23da01ec90d8eb50cea0d0c1a380a906920bbc8f1922304923752356c6ad0e4137566ea84231c27389c71c818f1c25389e0c3818b1c4d37567449225080e001c20b82151ba9001e13986730ce20a648ee8719000e014c3508e190e1645bc11685931c41489603a80771c61375605e80b71ba9488e023922180f602428f6c28700f6486c75a867b0cf219d41308343068e0d24177921d0152478c9108e771c3a3a247198279030e01d4203807b00a6477405b91ed1b91488674492211ca5475603d91d4a443092c73b521f8f721b728ebc09b23ae1aea90ec67b0cee19d406091c8a43719d433881cb048d48661e98394a42f45a414c521584de015433a809b23ba1b441a486a706821c1416f81faa42701ec0475211830e043a907c28705ed483614c916903f5482e3dc8700a4131eec37652078cf619e433a867104ca09a403f8283038a091a902c7bb0d9d480e37a81a2a39719ec33b867523954806023808ca3ff035c08f51fd8dc61e5438351fb821e016436e87b90d7547e637b87bb0db147de01e814723eb0f5c03851f38f821e8a8f8c6750ce2479603f91e4a3df01ec8f6c03d012147ae3568708a3d31f0c3c6c7bd0f19479e384809b0d5a1b520b6c6750ce605b28f2c2830485478e33a867302d701f40b551e180fa05b28efc1bf03f505b606f816ca3bb0a648edc09b23b31c648ebc7b90d994756022808ca3a719cc338840f23a345bc76d51cf8cea473604f83468f3f1f1c2fc86b38d661e7a8e5c09f23930d841a151c78c721a3c893865ea38b188c30d820d0aed470e0f9916ca38301f40b651bf88461422895c639225546f61b48677227e0ecc8ddc4230a3d464e33a828b06851cd633c86770ce20cec2ff8607083617aa35bc6b70e69073e8c98736839b07340e7862ea373466c8d4d1a90f7d46de0358152a36b046c17b51b38c721a428c7d18f0e6d46c615391af8cc646b616491ab8f5a1c9e3de8726a34f18d48d346b18f5e1ac43a6834ca3531ae43d58662a34f0abc16b51a58ca219ae31886990cd5468e31886950ccd468631c8662a33f071c012519d8d721d228cdc6450d2146661a782e90e921cbe3e0872ea32f066c1a747298e520d3c358874ca32b1efc8c9c7c10e49464615282c88dd3043417446b58d6a1ba28c7c7c10f5546362258526a31718c433351898d621ccc17447698f821da28c3c67506160c3415e8240a30b1ec43945183803e00842a2518183a60a14120517f850608fa8bec281048145ee34685f708ab1efc3e08798889b11340508454a2f3191419582e6a2ef004c0108392a2eb0c2c187807f038a0a0c1205173838a095411f517185a2036c080514586e245128b7c081083a0dc41fc516d8c6a0c6416a516ba2d6340e68185790b0a3412681cd090af6340a8b5ccfd19f615fc67c466f8d2e19ba8b4c70122cf1ee438c430f8cea0c3a8b2c31b0d11458e05081b0a2c303140a48070a2bf1e54371515d862a0ac416a41c9814a00920e3c1c7039218ba8adc653083a0eca8acc41d0761455e0628147035d455621380a8a2a71874314848ea2a31a64337514f8c9a19b28a6c0c5028e06c28a5c0d702052a7e54f831717914526318866e88a7146c20c8452a28f19c433a8c18a28b020420e83f28a3b147434445198a321a228a1c63503e6157a8a0c48f0ca644fa89bc08106d644da89fc41707a644f61b483b2a277146c20c8504a273031c1ec8070a26f10541f95135882e0f5c1d85133839608fa898c6610a9e44be3d6877d8f7a1df2896c43f088e02a2895c66122531a3c893c7ab224b1f043df51238c7a128c3314d5ba24634b424a8d5aa247126c2538d14a24318fc33145fb852617ea88fc2ab06460c0288ec1cb0502084a129c29304a5446e21a843919e9) (ReplayFast.packedGroup 6 0x30c13452b78ac2479a762ce291d8a035417f8162a56b387c71092b387ca0fa2958ce2908223882957d1db08223a12941d283255d4746339867123a14abe73c82791d894ab6028813102214aae0ae84d702c50fa62c983e8a50709dc94152858ce24a121f2c27705fe002c006816307ca08c292dc13124b54aa6366809aa54f0d2c17f8a8ca54b4a1c1388e78a3b3026c8ec829ea54719cc338840f22de3ae2950d2a104fa09fc73252a19ce609ec762529fa2de3b5a94ec34b18a54a6e2c98bfaa3cf479c0fe527f8ce619c4208927ea533164c73c52978b7e056a94ac3b3077601723d2c7bd0f4a1842940c6730cea4a04191832b17fd2d76339867516ba314c1988bbca5270bfc1995291a35a1c728ebd1d700c14a3e1b483b0a51b0144030528b808a023a944c131016a09bc8fd528784ee09b474552858ae617aa6fdc6730ce237ea941c27f1d0948a61a5829ea3f7014491487750e1207ec004800323f548a602886c10dca48a28e9c41323a537566ea8200a50319cc33a8b99064a2d2293fd16f1c8d1d0e3ca8742a4fb3a2c1708e1aa4f738e43775279a28e2f1293bc7750e2538f671e82ff1d0949d60c48075066605743a287750de548b6916809aa4e71b3c04d52719cea0bfc745526f80fe3922936d25106a149ae8e481a09c4b36fc7125269a35a1b22933c0d5021d499617f822aa4c701dc1155261864a0d32724c6710cea392292fd1b3060649763e187398f7a1ce292dc051016a06040d0810f1c721be292cc7950e21495e04392558e261dd436552538356149a928c7af0e9939260e58281048d38563ba86aa9b7f392470a813d1b7d392609a81331b8138967128e4902623762926c6390cc11ebe3d887ae8f931b5404d476b8ed61de43e447678f7a1d9a8cec2a70591451e1a486710cea46749269146a2cf1c2c8b38298a46706fc716ce2d23bd305e9198c16a49f0834179519d8ce24674191833118c546763388bb3064a2d8a39bc34d233a1cda926c32b16a1492e8d582c6a4930a7c2f685e2a48f478c71952458c8613b43485243854e0b1a920ceb908223b1291fc1b9048948f61e3802f00b948ee2578b8ca47315ec8985237a3aa0d82919c28b02b5485615583310605475606091d48f7f1f043df91b2a40b0a9c18187370f821eac33051cb818a472a8fac6730cee19e4338913b084e464e30385e68e6b19d40ad828b068e1cd40ad828b0cf6189c30d86770cf219c433a82f706860d8421285e7043e086430380c5028e01048fa4e2b883602a26fec26d04de397a39ac15b051619c433a9193068e083439a85e49bf7103c71d4ddf817e47ba6eecdfd1bf637740b78dde9bf705ec0b88dfa9bfb37f471581751bc147de06281ae9c630a9c7184e4f813648143864de78f721c2a6f1ce4f1bc6379a8f9c13100b1476e339867122de39ea8e7c7a90e09393e128824d1c9d472637c91ad8f521afa448c055112145862c98e669db319cc33884111c75398e029809b1c4e045271dd16f1ccd056e339867122de056c7514e31858e073c1814e1d8f821cda6a8c1351da9305e33a8342959b0a0c1a146258ce619c491745d1a35619820b6c70d243a0a720adc16d1c3a001c0b68acd0ba20a0c30d8eb50ce619c43128e770b26478c719815b22763ab42628eab091e11f46a8415b9d6a001c0b685d1050639dc2c98c17082201e474482730cf219dc3018ea7017a17cc0ad4de38496378a717c03f22c1305e0038e62912300ac02c46c7a35a19822e8c6750c4e186c17b834682db001c448800702da17443508e668d4f1eec36346a3a3b60a72350c6710ce645ba2e8ceb50ba205b433986710ac645bc76c415b837e015433a86730ce2360460b91c902b61a8404d87190da20a7c35383490e0a0d0416f91de82db05b42e880071d6a1a8c71785631c751a8e75a86a30b2617442618e30a3931b34385809b02b608c235cc6b90f7e1a42718c6790cee19cc3388e309cb744943bd4e57901a3b7a71bc61123e61dea718cd830b8a17fc6c046a382da48942e88eb51d1209cc00386750ce619c472f8e3100aa45bc4068e371cf63a04208818b098a026c36686cf0da21a8435186a70e321bb43ac87051cae396c0fd82df06820d2414f8e718b8a17046c14e5b849219c4339916f1cf6104433c8677001200340dd815f07d20f9c72785c10b9602146c288991bce1e4c3014e5780aa1044139809b0d9e1a8c3ac86cd0d421c6490a829d001a17041f445d182da3ad47448273000e19cc338916f101a17444488e5f1d0238c473d84131af301e471b8055101a3a0433a818b1af2026c8ee86d106921a9c1a0870505be080271bc0ab017602f405b80b11c7e39f46e191f71bcd35e64068e81098a062c03c8055049235e404d80ab016e02c46e191ef1bcd35e6124807900aa19d436786d10d461a9c37687590e0a08040fe82df001200348e7834702be0f9c05180850126379a448c6750ce201fc1418243048e079410c45d1901a05b475a8e8904e6001c2e888910b2638d47178d791cdd38d603b8055037e37b4716c22d0e0637de3dd870c9af33ad40038e890ba222442c986730ce2188c30d84c50aee35e2448c077101a19c4339916f02da38d47338ed7031606fc2099215015602ec05e80b70162391c7688dd123ee37ca2e8c077101a19c4339916f02da)) (q (ReplayFast.packedGroup 6 0x1d402886750f2e3ad475c85f31b021a8c2c98249048639e23cbc007001610a433b86790c06108c05380a50ce219d427b8247048606e412485d31ce610e473745d380ea014404d86d10f521c1400391dd03f60b7c94044f780ea014404d86cf0f761d6438686ed0d9a1ee435d84290cee19e40058603000e055c3398675252e10e41f2d1d11d0a38f41f2924117fa10d41f344398ce617cc3458d84800b10a433b86790016180c003807500a219cc3388e8b1d364afc0c4916f04fe01fc7248e8d0136398436887a90dc24b540898e950d16395400241138ce61424246847b022500160c4807500a209fc04d86d50eea1e5c36987950ee61b3c3dd87590d9a1ee435d80070d1613dc2e98439086e001296ac07f1c92398413f8189000e01d402886730ce219d40538423048e3a540dc868b23ce39566c185c11b09002e214800b084a4ac2005c429001638ee2128d50801719cc212800b0e4306240c38720801710a496a842500ea0144338800b1cca4b2c1378e79037e3a4c2f585e30146027c2f686a3049209341258def24023952005c4290cee19e4303807500a210a496a827101361b3c3dd87590dda1b343dc86bb084a001c33986710cea178c96c82ff2482058c5fe800b001210d474983e71c754b6621492d5084a19c42f3828509f60f3474152d580ea19dc33c86711d16062421292cb25a639d473092cd037e3a4c30385e2a59f17cc6bd4d518cee19e43388d5089f701d4028809b0da21ea438286cf0f761bb436687b90e321aec00386711cbe39e427d805d0ac2000400185e302c607ec2f68323053d4b2675c85931b014906003807500a2490295fc6730ce219d49388e9b17f62ffc94dc5c317f935ee33986711b0a36042e58d7aa5333a2c95b8e9a9dab108c212929925363b5494b92b78ce619d417f868b17fd4a6e21284171dcd4a6620b8e7c9dbf109c20d8ede8e43475c3908e1e9c3311ec028848d1c3239fc06a813502214a5e33986710cea3a04776916f05fe4a6c76b4511a4de19cc33a868b17fe13dc17f85111cfd49060b1800100b9475e0c4818b1d7d37566ea809aa39309d48ef51938ce619c403f929911253b5620b8eba82c30f940b084e307cd001600283e69d7b19cc338840b08124a7a27dc05101361b343dc86bb00ba000c8f343e38d1613ea003d2bf1daa001a1efc4190151001e95f867b0cee19d41f183df050e001c1a191f506c10f7e1f1926f23920f7c33986711d1645bc96992a52482475a1f1c3e3252e0f8c2df83df0ce619c495b8dbfa2de49021f1d2bf23923ad41f192b10deb3ad41458675068619cc33d867722760d821f1d2bf07be472433985090a0a464c285847b00ea015c3388e651d763a2c75e8e4322de2034965913b1bfa36fc0bf8eb91c3e39e48eb83e301aa06fc95686dd0dc61ee43ca86f50e22068c0ac8230a32747241ef919325a63ad420680071d1609cc8eb5193a3263ad4206815b256f4a848ebd2bf0ce64724284847b07be01d4028880d1c3e3af406a8187026a389e04d8e270221464e21491c90cee19e433891d704d6464a8ebc3df239210a433986712562475c8b784091d714ac633b86790ce20a2c8c951d7a57e0f7c03a8051101a387c75e8187026a0f2c8eb4e438ce63aec89d8e42a4fb0bbc1a3522b8ce619c41fcc08107f1451e2f686710cea30642e29146a393108c95f51478cea48ac60843dfa57e0f7c76ac0b5016e02e41fbc6731c8244ec74843dfa57e19cc33883f707bd386e33b86790ce210a420691d11aa30a248c943df9c36062495f80510ce6354420385090a0a11ec28583df101a388476a80d5026a044436e87b90dea451c9698edb081a3b4489d8e47034a0d2c74651479c4209dc9678e6687bf386c6a882ff0ce219d41ef83e317c13b6603091c90349354670d827703124afc03a80510ce6026c36887a90dc2130c40684231c42142406a847b1aa20442714c6730846142423d80511c52035408881351dd5388e72b8e229d27014495b4e29901a38a2736c18900ea4b22002c051000a017270dd2bf0ce619c470d83f78102107c1fb4e1b83124afc33992d1228e386c2068411255e2034768807f1c924ac489d8ed905c2391c9448e8c9c37451c13f8189257e01d4028867301361b443d486e11c3649bc40684231c32142406a847b022204d473f4e1ba28e09fc03a818900a2026c36887a90dc24afc3398e170986203421192d51c41385e0288673101a108c70b850901aa11ec08881351cd9044e028927d1d26386c09a8112a5af09fc03a81890ce6397c406842325aa386292dc4190a11451e95f92d1064219cc313861b0ce219d47428edb00fe392473992d708120f8c4068ee705f638a489d914701aa0b847258b5102b2496a96bce8500fe392473983212542062403a8673101a108c71492d58a120354170847b1cc54b4621392d125a70a2494252d1884e0624966880d2596397c73f8e19026a4b3e17091faa59b09c413d8e60a59719dc33c8671050a179c95c8606a59303541708e62a57f19cc338916f257d4b1e118800902b94b160148088a58746b438752c18842189295fc4bd09863b5a95ec29f22d2477a3afc0b7015a37a221dc75f08754a9e33b86790c0d37ce6f98265049a4a9a95cc67b0cf219c433a807f0486091c05481c525714aee2f6829ea573) (ReplayFast.packedGroup 6 0x19dc338816123a6058c1158eb508224abc03f8e4904fe44ec1ae927f22de203417d8eb906962d7213fc6730ce24a7a115c009000a19cc3388ee7082245bc7684163902a3a6a0b0c009022639e48ed840f25a23a02089c4072595002e7488e75050a4ae2004c0090016056a006ce7d05060032005c009000a19c433a828b068e05840b1841b0bd6083433880090516001433a800b022609b40b081630836179c2f68343069216fc03a80510dea39bc0c591d882c738ec73441618016044c13680090cea0a2c1a382df06860d24002807500a219c48ef87090e021dd43dc86d50e32026c14f818b0bda3b7c2f3411380120a2c0058005001a106c942800b000a0024145800d0836058433885eb0ac24b0473d8675068e0b7c2df807502ae014472f86f51bfa37546bc8e12801b19d41a382df06860d2402886711cfa01fc72491f1048e39a412481b904de4832004c00b000a001c03a80510ce619c413f811324de4a9404d86cf0f761bb43868759051a0f8c0048ebb1d6a45bc75c91930b260fa4006822d049209346f780c30125002676a92a504fe01d4339867505fe210c0b184f70012034406a822b0492093412586250a224ad495b880d252d14467088df91cba012c91844f78cea19cc5ff867117f619dc33c860325363b9a1f1c28d000a09fc03a80510016044c93792a501361b4c3ca87730da21ea437080070ce619dc33c8e851cf23b541f18509252e1a2c2ff8e830be236121f1ce85000e11ec70c83e3252d0a36002827f00ea0144005811324de4a9404d86cf0f761c3437684f70a220a3475d4511800a001c03a86730cea0bfc4218163001203441158249049a092c1468e091bea39646a8804b0142023227bd26f1cfa0a3620d92d28227001413f800b000e01d402886730ce2044c950809b0d9a1b3c36887b90f761ea435d87190dda1d64382828d09ee3aec7328eb522de3ae46f683e90ac20d9427dd13f1d6d13de003800504463b5495086730ce219d417f8bfb0c4a13dc8b08e7289ef001413f8075000e0bfc0b18001019a19d43398bff00a2477c6f6805905be1c84094811f1d890a36002827f00ea014408992a101361b343dc86bb051a3aec27d83e58c46186c2bb428d800a09fc03a805102264a8404d86d10f521b8400386770cf20a347398e1707ca39ba146c00504fe01d402881132542026c36687b90e32002c00386730cee19e43388511051a01fc27b85610ba61c846c185c10bfe3612390c6730ce219d42e585c50f2e2fea2e9c00b00ea014404d86cd0f721aec2e9913f00ba3b3c1e28eea851b044c0058005000e19ec3398677051a3a1476a92d7252e1a2c44c80a901920d7494e8e3e8a2319cc33b86790ce239f43018ee709ee15847388d7a89ef01fc04d86cd0f721c6433886751baa479c16f81b92502091421cc2490531044e002827f00ea014421c928701361b343dc86bb09ee044c73281bf1d2613ee89f8eb7247a3b02089c07500a2026c36787bb0e1a1bb4212800b000e19cc33a82ff17fe210c0b1800904560924126824b0226014404d86d10f521c1436687b90e3219c48ef8e930656492227bc00504fe01d40288439250e026c36887a90e0a1b343dc8719084a002c00386711cd23aec0df91df1d260b7c2f19281257510e62128439259639e221cc00504fe10940058271259613ec74183cf1cfd09fe0c4817f1c86475a089cde50f263932005c00b0226056a0b0c2832571044e00580051d2201d402886710cea16fc20d828b25720d1c2f58e7505be15849428e610dea09d474a818b1ba9002e0028e91000e01d40288e8b0312058474d827f01361b3c36887bb0f521bb438687590dc2002c089926f256639d2089c4171d163a6c0c480070cee19e473081131d2a0f9634585ff0ce619c46c186230c3636142e085771afd05860028e9108364b4c0028e9108363a2c0c4800700ea0144966809b0d9e1eec376870d0eb2002c9658e7524e20582002c0070ce6189c30d86710cea10a40028407081a102475e91d11c364ac48b7880d1d72399c96882fb1c420bfc1708b48801719cc338880e800b002c0ad84290cee19e40058603000e01d402886730cea001428884f724de4a0c6c0818901361b443d486e107ca17cc21c8bfd252e0bfc70c850887cb002c27b926f250601d40288007085219dc33c8603000a36040c4809b0d9e1eec3ac870d0dda1b343dc86bb02ae19cc33a83e489ef1444339872100164a8400284290cee19e4301800700ea0144338867509ee3ad47328d810be64b3c03f85610d46479c124923e89ef002c950807500a2026c36687b90e32001421486770cf2180c00386730cea13dc2f98d8517fa1e5e192829e89ef13dc03f800b254201d4028809b0d9a1ee435d80051ce6174c02e83cb1dd5174e01380030052174c6fc8249012913de00592a100ea014404d86d10f521b8436787bb0eb21c3437686710ce6001c002916f0a2213dc2848e171c524b5c246847b1cda4ad2288c005085219dc33c800b0c06001c3cb926f250636040c485109b0319cc3388eb51cf217cc8b792c88a2301d4028809b0da61e543b986cf0f761d6438686ed0d9a1ee435d926f085219dc33c800b0c06001c0ab86730cea108c94b851107c91e5e21191d70ce219cc003800b085219dc33c8603000a45bc95080a7014a))) (q (q (ReplayFast.packedGroup 6 0x51c08f80130032023a36ec07703120bfc36e815c8dc301dc37d86f70f2a1eec38886ed258d1b5690e870c885f495c117408f818a023a003c00721a210bc80d907d21223fc403a818905fe035413d81bf05c208c4387870d0e261ea43dd87750dc21cfc37986d5252605740948349032e47dc821442f89f61bbc84b8ff705c206fc03b805504e210bc7a3824d1c5910be17081bf00ee015413882ff085d1bbe138907b201e3fa47ab807703120bfc06a80b1049a08bc38687130f761dd438d86f302ba05c40ba903b1f3603140a486e385320d240d746d583120154170926689f700f405f9212800f001c868437d80f60304047409180f602420c6c05900c200bc1dd928f21f1022603d82490496480483840078112063483e907b1e22403c7f4807705fe062406a92ab016e014417f807704e21bbc37887a90f2a1afc3888231045e000c124800723e640ea003c05123aa001c7cd418d811213ec13d805506fa3c2480d90171fb602dc03b81bf031a4a248ef91fb20121c1409687a91f021c3c8ea824904590df613d805500ea1b540c4827b00f642447f68f13251202dc81f91fb018204b49458fa48113022427d80890dc6022403a818906fa41f483d8f111fd23d5c13882ff00a20934117870f0f521b84933813521150df60c4807500aa09ec1be8f1521223fc47ae82ff037e0354056802904621c3c38687a90f761a9437087050d9e003c08a820301360d8c23d8561080e0ee21bec27b00aa01d41be86d585fe06fc217c2310e1e1ea438291de86fb09ec0c486d51fd9022684390bf204e428c7918ffd1ed601541378075037e02dc0c380d5005209341168e350e1e1c3438985610f521eec3ba86a50d7e1b3c38d86cb001e017404d829d01120df421790f9227e43f2371d00f20363d1c80b805504f601cc12692328dbb186c11846d59e2602dc8fd8135215119a6282850708c6133a30dd2590de1174e3ba87448a2309ec02a81892526477c1afc7050f521d021abc35f0d020d5a27dd07f05c23fda27bc7470eb90fde3dc86ea87cb477c113921683fb1ea43dd86ff0e0a1c6c0f181fd0af20a72146c00f1c2a1c22087c0cf0256043a006d1e31c663a7c00684f724de19ec313861b0cee19e41468099042a0d641308ea307ca0fdc40682f50e0d0fde14491f487cb0bfc33986751d123ab42628a930496394a146c4f724de39da13fc023073102660028dc8801b3a7c33b867b06ba13dc93780050cf219c433a800d1ba23a347238e7b09f60d2c17f8bcb178a144404c8edb0b8617fc5e34099807a49bc33d8679084e354437a821504c1003633b867b06ba13dc33c83f70daa003406383d7082e17fc228400d8daa13dc33b867b06ba0fdc93786790e020bfc36e821504c202641f2800c813310242088ee6801b13dc93786770cf60d7436a870105fe19cc3388675001a210442583e11079003633d84f724de19dc1ae83f7042a185430d86690daa1c0417f8189001a489414686e3041a026413f85d31d4d0a3631186150cf2156414686e30b26451a383c27f1d691c0633b86790c0619cc73a8e851c7e39f41a585f309863142371c6e30e0239040588de08e0302ec0578de88deb031c91046e381361b343dc86c50dc639047288de902e200cc12780868dc7378c35146dd8ce619c433a803f007a37744f289ed07c227821fbd26f000a19cc33886751b8637141fb8dc08dab1b5427b46db9c9e08c236ac42525a513de27b92468da7010c89c44f789ee3a7a368c2850bd513de75184c309ed09fe338867505fe09fa345c2510162477204cc6710cea026493892788c4b01540fe45d38bea3bc2288c6730cea2ef45e586771dae13ac2918bbe89f739ec746867b0cf219d46f943f785fe0d2c5e28bbd07c22ee21f4c6d301350f9605f9220851b19dc33c85fd1dce37e477883fd22d509fe2c99278845748b4044416393920cac4ef416180420e62089c7950db502667468e750b263a6a04bc4450c0d003694392a51ce900160029246800f04b402c4005800a02ac05b80b9000e1d7c748807b02b6002e1458e2a800f001405c80b7016a001c005800d07ee4a6474a400d800e001405b80b9001602d4339875f07ee3a2c74d8e7500f63a54724868b1cc200345648d7e801b001405b800b0ebe01ec73a8e4907c9002e00280b7000e19ec33b8e8b04fe002c20d800501561d7c03d80a905120fa2005c005017202dc7484009884a02a2002c09702b6025c0048407000a19c433a85bf05160d0c1a385eb0bce0d2416f85ed00160034960820d01321bd408981611bf639ba0b0c0512579044e746840f1d29003600480970ce2101c14592a70bcd002e2df84070016044c00692c11cf6103c37a8e80812f0024003867b0ce619dc338867502c2025c8e9816304560a3417f8bfb17fe1734776913b06ba392c1a58bbc851b002404b86730ce236fa04bc009080e4b4c14681610012025c04c8407000a014402b86730a224a8c7328ebf0a12390c89d848d08f6387c71280d5255a1b7437187b90f2a1aec38380591bda00bc2b084fa8a23001c27bc67b0cee0fa413fc35904fd0fa6313861b05e50f8e0d78522851b05840048407000a001c33986270c3619c433a8ebb1aa20bfc734916f1da2103c7118e5705c20bec5a4427fa5022d720b0c009000e19ec33986270c36) (ReplayFast.packedGroup 6 0x3d1c126822d0e131c3c8e786ce85f306fc13782f9046208b417f824d1ed5022683f800105be1d74044909686fb011c1be418d808a0df2044d07f04de13ec02a800105be01dc0df80890e123c8c813904d016e1d140bf80070d9e3ff47e1870323d637dc36087c9045a101c12590710ebe04a408d818c8e1306fc13782df0d9e1c0c6fb870904611d7e06b85ad0242195c1794089837e09bc16f80c10ebe1b3c3818df7011208b23afc2df018206fc13786cf0e0637dc118822d05fe0924125922320191d7685f901b212209dc17f81bf0eb308c417cc70f239e07ea178c2f10c420be21f2c05507c90cd6028833480c309b4030475780e6489a345c0730d1508ae039822a8eab01548f347538c7e48123a8d15b091d1d3e03b92648e8f19d48ba410f8302043a3a2c18125111d0603992c48e7f09d471a405d80a2017202cc05100b1017e028805e80b7014402d41fb80aa07ea116c0770459057e03a815e810f01cc04341ff80aa07fa101c0550405080602a8200822b014c08a411180a604421f3c07907cd022e039808a846301dc11841fd8c6207f2399c7b10e651cb63d8877e8e2b1ef438a46a58f521a92390c7a90f111bfe3d486fe8e271ee4954470d8ea21d3a385c7510e591c1e3bc87568e0b1e843c847018f421e1a37ec7a10f011abe3e086ae8df71d1c3c546f38e8e1dda378c7470ec51bbe3a3875488c31e5423046eb8f2a1dca370c7950df51b763dd87528db31eec37e46118f4e1842357c7a30c2113963b684e488c31d94230400f8d5e003a355c6ab001d1aa6354800e8d4b1a9400746cf80aa4722366c0d500a6484235fc07f230119be03f917c8cdb01fc8bf461b8c6219ba2d7c631229d16b602591708b5701fc8b945a98c624542229c0c908a50fce04083f2812b01ec04a45598c66156216cc63505b10b6e31a82da87eb02041fa45a78ce216a2123c07f048d08fe03f823e848301fc120424380fe090a2afc07f2265091603f8244861719d418544cb8ce6132a2aec6710b59133633984cc899f19cc26744c98ce61322049c07b0125155e31985568ab718cc2af45178c66156a288c6330ab910e633885aa885f19c42d743298ce2169a16bc63505ad0b7631a82dc85ab18d416a43118c6219b2186c67506210c2633a830c834319d4184416980fa05a20b3c07d02cd060e32691a282bb18d48ae40b586e24562002c0051bb1026e0028dd0811b00146e5400180024342030d1670459001e05d817f01a204dc0b7802b11221af435f87bb0f521b6437c80fb09b2068a000c007000202348598271013601848078f47202e4024039824d037e1bba030c189016a01540308f131eb240fc05b8029069605c40d0926b00b1018613881bf00c21bcc08f40b580ea09c483d8f1120763d5c17f80b702e200a4126842e8137026c80b8f5920f63c4c2188fa5030605d405b818900ea00ac06880b4813710c4138807701363e048078f091e8e00ac02a81bf016e0934116870f0e1a1ea43dd86bf0e0a1c6c38091df053204a4194811f00421bc204dc077086209c40c482ff02ba06fc118870f0f52026c08f81290e0d026e138807705fe06fc118870d0f761b3c38787a90e0a1afc02a81890042033436e822f016e026c6f684070ac210e40159294887315842038f3900524a52117ceff02ea3bda0aec0771eae3e6c12680d102ea08bc30d815c8863050c8ff408da166023484b43358a2e0f2c76c42e38a8200920d0c13d2151060e09d90a8816b224435d86bd0f721eec37586d902be134c07d408d8002001c21c808d20fe4084030c1bf00aa04a403b827103120bfc118870f0e1a1ea43dd86bf0e0a1b3c37b871b0e7e438c8238f1b016a0d2c0d292290a2201846f6809b066a10c428982e3079e171c8bd408d834202347849009030647fc7c041838696060c05b81bf00aa01dc138807b026e224435d86bf0f721ea4366870b0df21c7404d822d034a48a4124824b086240343c99030811b1b848ff808c8dc309c403b81bf05fe08c438687bb0d9e1c3c3d487050d7e1a940c4805501a21b740b78f0d016e00ac04d8ded001e0174203856106c60eec1d9408d84e201dc0df82ff04621c343dd871b0d9e1c3c3d487050312015477f8f8b016e0d2c04d8ded2452101c2b085ed0b8e3f342f4809f011a047a0d0c2711e22403c81d80b703120bfc1a581a123fe3e6a0d0c13702de1b840d0443980ee09c4000800720fe06fc21c812902861c1c3d4870f04621c2617f90208e0f1afc78d8fb90e0302dc44846f180aa01dc387870d0f521eec35f87050d9e01746f6809b0776158420383b28ccf0c6c1304439823e004c1be408d80260bfc03b827100f608c438687bb011a1c6c21c4001a166001c83f8001212d07f63278666811f015438781fd0e1900061388077037e023c37880011e8e402412686ef845a1c343dd871b0ddd00060df82711ec6411c058824d02e2000237ac24d1ec51bce06680d70dba1bcc0b8816f1e711bce7a781751f15000603b82ff04621c4c3ba86cb0dba000404346ef84e21bba378d021037e01dc13882ff046202fc8f782490e1a1eec38d8271208e1bbe05d834b0531023e0df807704e203140a3811f019a035c04786ef1e8e02c4371c24d045a1c343dd871b0dc51bbe0df82710dba3d8c0ba8fb88ddb09341258f52811f)) (q (ReplayFast.packedGroup 6 0x182c176425d8ae6084a01cc03904b937d603f8283015137ce04f83449bdf014c7134ded849a06fc9314de9809e00926f3c64f1bcb1a5c8c54de38a7a378632a862e9bbb028404f85e68dab09b414c86d524c5360620e8d809bb3165c1908223034137568c2874c9ba3089c2e190a69b9f0cdc15b81a09b970cc48dc4dc98a56153a6e2c1ed05a9042623184ca820b042400981049b87170c3474dc185060d126dfc5b10d1136061b883b29af715343c7c72d0f1d0e6e2db860687230e4400b839a9af30dac1c94d51a31618742ac4c518e160b1a5fec2b1061d2efe32b82f4977b1a742ff4b5d863207cc16e4ac98d3e147a549c69b088a149a448c2a506560ba2425c6290ab2155c027836d0725210618c8688907b0abc16c481586320b5a407c65702360bd2406c4e709951f0629a83288f7b195c08d848e8f7701bc1ed47b98d3a0d823d8c7ad0cc51e9e3d382c88f5314e429b80248f4f182c33147a3862e1a223d0d251069d1e5e30b85a68f2b14d42ac4793854e0c123c8c1c504811e2e03c80770ee91e263d7878e8f0f1ebc331477988321dde22580a88eeb14b42cc477381861d96024921286c703241b1476381ce40aa3afc0c907bd1d6629d83288117037c0b34087810e022c0d140e581ca0ac40b3471b8b52186c0da471388c613f4264471182aa047a37fc0d902cd00262d9800881cf059c0b580e709910b8e2a182e28adf008406d80dd077215a62b4856f0c5d1bde1ba83730c5d1b6e03b827705fe1b6a37ac75d07251bb620b83b2821f0b8408746e3855e0b52365c42307711a9e29a8556821f015408786e50a6347ac367442d8206042406d82d486fb0df42f4442b8a7615720f1c5d70151000600090b28123035c093408f809e0e4a045c6a70ded00060009096806b0a2c8aa40098a6a1572003c5b10ab900068108007025241fc0df826f0002093411692770d9602c403b8055001205fc0b885310f921b8c04580351e36436c36990e1085a05b2003d02120fe06fc1378001049a08b493b86cb0e221b84058807700aa00240bf81710a62068c3e486e3011600d428584070856436c78d90e1018e0f642274001a0423d8c004907f0002024478d8007027a438a003c17f000e02ec13781e3008a023a0f1c09f018643840f190e2800f001c7dc45c7a226104c8884091801241fc000803d017e05fc047c0bb012206fc03b826f00aa08b40b6873f1bee17b42b09273080e171c04790e68dc700a4056875e8c930a9c1804531817605c4126875e8a3b105c1d8443b858e1c9c3a5834c86fb179c2b4855c86c7146c0da4335813e0d0a0f1c33507960d2494681e30d750be61b4839285371c4c90142638e2610ea12ec47501f508c6088927b02bd08be07d811382261aa20e3c55d0a6a150c0fb403386d20ee2004d07f037e09b400480b70066071c7a7824d005208b493b86cb045d071e019800920fe071c06480b7037e09b48708f63049a00a4116816d0e1e49dc8d686cb00ba10d43a0422f8e82138c04341e3837e482c6f381fb04620b7c17e833e838f00cc00480b720fe06fc13681c702523d8c12680290ec5071e0df8f63016e09b403b86e28067411c00480b720fe06fc03b80c1006604a40e391d5049206bc1a48060838f3ee409d90e2836f071c0fb409b884a44f2019c37d20d202dc136824b0ec9002683f800104c600248238363037e0154136807700663bdc126873f045a05b42b0870f1bee49dc2f691cf0d9607ec11782df08623c140c39273080e171c798808f851617a2019c129018a00cc0208071011e0f5c870408f8dea06fc0b685f521c900ce13686ed1ec600cc8344009a08e098c83f808f1e3602f4060800100f600f4048812900e21cfc1eb910d0ac60024887408f81820004131907f06421ddc0c68eff01a2023c787804701221e1c0238dcf0136030409481bf00ee01840b68349036e1de4796825d0a39023e0df805504da01dc12582f9006e1cfc116808f0e1e1bfc8e786a503c607840fd8531054a19241a7874b0efa1e941b3854c84c7098c14d836381623d8a14dc2631e3600f40558091000201ec055907f037e09b439f822d0e1e37dc8e7871b03f60b7c3ba829b069243942b1875921cd098e83f8789208e06fc02a826d00ee1dcc77b824d0e7e08b42b0870f24ee38e48e786cb03f60b7c11784311e0a061c06a81110f9211ec20383b906c60da435580351e5108be77b822f04c63bfa3b9c77302921e2a3b9cf63049a06fc13687728f1703140df8077035e0d2437a806080130a2c0044773845a49dc3658fb91ec61dcc131c031010d097e131868704bd1e263c484fb1e1905b6136816d04591e263bb8f1a8f0f011c060825b24411de62fa8f2e8eef1de43bb4781803e038416b81f68d9b1b3c8fe86cc8eff0a2c0544779807a03040484777800241fc0df826d045a37dc38d829d018201ec3bad0e50bea17c4870800b21cd1dce0bb8fb8872f0da41cb476d808a02523b2c1bd005a1d8e11692c300b11d7e043925504590be603b824b037a0182019c033037a08b493b86cb05f11d761b7836d0c5d097612e92208eb30a2c1a240898e5e1c92000c00120fe022480d9091217e06fc13b82ff05be1d623abc26f016200cc12887568113022484b47458192113a17cc179010d022683f81bf04de022400082df05f2) (ReplayFast.packedGroup 6 0x6ec7324e81864a46ca714c1871c5139fe39382c69cfb39f477a81751e0d39f60bd816f1de51b762db855687170e2c36e86bc9cf716ec344443b854a10ea73cd291053939de19082fa9ceb3c7c0998f029ce704ac7814e719ce204c409b8f769ce33e1c0968fde9cdf0adc1a14e6d8656466c1a68e698e1a1f2a733c7270591399613787549cc3061c0c491989cbf0c5c185427d837609f431240bf807a02fc0384e5d83920eca72cc4250765395e143927c9cab028404f85ea9ca70dac1f94e5184e602c47714115830e035408a460582860482101c27504051806300867f0c09393e0718489024d08c60c380d502de04ac1184e4d8f4219925f1cbf109be2f8a725d12d0a3d392672484d509a63342724cd2309be33a26e7c3131b9d23ce4798e49119603dc51a4e4981e203e44a848f391e626fc0798b189c87048400c80a89c831eb43be854c9c7f19d418986889c7b18ec32f4e3b8cae18ba71ac69f22c935ee328918a9af30e14628c52d0a9922be32b848e9147118c6c084c891430e0c2c4854c913f18e432f48958a66155a447c5590aae013c6bc48798b8614b46bd859490d70e341c7802490bf01bc0a841618026058242ec32b069d012602480948857020403f842a8e5b1cb43ce466b8c9a19aa42dc52d0a9e1e16628878490b307b412f485783da0b7242ad09d1ed2093485c484f89c2221a426c82301f2200a421c08100fa1332420c1ab06c11f9e3f3884109c621aa420c4e10fcd20ee03781529063449434747e78fda137c3f348298aba10bc2d885e8902f16fc34747fd8baa17fa3f8cf871ef605c479a47db895e03dc8d747d989c6135c43747d18dfa1caa132c31b00f601fc13247cf866244aa3b1c7ad0e4e490a34ac52d0a9d19de33b86950f9e03e43e8469581e603c440b46778f9a1f6407b87ec8a27192c374433f867e028c3b187db068e00640938e43100601ec03e8831203e10c471e433f8fb61d8c33b8019024e028c19f85131006135c412889684cf0c741334513814a028c04e808100fe07f433f86970d2a209428281b506fa10e428988290fe21fcc40288010ffa13ac2e19104905305644144513810201fc03e9015204e40a48159007205e144c2c9889e9053226442b888f112a224c2e1819b20a51f6e33b883b1052135c3ed48358d6617da132c5b904c91cf6382873c8fb720d43ed483b80322094093482991320cc4414483180f601f471d426783da099a415c84f10611d8e00c8127104a19dc051876310561fc441d83471081209e31f88269083006409388251052047c426807b1082213c0d5884310a73f140ba8f6c909f38fc7c481751e99210603d807d20523df47a2884302f606ac803483b8cee1fc4414863f0556042c051807b067e215c19187df05d238fc18187390e6120ce8c487c49063390480346b78d6e0ba2413c2e90cc61ade35b87b6903318d4420476381460d1c00c80eb024e209433b810b0ec620c44148827063220644268844906320c43b186770216135c07588330fc20c643ec8845106b0cc44024833810201f4191901f098643423b1c8330cfe1d8a419c43106b6006409388251056209a418c4d70fb520ae26b84d30fd9209e218882910561fc23b1c4310032049c4128763104e20a444787f10d3e20ae71a8856904f10c433b80a50146020403f882710561fcc34f869b0fc20df44028801064610e486c85c30ff920ae05280a3010201fc03e8e3502b220ac34e869f11420df44518439066220ec44f482b814a028c040807f00fa216434d885f06fa21741988439205e170c42d4827814a028c040807f00fa1f6c41581590d3e1a6c413837d106a20cc21c8325106220ee2e1902e8ec7006421881270cee1d8c26e87da8ec7142c412807b00fa1d8c421884d0fe240a482781711ed92096040807d08c6133a3b1c50b109e1d8c198880502b2214c41d882490a70294051808100fe01f434e888706fa129c21c9037206640642c988ae909f38d442747638ec60564427c7ed094e20923b1c50b01020034052807d2052401c28986690ec52136198889880b700a402d92690e81211631f82ab05920224174484390f2129c447483b90aa129c42c482580fe01f4811909b05fe43523efc63f05560c8c8cc46778fbe209441d80a50146020403f807d0cfe19dc34e869f109e214c334837d108a133421c8843109a13ac2e190f49077028c1a3883a9c8f0c6c1b0483b8032049c08f88251c8621440088e4706b60c64083807b00fa38cc0aa806f107612ac41f4e478032049c08f88251c86214403d807d035610c44228e33094e20fa721c64f0cd539067be817b1e8938fe0b781711e6d20e60ba8f50904b20e441280a3067e38d441c882501460cfc03d807d0862214c1958e3ba03e3d840ba8fb69c6b01ec71d8e351c7b3d840b890449c7701f480f8e3586460cac4294e339f7a408c0ba8f6683a307440e9862e9c5b01dc13687c89c5303546f74e2783760782712c0ff05b9388e320868e9c4310941db4e1f882e114270dc1c5047d38660208070996b16242c28cb4995f15fc2c1857b195d1efe3df87aa8aa716142a98e17a25e198270ac46509160dd43174e13873e00922a8c52d0aa138466fa80a900fa0c3a675c4df19d538263c485969bfb17e46fdc6b30f6537e63d0912085db0fcc21742e585ca)))) (q (q (q (ReplayFast.packedGroup 6 0x46ba913c5c31d09376629785cb1bb2388a912c6390b8a15fc8bd52238caa08342998576a43b195492748358f6610d42c58834a42f13bc74252119bfa4932906c5c50afe17da905c577084a0ec2787c3790aad36966e783371e1d32e631c920a995b32e42c2858b195932e66d285891971482e9268e7fa2621eb43068e7ea40b182c3c247a38b721e8a901c6550a7e18ba900c4ef09d635728fdc30f06160a0c1204d739ae6134426d8ceca3ef0a948d74d7399ee13546b951f5a25e197a1cac04d072947ce29c81e90ab147c62db8894a3df194c31747d18fa2154267accf51456136c52d4cf589c6137467a4e8381763a0a286c32b23d21454286834f1cd2466a8f4c32b224240343d5850f224a466a8efd1df23cf136c26e8a22a3c7478c61684e313f5478e26d84dd13e5477e67784e314a947768ee8cf709c629728eec4db23b713745164cff9b1e136c67f51d9a3b22c2658484e31379476626d84dd136d2c2e58584e3137d475e2e590b323d2388a8eac4d51435474e5b984d5170947462dc8ede8d631ac433051c989aa30a28dfc5bf0c05347e68f84d5199946e669384d519a9347668e91ab89aa332a8d4c2b7061910ee195843a9c2f385c62851a389aa334a68dcd1b09aa13446645199999a136c6954d1b998e136c68d4789a16615ec3c44b05962a1354582519389c227f28c4c4d309be3392583c4d3160d460626984df19d945fe2e586410d191ec615287a50f6142461069090960f137c5834ce389a6137c26c8ce291f703cc47d517d91e646428bac4450c0145ce2718aa8a2e32c1427189b8a2cf137c515516589be289a8b0c4e11339457626f84e1136d456e276868ca2b3137c585515189be2c328a7c4d913a1451e295863b2471159629785cb0ac91f463e882caa27b08241785139856e44ce32a82f68e5714b4152864521a21cac39286fd0d5e11b42a8510f819e37ba886c1dd204f409c890510589b2315287ec6630f5a1df4393855108ee0b2a87cc4d913793c3e3378f0e9af316246bc50f589c6332a873c4df144543860238094a1b70774868c2a5058d42fe0eb8e90a16714bc2e58594a14711142fe509786260adc19b830aa123195478750878c3e132a83ed07d20fe286c26d8a32a0ff13742718cc8a0fb137c26c84e1144141ee51e84e319a541c661484e313e941a620a851e9f4b0cac7d250538b963fda826c22109f609a2823c4150842180a821c46b02ca132a81fc41507e940ee1c38e40a0630dc420e83f4a05f07bc130502b970a0cac6934a43892a290a813c2a52495408614586028f4719d43d1501f863609a2745ce8b0cc5406e2c2858915fd28562c285891429405e2c285871975405639d87878c721e1a807c3231bf140361958df8a01311940125007a4da198a7fec69b0a3d3fde322832b0d1d3fc634f851f085217da0e7c1cf0c913fb6192924d231e19227f4d19d235649327edc37906d6155a7a8cf510f893f362c5865e9f870bd47dcc0df02d13e9639491909f3716142fc4f8b808209a27c4c6410b8a1a327c3cd450b8a34f27bec5c30b9634fa7bdc0f901ee23527b6c49b096231ea745ce8b0f593dae233862e8f1f14b43c78d7884c702f41314f63a4a219827aec69b0a493d66192868e812302440a9478f8f1e16627abc5c11a853d4e3df86628f8f170c8e347058e0a1f1c3474f518f5e493271ec5c51c45232607b80f911911e263c48e3c9e9f07bc2ad4f4d942e161450a4553870a154a7a3c63922613d160f785589e7307bc1344f37850a17fa798c1cb0502091a797c4a5094e124464a4ead8936252a6e5c6451b95021e05780868db7062436d478181ae1e02030c07700c139062bd8e409ca31904756407380e639422b7c4250add3afe31e8ebe9daf16d476b4e27805a389a65ac57b19693cb634d80968e9f09dc3a74edb88123b6a794c69d1c8d37262bc8dc884bb0a2412e4f238656466a78dc0c324251d0605687409e1b0ac478647c18b661f0235fc5a10d7d157e140855e9e2b011c0fb479380ea01dc3c94f13884e3c4614280a89e1f0adc1794f0d862a0682784c0c124413c1e29a85b30ab13c1631682f68123049404881548407030c04941bf837e080a77bc04b020d287e2698a1e980b16142bf8c049d7f125422c8482943f138426f8a1e90a7214c8144e05904622a4401887501f20e1c70248bf918622fc25588d290733afc41c900a9deb191c31e86431b6d251665b84d309be251265bc94d09ae230a4a4c98112920e1c4ab45818b0e16042c58da0995f15e42c38585196d32ae6588caf19553bce24391be83f706ec13d81fa9de300fc06b814502053bb64ce89a5070e267a775c0b3081a08aa773c53f00493b7e34e86029db70d941fd83e69db30d1c1a28313061d19be0e5866e8bcb070c10945e38bc6029c2f24ed7846e0982381c6d90e053b5624b849d094634ba768c1b11c6a06ba720c63b0a5639043304ecf89960fe2762d1a90d193b061958e949bdf060405d8dee9c5b498c93b8e2c9d7f05ec0b78f4886a30a4c1a84ebd881e1d5275dc7b30cc93ae627a86f30dcd3ade3b384789d6b089c88f4ead8b8a1592753c5c50656388a751c63d0cc53a7e0df87549d3709d491a4e958f7e4932749c5d123213a4629985589d1b1a7471f4e8b8e4e0b2a744ce410cc93a1631c868c9d07) (ReplayFast.packedGroup 6 0x156429b8392a52318ac30e82f4a4db0bdc17a920184120d0a2b8c5710c5d35c6273852291fb0c9447e4d53841217aa5d0c5b71d2207d417c4b6ba4da136426f8c6e8a732dac5d041eb8a7207ac2ac4c67a402354c6b84bb7976e319a917d22f00193bd632b92909acf3bd46b34de3855e378a96cd2d9092a12ac610532189fa04228e4d06d1ed2093c84e4e7389a64722738ce711e1639cc77e531f8baa169a98ec60b0d213d6e7ad8b449ed7194c7b5531b8abe4c3298cc07d00fe0c3a98ac5b70ab14c2e84d90b7049a3d9a82fce550c013d7e040930a9eb719cc98a4f559eaa42547af824f20c93d567aa824b04a23d6a7aacf55049a417a53ec32b064a29f298bc32506054c5694b8e3aa50b187c942530d95ee02d271dc4631c751e569868794889f39542275067864244aa7b0d0b11ec209448335313838a0912988c2b105ad4c3e06f811ea61b16dc29a888f25f54c2e1b58024a613139c74a47958b6e1e52983c0a7047d4c160678110a6070a0c123522ba45600321bbc37707e5492e09082f696d7492c2588b6aa4eb1ca4163427784ee0bfc93a5301851617aa97fc423076522463228890976f30741918bb6a5fb0c941a752fb8a6a16dc3e0855d038a4bba887c6ed1cb218026f7c0d51bdd0226868808911212dbe03c8411221d2dae5b48b6b094e2dba227c607089e17fa35bc6390d6e468297cc227039d4bde32a92970c5d2f269728bc8a46b0c945a84c198646306272ec3691cb948ce91a9232a5eb0bdc979c0e30c5d4bc632b8f6aa5df15742ec823ea5d70acc15a8024a52f0ae494b444f8836113a94bc2bb004924d649a8931096a31fa49ac4af094e24d2894c63922514966857910305fe40d2762c6391d89495e144821297932f241988b64a4932b341794d5389da354a55cd25924924a5c697492b957224aa711c65708ce0aec31744a5894a4bac92b4d958f7a11941d94d7d8d26388c6be84eb1b294bb608d82f097432e845c744a59986353c2528d9ca5d712ac2538ca896ab3fdc5aa868ea5d3435485b834b2091248e1918922a5cf2eec1988b5aa5cb0cac5aac32516a94b8e06d80dd0c5d4b8615d82f2839f490c19281ce9e8b14d42da8f44a2f70c9471e4d678c76359a7a8cf511d092af619c80a8925724ac6214ab9957a125455e84af124d257655c8495095e2572716c5c322f520ee08d883a852f0a5c7164d0b8326149a61ac4a312ad2af661a84a312492ae64a684a31a1512b655e8ab9095a125c64a4c4b9a96264424b8d6a9257312c24b892a990b161464252df8b863216195912a91b3321425584af11b1321655184b711b524e664284ab095e24e2642cc85096e255296ec5851d294b6e25584b712952abe5578495095e2372557caaf0946236a552d2db0956125455252db955e127c5514c91a5b612ac24a8c90a5b7321424f8d12a5b3307c24f8c3495ef194c2bb4abd9a2e25642508c88957324f4249896891cb2ae455e849711c92bc657b84d515e14b5e29688a09adb18e431e8d6ca5ab15ec2c28b3aa5a72d042c38b00a5a314b42ca52cf843e386410c52cd8afa36ca73bc6431ced206634f85bd10312dd626984df16e94b2e0868ff89973077465c52c98caa15da963d2b505a92c76195834c8eab170c6fe889e85cb1d541724b0789be2c72582cb07160946e68c091b8a58b39a434751a38c9a3792675cceb09a6468a675cceb1a491ae627386b8a58719bc78652c1896a254293ac0d124e94afe26d8b7295d316245745205a40a153a95ec6530c5e3b9e29e8ee6a577077487e5203a406009273bc769224a116c27784810d22042c73b52b98ed6120295bc5851ea2489a7a9c6391ea53aee75d854e8f0f1a741ac4785a48a1e1c3e245518f0a154295ac1e703e200928dac65723694ace2328de29d771bf475d4e2d84da38b23d8c63f0f610f9e20883e6a563125481350fda1fa11c423987d0a55f1124300512f8cbe44bc34a52ad895e12544af4cef870e0e1463a483189be33ba3ccc8310f314aae1f486eb09e94aa62e18704a54f13646a452a59cb61a52951cf23232a4342382c705254314b42cb4f6d9eda133a94fc2a503ba216a6eacdd505914a7626d8ccaa5371bdc1dc52998b7a1a22894d1290cc54a5e2598c88a52b0c841118f0ca52707cc28b529188ca18ba908c5c324214a3643585569b830c3c6e0830a8bf30a4c2fc528b871e145a944c41f07e94a1e26d8cc4a50b118c90552838b860a4c908528183ae49fe2998516a4fb16dc748527b8b6e156a85fc5b7217d49e62e185f6a4e3005401183929a37010c10d4ce399c6346a6f0c6330a663782936cc6909b631fa935c4e722fd49a60fa855aa4b349649245267894e12ac25789349c13382433052658c8a1a3a92cc4a9095a329a92bcd310962322a5d0cba1094a2dba92ac72f03f2493e152863f05cd492e5c384ab16d549264bc893d094a25627b6c41f0a0d3cbe9258f2f1eda4922925d255249e492a92acd0d1a5e127c63f524f892a12ac646524b994e124c6ae52499a2e126464452478c7218fc31d8bb0a4830484178523f883e48b291ec52f0b82165a184c30b061201fc15e523980fa01fc1845235896a126c2588932a46748cc25184b7191948ce49a849f12bd0af615e82bf004948c60fa8516a3f303ec8fc81a2a45b0dac1fa52298c72)) (q (ReplayFast.packedGroup 6 0x207e319863117162ebc5d184a70b0a2e749e88bac8ff305343fc881f104201bc33e868327b217fc144821e904318c42398a3c903f18cc318863514c91fe62bd857f0ff218cc9ed93d1253a34a23fcc6330cfa1a0c23a84a70ff2207c6c6860707a63a8240fc63327a2298a3fcc6330c6a381407c93d11669053694383a301d618cc31a8885074e0534410857b1102207c07c87f8904318d444187fb01f220820a6c3a7074618cc054844727aa4f6c25393df1b1a15ec0a653df8c6618c42bf8585124d4f6e31993db27bb15fc2c28d32a7b718cc9ebcd370af634fa9eac67d0d064f320a6c3a700de0e8c33e8683029a02a472593cd1b2505361d383a30cfa1a0c246814d0ebe02a430384471b2538163198635094e03e459748858c6618c431a888514cb34e459b80f914c9221642692871c0a0e9c9ea484d8c6218d44268884a7ab18c405492af27ad38169ea80eb0cfa1a0c21293db27b2181c318863507a611240548e0511094f6e31893db0af24f7c05493dd089229ca9efc63110054f7633e86310d06181c53953db8c6229aa9ebd3d727b318c431a93d90af2352c07c8b40a7b318c431a8d4101f22cf29ebca6b0af229ca9eac3a7250f18c494384731a2d4f4e104821ea50f11cc3198d0f0b0a162468a8c7b27a24a1c68653d18d063cb29e7c4af12c14f362248606a79718c431a898901ee2cf29e4c5dd1c55111e33e84470352149a9e3c65505f54a969528dc29c1314bc2e0857f1c114f169718024a7871bfc26753c183a209029dfc1dd1cfd4ef60ac8e30a7774ab44a753b983de4ede2dd8558a76b03140d8532ba65600921bbc46306ed4ece02880b704da0fa29d8c6730d1113ae2758e84a573190c95c8690a75f1164321924509da124495c51f989aa2872067c0cf030247e236dc2ff0822164c36d8bc5033a247a9d6cd79095647d298fc33105560c027a1c5c30b2d318629d931e82eb31840ba8f42a757036406e84ca9acb17543ac4c6182f63d0a5e1cd651312125c6a04b6198c22f0c1988b60a75319b412093110f8207da1c5c02f06ca0ffc1c593a7815a01729d2c285048d4e8e20b83b68e6f447c1918736a743083410c539f87061532802ce6910b93d2e28f80c90a4529be53783e114a13cee79d8f8302e23e327a1cf4b02de3d0a0bac175200922a6454881303ba208a38fc28b0bcd1b86370871e9ceb39d409e81311ff1268e26a89a2a73b0354088539b83a208fa9ccc24d04da0a62916c415245936861ee84c886070aac1814d8985de0d5a36ac1bd04961b5214fc26d053d19462dd8556862319441884c598d2e149a06fc0df0241249e6c48d33094e36820cdc41d06e20ee20ccc4ed0332067c0cd88c48333249c0cc89f694bb297462c892d0332281a52ed39914ba065c4bd5399833e066c46a539786f2133c265923f0a2d4e562db8bbca6cf16cc9b342eb80a601541754edb8bee3b6c96846678b72199a9c9c6870c0d4e4606b81229ccf03dc733506989fe41a426452058236054a73fce7f0c12481273fce7f0cc14e3e0c98a929cf302dc73c805ca71b0a242f2427f809e09fc0fb538b875a4a5c8da5389809e07da9c3c0a9270b176c2bb538383e64e0c16a86870d0235429c1c6210c56462c33f8558a703082c054478589361e129bfd2eb004a03f416b537d86d20e629bdc3d7043d4de618a82daa2c34584554537783e614cc944c2d50d0e15621b7c5b703e647cc8a1855905b20dbc02680fd00491a3631d85cb0d190de631484cb099e0de494452098c5a188424748e5955e23926f1c6351bc51dbe27a815f24121dba3e7c5c50afe1f3a9bacc0106622e6a7cdd12b1b930c841ac472d8b8a37243968f9aa6e714ec2bb537186321b8a9b7c1f30dc5419e18d83589cb71a7493e86070bfe156420d85350bd60a2410c4e3d9c7a396c6e4435d8b86419c1ae536d809e3d7a044c645011120ce3228833233547b603e80c923d90f7e1b2803b0d510a0606383de848701fc14080a883a7090c11f81d306514dae1aa83530d114da606184152426005c1f953678a6a169a9aed35d0e954d7e9af82faa6cb46548ce53639e464d8673492fca6bf0c847a9535d8e724d629adc0f923214d661538302a6af12d499a535582ae48526fdcdfb0cc14d4e15386aea6a30aac19182e6a69f16e45de428da42609a20fdc1bb051a07ea79cc31b1e7101660958058a63f16c498f534d86321ee283fc4e120fd4d2e2dd8f4e9daf0c5c76b41eb8b7607aa988c3152621181606b8604a69319446f24e058c663812730c17f1cc10f9611483e484ab09542d5931303ee0a143e0405983024c12001c05900061892714c0751c514d1e2ea83f4a33f01048cf5345807e01c26e2c31d1b894d0e1058576a683155c8f9886aa67f031c0378450a67b0c74344533b809a0e4a093c12726730ad416b4e2b819238aa3d0c7a10cc14cde153933581e246ba5bdc9d709c62dea6eacdd525f94cce037811b02a148c615d82b90a660e844359231252d41ae7de8f1f025a3fe23dfc7bf113d1d5e85b906b1ece1d5c841533180fa0204267532f823a4bfc247532d8d02181a995d29725e119a603e80810cd2210a994c11705ed4c9e08d87bd0c5a2efa992c5dd0c0139ce2998c378caa08349054c2b9ce630ac26f8c368c93089c324486f89a6137c43753238ab6) (ReplayFast.packedGroup 6 0x18e431e8d550c7635fc1d38c9f0c7e2e648da8971096e43c27bbc6390c7635fc31e8d550b163c2e1d38c9e9e0718e431d8d7f0c7e2e6444c863d1aaa18dc157820d05ee0eb408e92b504313b5618e81ed0dc5343626f8c6c962b2c5407980f713852c5651d80f1163d249e4938a3101e22c52493c0f301ee26ea09dced5027612bc25a8d0c910b22144934efd8102107c0544ead9d5a093412790610806418a756cead04a2423c20190929d5b416c201905c895319fc343835882773b546ae8ed50952345a09acead12f225642488968825f41ac0978f7702763c0a097c135025e3bf2756d3bb094e3ab274fc61f0c5a0bd238cc31302cd1b162dc84508d771b1435d87190e824e9c21a829c84eb09d474f4e759cea3c2a99ec63526794de62df9366a5e702ec351526785d211f48cd4f6d9eda132a35bc3310556043425186b6901b48541988157101a3d4a8b4c227263d457e1959045a25216fc3004fe58b6a0982771c0d902d132d6315861d05e5248e2dd81ef1d21244e05d8ee291fb23f4491832b0662244a0fdc2e103f532be18c91a6995732ac65a8caf197d3f7e2f185e9084215727d8c2b126f13e8e3f380a89f2702a400e83b29dc709cc7714de98a6a14423aec2890ae6084c1dc82df08f604522b8c56d0aea18ba2b5c56b0ae1091e0e8824684c717cc13140e181c24bca05cc75d1bd1017605c805c887b02f42fa843c9d3f01dc74f4f75a2d208027a0c24b0e7d24b62f9892c9573181c0638220929f2ae449ac93524ce12dc258894e9d8f0b548d3804b020535f634786391af92ec625784b51a511fc62dc8ec682eb05d43f848c79186134c4634b619f263e8c1258fb0969f30ec1928bea95432d8460a8323176129fe5d58c5f0646303253eca7d16be0cc45e04a7d86560c945a6448b96c20cac1928b4e890f121c53f8a8d06622a82243ca7d15160c8c54b41cd890e122c0e6492d817a05b2491c8fd124624b279ec5e5044123f647e89109e17412478581351fbd2f2673a9044976f2f245db413d826a04ec09e8f7494f329e4127824b1e8129e679e824d1fc9265e6218a0501f22bba46dc8fb12b5235e94b8bbe8dbf1b7c46b899f01ee265a46bc0f101e629e236fc8db116a03e446b43dfa2be0f7a056c6df1bee1d3a02dc0ad00b54f660228106a7ab013408349c18baa4dca47fc8cd146e03dc4e048fd91fa23fa47dcf7b11f6271a9e8c4d91b1d2d2e192832b169519a633480a89cfb04ec73e4aa397222fcc1918c4493372a8c270899a9937320c2698c9a9113223c1c8487b89c2138c666487787a6155a3f9c20d043d001e040807f000d1fbe3f78495094e22223f7c877093621ea3f6c7ed00fa125425387ef26421fca9e5c08100fe01f4186862d099d1cde14987369e7744848c7911e84cf01ec03f8266907320e479d4f398b763ce29d6c0bd0da94d761068828a00b401479153198032004408146698ce602943344f8f849e09347c752c586264c62324ce1d0c9104b60968fb69bab0a9c6ea4e5b8b6e396a414c0a50146020403f8828a58305c40d14bfd80fe01f418a8bfca51318743109288a53b059c26751f5a3ea3142943c58927592fa65f484d709a6278a5f4c9e509c22fa25fcd28717f213744f2528789ae13444f34309804a0594184519989b6138c4f34ecd80fe02040044ec7863a07b41304e8f864a4b1497e40ef855203bc1644e4b864a4d7497e4e45870e314271bc0c51c312e8e1e08ba29c5713f428f4e05a5aa2ccc2bf8b349be302e405b8e8e838306ec0e082c68ba318fc2e890d09b2318341634d41851638aa644d39f12812ebe71b854c975b138c4a04ba39d9a013c5d74b9d878a0f2c7644a6f878a3b32437c213042d1f6643787d90fd928f60d587b890c329442698a3c8ff340c4264414d829a3aba3d0cdc106810f26319839082f718fc3d0414da50e05340bd83c916d618cc2558589096234a21e4c14d0ff20f0c1e447f9a50e05340bd87f90c6619f434183c908ea3204430857b109a320c537852317461de2537c67d0d062eb2426c67d0d06181a1e4c63307223a820bdc7f90c6619f43188683109a2e741e483cf078632245378ab908960e446e68071017e005c376817b175b4f242ff417b82f637c2537cc8914de2eb2644c6331d92374c1cbc043072d2eb64268bad00ca3a845d7c633072d2eb633e86831b9a105c89f80a9174717742ff4a6f8c6601ac515c3911b9905ee426867d0c621a0c2918e4509fa1de40bd914514563b1c2ff85d914dd2e76318847319111fe65ce84730c6618c43fc4b9d8c6611cc5ce85890b1634da5cec63314cb32042c28c868ff334e46a585871911053694386330c6218d40a683a70e5629945ce87f927952e763198631103d29961d3872b0c624f4467a49758a02392a395c63312ea12bc53293d10e5625f4598c57f1301299625784a7110a15ec4b949758c664f6c9e889270af64b0469449279a5612d44a947f98ff22cdc2bc8b40910b129c2578974910328f407b89c48e574f6c2c2857b0e55208631a8676903f34e46a585791a811fe63198631279603dc4c8857913051cae2578986829b4a1c1d39287029a18c43fc872b08e63502395c0eb2666207c395847327b51cae03786330cfa18c4341863527a2249c2ff82890bb2086c0eb9199094e2cc46cb872b1b21))) (q (q (ReplayFast.packedGroup 6 0x187425c847b187234bc6958b87169608c427381092772055c694857b0ea52c5e07888da937b4774a0689bd0636478a4dec9bd063a47624dec317137a137498b49bd88c626f426584e7162e3a0419282a724ba4fc43e187cb0e4e1c34164834f08e605bc5194b17862e279e8cc8bdc937b055ca0984e7281a477418d8317063a26f426e84e109c62c5c4f38c38962f0c7458b49e7a4ba2f724ded31d137a279c4fd925d9d0249749ac531d89b627cc26c89b9262f136c28a89e095df497498b4997932e0c9498e9316932f265c8ce8aeea8270c5c045941188c6123aa07ca7709c2353aa06c64f19e94b4e566825e9367136c2718a588a1f271428789c693630c8c181450f89ba26c428789b2a037406c969540b864a0c8c4ee54098d021a1c2ff464f862e41f432793fd88c64c8427e93fca1f3138487c540789c2254a3a8c4630ea1501631582bb2519500e53884e11a91405680a9358a7cf104c9f342319a6208c45c34b0f961e46829aac64506623d4c33184e70f5a042439c9354a80303e449253ffa7fe278c07b88baa7ff03e407889168ea31d44264423186460aac1188f22a7fb022c24753fb8656191434086870e4a449434793f98b7e17fa9fbcacd1e620bc27adc32506563d6a3a8c4630212022c3a85365a6ca3a029fac16f25f94fce27089dea7e30c947a953ef82ce4c829f6cd3b14ff13845334a7d94fa29fa9f5c6ff26414d661929358a76713844f453a58c421864313862d048d285650a8a629d370c0c1808f0523fa3a6a960c62b0c42189c31681d11e624e942bb52458662491291cc33123352e5631f86391729361e6338d86a30f48e48c3464182fe4b022b3c6410acd3f8e0cf8fe29bdb09bc6f6515b8c86456a9ccc0b1273101de03b93b2a50b18a494246238c2e188a9d3c029274d359e32d8d668d4f16cc3534d658b6235928b7c671084a19cc8b7871f0019002e06487e700154bd615d92f4a5df16c497753e98c9a15da9a3c5db268d09560e28254a50b11a4942478180261e0271dc6731c75359e31c8d66895b29e425652ad894e4ab29f3ceb926093c46194855d084a3c4279ecf3d043d4e760608764a58302bc9604f05830e4e726cfc61f1e09188e30e862b0c46367a90cc36924313f8e97e92511fc54f962df9222a79b1a742db93cca6834d3c9a08d7ea7c711249f0c03307b5144e15585129bfb37f433053df841a0bc273dc6331cf54b2e25192ca97432e848f8502f82ae4c82587d25125f92c1e5838b0e9f4b16ec18d902e9f130c6c3c34b539e96114428f4ae5842644740d0479f852615fc2e2879f1f1127be7478ae513de2fc45a980f91f4936ce6c3815914ed36c66d88db30b9636e26d8c5c30b8a36c26ddcdb71b7a17046dd53dba6fe03fc8d345678a5e172c2b353bb84d2097c18b93a4a683106c18d87870f7203243bf52f18af216144b191a312d14b6e68c84af12d53cfe2ae8329050a17a23ccc7990bed29e653c849f25b529e653c84a3095e31ea53cc931092a24ca041c08314f23cfa966c1f922f14a2e10b8213850e084a934c2d51fd718848c54dfb834e0d826f4c5b31bd1364631d8dfb0bed205e0ee877d0e4e36442a746098a52182440b85a68a1f0c948d08f530f6e143c7f54fe3896a468228ac3250c723f8c3488f530f9614547f5c70d25f908c641987c30f961c9c39c870d046246727f1c4e70a1e04240ab8e4a84634bf411893168ec71d8c8d04e13990212bc49b4cc38b0e16146614cef99de321c1c18cd08c8f03c407b89f48c2314ac323861084a322bc08e8e128107020c53c8fe304a23faa901c6f7076123fe00a801f020523d647f920301e603e447a520392a603c458d51b78182024a71fc69f1c7d46562e192a0a19303146fa434b81760d2c849c2ff0da9423e20a83f2a0d712348645063840a46d2830c2272479402606e9008a0bb069c8db505b84120cec97650138a02105c290473d8b2e1cf418046d18da24c040d04f0b855e378c9014d9f8dee0ed252ec69b1b7d06ce52e81b3209136762ae84218842394a655cc671b39160665585811e1616242c18d9e9e1716047858daa9eef01bc1104f0b8a8e16049664f038b0a44aa744c323032e05ea6dfc6711b7d1ea69a091f30f5221ac9344d85a1a246547fb4d7f8d3a16e430341e38bb2078a6aac31905b9327e299928a91330c649b8804b234d1e0e15780ff05b11c1e157880e87a3065c7264177a02605dc7d0405780ae18f431d863f0c7235545cc8d7f11320f444b8811b041a46d41d6929700ca2afc10b43d18e0e18e431d8d7f0c7a35541d386390f0635dc3048c9f0b120f447444d838d6a1ed255fc04b008205423c1c6390c7e2e6431d92231afd192615791b480af18f431d863f0c72182c31b8d55173235fc44c8f03165a015c2ea8d830f0618cc299927d23e2075c027892303d20eb455f8025252e047497882c705ea19d439283210c922ffa42dd0d7213a0bfc81247838c722cb46bb86390c7635fc31e8d550f06162478547838c7218ec6bf863f1732182c42d81d727411c1e31c84af1a4d0f461c28d2680af18e46c286390c7635fc31f8b99041a18f46aa8f7720b635dc30483a7193e349c25583850a9a1e0c38383d100ae087a82dc6390c7635fc31f8b99041a226431e8d550a660eb482d929703ea08740218516a0b7) (ReplayFast.packedGroup 6 0x19c00b8371073e0eb41ba8f1127ee484c10482f104be0a2c0f786030b02423481a90030d9a42ba033c11b062e0c6c0188abf00ce00f497f821125a60bc208cc1a91f4500c605192970061045618d8317063a04641a18acd050e46d415d81148233046c18e86850cf64a449768e23048604569ec8ef704bd030e118831717d102b6013831704620c7418d82491bce02b2058cad7139203e45a340ad8d020d0429381930a3e139c0b580ad0186277c5a18add153e2f2c152863f01623d4a061c0c3019b2d2426b89c8818740145738c1d13e20a946fc863f019a46ba056c193015a030c1918df920524d8c6d940c3815a030c06dcb9909ae2772066c0f91545030e9f8832513b62e5c0ac9028815b02b45b38b6513962b6431c8f53054e02c68d780f925cd02b681190d5021e0cc40ac8c5280ef043c0b14027862e08c40b59023004e42da028c58121e1009e0148681004e3d2c0ab81290a1608c423d8317063601440568077082e451488890011bea062c78290a90dca1b9c8f586f306820b7c1a182870516422c00085c7222606fc2e584f8815b046c1a040779ff211ec09481871e0a1b9c37980c321dd01460148681004e148c094850b046211ec18d824901624da412c825b00ee062402880ad022a033485680db1fdd045683b8fe701b713142078eb91e090336094847b037a1d3c3878e391e0a3fe2056d0a920ea40040de80ad1e09014623d814721c609c40c48f1f00a202dc8778075098a103c9554077a20243fc852818b098a103c27a87710dd638e403b8f051e4a455c7ff40b181624352061c4c5081e13d2058c0290d02009c2918157025208c423d831706363d9c0589327018603347fc843121de38cc262810f13c903361388e29081e43ba061c231228a438a013c0271ece00a428d904902fe140427381290a1608c418e83170636092403d936904b2096c3b980c302f200f4054826b019a4f640a7811b06824ba40d2906a819b09ac0bf812908f600840668119029e036c018834125d206947f980530229069605d82990dc206920bcc15302aa04649ec411580ea425483290c321823fcc0de83df1e09043ea05810f140d009e28d80290a16009a043d17727a9009e094847b004e0452018c657241e235a013c31d0252092408c904902e205fc04380270062041c7de41159ff23c1471c86f90c824122087c331139500a6119848d00510306493894d01f223c2014c317046205ac18e81050a1e11ec18d86810d0e00a41a0833506862b3416f81af04d60a2c293883926d210e4060822b03f605640b7892712da410482c859320ad03067c68f831ef23ecc7eb8fcb00ea05fc06a80bb0822398a014c317046208cc0b58501063a04140bc850f08f60c6c342867b0d021a1c124810f0a4e3b4405580c50182214c17f8f831ef23ecc7e78f011e6a073413880291f3a0b8408a921f0d750bfe115832505fe03c4a0042ff89ae2baa115c40927fe23a20e6c6850cf63e0c7bc8fb31f9e3c0479a818900a609c4014822b1f960bfc77587411fae1b2471c81cd06e21d7217fc4031ca63f22115c3fd0455043e18b823102d60c74082847b06361a1c89d883900f64da412c825b0ee6030c054826b021e0a2421c82ff1f1a3e0c7e28f791fae3e547e58fa900a606f436d42ff83f605bc82790572082416417f85930812247a0fdd00b1fba40cc80e903702562dba087c34b03f6402c7ee90292032043c80841fb80ea05bc0688fe1209e415c81c9055207a014c1b2803703f50d2e7c68f831f8a3e547d4834b1f65102607880f315c105e64dd850f04620c7418b831b02d610240bc89d109ae25c24e8c19701e2314c0ac81051f0505e62048179062e08c40b589bb0a1e0c74805815912e203c40828f8c881308c418b89d10a1d08ae204822a82f3143c11883170d0e19ec342831d13763b44060817893a3135c5ff417982d6041458b8f3502f23e0a4ddc50f04620c74440c4d71659143e118831d11020c5c118831b063a2744463850f1376379c43049d193a2294a4f3ca190b12299a1f1cf4b07c527462698a3e937b064c6b849bb97d218e433187ad0e4e467480a93f1097a249a457c4d71a4d1e9e1a7874b0e9a1c9c3d787a6910326ec26989b88c9f4754518450f93f2134c4fa42338d0a19ec34086871e963b44291423186360c5c32782310a1e1a04990808b09fa1c4c2318687091e147c7a5852322a6059c8188653228247b400982332426097c2ab81d71102310c2708a04910322044ff914713f9220627090708f9f28fc26f8a2c8ea7138459145158a2a220407980f1164114564ac88d301f223e2287c681062e08c4990808b02ae13f4389831b0c9e118c998831d0d0a1a1c24788af0a3e3d2c2919153206218dc3298429228247b40c9816706e236041198013088a169c90985570b7e097c0eb850f281e4b9474789ef0f32304c2bc8c0a8a1f143c28a8e8f13de30143cc84e31eb5145628a9147167e30545508e308a2b29f459c8e311819143e2878a3f145a299c81d8a6c8a1f3a3c4f789eb0afe3642118c64f06360c5c18e823123ba143c26e8cf509b2278c28a89f48a1f13744e2850f094e26e2118c31d16120c5c4f389bd0cae0c6c327865323ba08c42708a5b13f6295c4e887cf26aa29649fd8473233908c64de86570636193c18b865323ba)) (q (ReplayFast.packedGroup 6 0x3d3c1cd81eb0221019e192817e804f009c1188ce280b7136c5124059a26e0ca2013c23108f60c74285802702c6379c03380c30646016c066813301d6073439c830301b601642398a3080b30c8c0e687390606034439390d1006e0aac2398059097a401202cc681032604e429180fb09ce1b5c419921f00b103ae06680eb08e628fa075c47b02660c8c07584f50e6205649278e3103f2075c10c413382661d4c4e341338646142c0e687390606036c23989b881b70aac31f8e6102b205bc4938e8f200a4f9c3ef40cd8d0211ec1ef80cd1a9e03e453b40cd8a2a04a40668e4b200a084425e8a50819b0c8c155850b0326148c2738f231cda20cc3e180bb0302016439c8e3906061be410881a280b7019c0b180c306460aac18b802700b6379c118847b063a03341ef82c90e4a1c9c892872f1c3a1d2c88f83030f2636cc3228dd516aa3c8c4489261082609e40998dee819b019c0b180c306460aac1188681004e379c23d831d0d0e092431f80db0312060c12c81cd0e720c0c066819325fa3a3c20487df0e9a139c08587330a3e454c1738445074e21dc2b192d5166503363f3863f06460aac23d85230a4e139c8968e81081239b4419826b017604cc78286e5019a06920e6c6810e961f0c1a789bd1d01062631f832302f619840c987ad0f56148c39c912509ce0c0c74089c702b22cb20c1c24908f6009c0b180670186036c18e81830b1615fc2c28afd12462bea0c1c24908f6009c0b180670186036c0c1863f06460aac340831d031212dc2c481a5039a3a04273852303264bf43ef874b0e9a1ce43998e9b05cd073659c8923167d069615587c30f8a1ce439982e71d360ba20c4c24908f6009c0b180670186036c118831d15e1060e18e86810d0e15ec2c18aff15f604f60f7927b0bfe07ac783839b02231dcc9dd40db8c7e0c8c155884505921b1c39287270e5e38743a5924f06060d3c1a6826f1cc2035409980bb02223a6c37280cd8afe3a62033c163063a016c18b8231004e379c06680db027a139c033818326ca276c26b8b968307019c0c480f903062e3c0b7925c827b1a042918193027a019c0c1818988e6273a0c1c0f9170a0564725413d9baa019a075c2ab0e4e1ce4164830302b213d2033cadb09ae26ba02dc06700b603ac22584430fce02a42ee940881d7009c033805b030608c407583fd01d61a04293806700b6147c20885010352069405440eb8186058c19286810a4e064c28f84e700ce1a1c97e8749224a46fc349405b80b6046c340831b091a0f8a02dc6810636019c02d80eb0d0e0f8c1b1860680b7019c34085272026090c118802700ce0c74075805b0186058c05186810a4e4514225852309ce2a4c08281570d0e1bb400b83751e3601c47888189098a04f446a815912e104f609e81fb1dfe294c51683e114e1062608281fd025e22fc060815911e24d944b740eb839a019c0758443088a365418d8317063a0d8c0c440eb80ce1a0434380eb0512180a0e6c68100ce195c18b831b0d0e0f141198363039a0bc21e2c31d062e0c6c0c442ff8d024e4a0e6d0210685016e3438067265a0c5c11880270cae019c119816b09ce0c7418d86850cf61a04124851b089644fc22291450dda005c70a81cd1e360a8c0fe818900e20bfc7c08f7f1df23cd41e283ff027a016a17fc0c302c60c7428a82ff15de3a02262c8db11f639f451f40eb80ce03ac34086870c0e090e22584451f2508ce340851f091e111423286ec81d71a0420b91ba80cf090c119868103fa030c0b18231063a0c5c18d806701d6139c26292fd03260622262c74b0e921c9c39c91251d02265c430821182b213e2075c0c302c6019c119868103fa090c075811b04620c7428f8f4b0a461ef48a9819308ca105c262821109ae13e669280f91655131634081fd10c21a0428f811b082e1ef423285230326454c7a582118c724ccc3768e8f0b7e1f9c054821115ed05fe1a792512499019e340823303fa090c075802700ce29dc99984c480cf0c6c18b8233048603ac18e823102d6046c06184f502b2053c0a8817f2412019c81244f59a4e03e459642438462090c8dc44c5947e12ac50c4411909e2012121c31b062e08cc18e82430313062415d817e8487030c0b182430d0207f42738231063a064c2044067846606a418d83170a021a040fe86870fce02a40bf862b00ce0da41cf83ad0aae1602204c3251baa0d3c3a4912523660f7a121c3170466046c18d920902fd08ce0138231048608cc1fec3fd11aa28fc2578a7687fb138445742ff863a096e47d88db147e03c45914233863a08c401381630186090c12d85150466139c19291b30f961c3497e813902fa231a060c1590181096e0618163063a0c6c118802704861a0412d84e707c5096e17f83df04b623b427088b684b712bc12d89b887bf2cac26b89c485ff4d9417f836592b20d2e27088d285ff4d946ea819710c1096e192819709ae2cac9b091b284b322044e342438d0207f20fdc197027a3bea0e6c021002e041a0d2c6810d0e177430141898236053c902803f020d05fe40791b5050e0d0a0b1c31b046230aa08ccc230b12313208ac5e10eb102b60f5928c80534fcc5dd402780521a04013851f0a4e14040d480ad022a046c0a88163023105e674f82871b3d058e051811b0d0207f416f8317046205ac094831b0d0e) (ReplayFast.packedGroup 6 0x158a3e5c5c30e0b089c38247bd8eaa092c8ca47a1844618223cbc69f10811b362708f4c89cb1394366427586620aac31c81a32242403c3d687ab0f6e372c0c287390e5e1c34209931f05ce498405d82748e7f0a4c39f479396d212bc48047719966330c660475d85262c722f0c5df0bc202a23a0c0b50eb107460e882448d231a443a0475389ae32723a7c19706a11d0650784d514111cc604f828900e2086a384c4e318e91be663b84e3142d1bce05081ae8dd72c0447584a315e91b9e65889370946323a1ffc3ff19391b9663a84db194917be2f78ca28dc30a4c6fe46938d262f5236dc8ff05b51b5e0d685268d9b282c2718c688d9331f426a8c688d8f0ac46e246bb89a63432334c38714111396270866887ef136461240e781ce13320afc2ab13620c8c4138e61069e03540b9815f07ee1392308c70b0c211a4e5e8858517a511de1538e1708ee1b1a348c4e309ae31b2334c4df141119065b8910d154d18de42584c88bdf136c639411181fa4b1a075c11101d5171e11193788b3f1c246f6459d8d36428a107c20f2591165641a8fcc81c30384090459386320d6e34f81ab06b5158e07b91b08a1f15fc287453989fa228a295c1f31e0d143e31d85c11bf913e634d84f88a0f075c0ae44f98b724cf227ac3290aba0a149cd44c5979a16245ef41cb839617da24ec5ef0bea433224bcf3104c112466568da7202e36e2229c07d0151104633e851e881b3cbc87844098cfa1a141b043ff89a6321a1fecbfd06850f8631e8b9487bf16e4796413b9dea4caa09ac13b02690f1633f852686ab19cc317835388d611a40124317976a31941918c1a860714d408a8f3e858318ec70442bd8a6a1942135cd5b1b3635ac2488d4a84b344742d3412d825a3c5a126c31d10ad08ce31487f88423157c8f282f283fb125461a41fb936628a426e8cf2839b01fc789410f98e633341c28cf880ef01dc08789f083970fec2ca41a3a242449c7fb4179a5fe454a0b7c03f278904ce27184df1415020e63884e3142101d60218398807b055c062807509ce020c8a681b1036a00f41aa828305160a1c843918b02da50449b39373026505b62d885fe826701bc79780508107055c03a84e7018a4c8409984cd0996432404083f10c521dfc2d3867f0105058e6778cfa81d3137c4ce4083a26a147a03ac157039a01d40a3803d01460a0c1458139010618a4074408380ea055c01e8283051604e404181ab26ce028c0a381cd0b2219cc2d3867f0d061a1c2da85b102c605b40b780a302f2019497b416f80ca05ba0c4c1fb20f505b60ab81ab09f60a1c1458283014e028c190806f00ca2d4c229858121e208640b781d7234e07dc0dc81a302da06220d1c58103463a5455d84ab154d068e5628ad115aa38f456541638d0e19fc8c593490c421e8209cc54107e210ba041c15700ea00f406281b506760d54141828b26ce0a1c053832102721a0c2d882630106141c0fe8af700de160487884a50a72466c3e287af249a33d2041c6730996042404141398ce60962074c62b0a8603a201ec147018a068c0da835302c619a41f78347099e11ac2348d9f0272072c2af81c90b6a00f47c54163a12e058c119862d08d611a476c823d042108ce1f784ce842301940e441a3818a06ac09990c90152020499886290c5a0d0c2ae86871c2101d60628157036206bc99083530266058c03a833b1c8602a4998862926ba367a0b1c33901523844316933082670fbc099407582ae03140d89321024a06bc1a981cd064216443398347014e09ac141828b050e4d9c12c86830b6a16c4131842f07e201d4041c61f0c5a15dc94d4061849a018203ac4fb02ae4c8433984cb0a36058c00a80130086010416e82c10c5e084403a830311f60af40d184e1135901d618b808300a60d2c119807486972c5446880f911ed0c5e27089aa860718dc16e86910f860c5c18182bc862f1b7c2398f5486073cd47c7830309c222d2181c7670e4e0c0c53d919115050c0e22c849708f2138477642bd9f3e3eb42f98fa6842308449f483b884673cd47aa8b611f1e0ef47d3416389f616a410c83b901b60b5c0fb81b9042207ec0b1816d046612bc24a896125e2259a131c6290b3a133a12cc28b050609620e6c0c5064219cc0a4803f036206bc99081872662133c265803507de139c77e851b157a0a1c19d81cd219209663cb936a839b03140a481af0b5216442da85b30b6206342cf8163042207ec11984af039908ce879930b21e23d4c2f78ad2842341ec108823312b6255c96e8950846708cc121c4e319a908ce7a984a30463138c6624211945e230c4e789e30d6e28fa0fdc4e122cd07360e681eb89c223120e6c495069506960d281cd121e125448341cd892e12bc5c941a5920a2e0c2518b8e830f11ac08140e981d2019401240759e6a01d40418f8f1d5a061c7d38f9f1f5a103413141a39f1e3cd20c4d0ab1ee209348634183a22e17c4862417f9b6e36f42bc8dae82db42e47b4816d213905be1a082bd1b8105b6059824d02da24b42fa90f682c743b47b29099210242d4875856302b3093439f4139814a0fbc26684cf006a18a4217413389fe1332088c47b2466329c24e893c81f736c46dd40eba46625a464a84b31ab9036e310862b0aed03463438f2c819b15f4295939e81871a0434381ef1e0e17fc340868703de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232448d820d0caa01cc0bbc2af124e0bcc19a92ce80e71dac2c4817680ab232448d92ad127a46843db870d0f5a1c9c106856105be420c02a81c103fe473c27783210fe644a47a9834f069a02fc209818500e63d9a277c91b255a24f48d087ab0ed20834178909121aa042c27783251d7e2fd249ed3d1255a13644bd80f51abd232648d812b09e22324493893b86861fcc1eb93249193246c95690f9058604147de84d91191246e106865502561f9c4d98753121e0cec3f9806b00ca02a47739384921f25c432d8f2f02561b5e36b87528ed72be4581876b15e91d4e10686550fce0bcc06d84250bba02a4384c06b0fe51b5e754820d1d5619544d987e70fe601947738c370aee1bdc2ee8e6e89df136495684ef12be357c31c892889df18f407a84ef123513c6106865525c249020bbcb39165e1dac592412b825605dc2bd85851a7e15ec2c284f08d9b13646c9417782ee04ac2c48585074e321c2c4865b0d991a4e27088d08ac729a42708d3e82ef196c0bb812b0b0a15ec69f84df22d51526343830a89e3138453444ef88b2125475185490f5911fe89686d7015105de09585850d26277c23f820d0caa04ac2c285890cb61f9c277817709e21dc449d901b094623dc22d89e9193913c623f812b0b0a05dc34987e70caa08341d088f713dd05de277847f0d26083432a812b0b0a27bc31a82af1daa249c17982f701be305c09080e1003e035c29d866d02ee13845f8417782ee138455b82271a8913be23f820d0caa04ac2c4865b136613bc4968971016a265c34844ef841a19544d987e712e2406c31a82af0f060bcc773890e88ff04ac2c28d6d0b120b0c278892d08fe324c4b8856288ff13c4349812b0b0a35b423f80f1125a128c2c280f523622fc223fc7090256161434984e112ad116e22d8655137a13bc315847e8e1313c44968693041a195409585850b1226cc4b880b5132e1d4a278c12b0b0a16242788c9312e2259c4a68585127a259a278c12b0b0a1624349870903fa04ac34985890b0a1c246b684f109c23a8c4ab87b50f6e03c40cb86b50e1a3a2c803834f0282244e0ef81dd04e239e2384c9710e111a4e1068655025616143f3891314921a4c50a89c3074223da349c9fb0256161434984a311a11a4e4fd812b0b0a1a4c46849f9844e426a489c12b0b0a244c524494d895e345249ecd6d1a2a24a607b854b8cc63a2c8d787ad0a96183c75b4913927a04ac2c289fb142a244c4a689c29227161446884a30d2703d451d40ed894603b458745498e4e0a9c92185490f4913c64948c4101eb116407b863d1d461eb43b3869281db065475187b70e1a1eac89287ad0e4e18f48d892431d020c9493089f901ea03b40ed84f10d1e244c22e86a48d271a4c74549fb825616144b88a1493f3490c2a4935293df138458f49eb856e0cdc7e19096927b24f4095858509ba138469649df89c234523b5c45909da126c32a847f0c5632d417b832102164eba23fc6390caa15dc2df847f0ed63a122b1cd15164e259c2b18bf6927b04ac2c28a5909b228ea349c54b08f106a6037920503524f4c3f383a3015104ae365812b0cb624f44ef412b8d26277c2c5812a93bf15fc52f858b14221a4e1d38692937f1f9c4d986f70049265e942929c8d271a4c365ca6309c234da349c57f0d26265c52f439d8fce06ac4df912d0f761484365839d006526fe19d8840932f196c49ec4e322d524de0d683568d2719542c587e7127a1a4c6478d63041a24b41d089710c722fd447b8961132e2c92373d12d0a4d1a4e31e893d0caa162c32d87e7041a24b44ef89bf0ee2284434989370dce4cdc57d82af11ee27a44de8c9893d319cc9428de2937f1f9c32a820d074223dc496863d137e27a42708b1893d32794496863d09c2254499b8bea93cb128c24a8950937f28d44df88cb0ac627a24efc58b12e204ac508493d927a27224e8c2b713a20bea4e4ca4509c2343a49ec93d1391274606f8e5e9393162c04149c58caa08344d986350f063c2a4dec4ef08b60bcc17b832102164ae222bc65508ae18b417d84838216120a49ec20d0caa477c4b889bd13762c6461d895111e628d469d81970946448c914893d0f6a0a8c19086b505f6042c09f49bd92e225361068655055e249c17b894d066a06bc09080d70fe6469c1eb86810a4d26ee27090e693670aec99449af81be0bea4d6d26b099126ae26d8cfa932f158c687497180de1fca4b7c10b278d25b626d8cda929b0834178865525c20e9c090493da3421edc3869129125f17c41a6492d866e4242493c15d1daa0c5431a82b70cea1f9c32a820d05ee1e0437b92c6923f316c6e18c5e91ef0abc65788f701ae0bda487cc170dee30da480d2f524951e0e0f8878291f732842c58d8c91ef4ad49b848eb91d634ca478d1e7106123ae2708a5e91d346fc7fb48dba6220ac48b681e703e21b1c31a86752012235c95e853b01fa220246bd00923dd0d7634f81ab06b9231e23292bc915f06b41b048a38f5644943d6878d232a4a546e1488185620c4c8b681f10e8e4c4443bc0d9020521869d685f690af16f471f412b89c22992067c12b019d1d163a2860090a717545de484fa39a06c2422c3190f0d21060d58356907313f4a0848358d36148a406c463101920ce1ee8712901f137c4974805830a104c2e7819d0fbf134c9554563895e) (ReplayFast.packedGroup 6 0xb5a09fc6350f464b0a095cc8f092a320207ac443015103c627184d5146102ae34d8d0b069d01ce34d8f4a80ab195409587e7041a01541d68073015623dc9a082190fe6010494b82f305ee0cec24483a7075e02a471b91cb081206da055c12b00aa03c407a80ab027e24ec26c890e827f01540958655041a27041d683af07ea1c4c07880f50156243c57884d3027d03d60398176815704ac02a807301e203d432a820d13820eb41d783f50e2602ac0e081ff896e12bc36441c1996e046625586ba81eb02ac078812b00aa01cc49a40ab82560154078820d075a19544e080ab01ea0ebc1fa87130232134c0d9cc1f0b1230ea07ac0f103fe19541068055025603c407a80db07ee2bdc0d989c109a208cc08c40f581e206cc095805523421eac89286390b7e1a3c76284eb0642139c08c85db041a0eb4915865513821f9c07a8456815702ac18681c10caa083402a812b00e6036c1fb869b07c507060958055041a0ebc1d6865513820fd40e0430d825602ac02a80f1041a0eb42df85db0bba0c348948321064a116c26284df169e16245e7445b875a19544e0869b07ea1c4c3f382b7278e02a422586071f7215221fcc9150b122472186d34703831c4c8dc40ab80aa195410680ab01b60c340e083f789ce12349af41c180aa083457b86170c5247141d686550fce123c08e87f3233e0862055c12b00aa08341d687e70b7e176c2ee830d22523b148d08321065e0cb43d6922b0e4e0fdc9e380a9091202ac27385db075a19544e085610ad2115c1fc8e6b1da6070403c8ebc88af118c2b486830cfa181c81f84c887ef04ac02a83ad0fce03d607a9296861b03c446484d90ed50b160278d1a81eb17742ed87e70152018c3f940f1874e0152076c161017101ce106811b236a4bb44a6913901b617741a140558256196c03980f501da03c40bb8927058a015424f86ea858b2ba45764055825601cc07680f501e205dc4938ea30f561da42768055041a0b1431c8927025619544e085bf0bba44a4190832508ae0fdc33a82b713a24f1c06f9187061a1a149e043f795be16245714177841a19540bb42c58906110c2118ffc827f162459440ed81ea04ac03980ed25b204ac03980f501da07fc02a820d058a116c1fb85bf027e120a1fbd1a10f561da489283f70c7244a490b83210232115c05a84c888b7139c76285bf0846120a162c12b00e603d407683f703fe083422d8119250a0b1424180b508461322162c7530caa08344e087e7250a1fe4384803481db03d432d80ed095a03c609580f5041a19543f389b30fe601940358ee7186e15dc1d585dd015103b607a812b00e60154106848101e203b42df8483084604fe22186f31eb903b68d087b50d6a18e4894832101da0b1409f8a0d0b122912162c9330b122582076c12b0caa27041629129064246843da86b50c7203b2162c639058a138449490e681e313bc4f3891b01e2065c3d383210c7a3a8c6c1813e8907083432a91c501b615dc30b9202890303d409580730dad05060a088ed09462c4a0a0c495095e23ba07ac0f5025601cc242810ba2ba45c207ac12b00e625c432d810b1256042c095807300aa0f7c4b881410c7203d461d8a99124a07743238e8a81eb13844fe89f701ea22f20a0cc4509c2281a085c12b00e601541ef820d12e219544e0810b0cba2abc2418321028212044a58d0f145e077407881970e520b2a0a0c4950281120e095807300aa25c41ef810b0caa08342228aaf0cba270448984830282252c6878d13145e077407892f90fa22f9c1bd82b707b62a4c8ab93c6828312bc4b292bb12c1042e095807300aa25c4222810b064241140a0448392e21254240c4a312d9042e4898639041a25c48d087b50d6a042c240896d027e28ba240c481125204fc522448192c2231407c854a821725c4106891323421ed435a8639090603b64b6813f146a46843d587690c72115c3d687270caa1fa43f580ed13c60adc4e893c71cee267c08580df1462077426582c709ce183c240496d975a230a241d1a10f561da43d686390256195410689c108b20b1473382a309064f1a162c4e108b246843d68639119e232c296854b0f4a0b1487e491392e2244c4afd2db092a128c4ad4913825625c40a0c3bb0bda24f475187b50d6a18f49f6895f12b628fc0cb80f1200e1e9c0a089131d15257e7bd854a927b346426f8ce080e7083432a87e726824e843f98041127a25340398e37269a07da4a6c7f32742010410686550fce26cc3a9806b1dce0cec9c3493d8082083432a83a100de23dc03981f692772be42c48b2e924f2bd42c48b24921f2bcc2c48b1889db2c0c2c48b38890b083432a82af124e24ec17943f7988e162461041b398aa16246124055921e01541fb81b3090a13b46ab8589191913b64b6858918f512169198055041a1214276858918fd13b602a8d28890b46843d58769224a18e43c2915b09da0c84242491b9ac6162464b48c99b1e1624654476b9916162469d44ef930a162449f413f81e24cd40cb813f054625ba242c5bf01b64f1c085848487ef243c32d812b036604d427883210fe644a42df83d70c0106ce487865b026a243c0d941ff984e162462f4055841a195409587e7123601549a093a10fe6010403981f7055e0c6417b87811d8d01ce00f82b92495015602a88c9220a16241fb405580aa)) (q (ReplayFast.packedGroup 6 0x173c05d92aa84fb46843d5872f224a1eb4393847b054a409c16485631fee3c8c4489179031e4c148fe827c8ac746843d6872718764d6c4fe45559712136e27089d289a3123459a8ba71a6e4d6c531448d8fce1e1c17f940927920d5a23cc319157a069c3dc4467822e26cc10a815087ff4b8c081439d8a660da4905419b88ce116a047c4e31425015666f84e3149100c604780550062066c78381f307fe2c7c2bf839d16350ffe02a819b1e0e07cc01883ff0afe12348a8439d873a015202dd29124020bda018c03100aa0b0c23c857f00b604a40cd8f0703ae12346b384c50cc61eb439388f50595123602a819b073b16cc29a86a70ce218cc32a820d06d24bd4477419b88f215fc0cd82fb891a12120cdc05b025200c404780550c661954299820d244645bc21280e10e3e0bc202dc2fb08f2162c2bf803100aa1f9c02d85350b660e744a98c8300de333426d8d2b043e0824896819a873b3c1c0fa85b323e614d435386710c661f9c32a820d06d24a5c4df8355196d016e17d84790b1615fc02a805b12a6320c1ce81ef1eed0e7617d84790afe016c4a9858b1906350c69e85c30062023c2f18ab3199a136c695839d187a0a4c85d405b8b16023c02a92230ac6377449884250e3e016c5b542fb88f2134417d857f09190bee02a8f0703ea16cc8f985350d4e19c401886330fce195410692230b7e0da4477929725ee0d544df80e305f60c842aa91292371155624a895d09aa250a268c4790afe155426884790afe155404785e3006217bc24a84df1a02170c87945ef8afe137c66e4555811e01542aa8563a446195410684250e3e1f9c91882f28aab01549118425011e377438f858b16d6016c407451781ee12bc7454479811e08441ffc08f078b137c2708a28842333442718a3a83f71a1c3d441a986a6132202dd2230caa083421285330fce0bcc4d9821905e21fcc9188913028e0da42ab8451078900c60fd8055011e1cc40d4805b006215fc23c41fb80aa06a402d8505143d00c602a808f006206a4398865703f6178c58f8d4d1a8a3df415781f31daa057455b821117e2089c84f41fb80aa023c0d4805b09be134c2828ce8806301540478731035207ec2bf805b00620ffc257847887ff00c40fd857f00b601540d4808f0e620ffc23cc5051a3d0ffe02a81a9011e1cc426f84d31a0e03dc31c91a124523a2c3d6860f03ae1d9c23c837b0ab6145c33f86290a6e2314673403180aa023c39881fb0afe00c439441fb80b60154018808f0e621f9c1ff81f503d2158c2c181fb091e12bc6438cd109aa348c23184fd04a107ee04780550e6206a401885630c760ffc0eb82c30bc607ec58a8e8a83f70b0c0fd43ff80b601540d48031011e1cc42b1848f07fe12bc66884d51a461416818871287ff18ec33187ad0f561e3489285051a9a3514859917f07ba12ec1ff45058cc61eb43b380f709be134c8d7860f08f20dec2ad85170cfe18a429b88c519d1123e349895687ff1c4c69141fb92ae264c4c685cb020a0d2c7eb405b811e015439881fb0afe016a0fdc08f03f506a632b86330fce19c429a85b31e0e1a9c3b493b923e6244c9b680b906da0adc27a40318236195c02a86330fce1f440fa81e907fe06a4037933302a6402424783a3073e4a5c01885051c761d7c2aa83da87ff01543e881e903ea07cc0eb811b011e1cc432b86330fce17bc41c81790dca155c33c813b056e1b341ff8583167634fc6da8c1109561d8a372d1bd06d24caa366c57f0b16326a2f7c08f00aa1cc4366857f0b1617ba366c6cd0b061b923e8cf770236015404787310cae18cc3f388cd0cf21a1c37181790a2e1f4403286f506d24a5a466c11b00aa156404781790e6318cc3f38533041a488c1d383ad22de0ebc71188cd11de244c2d987310bcd244e0fa81e900491cc693f82c50e6123be3f388ed9d2247cc0fa8024919b08341d792230fce4bb49c5871f03ea3c1a464d0b309ce3682462c71320d20fd245ec33b05e11fe6748867f24fe0f4c29347d18236021c0a840ad8b7602b2366c6cd1a7d023e02a85b720fa3cb404747b589ae138c673408f80aa41f434d85b7011e181a3d3c4e50b0621ea047c05520fa2e842db87a703ea1a6c2ff8e210886112c3f3808f023601c49e980a88f4f015483e8ba10d3616dc2ad8f072646010c1cd85ff0436110c6a94773889603d23b4c6330ce214d471147538ee61d4a0cdc7e727c202840cd4753a0be1d9236eca431465023e0bc86dd06d2023a22dc657265d06d60a7815100d606d202dc05b08b5023e2db86dd011e1562394d40711991c2679487e7269e35fc6a08f8882f314dc0bc46eba3064b8a02ac0550d911b5e4f293cf1a1d1b264dd86bba1ea28d235ac8cb09c22542323d1931875152647981051e6a26ec51a8ab1010a332a275c0491bbe0f6a268c4df1a0d13162628d110946254a262c4af092a258a019c4450d361eec8dd803280ab15ec02a848500aa15ec246c4e10913137c512448590f628da241cb0d09be2c6a240c973094e25420cdc19b1e21116e52b84e11a55016e26e805a88af0c4c19b8786889306ac5494441a40e0032204c69d095217fa0e9c1d308710c363f38a93061a3ff21fbc17705ed0cf634e87e71592149c27f81ad264a02a2186c1ad006a1802119c441089202a20e0c33d015105de157812101ae) (ReplayFast.packedGroup 6 0x289c95d89b689db3cb483e44eb89c2137c50e92b1136d0fe61fc848996e6138c4e743f989c2137c4e643f5840613aa03cc4e50b0601e43d38489146d0b962dc80c31e9e07bc3a98268827b16e409e410f8702043a164c5db0c010ab65c084e313b908c654d8c5b22d22f0203cc4e500f208c42c5821084fb0cac58e8e691b8508c627280790b160f120d9c49f046228ba03ccba100f1067695f8b86810713848a7407980f213942c4858b1a6e13942c585890fbd01e603c808309ca16240ccc49f0956343a06dc3131479020e16480830b7201e4018870901b62e243b58d0f03660cac0d187850b7e13bc69440db859229fc03c808305921c241fa85b9049217b401883e10cc61eac89284d909be30bc0d18f230b7e17fc34d8d8b113a226c13e4083859201e42b0808301b60fe40cc8a7f0ed506660cc887f12a234d468781b3021a4484806832b0346209c7a987ab030a067420985cf055a1cbc1724199a3260cac6fc8f530326139c0cc8835106106568c982752765036e164808307f2065409486bb23260cac0d191211bf23d4c20987b7030a1c341a68273017623c428584e10fee1fd414d408381b600c404188450dca076644083468107036c04180db00621f4442240db8592036c03c856100620f842aa86630f5a1c9c0ec876b09da4d6c53341d98ac6198c3db870d0f561cbc89287ad0e4e409c8fb81d926b606cc0be900c83b30a9452289a50fee27f40ec81a3201a3c8c58e9179082602ec2798e648963317c6d48ac7181a12361138f3a85cf254468786b717d5036e164803100f20f8424683210ac600c42aa82a50c1e46bc3b580f913cd020e3f382b1262203f418a8845258e0eac23c407980f2009c04180db059213942c584ab033e34da06dc0830c6a01e401387e70962036c0f682c91966162c6d685b90a95036e27282c9010601e4018858b0b262e9c0f691210f561cbc36380da84fb173c13e40db80622e9c31c856118120aac198912905ce16fc0fc80db22da09d462e45938962020c31a8079004e1f9c2dc81ed0a971fc413480bf0436081c798926f05623ec402290090ae113be34d85fe896301e401380830fce07b416e82d501fe12461d692ea84fb44843db870d0346104c8068b1d030a4bca0cfc63503da1b1c3f892c105a9020e041827d0ed613b427784910062067c5d54491806216245b8819f8c7e0a943ed408380f2196c3f380830ed613b40cf84a509561dc42dc8490833f29fc0188589197a2dc4296863f0a9611bc3d8408380f2067c164808309ca162c2558d3681070b242dc80830fce12ac25884911a51136e5b684ab1711124634d85ff0c0e176c2ee8776833f04a403c824908f60b240cf83f923421eb43d587b70e4e4494397870d092213942c584db18b91246164807907f246843db870d0f561cbc89287ad0e4e04a4124847b0bda124426dcf230346104c8068b1d030a02ec139829d0e3a38e426d881d10361a8a26dd191260a2242248c0790592067c32343f980622e241fac03109b5067e01387090f2e139447d858b135501e603c81958ed60b2453f40798b261b342c9864108f600c432d87e705920fe446d8079064215540cf84e50922162c62e88a7114a34dc0ca8980833f00c42aa847b07ea21fc43e89511a6a06cc0d1900d1ea6173c2e68185033a067c8d592aa87eb464c0d185bf09c247a426f84d3075a180452a844307ea1c4c6724195834640347a985cf0b9a1a4a03cc03105921f9c46d85551e1a19bc111865308f61b2c03c887f10fa25440d991210656068c80687ad1ea616fc2e785cd032a06740cf878d0aee4aac29484bb0b311b2e62d897f201a065c530407980621554786866f0446194c23d91930656068c890900d1ea616fc2e785cd0f5a1edc8f484df09a606142bb878d0e1a14a41a68599017601e443892aa87f3158401886cb07f22114398c3470dcb027c10592ce87f300c453e880f0ece1cc4372850b07f209d48c943f997820fe44248847034640344028f52901f2d7c485882f105a2e245d28b4d27e23f8c587880522511b2e018865b09ca162c2488ba715863024890918f22d1164e32080310fce197427285890b16164c5d58da91a762b1c6068dad0956089c3e8848d1e76317a2c9c0310fce190432e84e50b1616242c983c309562e2469b8beb0fa20cc41c890ce8b2700c43f386410cba13942c585890b261f4436547df89c2298a3e8c34106324d3451e8347014e17743a24593806213942c4859314fa43523b3c4e50b122fac13a81b28e63316c394c275180d1b96882827523d230022c9c4e50b16162442285931a6e13646c6465d8c6a19d4158815d2622079c0f880fd1dce235a320c27d0ed613b4320865d095632cc65e92bb154d19062768a7f0062162432046cd859217bc7094693830a06740cf87de84fb09f416484e509561aea13ec27d0592158c16483210c1f00c42aa90272342075c3d5925504310b262c484e484fb139413e8589059217be25b84ab12a10b262c482c90ac7456448742c980621554152863911e646ba13ec27d05921392268c4df22c10b2601885890b1612ac1e18b891a6e12340d983910656433a13ec4e5025211ec2b080310b12162c8d087ad0f561edc39391250e1a13442aa827d121e2c1c40e881b15da40347fb8f23163a06148f484d30b9a))) (q (q (ReplayFast.packedGroup 6 0x8c418c8305113e1eb43be878d02aa2dec24e85550f7a1a520aac079113e1eb439c869f0692055439f874909c2134c4f6880d149d1d265f78a39242a135c0ab93211a41055603c8f9b0b860552182c079060a2e445d98bab09872d5c54584d3044e2e64419878e860b01e431f865f0f5a1df439c878d0e92500c6bc8bf315760aac1138775060a0f7426187131a4d1d2669d8ac7181a36a42698227055635dc81783048e532d443c28a868d97313c13a8bfa892f01e444f87ab224a18e453e84970f8e1ca22f2c07909620afc5c88bb312220e142f242bf80f218fc32f87ad0f6e0d143868acf069a318a118c0790cca1eb43be82312642055c15f8195097b2dec24e85551af21d220cac739242a065436583458e721df46bc8344832b06545f542bf8efa12c4a0182bf1af22e42118c0790cca1eb439c879117d20afc13a82311b96485439f84bd189d0afe31f8739057e12c494394028f4f12ac25b88d90bde24e4482891712b6089c31f833125511e465ba91d28dff2e2426c8b9a8cbb2ff432e464780f2196c37f83a712e20abc32a820d05e60bdc0bb868106320c5419a81af0fe60f5c878852702690b6e16d86468f0b2d8c1499260869b0a4c1a68b1d18311d3e6a48bef04ea30fa1a2c2bf05b60d123a4cb5b25062e4239fc63f0cbe1ecc35987ad0f1a44bc29687c70b861d547a1833110c11bfe03c855120fa3ac440c451397de344c19885128dfb256c27088d48c8328fc3a78aba83472c742f981a286470ac45fe83a1022105ce03c86610f6e1c343d5872f0f5a1ce470b83230c8205cc365c9ed09c22fba320c95f0eba2aba2f2cc511c2e1bf431c87b3172212bc332455180f20fe4242854b25be090a24eca8109c22662191ca0109c230fa0b9c63f02e63cec19193510e7e0d3224bca7d123d1236975878482e712344d88323201e05cc4d0851311690f160f78220830712740c1407980620fe424b80790b9d0b6e2e181a280f301e41e242bf9a922fcc6228eb5157507ee4a084a3198901e603c87e70e9207cc0fd8633057e179429986ff1d2219e434382db0aa2040c46b80dd01b24e5c4ae84d70c810afe3f380790e92470c0f981fb0d9615fc17d89230dfe3a4434382db0aa2040c2a580dd01b20afc9cb8be904ea090a3c2d37f003e4b1a3b8c7bb073e0e623b5c7e703f707cc3a482d905aa03f40fd47679b5a15ec6da47538b96068a3a4c62b05660ad443592928e670c6431a81ed0d8e3714960826082230c5408893108db714cc3f386ff25264ddc1c692ea8d7307c407f8d54878b0f1408545ed89c617b435c46638292149a1e2c3c50bcb1b2c2bf82fa878b179403c907d078a00c436583f9090a1b6c33187490e66230c25183a7145d1cce25787328e931384271894109460e9c66246638c7e1214813866303ae1eac74891250cfe147c273922704851cce26f88c08db700c41fc806f0e12152c36d82428e131a7c9294345868a311237fc1f5193d1b6e15285c31fee36143e281d704361ccc96646cd892a2912365c497042107f60fe8d15095e259a068c0d1094e12d448246b994d215ec5314693943e193e32084e309d7135c66343c5892e01e4108857f090a042c1e283a705f5121624291651471121627084e3199d0f1624b821100f2090c2f285c3078a0f4c2bf803107f2121426f8a25250213aa242d07d090a28bc93f889503ae1a1c8138d85094627d43cb88c28c83287c32743c580620fe424b82110afe01e412185e509c2138c43d8cc507a641f493f889503ae1a1c8138d850946152c3cb894084230f14108460f86361e5a2f6c57f0b0a23aa0aacd3509c229820a9c15501ae054a2f2c4970b9f173c35d85850421173e1e28585137515261ed83a107310b9649182e4892f01e404983df20f90a3624b821a83cb00540f2828c89e740c4266448b89162a82186d1891a39034648484af170d024e03c907d0d3611141cd8093048502ae6a184af1315024e049830d015641f403c859901a211260d78a9284ff152c8af83f881a311143f380d10f7605841b492b51c4a0e62049c0ab00f21664049827f0a9215ec01883f909e6121213fd07d00f2111401887bb04fe0da41cc80150c02097410c430da0fa01e42228449061a2112224c079015641f4224869b088a18042df851f09ce3a143e1872700620fe427984850af645f458545999caa4aba15fc2bf0b3117366a184a71b2d166618a81f323f603647d844b189622eaa240cbb109011026110821f0bca0a2414384088b271bfc16b458b9546137c5c08c3306462f922b1cb9f09b22e32164c787068e082c9bd932481570b2403c803107f241f431f84450d36152c121832b0156147c35c874884871f3c27082428a9741c427084df13e5067648284e11171020e041819c868b152c54c433d868a0cf22a5cbbb22d230fa19ec2b1062a05743c881a085930cf403c803106320b24422934d0a96220442742c98d3a1f9c0378dfb043e082c11982c90151154615986da8a97211418c8445147a4c940ec433d80f20cf42db84ec867b00c41fc84f322e201e483e844500620fe42a58a35133e286c86d84d50e4e28c4549833d0e96064c838885d147d152e01883f9054a41f403c844509ae138c66391611996333c0ee855106f62a4c19e83db0f7601b40d744f38c7e138426f91611446) (ReplayFast.packedGroup 6 0xf345d142dba7960c2215fc4c517850ab603c90f084ff1a6c3d1427b8dba129c24d8a2e84eb14cc0f982752525048e9c88123056a20520ddc6c71b8a07b431a827e833f067c24a84af1231067e48b84a317cd06361058216800300040c6831d033d0636000818d04f6183c83e418d80021b1c00081ed063a18d40dd8733049a45b433f92c110b206341b0428d826a43c20ddc28d074e0ab414680011daa07b412482c30ac201e432d834104f61fc41ef8f31026a06ea156c0011daa248c0b0812306f60a3432d83e104f61fc41ef8f31026a0ab213dc2bf000106ee846910320f244240dd827b00760784381862485930e141c18940851b000418e81ed051a0afe76a8156855b0d0403c9003211a440c1708a7d23ea2d8c91a8bb2851b16e414680bf04d109fe11092c109f62162000c0010a6607cc9498e910d0e0b7436d8369267509d65ae81a3809a10b20abc5510421000600081a30caa0abc10682f702ae0c649b88caf269a1e040a18ec682af068c0008157055e195410682f305ee305c0bb827506864c949e983d70dc9068e00081a304fe0c643f386b9269a1e1c2468023055a0ac49888479067247ec2ed8ee30c020d4c1f5875f09910ab618c878705921f4213fc1a3000201e413f8bfd062a0ac4088815d0046008400b853d0e8e0c8c19e85dd041605a498683530992139c121854b1d820fe213fc34100f2090c2a583f9044f0cac86b41a38002068c18c88810f0e0b2439841a3800201e432d907d044e068c222824b895a43c20d1c69b00f2068c13f8242844f01e41d38243249a1eb43be84e5044e1b24242854b1af214b44b6939f14360fe419583d0844f01e449c85ef095612dc2968c8883a30e145b941a38cb624ac4af81a50a3e0cac9844195870a0e0c5eb4001800208420aac52d1c2e11b4357400180f2191c0aa8655055e08341798321000246d40ab8319032a090c3e38484832b01e432d80e103463cba0abc2af0caa083417b8157107a051410b41578caa083415782f302ae05de05183fc82af0abc32a820d05e6305c4d989c506e64ad2070c157192e1254645400182aa0abc32a820d05e60bdc19086470c6a01e412580e106324dc444c892d02ee1e0498981d10f8e1efc15691c1032a020444984bb000107469b881d7055e195410682f305ee0c640bb8639064201e40ca81d1096e1f5495287d283a321949528862832b195410683ad11ed038612582af0caa083417982f7064218d403c8c17032a03840bb80df024218a4294853d062a035c0e88343107a29e405381d7113e1f1c3df87ad09ce1df42658ecf0a9e000425d8d74832b0abc32a820d05e60bdc60b8635023a4acc0ca8bfd062a4b1a0cac2af0caa08341798c17066a0d0c0ca80a3044d092e1578655041a0bdc31a807904960c649b8889902ee1e048dc82ad8ce6209423192bc84fb12ac25b895a84970abc32a820d05e60bdc60b824b17fa09d618a815d044e05da125c2af0caa083417982f7182e0c8431a83350686028c0ca81d7044e03842948a791d76261462f83d114cd089e1578655041a0bdc31a811d25664ad20cac83d268a085a0aac155032a15420d1c35d1921065618c81738f2e41f20abc49f095634620aac1550c8e139431a856102ae05cc0ca822710ae01e41f0865f03461edc386824b16c624345438351032e275a125c7b30d66170c4518b5f0bf22a12113c4e5032a220413e419587c201e424f84b712d625844b288a3249905ce1f084e500f2089c32f87ab0e5e092c0b983190d3e0ab45bd82db09c2291c46786b713d905ce03c83e1044e197c3db870d032a1ca403c8227032a125c3a7838507c205ca125c07907c2089c2f2940304962e449438baa84970c6413a824a855b37243e3424b8d3e358c4c28c0d021a0aac6e48826844f127c25b896b1232241c46e896112ca0aac19882270b8614b439e415782aa191c27285612466055c440827d0346020a0abc07907c2197c3d5872f0f5a1e343be82ad02ae0d2415f85630dfe1d548ca8d79225e092c54042bf80f20afc16d84d91ab2300c35b897685b7144c4aa42bf8e7e1f1c17384d926e90ab603c83e10cbe1eb43be85e5063233fc1568d7904ea2e42156d2a71b3109d61f0865f0f5a1df46bc912f1a32256c0eb92cb27220b720abc3e100f2197c3db870d0f5644940ca8157173e24345b18fe316a1055e0ab8c57189249145e2415784ea14341a68a9482ab191c272856100f241f40aa865d04620b6c156815716f6065644f87ad0f1a18e43e385c30eaa29f424392a1052a44bc14982270da9055e03c889f0f5a125c1a2874f09a61b2c990815703290ab6118865d00f212c415682bf09862eca16dc2310cba12ac156863905b6136c5a38a81171a2d6c19287ca85b718e403c82db187e2ad47b1834c85b718e42e182db190a2eec54c92e70e090b6e53e912a855b19745f98d4915762e441138737188a08c618c879682ab41f432384e50ac201e40aa8bfd11b608c413e889f0f5a1df425e81a380f2227c3db870d0c720ab445181a309c226a43ae8a00834701e444f87b70e1a1ecc3598c3f156a068c2fd42ad80f2227c3db870d05b62b043ae8c5a84fb0ab403c863f0cbe1eb43db877d0e1a4fb437e94031af219046224231895612dc46c893912b6249448282930c7209f20aac0790f4e)) (q (ReplayFast.packedGroup 6 0x88404983190c6a082c1f3c69d1b7d082e0f386b901260c643cb821f08823cbc22e80910fce069c246802107ce12a41058f3d223a0a24079420b8bc2082c3ac83ed01510f9e14383e70425117618c81e7088207cc3f9805088831a648d2866b06f510e6710842e87d73f7c2d341d183a22dda142c285047d052646888cb11a622e4461863f0aa503ce2d3843901020b8a049c31901e6024c0a4934d1c5e0b720a4c093044103268849107079a3caa049c09301e60c640648e370f7103260a481ed012603cc4228881043e0a1c06486010ae63882064c319019206c422180a9068e00641734149a69a03ca049c0f30126049e34e831902921e5c1b08359234e4c443f38127073e1802093cd41069a1d12049c22101e6049c34e831905a2371451e934d1bf61c6c79790f1012633d2093c319024d09ee8b682b304f5049e8d38126855b32446b48d47092632ea079c0f30909049e093815081e703cc32d83eb095a0ab2219d1091e660f049d19114881b008400b810287ef10b416e40578f661c0402b43eb81e601e432d83190f2e1032001c0b704de0a6438e91ad239e000a117c22f02bd0a06140852282470c64091833d855e0cf21f3c3ab0151067618c863503390e7e145834686f7087c109835884f74a2c1ac423184f608c41e683bf1e3108c679083c121bd07ae34f88ae8377170c3cc4183830612cc24c8968830725e42508d5c821b060c88c90cb0be64452079c23106f603cc30d84ac81e716a437c80f30b520434193419d995e0b9c32a92e2821b0c640dd8275110204341578655041a0fda086c1231ff206742c38d61130604345d4419d833a07ac68b810d171d06760ce895883d707ac086839e83d713844ed40f38b520c9c6a5899114e603cc7de88ff037622045688c1b048a27e20cec1eb033a116432586b50a5a0e145d784e1055622ea118c23106f50e7e2708a4a86f716a467a436f886634221aec44d21d10d360538346867b0b5416b804b22950c9e07d835c829305241b0427ba1d63c741e390dc8347068c16e42798c9a462a117c4ab092a134c64e8c9303ff195c08d88388233125425584df02321414635417d83fe32da02bc05704f208bc0be856509ae28b213cc4d509c6294c2b28a4c845f1ed4512417d99da1594673415789d6286a09ed173133d03c607884e3134503c64ce84d71555015e31e805709ae47e2068d35927ea467201bc03707f100ee0eb8e7e806f00dc242403981ca164a01bc15720fa00ec0688037007214142a580f10fce0dba078ca1f04f100de0ab803b01a241f431f80790a0a152c33087ab224a00dc50f810b01e242fc2e840f181e233548298ccc8073055c01c907d0d3604f201cc157007241f4236869b0b7218d431f854b00f219843d5912523724cf413f88e90682110201cc54b20fa034401bc12900f21b240858039006d00ee068803b20fa05f4243815683331a4424f832282fb08bc0be803b0c7e152c03c86610f5a09e43be84e1033109e631f80790cc21eb439c86c90a5a385c89881d702ba09e42718aa91d6a2f5a13cceed1d6a278a117c22f02ad066624a8199143908be01d83eb01a106667228a4482fb0e7c01dc03b021504ae5e7849f17cd00ee0ab807901a200ec095817d0c7e19843d687272322066423981b309c906662e881d724fa00ca0bec63f0cc21eb4393827b09c64d6c664849b1989057e68a849f190d04ae08581570a9601e42e881d7007649f41bd403b81a201e401d810b0c7e19843d68727025200e435d935b0d9903be0cc812a8077152c068822f021600de03c81290a161b2431f86610f5a1c9c8c885d1006e1eac39782a505d61edc386878d0e7214b48fa878b00764a7c0ed834d0f62138c07784d702fa09e422e815f1c9a1a94193870f0eb6498c95083e70ee908be8ec854b00f2034409491df20fe00ee31f912f23ea00ec33087ad0f1a1e2c29687ab0e5e1ce439382a52322076c3d8834d05d60cf422e845f045d121e00081f306de00cc93d8011003a0e4a1f5c31d0b72093436381ed1b8a03fc13483eb24250dbe1b781f30c564c5223cc0a127c5065e36086ad0541034615680d1032e48ec48640d1832e06740cb82ad00f2196c25b84af034a2d6c068879317220e9c5c5924d0f5644943d6878d0b9642cc8bf912b07ba12ec389902a832f065c230c33912d9065e1568079096e152c0cb84e50c7e01e433087b70e1a090c0ab938f10b9065e31f86610f6e1c3425784b51466065c42e8d3087130a4c0fe411381b2370201cc63f0cc21eb439391910ba200dc3d5872f054a0bac3c6852d0f16385c0ed803909c21e9407784e309ae0d9c354800f08c21bbc24f8388807300dc33087ad0f1a14b43c58e1703b61e940698367022600e2236c67309f10ff62e18eda87d716e404f93a504c10f863758102873f00042a5837b85f61d4c121434b86962c544ab4005800a39ea1aec5e321e50d462cc8448869b44843d5863f054a05521a2c39f25d50cf686d827980761e2c296863f054a46440ed87b105d60d9c06986ab0d5249dc23084bf09824b443ba89b104f2498a19cc4df09c2230219ac2330c0d0c8e19184e309ae335a191d1f914810446158811082f314cc0bc42e187760b82107c53f041d0c263219266838b07149d443059b3a169a173c2af1d8d062e0c5876e85c3) (ReplayFast.packedGroup 6 0x198a0a4c04503da16d4826405f89f60882016c0fb0bc641cc793802d00be1af436c81e11c4e06f4844911d214d047e3f3848c8227047c0a48d38808b41f430d804520fa003431a811303110b5622287710065097e03784450a9108c62ea859c834713f43a84045807200340ce863503464e0c0f982dd05aa03f431686270c4218ac159804502e1068e364907d001a068c113c2110a960d3412183f905f6171422e8c8503ae0cfc0c441d9a7ae352a0d1c00d068216bc0c482110a96090c1fc8585044d06760f88e2482c7008400e816282ff00840b1c3f106a64a72042c9f117ca021454b414987020e1467e411f87060e14669407ba236058a022cde90b663d7c27a4039801a00e40ae81f100f500e683e861b001a00e40f6824d07ee01140c480370b6a09a2089ca5d006d00e6006817120fa00e431a8a5c812b0d9435a848f0b0a435a046c8e111c6237c71e88e6807300341a08039069a00340c490d5216223941c4892a807302340f981d7001a00e41d3809508b902760ec817e812b29f45db91470915023601c845b07ed018e2bc89908073003401c825f00c637cc06383f703e60e4403d84e5069a023203dc2b100f64c42046d0d321ae0efc867403980720ac4988815d03e2003403dc113020500e601c800d013a06bc1a0807a807300e40f68220807341f401c82d70c423794006803905ae18841a0907d023e04bc47e808d0129047e16b82b5023e1c4204ac4ad21a900e6206803903e60b540d1927f23fe0eca01cc40d20fa0e5430d800d081a0d0411880390de6047c1b1922b0a3a18d40a4403984620034206834120fa00e4221922b012905269049153258e3dac3764095a21e067428e408d9072251201cc03903e2088201cc231007200341a091ff1cea23f4046840d20fa18d40818149083214642de8095076105269d58148846308c4272434d8a96162c19583f885a3178c01b8bb701f643620b8c037031105261a08149179225120a4c7910b160cc45f4409589ca23fc1a08635085a02540eb82d104ea1604098834d20a23dbc816817102910cfe34b926880f74c6419f807b00fa39c447e882b0f990d3647e834d02610ece1da92ff24110d36245857d14f90c661d98e591b02029c0e942ed98c214ec6b285d526350b9e2d892ef06510aae0b48dc0821b0edc983810c82e7221c24a888c801b0c640b9800c83b31d9c2bf85851b4500f611f83ea801b0c64006907d03d600f43c384450c0207641738019006a2b220ecc319007a1e1c006907d088a1804145869f038a0f7c0ec403d863241f431a803d16ba093416b862705561a7c94c42ab807a0c6416e81f126220b5c3f392eb056a18b4349828787e24a7201ec319007a0b9c00c800d20fa1a7c1ac833b225a07ac8dd80a8807b41f41ff87e703e6075c18c81eb0d3e00341ac803d157a0e9422f8358807b00f418c907d0d3e0ffc1ac81f308d905660eb845c807b0c6483e869f07fe0a1c1ac836103d61f9c1a6877f03da079c336800d0c3608540f88103246e0e9c217800d0ac20c8406e80d900421644176803d0996139c0ac81a50312067c4af82ab24bd056680e8f4920320564808428787fe07cc83e87e706320b44143800d03e2040c06c81eb06162af41d2846d83ae117e190845c850f0ffc0f8907d03ce040c06c831903da1a7c16883590cda3b64143821e88bb1b2410882fb1c7a090a1ffc00d0c6a45b431386210c560ffc22dc0690441113625781fa888320a409d4439806233d20e4c54101e607242f444378902451c44244319a0a138c5354387870e352a098cf21209604c47fd42ed874a14ec176433d98ce32ac6c384e91add09ee8e480f0801b41f4006831903d61e5c12fce1900e200fc16e424784be09a42da8246825b04b47fa404187060e14554400d80820034350804184f6010432b82af20fa0cf417b83190f2e0834173819b8042066a19ec3190f2e0cf213dc27b20fa0c643f3843105ae0ad4159869f00820c6495a83ad06f510c683e87e704f60c6434f804103ce06741bd427ba0fa01043f3831905ba1a7c0ce827a885f00040c4400d8e6a0032201c42b04e90f9e2a0862908b60b8a0cec6350442012c16881e7033a15b410f427b863209ea08fc4312672047a1a3c41908a109d6338853b0339082e01a8ede838b16c4303419d9ed6231c01241839ca63cfa0b1ccbf18ee10dc6534127a12e0cdc091c0df05e1043605a843881d702d471087c080af015c32f40c98a66378433c8556812703ac9198182808302d4064810d0632010416e863522da18ac04986710c420574717862d09ea19fc1b0410d8082032404985b509f6407a020c0b5019204340f680930082048c064810d1c320c6471b83610cfe0d5c04f8093008219c431a853b033a1d641a393110ade040a086c0c903da377c04983190f2e16a4797812703e607142c08f73089a0e4488a9109080638840868162838b0c6403581ed03ce01043f3848d016a14ec1d581c509523c420e2cabd0cda1dfc21740c981260c6431a83e70442024c10580c903e207b4091c0b5076a0edc71086230042029c194842f0206071425440c98442082c18c82750722139422081f1041619ac256831904ea024c29d81230ce218d410f857501920ffc09740c98ae60324086894888830c6422681eb1c3d0fb625680508417)))) (q (q (q (ReplayFast.packedGroup 6 0x5260ae81d7029102d605a81ed043902d631a800d005a00c40c580b5024a0abc338821d03ce07c422085410c52075c21b84fd03464cc4128421d801a00b405a86e30d02087467183e309ce30ac0788e492372089e3cf82fa843b00b441e800d0062062c05a812527d641f2092c65b12be067c49588e503fa0afc8bd85c5024907b600680f383ae058a05ac0b503ae03cc006816397d230ac8dc832508b902d60168783107a1b8c07e8687016a058c0f0803c82c7082410c40f3805a1e0c0f681e7043a0b4c07e816300fa01fc04080a3014a20a4131837d01e5058e3c1816327b508760f38783234e1a1c10e80b51052079c1a982872569087608b846702a2187410a803d05e20a2c14185a683db00b40068783055e18d441e86e301fa1a1c05a882903a2187c94e83f1004a0786102821883a30d54102924903a906f644184951115065617b818d9de2085a0c5c02d006243c20abc63b225d00a60ab802917e62fb40bfc5c50bf1055e0ab8a9082e3003438392010c9105be314933082c3055c0acc9e309c62f5a0abc4e109be27820a4c6c9228e0bea09cc41325e5035606a818a825b3b8c8fd41298c6a297483e412588aa17e208fd12b021f0bec2e2821081db491c33087ab224a0bec108854b1d4e0fe206ed29d0d25026e0fe8c4a8083360404d8328805b00b407680dd0081043612f82d481db03b4006802d062a0c74020907d0c361a1c072817081db00b40068315008241f430d831d05da05c2072cd810632008c08f40dd8d0e13b203ac0751c3102565058669142100e608980390b06043a03ac44b0c0d010602080750ed603747bb81f126f901d6006802d062a0d0483e861b00ea0b4403a802d01ba0c7418a86870a5602540f381f102c24db405a8138812b14ac03a80dd024a04a203ac00d005a1a0402080dd20fa043430d831d062a19ec31a807501ca088416981e703e60b3404a865301d901d683e800d005a1a0402080dd021a186c18a86870c6a10ac295807505a6079c0f882cd04ea0252086c06d0da6043203ac52b0a7600b434380dd062a0c7433d8635025a0b64316862109ea0dac03a8220825b14ac092c04d081a0e6206ec02d01ba1a048a440dd801a00b418a86872286037409281d7069a1172092d07d001a01040168681044201bc03683d7021b06bc29340dd801a05c4020802d0d0e003418a8341063a18d406e810d00d201bc09281e7059a100c1a690d511ca24ac7db90cf216211d414981fd1a950496016831d00821a1c8a1810d1bbe003403780690856037418a82d905664bac1a2817f069a0d040928f6111c904961a68341220606340c4410d805a1a1c02080dd22860c7418a867b001a18d41d38149059a02540a8821f1c9e15c204ac34d024a0d04096809481bb14ec343831d062a19ec31a82cf05a60524034806f0206043406e856b0431052629d821d0abe15cc2d3412982920b62086c5a70abe086205ac54302510106006802d062a02d4020834d03e6056205ac10d005a1a040f6907d021a0104016868102ae38bc05a8e2f18b1055e6f381e0821b00340b88041005a0c7418a86870632008c0864149805a1a1c31582b3037a096410c4041801a010483e91a302e103fe01b8cea81cb00dc05180a5029102d606383470a4501060168315063a1a1c31a842b0082079c0f882cd022a09d405a40418c6a00b43438315063a14ec02082d90c5a19ec31084f5056614ac006907d085616442b0834107220d340ab80e5210a05bc07f82850e81039607284e482af14ec2af825d0b4d039631a8687062a0c7429d862d0cf6188427a80b501ca4c840ab416f856a0acc2b090850922005c07f823f014e4fbc1f940ffa0de42847a090bc8083003401683150a560d341a0839102de433c18a800d063a14ac27280ff01fa0b3c29d86870856089c10381d504461b241c18cef032a01041c281d10e6e30a2113c02502fe055e3648383070a055a0b7c52b072200b418e800d062a41f48d184e5069a0b3c29d83410cf61a1c31a88ff081a089c123865302de18bc2af855d0b4e177c1bb4247895a43ea0b7c53b085618d4329816f042d089e08986c905920e0c0ca83850b1212dc1138c291d12286a08ac53b022a386c2ae4227939a2dfc48183d116b107260e4833106562ee20e4cb45064a2d62086c3190392150408641ed9fd60b620f0c3b7076a029c011886e82530b8c094807f01e507266c0831906ea0ea479f41bda4ae08620cec9890b8a26520c6ce490b0a0c320a4c5e700fe0d04456881310a222cc4588bb71ba101160228f7d1f0d04e679f80a70079027e04f80a10bd104a62f182e30b42166c05181c8823f150417340459a9a3d5c6a440398b061624699402d807200b483e861b056219d431a8bfd02221bdc1b983710042003408f86590ad215c41d5821f00d60aac0228170823f1c4c155405f85261cb2022c139047602a2016c0451b8a18ac9dc804503da00b419f907c805b01140f6802d0b724132016c04503da09240068341007204a4161805f077601bc0a48037176e00b40ce83a1023d052683e800d0292089c36441498072011402f85b504ce06741d0848c80bf41f40228039001a0e442728149006e044c02f858101f6178c885405f9b8a1884313862d049a07b431a904d031a017c123418d8cfe027c053818d0d8a) (ReplayFast.packedGroup 6 0x1a7c0d580b50dce3d5440584df100d057e420810300023c1c024815d84320fd4337815c812f06ac41d4049a0fa396c00e80491e0e057c32d84ad0a0a025a0afc69f0356149c291841908a2031c82e8d89042d017e15b8313066e373c337805e82bb041485790791ee63f5412786de82b7133c91f84ca809300749d08048827f0cdc9814049809241f2021c11b02a2010c72e40498d3e3c1c00e800100921a1c2db85bb0f2e04140ae84a906c247948db85e302bd043608d81788093156c34f80490b7604fa024c001010e49c4783801d02060124086868702ba09148e4879702b5057619b84a8821b0434349415b8dbe3f52086ce5b1e0e0124000808724e20074319810d0bc60c4c122815b008605740afcf550dbe3f5c087824282bb06ac0ab415ba2ee49c41c98f5f06da4a720abc2171b12052a0a7c1ab0236053a0a3c357028e0bc20a4c313066e373c11e82da828b07ec2268495128504fe18d8269273a0d8200ec01d1cb641f41088f07003a040c12184850b8649347a887b309ce1acc7f8412d8002042a094c41b084e2b22092ce330ead048e09284af02450496055898f0582264a091c0ab1a920b046a6411d8d364ec208cc89f0f5644943498485135a0bea088c27d191612bc49f410d8d3e4ec2081cf0700f103f62d8823081bb4d9c3e0823f014e394a06cc2350609035e2db8f2c816b46dc101852680b7080c30140578d4e01e2016c19d132100060168311000100fe01e80a7030500a61028209007900961c38d08801b00340368448801b11e422440018312000476a802c800300040f9802502ba00fc9b7868700ae144430e82af001a00a4104869306f20d0c04582f480af00040f9802502ba20f49b7867b055e18d402b80fd0ed6013437a92710c3e3d7c06e4057800207cc012883d009a0abc0ae800d0206035c944926c807f14ac0004025800207cc006801d9e0e00da000c01d004a00040168655041a2702012c02d003a00fc01282af062a05740f393110e8e2ff40f88877025a41f434d80570896110c0e080a9027e0bc40a293d280af1a6c28f84ff0da2180201fc02d00ae009401f81d7003a00340b8907d0a0a0d44018907d00b6025e08c817c80b71214364815705f5015e6b38025007e075c016865b00b6015c2568031090a44bc364405780b60074006802500ad016e006802d0062009401f81d720fa359c0f8801d021a062c07792d901c2324434a877b05f6046489285cb1eb204aa01fc025005a18d441e86e30cf600fc32b80290412044402d83e080af0d4483e403f804a00b437186810d0e00c400e803f20fa025c02b403f823a036408e8391005a20f4012803109ca02d41ee93c30246061c01f8432824700b441e800d0062009408e84e5016a0f749e1861f005208241c883430866051474f411d805a1b8c3408687003a025c83e4111801a0d0c38340578332359c02b848481b3139425581b2816b121436482fb0f12090a02fc123061500960168025016a036402f80310cb6092c0168025016a036402f801d0b6200c432d811081b307c40f38671055e003431a865708820bdc1798541023a05dc95a40b5804a00b4104805f03e2079c00e85b10ce200c4157865b0c6a02d45fe83152622049422082e301b20c3c35f860104660f9a092c24b02233cb414640b5803a16c4072801d0b6213b202fc02d00be00343838649016a05dc104802102220d0a02fc02500be0b4c094801c80bf4c4400e85b101ca00b48d38681003a071498881250bb216fc00680310066052402f87ef046505260038232824b007401691a70d0205b2079c381070a288a02fcd670cb6197c3d5912517f235cc61583251af90096016883d004a016e01f8220804b00b441e82af004a040c06b801902ba23fc02f86e30d0200742d8800d01e6169c30e805a81e716c455c81e2816b1e0c33882af001a18d4383864902ee0814171813a804b00b40f0815d0c6a003400e802d055e20f43c180fd00be00943b6803104f5017e2af866d00bd009600382e303a2187c9e183f1004a08140ea82390686017e0c682f0800f05bc003401d805a007400680010ce2083432a86350a764bd415782f302ee00a437b92b480530abc0ca883c803b062c0168031001a18d405a801d0052195c02f867502ba4c440f883e080bf02d4006802d0062062c00e802900be075c21b850502c5017e006802d0062062c00e80290cae02d41578635107a1b8c47f840d0d0219ec2a2862f1c76338c77983e280530494283805e803b05240168783016a178c157800d0c6a007432b87070c92068c0bb8205004a056c37b401d801a0074079800d005a00c405a801d19c600a4371414382be12542558c9280531a0472480290852147c27382431856089c07840299ace090c5f48c2b090a0c940dd401d805a05c4014801d014a0ee2014c0b50052079c01681711ace1e0c0c58353028640c494e414383ae003401880fd022e217c0a881b501de3244070821505e20c84952822e805300b40b880b50f0600340c5883d0dc603f434081e1005201f4040817702e61fb499887ef037a133474f84e70286149c214922509c621ca014c353253a0f742a586c90062090c24282fb042221e485991d708e21e34192879b0051068e15780fd08ce0b6202fc65b12be1b5c49588e503fa017c15f40b5816a)) (q (ReplayFast.packedGroup 6 0xdfc04a82a9001e0f7c27b83fd0421021e92687b70e1a1eb439c87270c72021c4f08477143501de033800d0062034c085854b277e04f42da8ed7048649343db870d0f5a1ce43938077010f13840688bd680ef49343d591250c72278450d82a71fd202cc23786ae80cf000403384e3001a00c400e810b048641f49df924d027a1eb43d9877d0f1a1acc76b84850a5a314496b80b5012a0f7c1084067821601dc00680d30062152c9df84e309be121412189e30fd21fac31c8fed064a019c1148e9522561ac40c285c3027101de085800d006201dc73f81db010e09242c884e309be023a059cfed064a1e82047c24313c61fa43f586391fda0c9403386b104da08b474a912b017637dc209818524e5021e08f800c80ef034c2a54033a3b633da006d07d001a01dc019858500b728a42708cd08067034c03b812d0066158410883f90a9618fc33087ab0f6e4494397870d00b601f643484e10fc901de00e85cf0066000406984e309be158410883f90a96042c3f5863f0cc21eac3db91250e5e1c3402dc2430ba20a946428891163a0cac79191790b92063c741817a80670004121850b01a6007432d803322d603b2019c0d3003a17b431c924d0f561edc27184df0e5e1c34019848313fe275473f832b02f63a4c4488b1d03be02ec0674033a49a1ecc3598e4108024834108400d81a600dc006857b0b1200cc0248d0701fa31e2024c5890af600dc2d88049000230c45868b7918e60f7c2ce91610b7e07746c240338b12034c01b8033009303f4272403381a600dc2d88f2d0b1215ec047400d81a600dc03b8ed7001a00cc00080b3162100ce00081070215003600680d3006e3b5c0008087277e01f2006c0d3006e3b5c2d8869b003a003407e85d500b63da4202839121bd003600080f1019a0124019800c819b49343d6877d02be32e4066899a82bf057c241407780ee090a0aec5b10ff901de06980370b621a6c03b81c927f244aa03bd24d0f5644943d687390efa034c01b85b109c6137c03b912b0b7e167427288a10c1a1824111830113c5053e2d8885281a7034c83e411f8062053a069c0d301b3007436440d381b2034c01893710d3e053c83383212742047c121414f82ba042a083ccb9027901960d5814f240a066c0328106819b49343d6877d1972138c06689a682bf138c06689b481b3007436480d302be00c40ae80d882bf1a7c2dc82650cce0c6c83381eb03ca0cdc6fa930303c6110c8e840d981a64dc408540d381b200742e780d2812306ac037809081a70074069860f025a1b240aed3bf027b134409e40d3803a05740af86c90002042c73f81db03be0fe4242863f054a14b43308e930d26385c3d687b30f5612e43c687a50d661cbc3c580d306ce0bac352875b1db6170c121415f803a1b2409693bf00020fe431f86611d261eb436f873906363f9476b822302c24c7c121415d81b20842086caaf0dae4efc0a040f1a49a1eb407888171609042634f8079038a110c2d88bbd0bb21f9c3bb40d98d261a7c06c87e700f216c406dc1c50bfe112c22185d90151036633980d90b720f7c3078e350c263ba453c883909fa4c3c08440d981b228f406d8841073e502206cc001003a090c364863901b20432053c5b3014d012634d8048825719c427a4123800206da053c0a70605046615c9404821b1b7c24e8e93021503ce037840881b332e408540d58a9a0e0c0798a1a816b170c0e540b3a77e2ab204bc41301a9021e27189c680fb137c55d4049888a38aa00ec01d000a012402cd27f041a0f5410d4049803a001432a820d24fe0e741d682c5072501067af81a8802b04ac24a84df17b1001600281031ace19843d987011e0e121417d85650485001683e800500fa007400a80490b7637a429a8ed70082021c0c186f30a02148420d8058810f195c9fe407d802a3c1c17240418ed214d46f48ecd0236195c2dd883901b221ac0204015800a00040818f07002a01f4082854b090a084417d85c10a1e0a4c2f186df1fb101f683e807d002a196c04380d70959021e2db807d002a3c1c0028001003a040c319848505f61a4c332811d0f5a1ecc3d5831f04861e343809125056e172c2b390b30d1a471c0fc83dd09ce0c8408c84cd0c3e26ba03ecf0720fa01262828692808712ac6884015a0fa0054783810301ae178c24282110486170c87b4015a0fa3c1c00281030086005429c8692808749ec8bb92710002021c7838005003a040c0248043002b196c6b3801525b20ab455280e10286170c3704049803a4c5429b810d076900566b3865f0f661acc2a5821109ca090c17d920d021e10d42fc9160800b41f47838049000a007405983370206005429987f9276e0fd40d591e523920e9c55740159e0e0124002801d0166396c19b833b0642040c03e80970b760c6c1308269044601fc981912d002a484c0d6852109ce3a54091409780020074783804901660cec03e8337020647941fa80b480fb1a7c0d58797012e1a1c38485230dce10fc03e850906f2156205ac105239202d2059c69f20ce000400e8841020a1a7c0248f070692040c11083f504320d64254866f062615642ad91c925220f6436f808b1e6a3ed47d58fd11f0a3e5c7e380b3212502d636f8fbe800b1a7c05a85bb063609a427d8004816b0124783800102060574783801d02be0cdc8f2833b0092) (ReplayFast.packedGroup 6 0x622025c1050095014e03d835c8097000c1e2804900623efc8d28031051a1a7c10682090dbe001408d8e1b21c22152024d1a50311000e082808d000601240258053067644b403680a9080e0c84093850b234a0eec030803100b6096c89585bf22ea0e940284061869214547cc8faf1f7609bc05e806104920a6439186f1087a3efa030cfaf1f7602f47cc833b06920b7c6ef8f35043201c470d81b91f42167c1f28060811b014c0258049000601a434f906705e2048400f81f70431014e10f804b8092000c0828209040a142c8d283bb0692014c0368215225a02a4203804b066e01c4069851480e33ebc7dd8fbf017a17d421e87610d5a0a8414f82490cda3e82029c20d041208148d2804b06420cdc72b912d025e014c018805b00a20f7c1ed93890441016e7de819f12be3fa40a040538a2a26244ac8921130623e44b48459054e18448ce405191e6096c1a5813b1e05012e34f9067009600c408690f0809708248d285151f7a1a7c8d284a91f5e44b423f8f2d1f7604a462585f31f8101268d28135087243c2023c2df21ae42747df82772049000e02380b700a21a7c001833b0502149a023c05300a2000c05b8337234a1a7c7238655009208341b0821703ae07dc78a80130096048438c8e7102ea234c45f88bb11aa1d8c45b400380a6083405b833700a246941a481ad000602fc71b8e2f00e2004c0b384ad0249000e05b833b00a206b405480530caa01241068561234a0d2410b80470492016c89985ad025e12b478f90b70006420a02dc3370d3e037c302812101c641a425690231f7a016c060822a808f0cdc02381f70026012c0b384ad1c66016a029c0b700a246940668053259e02841db40538d3e391c19b833b0692395c2af808d017e085405a80531572047a029c5811ed2412c84e80af21723fec836826d00a60604345408d866e1a7c723855f1cae081419d8321016a02348c6811e811b1604110813103ae3c5442a808c819b014405b833b035a02a48d283ed088604a430040b789e2014449b91a5019a01c4009812105e2082405484a9016d033602891a50d3e419c49b84a9019a0bc410b8121003e004c0fb40cd841202a405bc12907da110c76f40af880e0eda02dd083066e0cec1a482df216e09bc10091cf0e3a016c05f8e370ead016e84190b704de3c7c10b80b70532092470d8f15261501468d2809306920b7c07280bf1ece04fc19d8337276a412405780510ac2195410680492106033412490b704de016a066c34905be08fc84d81bf239e1c749cc90b680a3024c9da80510d3a1ee479480b501a2033406382fe827f13c40a340e5a34a024c3f980510d3a115c09f8e47016a03940684149806244aa0a3c357027f458c1db413b8696096c2e288f4827316ec34f831b1f4a3ce483381eb03ca1d9415e813e8267139c716411f8152110c1058f5c81b314d406c8de881ab18cc06a411b866e0c4c1ac41098ace48f4084835f0d9d0426830923d044a0cca083c5b7279a041c1ab81b10d3a01bc9e98334820f1a7419d833481fb1a9c7838769071a244a06ac65524620834299922322de2402014c029117a00f201fc6330ce21a9c78385350b660e3c1c681e90f52035401f8655041a4bd206ac1350292140c06a403f805200fc01e8353067602cc17840ed8b6e47cc31986710a6a03b408340f381e603f2083c5b723e63c1c3b492fb26da1a9a07ec4570d3a4e541cd841b0f2a17ac72a930104124f4c0a392ce81e7195407991f0808f011c78440d58a2a041406a40f3841a0e72078c20d0a661954319922322de4bd421293a112260da435385570e3e12a2076c2b70aae1564027813a81b349c401e4087829e021c22b85b101c9017e6d2865700bd035619e8fd281a31a742278bbc819f17a40e983f30046150401e40cd8b6202a40f1904703a502d633f868706c102ce06f8f6c80cb06ac000883b00c9019e08d905b00cd02565a08579167901ee03d8d9b06de32fa047c20d2265020e02581f680ef0ae48314067a0ba0ebc054405b9eea0a62024c01f0572081492540278a8e0004013403384ca47447c48f290bae06b43bf4027801a075c03b805b0216012401d857b0b12020c8688725204e0a94019806709ba30b46378cf7074e0cac0138cd880cf2884504849b074e2872019c00d03ae4344393874b186233c45129197065600ca02dc049021601dc00681d70cb6019c2c2857b0b12016c6818cf316fa1394813849b074e337a02dc079029e02549238cf1144a31cc152935701e6251a024c07700ce1614059805b0af601e4024808f1a0d02ce03381090b9d02560a78b7880ef41f400681d700ee042c73f8585228e08441a4803705f6023e34d815c80ef138c03b40878b623cb203bc077010e16142bd8a0700f229b40a78a74810f021c01dc03b0019021e26f89b880ef18e400681d700ee01e4898852d09be28e203bc0670b1200340eb91470b9e04cc17d80fd20f9019e00681d71cfe042a013d1250e5e0c22006c00d01b1003e013831e801b000483e824300ee019c006803101a6007431c924d0f5a1eac3c691250216152c2428693277e39fc09e84b903be076c04382fd001e1384433808f0422170c95b92111b8646549688191081e0a5a047ceaf04fd003e31c8e170a5a01f492687b30d661eb43c6877d0f561f8c50d80d502aa))) (q (q (ReplayFast.packedGroup 6 0x6683e8079001601fc0408019002600842358055001a121412181d70b8600049a5810b027a17441fc929700b605249088f5101920212040d07d00160204043c485048608442e1800d03ae01e400b8537015a04f4000810b0ba20fe402d8149074248447a880858f5a1ecc0c882fb05261e34380810880ff41f4005838d090a090c10885c300fe005c040c7ed09c621b203fc46b02b6059403c8f5109ce40c4073405380a6000400480f700f707649ee881e80a7014c4c3897d0b0a10c203bc049003901d6305807380621982023d1850f5e4344023866080d70cc4932405f8b2201ea025c04b00bd00e61dd80388083210c02040678c7e10ec19581d700cd01a6049924280cf040c358405b80624932016c6610f5a1ecc38a86b30047094c2e385f8802f244c00e400f83ae0032005c00b1526003c2db884b00d2133c26493310e2618cc08e86730d3600b402d80230042005c29b929d2646155c18380b9073617fc3bc85dd0c36196202dc00f0b6e212c03484c909fe1c4c1d8402d805a1a6c6bd8188805b00b48f885b70d36155c29b80d700b500b600e804f00162a4c17c401b81620b2a007c00f001620d2007c0d7001e16dc34d8072801f16dc8f98001001601ac319869b0a020b9400d839b0bfe112c3ec80a9006a17740168075033605a40338357001d01d66f38ceb0b6e1a6c2ff839b08961f6401a85bf00d60b9410191f30036139c3198079006e2104746816b1ea204447b99259010901ce92d860680e34b6407083250029002e2db869b0016146c303400b80d616dc7fe844500e2002c03980750fb2350203ac5b709dd002e2db869b00ee002c2ff407380e601ac2db869b0a3e1114221807100ea06ac03f800123e6030c00d831f2352114c7dc913c80ff01d40d585b700d61a6c28f844500e2186c07f40758b6e01ac34d851f088a110c03980751c3201fc2ff80810fce4f242044081a7a61fcc2f5407f80e606ba03ac5b70d36354403a85b700d6146c222807f00e301c431b407f8b6e01fc222816900264c8a03fc06b003a33ac28d84f280ef18cc2db811d0d36110c016406b8d363b342db80da80cf07048d440658d1218640d0401b9e6e0902008c01b00fe004404081f70b6a1572004ce050011018e21080dc80a7014c598898280a715ec03140519c1a382c344404783ae040a01ec293087500ce464868c805b36fc91786888053178c144911d07d5002604a8b36800b10ac2f040039e8a16cc29a8ecd000e0004025800501fa3c1c3d48003020e07a415d8117011e00a2002cecd000200240018769000900260048ecd01e603c407540098b6614d4766804b01da416c03b80f10079001676685b30f5246940038001000603b4078800512260004766800900050016002894f00a5002632b804b08ca16cc29a86331fb64ee409540078002001c3f3800300120cec0258033005a14d42d980fd01e204e41f58e1b01b100b60198001000e1f9c00181051bce002419d8321005a0c6c0f580a9075e011c1d18064805b000400387e70006002419d802d01520ebc34f800906420cec00387e70002000c019802d0152379c082804712ea0192023c0510a2900b60198001000e1f9c001810500120cec34f804b03d606b429380a10cae379c000912d018e011c0068217041a00b2023c6850d0e19c42d58047038e0ddc09140478026005c0b39321019e423c08a40338fce002419d8087063600cc0f580f4800f002419d83210002012c9a4860f0356011c766801b002207dc052808100fe02d40e9837d000e003442888a91006225c9de8822808f06ac307800906761a7c0258047016a074c0338525006a01ac06590e10eda055a033c1d3083602a4035844b013e0454110404783561a7c293804700120bbc19d8773082a4cfc10f4047801206ac34f860f0676011c82e921a808f149420f80a900d6032c3b6814a80130024420800100060064090929127be20a2004c9371082011c004806705e2082420e80a880cf012c04593211082011c8a2800880cb16047df40478002006c34f90671d9a00440fb80191bce19dc0808f91001a22a2004c00900ce0192004c6570d3e419c02580090c5a186431584a90255002600081050d3e419c04387130cae24dc0258349177e0bcc8f082090abe02a4004820d1bce00041d185811f7e216c115804680970adc1898337258a0004025907d06b6000c32b871313d502ce1c58f688097425c15b92c502361a7c0008dcf04760cdc1ab80b305e22efc02581a708a60fbc67140b382361a7c33e8dcf0b4a0adc11d90971f7238ec26383ef0166069c22940b780f244aa057c0930ba1029e0f7801c8127075c00e408d80f23d1a03dc079242101a603480758d360e6a034c5b700d201c681f922d1e1d01a6353853500c216dc4444061888a41f202dce590dda17f2024c009014e386a016c581007e3c8487b8fbf209604dc016403f883617a2001c0030096049c030803f0d3e035c06a8139009200c410f806900da0014082922100b6096c09d86df21ee21547cd85e30b46095201fc107234a0a34018813501aa0c9c7a2803e80c3012c0018127234a0184018807100ea03c4256810500b604ec71090f280eb1a7c2db8e5b00ea087a038c0610062469404990f080c3469425681050a2a3ef2025c003234a08340258215000a) (ReplayFast.packedGroup 6 0xdc00c8035001e488c1d6916f075e00bc2f380a3002d00d60228211005b02dc197832d006a01e492687b30d661c043d6878d069200dc16f86390bf237f42fb880915662ad402a852f0ace14c42cb402b89ae01d2004c019001600242448019003a075c31c80310056138c09e802d1475002603e812d0c72002c023832b0e761d343e2834f1fee3c8c0c985bf09ce4d9c3e085210446447c00e81d703d21744004805717e2010489b401980321b22021c5910b8600d200dd0d12486006a004c63921a200242e8403f83ae00b201dc1ab00e100e619b831306b6012a00cc0010032042a010c05b09ae008201ac0791ea100160028e3e805f0014711402b99a200b45544029854a0cac93a4027803a01dc35381e900c500963228331247201fc90a868f012e0ba200cc03b004d004e05d80428023287c66384e3146100263928727224a1d2c497868e800b002401283d7004a00240378635020a0024012806f000a18c433e86830c063aa4008847b013600644108135082201b431984230152004c0298eef1d2e17cc770402589ca3aa41e48ea107863aba009c0050c2e184c9a14005a0fa002431980251d4a00142728eaf077e0e5c75040059d5e3a1c0128ea50bea1f9c00980090c26186434286150cfa18c434185271d52147c06281cd006a45541ac8e9d00ca0a24179831700f201bc002872a804b00241eb841b0012031c22880138c6618c4426844509ca3abc1c88ea10072044c2ea80788013002400980610049004e00984e500520f3c004803f109900a627283c91b9a01ec6ed4025909a0022009cdd70c66013404684e48013002410d8013004a139431983db009e4df2012c633077600945158013004a374c1de8dd6804b004c0148025173a3b72014c3cb07820eec1e48eca804b18cc041400980263a941108dc70056004c0178e871d5e00a410482e1038637c42fa8025049218d431986310012075c30b8683013a01441f582370446095c60d8deb039e065c9d340258c6218cc6d586352712009475040518c620202017c1c30056185c30c86850cfa18c4341911d271a084c572837b0b4e00dc017808480573abc7438013005617c42fa85731dc900ae01582730ae63aca015c0510026021c1dd8207041a18d46f886331d4a088404587210df61c74361829d00ba4e9c124802b00e5022e1dd85610b1e009c2c640878c66139404583cd010d0146009863300a213940458a2a80a3004c6e985f51bae1f9c31883a7074a026c1358447270100a630b8683006201e401482588027004c110404d87223b2a01fc4170d0a19f434184e5011e4a3c01f847b009a0534028408387760e4203dc3c70786375a009c0131d42013c01fc633243100be30b86310d0644742d380fa802700fc31986850cfa18c434186351d0e371c7598273005e087c75781c30be20f1c73c82490106004c754847500f634dc6a587f3004d00fe10f82890ae600fa047c3cf14dd02361e38ee881170f1c1df8dd2810f0e447644085976e3b0a040c5e301f63aca03fc64306621ba201dc031007501f60fa801c80eb267c2fc8a3a80e73c540418f3480e3244c03781528083410c02040158816064400a4055817a102c02a401580e20cca007c00f002a19d415b86330caa1bdc7394015801e04b403987ad0e4e01d4034801480eb01d409680730f5a1c9c00e81d724862f5c00785330c66195426982c717b60a8c339862f08d239ca03ac12d00e61eb4393801d03ae490c007907d09be0b1c0058bcf17e2182c9f2859480e700c4926807500e618f449e407580e618ec0188665249a01f403a85cc80fb00c4926807d00621994926865b074e129203ed1b90062199492681ff074e044203ac0730c7600c4332924d0156350c0ff918080e3174c02a402383ae00c403887170f3a008c001854a80e346143d78075058d0086010829a80b70084955405980420fa202ac0210f91010e01086a28023010c754400f8a6618cc32a87e700b2003c2ab8679041a4bd41d08912801f195402c83d501320e3400787e7071e4a5c6f080310a6618cc2d780111225003e9118eb10a6618cc32a83a10ae64bd400785b31d9a23b2007ceb10caa14cc31992230ae64bd41d0800f2062439402a90eb00b60f543f9405b8a66155c93f90df0cfe244c1fd827910e901561dd85330a8e0f5c1e98f2124fe194486f88ab0165004607192e3025e05441b2400f801e0e9c02a400f8a66007475886330caa0e841d3857325ea000448990f10022003a02ac533003a19542bb820f042a01548788633001e0f6c2d98ecd0f820e3c08c8355228901561e990f10d4e003a021c14d1c01008603e84df09c61faa00fc09321a100667038dff0be6383a008cecd0021004e7008e030d11003e0078323001e1254327400f8026324400980190a5a0384007808c8033004c83e80790cb6038425680ef0c72002c0a18019006e1a7c38481ab085204cc291401981c203bc00581430b86196c256805b02923d443d687b30f560c84273878d0d66449442085f700e210a415b851f0d0248742728dd9093e010a009c2430032128c83e8079004212143648461001608442e1801f00b6004c3d982fb0e0214bc728401f812200da009c5330c6601e432a8f5109ce210c043801f00260aec1aa401980322724010c00d090a090c0eb852d0119)) (q (ReplayFast.packedGroup 4 0x400c800b05be002401c800509c2137c5f08be3069249343d591250f661acc31c805f0086370c93c82710816064419980bd0e861f7402c400980120b7c12180010032002c26f8005001a2a3c5f18079249a1ecc359817f052617e402f85bf2446303a006c079249a1eac89287b30d6618e45468837178a2f1c02f80431b8649e41478295002900161218079249a1eb43938005003100261218079249a1eac89287ad0f1a1c9c0008019001604b433a82b7001a075c0f481f5059603e4269801100123784242803305f5002692687b30d66118c1a9800f0ff61f843eb817f1001001e057812c800b01a4096400184860064004854b002e16cc00280190012152c00b8007003a075c000800b025a006c392912502b20094087806b07f1009600c800b002e007402485350b66223c09680190016005c004854b0002001c00e81d70036196c38587b702b20a9c02485b31fb646843928e1d0e5e4494766850b0076009c25c83a7028a069423084e30049005e004854b0032002c0968079249a1eb43938017003a075c921802b01e200e441f402b803200740eb8079249a1eb4393812d21a20fe200bc019001601142f1807921ed002600c800b001201e492687ad0f661eac3c686b3224a005c3148533008a00b40158d3f1a8a00cc00840178692) (q (ReplayFast.packedGroup 3 0x90c31c8001025a001c02b8517204e12ac272838d00760ce2003c007003100261218019025a002492687ad0e4e007c00582430012000427080050c720064006801d133200fc4e5400d825a00042708019000a007401180e880170064005821080130064121800b025a00c408181d70012003454e8a8910223614033808900524a8c2098273031e004a006c009000204b400c810303ae090c31c85170062002c28584e1140627643ff8d8500ce022401490272546104c1398291031e11f401040098032090c000812d027a040c0eb803109c2137c4e6803d13e5001603c8019025a001400e81d70ba20fe2002c24300f2) (ReplayFast.packedGroup 1 0x20fa186c0c48019014e41f400c80050012000c1fc8019000a002400e81d71d9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29524 : (runProg 6 (evenMask 217) (s29524,get4 s29524 0) p29524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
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
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h79 h84 h88 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29524 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u78 78),(R Z7279 u108 108),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R Z4987 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1935 46),Z5566,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2927 u88 88) u116 116),(R (R Z6130 u28 28) u92 92),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4568 u106 106),(R (R Z7592 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5212 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z5666 u106 106),Z2212,Z2212⟩,⟨(R u126 Z3203 126),Z6484,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4801,(R Z7791 u108 108),(R Z487 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5361,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,(R Z5743 u102 102),Z2432,Z2432⟩,⟨Z3498,(R Z6744 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4891,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R (R Z5463 u102 102) u127 127),Z1723,Z1723⟩,⟨Z2672,Z5832,Z2672,Z2672⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R (R Z7356 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R Z5005 u78 78) u102 102),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z5589,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6212,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4664,Z7652,(R u71 Z322 71)⟩,⟨(R Z1208 u20 20),(R Z5246 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2251,Z5687,Z2251,Z2251⟩,⟨Z3318,(R (R Z6538 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4824,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1553,(R Z5380 u106 106),Z1553,Z1553⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5764 u106 106),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3550,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z779,(R Z4928 u78 78),Z779,Z779⟩,⟨(R u99 Z1794 99),Z5492,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2758,Z5855,Z2758,Z2758⟩,⟨Z3830,(R (R Z7108 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4389,(R Z7430 u108 108),(R u65 Z64 65)⟩,⟨Z1072,(R Z5021 u78 78),Z1072,Z1072⟩,⟨Z2062,(R Z5614 u106 106),Z2062,Z2062⟩,⟨(R u57 Z3029 57),(R Z6308 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4740 u78 78) u102 102),(R (R Z7708 u88 88) u108 108),(R u71 Z362 71)⟩,⟨Z1282,Z5299,Z1282,Z1282⟩,⟨(R u46 Z2302 46),(R Z5706 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3357,(R Z6596 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4849 u102 102) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5415,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),(R Z5781 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R Z6906 u88 88),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),(R Z4947 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨Z2826,Z5972,Z2826,Z2826⟩,⟨Z3881,(R (R Z7136 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4476 u106 106),(R Z7514 u88 88),(R Z166 u20 20)⟩,⟨(R Z1124 u88 88),(R Z5043 u78 78),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2105,(R Z5646 u127 127),Z2105,Z2105⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6408 u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R (R Z7754 u28 28) u92 92),(R u65 Z427 65)⟩,⟨Z1358,(R Z5330 u106 106),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5724 u102 102) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3425,(R Z6682 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z623,Z4870,Z623,Z623⟩,⟨(R (R Z1658 u88 88) u92 92),Z5438,(R (R Z1658 u88 88) u92 92),(R (R Z1658 u88 88) u92 92)⟩,⟨Z2613,Z5805,Z2613,Z2613⟩,⟨Z3694,(R (R Z6992 u28 28) u92 92),Z3694,Z3694⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4968 u78 78) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z5538 u102 102),Z1879,Z1879⟩,⟨Z2864,Z6044,Z2864,Z2864⟩,⟨(R Z4072 u78 78),(R Z7198 u108 108),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4213 u106 106),Z7301,(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R Z4991 u78 78) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),Z5574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6152,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,Z4596,Z7604,Z270⟩,⟨(R u71 Z1174 71),Z5219,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2230 99),(R Z5670 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z6496 u28 28) u88 88) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4806,(R (R Z7813 u108 108) u116 116),(R (R Z492 u78 78) u106 106)⟩,⟨Z1495,(R Z5366 u102 102),Z1495,Z1495⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5750 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3505,Z6773,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4896,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5467 u106 106),Z1734,Z1734⟩,⟨Z2680,Z5838,Z2680,Z2680⟩,⟨Z3795,Z7073,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R Z7366 u108 108),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z5009 u78 78) u102 102),Z1038,Z1038⟩,⟨Z2030,(R (R Z5598 u102 102) u106 106),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6232,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4688,(R Z7674 u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u57 Z1245 57),(R (R Z5258 u102 102) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2255,(R Z5692 u127 127),Z2255,Z2255⟩,⟨Z3323,(R (R (R Z6554 u28 28) u92 92) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z546,Z4835,Z546,Z546⟩,⟨Z1559,Z5391,Z1559,Z1559⟩,⟨Z2507,(R Z5768 u106 106),Z2507,Z2507⟩,⟨Z3566,Z6857,Z3566,Z3566⟩⟩,⟨⟨Z802,(R Z4933 u78 78),Z802,Z802⟩,⟨(R u99 Z1802 99),Z5497,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2767,(R Z5859 u127 127),Z2767,Z2767⟩,⟨Z3854,(R Z7114 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4399,(R (R (R Z7449 u28 28) u92 92) u108 108),(R u65 Z68 65)⟩,⟨Z1076,(R Z5026 u78 78),Z1076,Z1076⟩,⟨Z2075,Z5621,Z2075,Z2075⟩,⟨(R u57 Z3033 57),(R Z6336 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4744 u78 78),(R (R Z7727 u88 88) u108 108),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5304,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R (R Z5710 u102 102) u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3375,Z6610,Z3375,Z3375⟩⟩,⟨⟨Z583,(R Z4856 u102 102),Z583,Z583⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨Z2564,(R (R Z5785 u106 106) u127 127),Z2564,Z2564⟩,⟨Z3614,(R Z6928 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z5519,Z1835,Z1835⟩,⟨Z2833,(R (R Z5992 u28 28) u92 92),Z2833,Z2833⟩,⟨Z3885,(R Z7148 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4515 u102 102) u106 106),(R (R Z7525 u28 28) u92 92),(R u84 Z183 84)⟩,⟨(R Z1128 u88 88),(R Z5048 u78 78),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2126 121),(R (R Z5653 u102 102) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6432,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z436,Z4785,(R (R (R Z7759 u28 28) u92 92) u108 108),Z436⟩,⟨(R Z1364 u28 28),Z5340,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R Z5729 u102 102),Z2402,Z2402⟩,⟨Z3437,(R (R Z6694 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4874,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5444 u106 106),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2651 99),Z5812,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3716,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z894 84),(R Z4973 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R Z5543 u106 106),Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R Z6060 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4081 u78 78) u106 106),Z7221,(R (R Z4081 u78 78) u106 106),(R (R Z4081 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4241,(R Z7328 u108 108),(R u65 Z20 65)⟩,⟨Z961,(R Z4996 u78 78),Z961,Z961⟩,⟨(R u7 Z1993 7),Z5578,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4633,(R Z7637 u88 88),(R Z296 u102 102)⟩,⟨Z1196,(R Z5225 u106 106),Z1196,Z1196⟩,⟨Z2243,Z5676,Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6516 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4812 u127 127),(R Z7837 u108 108),Z515⟩,⟨Z1499,(R (R Z5372 u102 102) u127 127),Z1499,Z1499⟩,⟨Z2459,(R Z5756 u106 106),Z2459,Z2459⟩,⟨Z3522,Z6812,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5472 u106 106) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2719,Z5843,Z2719,Z2719⟩,⟨Z3806,(R (R Z7085 u28 28) u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,Z7383,(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5013 u78 78) u106 106),Z1049,Z1049⟩,⟨Z2038,(R Z5603 u102 102),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6248,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4724,(R (R (R Z7688 u28 28) u88 88) u92 92),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5271 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z5696,Z2259,Z2259⟩,⟨Z3333,(R (R (R Z6564 u28 28) u92 92) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4839 u106 106),Z551,Z551⟩,⟨Z1566,Z5398,Z1566,Z1566⟩,⟨(R u57 Z2521 57),(R (R Z5773 u106 106) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3574,Z6873,Z3574,Z3574⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4938 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5502 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 Z2800 126),Z5864,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3861,(R Z7120 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R Z7459 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5034 u78 78),Z1088,Z1088⟩,⟨(R Z2079 u102 102),Z5629,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3048 121),(R Z6360 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4748 u78 78),(R (R Z7735 u28 28) u92 92),(R u1 Z392 1)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5714 u102 102) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,Z6656,Z3385,Z3385⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4862 u106 106),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5427,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5792,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,(R Z6942 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z4959 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u35 35),Z5526,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2848,Z6008,Z2848,Z2848⟩,⟨(R Z4012 u106 106),(R Z7165 u116 116),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4529 u102 102),Z7533,(R Z189 u67 67)⟩,⟨(R u7 Z1137 7),(R (R Z5053 u78 78) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2147 46),(R Z5657 u102 102),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6444 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z452,Z4791,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z452⟩,⟨(R Z1388 u92 92),(R Z5352 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2418,(R Z5733 u102 102),Z2418,Z2418⟩,⟨Z3446,(R Z6712 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z4882 u127 127),Z654,Z654⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5453 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2657,Z5821,Z2657,Z2657⟩,⟨Z3753,(R Z7029 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4978 u78 78) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1914,(R Z5548 u106 106),Z1914,Z1914⟩,⟨Z2885,Z6070,Z2885,Z2885⟩,⟨(R Z4092 u78 78),(R Z7242 u88 88),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4284,(R Z7339 u108 108),(R u65 Z28 65)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R Z5001 u78 78) u127 127),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2012 71),(R Z5583 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4648 u127 127),(R (R Z7647 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5237 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2247,Z5681,Z2247,Z2247⟩,⟨(R u126 Z3303 126),(R (R Z6528 u88 88) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z523,Z4817,(R (R Z7851 u108 108) u116 116),Z523⟩,⟨(R u126 Z1539 126),(R Z5376 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2488,(R (R Z5760 u106 106) u127 127),Z2488,Z2488⟩,⟨Z3545,(R (R Z6840 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z771,(R Z4922 u78 78),Z771,Z771⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5487 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5849 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3826,(R (R Z7097 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4372,(R Z7407 u108 108),(R u1 Z44 1)⟩,⟨Z1062,(R (R Z5017 u78 78) u106 106),Z1062,Z1062⟩,⟨Z2047,(R Z5610 u106 106),Z2047,Z2047⟩,⟨(R u57 Z3019 57),Z6284,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4736 u78 78),(R (R (R (R Z7695 u28 28) u88 88) u92 92) u116 116),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5275 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z5702,Z2295,Z2295⟩,⟨Z3341,Z6580,Z3341,Z3341⟩⟩,⟨⟨Z559,Z4845,Z559,Z559⟩,⟨Z1581,(R Z5407 u127 127),Z1581,Z1581⟩,⟨(R u121 Z2542 121),(R Z5777 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R Z4942 u78 78) u106 106),Z811,Z811⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5510 u102 102),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2813 126),Z5869,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R (R Z7131 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4444,(R Z7485 u108 108),(R Z162 u20 20)⟩,⟨Z1110,(R Z5039 u78 78),Z1110,Z1110⟩,⟨(R u57 Z2086 57),(R Z5637 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),Z6384,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4772,(R (R Z7740 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R Z1338 u92 92),Z5314,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5718 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3413,(R Z6668 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4866 u106 106),Z609,Z609⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5432 u102 102),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2608 u116 116),Z5798,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z6976,Z3663,Z3663⟩⟩,⟨⟨Z869,(R Z4963 u78 78),Z869,Z869⟩,⟨Z1857,(R Z5533 u102 102),Z1857,Z1857⟩,⟨Z2855,(R Z6016 u108 108),Z2855,Z2855⟩,⟨(R Z4060 u78 78),(R Z7172 u116 116),(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4560 u106 106),(R (R Z7562 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5198 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),(R (R Z5662 u102 102) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3197 126),Z6460,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4797,Z7770,Z459⟩,⟨(R Z1392 u92 92),Z5356,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2426,(R Z5738 u102 102),Z2426,Z2426⟩,⟨Z3471,Z6732,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z661 46),Z4887,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1704 65),(R Z5459 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,Z5828,Z2667,Z2667⟩,⟨Z3763,(R Z7049 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z917,(R Z4983 u78 78),Z917,Z917⟩,⟨Z1923,Z5559,Z1923,Z1923⟩,⟨(R (R Z2900 u54 54) u64 64),Z6100,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4100 u78 78),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4116 u78 78),(R (R Z7288 u108 108) u116 116),(R u1 Z6 1)⟩,⟨Z943,(R Z4988 u78 78),Z943,Z943⟩,⟨Z1937,Z5568,Z1937,Z1937⟩,⟨(R Z2928 u88 88),(R (R Z6132 u28 28) u92 92),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z247,(R Z4572 u106 106),(R (R (R Z7593 u28 28) u92 92) u108 108),Z247⟩,⟨(R u71 Z1169 71),Z5213,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u35 35),(R Z5667 u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3204 126),(R Z6488 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4802 u102 102),(R (R Z7792 u108 108) u116 116),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5744 u102 102),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3500,(R (R Z6754 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4892,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5464 u106 106),Z1724,Z1724⟩,⟨Z2674,(R Z5834 u127 127),Z2674,Z2674⟩,⟨Z3782,(R Z7064 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4308,(R (R (R Z7358 u28 28) u92 92) u108 108),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5006 u78 78) u102 102),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5590,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2958 121),Z6216,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4672 u127 127),Z7654,(R u71 Z325 71)⟩,⟨Z1235,(R Z5248 u106 106),Z1235,Z1235⟩,⟨Z2252,Z5688,Z2252,Z2252⟩,⟨Z3320,(R (R Z6548 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z543 u67 67),(R Z4825 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1554,(R (R Z5381 u106 106) u127 127),Z1554,Z1554⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5765 u106 106),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3551,Z6850,Z3551,Z3551⟩⟩,⟨⟨Z780,(R Z4929 u78 78),Z780,Z780⟩,⟨(R u99 Z1796 99),Z5494,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2761,(R Z5856 u127 127),Z2761,Z2761⟩,⟨Z3833,Z7110,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,(R Z7438 u88 88),(R u65 Z65 65)⟩,⟨Z1073,(R Z5022 u78 78),Z1073,Z1073⟩,⟨Z2064,(R Z5615 u106 106),Z2064,Z2064⟩,⟨(R u57 Z3030 57),Z6316,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4741 u78 78) u106 106),(R (R Z7719 u88 88) u108 108),(R u71 Z364 71)⟩,⟨Z1288,Z5300,Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z5707 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,Z6598,Z3359,Z3359⟩⟩,⟨⟨Z573,(R Z4850 u102 102),Z573,Z573⟩,⟨(R (R Z1603 u79 79) u127 127),Z5418,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2551 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R (R Z6922 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z4949 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨Z2827,Z5984,Z2827,Z2827⟩,⟨Z3882,Z7139,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4492,(R Z7517 u88 88),(R u84 Z179 84)⟩,⟨(R Z1125 u88 88),(R Z5044 u78 78),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2121 121),(R Z5649 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6412 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4781,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z428 65)⟩,⟨Z1359,Z5334,Z1359,Z1359⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5725 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3427,(R Z6684 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z625,Z4871,Z625,Z625⟩,⟨Z1659,Z5439,Z1659,Z1659⟩,⟨Z2620,(R Z5806 u127 127),Z2620,Z2620⟩,⟨Z3696,(R (R Z6995 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4969 u78 78) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z5539 u102 102),Z1885,Z1885⟩,⟨(R Z2872 u127 127),Z6048,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R (R Z4077 u78 78) u102 102),Z7203,(R (R Z4077 u78 78) u102 102),(R (R Z4077 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4216 u106 106),(R Z7303 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R (R Z4992 u78 78) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),Z5575,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6162 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,Z4604,(R Z7619 u108 108),Z271⟩,⟨(R u71 Z1175 71),(R Z5221 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2232 99),(R (R Z5671 u106 106) u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3231,(R Z6500 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z493,Z4807,(R Z7817 u116 116),Z493⟩,⟨Z1496,(R Z5367 u102 102),Z1496,Z1496⟩,⟨Z2454,(R Z5753 u106 106),Z2454,Z2454⟩,⟨Z3517,(R (R Z6783 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4897 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z5468 u106 106),Z1735,Z1735⟩,⟨Z2683,Z5839,Z2683,Z2683⟩,⟨Z3800,Z7076,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4344,Z7367,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5010 u78 78) u102 102),Z1044,Z1044⟩,⟨Z2032,(R Z5600 u102 102),Z2032,Z2032⟩,⟨(R u121 Z2962 121),Z6236,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4709,(R Z7680 u116 116),Z334⟩,⟨(R u57 Z1248 57),(R Z5260 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z5693,Z2256,Z2256⟩,⟨Z3325,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z547,Z4836,Z547,Z547⟩,⟨Z1560,Z5395,Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z5769 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z6859 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z803,(R Z4934 u78 78),Z803,Z803⟩,⟨(R u99 Z1803 99),(R Z5498 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2769,Z5860,Z2769,Z2769⟩,⟨Z3858,(R Z7116 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4405,(R (R (R Z7451 u28 28) u92 92) u116 116),(R u65 Z69 65)⟩,⟨Z1077,(R Z5027 u78 78),Z1077,Z1077⟩,⟨Z2076,Z5623,Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z6348,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4745 u78 78),(R (R (R Z7728 u88 88) u108 108) u116 116),(R Z386 u88 88)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R (R Z5711 u102 102) u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3378,(R Z6614 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z593 u92 92),(R Z4859 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨Z2576,(R Z5786 u106 106),Z2576,Z2576⟩,⟨Z3615,(R (R Z6936 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z4953 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5520 u127 127),Z1836,Z1836⟩,⟨Z2836,Z5996,Z2836,Z2836⟩,⟨Z3886,(R Z7159 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4516 u102 102) u106 106),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u84 Z184 84)⟩,⟨Z1129,(R Z5049 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5654 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6434 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z440,Z4787,(R (R (R Z7761 u28 28) u92 92) u116 116),Z440⟩,⟨(R Z1365 u28 28),Z5344,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z5730 u102 102),Z2404,Z2404⟩,⟨Z3441,(R Z6700 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4875 u127 127),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z5814,Z2652,Z2652⟩,⟨Z3722,Z7003,Z3722,Z3722⟩⟩,⟨⟨Z897,(R Z4974 u78 78),Z897,Z897⟩,⟨Z1908,(R Z5545 u106 106),Z1908,Z1908⟩,⟨(R Z2877 u127 127),(R (R Z6062 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z4083 u78 78) u106 106),(R Z7227 u88 88),(R (R Z4083 u78 78) u106 106),(R (R Z4083 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R (R Z7333 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),(R Z4997 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1997 7),Z5579,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6172,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4636,(R Z7638 u88 88),(R (R Z297 u78 78) u102 102)⟩,⟨Z1197,Z5227,Z1197,Z1197⟩,⟨Z2244,Z5677,Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6520 u88 88) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4813,(R Z7839 u108 108),Z518⟩,⟨(R u126 Z1530 126),(R Z5373 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2461,(R Z5757 u106 106),Z2461,Z2461⟩,⟨Z3524,Z6823,Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z4902 u127 127),Z758,Z758⟩,⟨(R (R Z1760 u102 102) u106 106),Z5479,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2735,Z5844,Z2735,Z2735⟩,⟨Z3821,Z7087,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R Z7384 u108 108),(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5014 u78 78) u106 106),Z1053,Z1053⟩,⟨Z2041,(R (R Z5607 u102 102) u127 127),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6256 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4732 u127 127),(R (R (R Z7691 u28 28) u88 88) u92 92),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5272 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2260,(R Z5697 u127 127),Z2260,Z2260⟩,⟨Z3335,(R (R Z6566 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z553,Z4840,Z553,Z553⟩,⟨Z1574,Z5403,Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z5774 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R (R Z6879 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4939 u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5505 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2803 126),Z5866,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3862,(R (R Z7124 u88 88) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4420 u127 127),Z7460,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5035 u78 78) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2081,(R Z5631 u127 127),Z2081,Z2081⟩,⟨(R u121 Z3058 121),(R (R Z6364 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4749 u78 78),(R (R Z7736 u28 28) u92 92),(R u1 Z396 1)⟩,⟨Z1331,(R Z5311 u127 127),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5715 u102 102) u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,(R Z6658 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4863 u106 106),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1635,Z5428,Z1635,Z1635⟩,⟨(R (R Z2586 u54 54) u58 58),Z5794,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,Z6953,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R Z4960 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1845 99),Z5529,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2850,Z6010,Z2850,Z2850⟩,⟨Z4028,(R Z7167 u108 108),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4544 u102 102),Z7538,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5054 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2149 46),(R Z5658 u102 102),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6448,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,Z4793,(R (R (R Z7765 u28 28) u92 92) u108 108),Z453⟩,⟨(R Z1389 u92 92),(R Z5353 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2420,(R Z5735 u102 102),Z2420,Z2420⟩,⟨Z3447,Z6715,Z3447,Z3447⟩⟩,⟨⟨(R u46 Z656 46),Z4883,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5454 u102 102) u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2658 99),(R Z5822 u127 127),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3754,(R (R Z7032 u108 108) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4980 u78 78) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u102 102),(R (R Z5550 u106 106) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2888,Z6080,Z2888,Z2888⟩,⟨(R Z4096 u78 78),(R (R Z7244 u88 88) u108 108),(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4289,(R Z7347 u88 88),(R u65 Z29 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R Z5002 u78 78) u102 102) u106 106),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u71 Z2013 71),Z5584,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),(R Z6192 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4649,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u7 Z317 7)⟩,⟨(R Z1204 u20 20),Z5241,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2248,Z5682,Z2248,Z2248⟩,⟨(R u126 Z3304 126),(R Z6532 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z529,Z4819,Z529,Z529⟩,⟨(R u126 Z1541 126),(R Z5377 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2489,(R Z5761 u106 106),Z2489,Z2489⟩,⟨Z3546,(R (R Z6842 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z774,(R Z4925 u78 78),Z774,Z774⟩,⟨(R (R Z1764 u102 102) u106 106),Z5488,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2746,Z5850,Z2746,Z2746⟩,⟨Z3827,Z7101,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4376,Z7417,(R u1 Z45 1)⟩,⟨Z1064,(R (R Z5018 u78 78) u106 106),Z1064,Z1064⟩,⟨Z2053,(R Z5611 u106 106),Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R Z6288 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4737 u78 78),(R (R (R Z7696 u28 28) u88 88) u92 92),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5276 u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z5703,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3351,Z6584,Z3351,Z3351⟩⟩,⟨⟨Z561,Z4846,Z561,Z561⟩,⟨Z1584,Z5409,Z1584,Z1584⟩,⟨(R u121 Z2544 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R Z6897 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4944 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5511 u106 106),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z5871 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,(R (R Z7132 u28 28) u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z163,Z4456,Z7504,Z163⟩,⟨Z1119,(R Z5040 u78 78),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z5639,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6392,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4774 u106 106),(R (R Z7742 u28 28) u92 92),(R u65 Z421 65)⟩,⟨Z1339,Z5319,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5719 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3417,Z6672,Z3417,Z3417⟩⟩,⟨⟨Z615,(R (R Z4867 u106 106) u127 127),Z615,Z615⟩,⟨(R Z1655 u92 92),(R Z5433 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2610 u116 116),Z5799,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,(R Z6978 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z873,(R Z4964 u78 78),Z873,Z873⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5534 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2857,(R Z6022 u116 116),Z2857,Z2857⟩,⟨(R Z4064 u78 78),Z7182,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4564 u106 106),Z7572,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5199,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z5663 u106 106),Z2189,Z2189⟩,⟨(R u126 Z3199 126),Z6472,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z462,(R Z4798 u127 127),(R Z7772 u108 108),Z462⟩,⟨Z1393,Z5357,Z1393,Z1393⟩,⟨Z2427,(R Z5740 u102 102),Z2427,Z2427⟩,⟨Z3472,Z6733,Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z4888 u127 127),Z663,Z663⟩,⟨Z1712,(R Z5460 u102 102),Z1712,Z1712⟩,⟨Z2668,Z5829,Z2668,Z2668⟩,⟨Z3775,(R (R Z7058 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨(R Z938 u20 20),(R Z4984 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5562,Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),Z6108,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4104 u78 78),(R (R (R Z7255 u28 28) u92 92) u116 116),(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4120 u78 78) u127 127),(R (R Z7297 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R Z4989 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1942 46),Z5572,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2929 u88 88) u116 116),Z6138,(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z267,(R Z4584 u106 106),Z7597,Z267⟩,⟨(R u71 Z1171 71),Z5216,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u35 35),(R Z5668 u106 106),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3206 126),Z6492,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4803 u106 106),Z7795,(R (R Z489 u78 78) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5363 u102 102) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5745 u102 102),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3501,Z6758,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z4893 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5465 u106 106),Z1726,Z1726⟩,⟨Z2677,(R Z5836 u127 127),Z2677,Z2677⟩,⟨Z3783,(R Z7066 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4316,(R (R (R Z7360 u28 28) u92 92) u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1027,(R (R Z5007 u78 78) u102 102),Z1027,Z1027⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5591,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2959 121),(R Z6220 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4681,(R Z7656 u108 108),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z5249,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z5690,Z2253,Z2253⟩,⟨Z3321,(R (R Z6550 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4828 u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1557,Z5384,Z1557,Z1557⟩,⟨(R Z2504 u110 110),(R Z5766 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3563,(R Z6852 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z783,(R Z4931 u78 78),Z783,Z783⟩,⟨(R u99 Z1797 99),Z5495,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2764,Z5857,Z2764,Z2764⟩,⟨Z3835,Z7112,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R (R Z7444 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z1074,(R Z5023 u78 78),Z1074,Z1074⟩,⟨Z2073,(R (R Z5616 u106 106) u127 127),Z2073,Z2073⟩,⟨(R u57 Z3031 57),Z6318,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4742 u78 78),(R (R Z7723 u88 88) u108 108),(R u71 Z365 71)⟩,⟨Z1296,Z5301,Z1296,Z1296⟩,⟨Z2310,(R (R Z5708 u102 102) u106 106),Z2310,Z2310⟩,⟨Z3372,Z6600,Z3372,Z3372⟩⟩,⟨⟨Z574,(R Z4851 u102 102),Z574,Z574⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5420 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2556,(R Z5783 u106 106),Z2556,Z2556⟩,⟨Z3611,Z6923,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z4950 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5517,Z1833,Z1833⟩,⟨Z2830,(R Z5988 u88 88),Z2830,Z2830⟩,⟨Z3883,(R Z7141 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4500,(R (R Z7518 u88 88) u108 108),(R u84 Z181 84)⟩,⟨(R Z1126 u88 88),(R Z5045 u78 78),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2123 121),Z5650,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6416,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4782,(R (R (R Z7757 u28 28) u92 92) u116 116),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),Z5337,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2370 46),(R Z5726 u102 102),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3428,Z6686,Z3428,Z3428⟩⟩,⟨⟨Z644,Z4872,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u35 35),Z5809,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3703,(R (R Z6996 u28 28) u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u84 Z891 84),(R Z4971 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R (R Z5541 u102 102) u127 127),Z1888,Z1888⟩,⟨(R Z2873 u127 127),Z6052,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨(R (R Z4079 u78 78) u102 102),(R Z7204 u88 88),(R (R Z4079 u78 78) u102 102),(R (R Z4079 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,Z7314,(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R Z4993 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R Z5576 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z6164 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4620 u127 127),(R (R Z7628 u108 108) u116 116),(R Z294 u78 78)⟩,⟨(R Z1177 u88 88),Z5222,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u99 Z2233 99),Z5673,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6512 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4809,(R Z7835 u116 116),Z503⟩,⟨Z1497,(R Z5368 u102 102),Z1497,Z1497⟩,⟨(R u46 Z2455 46),(R Z5754 u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3519,Z6787,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4898,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z5469 u106 106),Z1741,Z1741⟩,⟨(R Z2689 u20 20),Z5840,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3803,(R Z7078 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4345,(R Z7368 u116 116),(R u1 Z38 1)⟩,⟨Z1046,(R (R (R Z5011 u78 78) u102 102) u127 127),Z1046,Z1046⟩,⟨Z2033,(R Z5601 u102 102),Z2033,Z2033⟩,⟨(R u121 Z2963 121),Z6240,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4716,(R Z7682 u108 108),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R Z5267 u102 102) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2257,Z5694,Z2257,Z2257⟩,⟨Z3326,(R (R Z6560 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4837 u127 127),Z548,Z548⟩,⟨Z1562,(R Z5396 u127 127),Z1562,Z1562⟩,⟨(R u57 Z2512 57),(R Z5771 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z6869,Z3570,Z3570⟩⟩,⟨⟨Z804,(R (R Z4936 u78 78) u127 127),Z804,Z804⟩,⟨(R u99 Z1805 99),Z5500,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2770,(R Z5861 u127 127),Z2770,Z2770⟩,⟨Z3859,Z7117,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4408,Z7455,(R u65 Z70 65)⟩,⟨Z1079,(R Z5031 u78 78),Z1079,Z1079⟩,⟨(R Z2077 u102 102),Z5626,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3046 121),Z6352,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4746 u78 78),(R (R Z7729 u88 88) u108 108),Z387⟩,⟨Z1319,Z5307,Z1319,Z1319⟩,⟨(R Z2345 u110 110),(R (R Z5712 u102 102) u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,(R Z6622 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),(R Z4860 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5787 u106 106) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3616,Z6937,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4955 u78 78) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5521 u102 102),Z1837,Z1837⟩,⟨Z2839,Z5998,Z2839,Z2839⟩,⟨(R Z3976 u78 78),Z7162,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4520 u102 102),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),(R (R Z5050 u78 78) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2141 46),(R Z5655 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z6436 u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z443,(R Z4789 u106 106),(R (R Z7762 u28 28) u92 92),Z443⟩,⟨(R Z1366 u28 28),Z5346,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2407,(R (R Z5731 u102 102) u127 127),Z2407,Z2407⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u79 79),Z4879,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2655 99),(R Z5815 u127 127),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3742,(R Z7005 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R u84 Z901 84),(R Z4975 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1909,(R Z5546 u106 106),Z1909,Z1909⟩,⟨Z2878,(R (R Z6064 u28 28) u92 92),Z2878,Z2878⟩,⟨(R (R Z4084 u78 78) u106 106),Z7232,(R (R Z4084 u78 78) u106 106),(R (R Z4084 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),Z7334,(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R Z4999 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R Z5580 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),Z6176,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4640,(R (R Z7639 u88 88) u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨Z1198,Z5228,Z1198,Z1198⟩,⟨Z2245,Z5678,Z2245,Z2245⟩,⟨(R u126 Z3301 126),(R Z6524 u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z519,Z4814,(R (R Z7844 u108 108) u116 116),Z519⟩,⟨(R u126 Z1533 126),(R Z5374 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u46 Z2467 46),(R Z5758 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3528,(R Z6833 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z764,(R Z4903 u127 127),Z764,Z764⟩,⟨(R Z1761 u102 102),(R Z5480 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5845,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R Z7091 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4368 u127 127),(R (R Z7393 u108 108) u116 116),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5015 u78 78) u106 106),Z1056,Z1056⟩,⟨Z2042,(R Z5608 u106 106),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6272,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4734 u78 78),(R (R (R Z7692 u28 28) u88 88) u92 92),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5273 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,Z5699,Z2261,Z2261⟩,⟨Z3337,(R (R Z6568 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z555,Z4842,Z555,Z555⟩,⟨Z1577,Z5405,Z1577,Z1577⟩,⟨(R u121 Z2538 121),(R Z5775 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R (R Z6891 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4940 u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5506,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2807 126),(R Z5867 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3863,(R (R Z7126 u88 88) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4432 u106 106),(R Z7464 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R Z5036 u78 78),Z1107,Z1107⟩,⟨(R Z2082 u102 102),Z5632,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3059 121),Z6368,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4750 u78 78) u127 127),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u1 Z398 1)⟩,⟨(R Z1336 u92 92),(R Z5312 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3388,(R Z6660 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4864 u106 106),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1642,Z5429,Z1642,Z1642⟩,⟨Z2596,(R Z5795 u127 127),Z2596,Z2596⟩,⟨Z3641,(R Z6955 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z859,(R Z4961 u78 78),Z859,Z859⟩,⟨(R u99 Z1848 99),Z5530,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2852,Z6012,Z2852,Z2852⟩,⟨Z4036,(R (R Z7168 u108 108) u116 116),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4548 u102 102),(R Z7553 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5055 u78 78) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5660 u102 102),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6452 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z454,Z4794,(R (R Z7767 u28 28) u92 92),Z454⟩,⟨(R Z1390 u92 92),Z5354,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2423,(R Z5736 u102 102),Z2423,Z2423⟩,⟨Z3469,Z6716,Z3469,Z3469⟩⟩,⟨⟨Z657,Z4884,Z657,Z657⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5456 u102 102),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2659 99),Z5824,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3756,Z7038,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4981 u78 78) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1920 u102 102),Z5553,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2897,Z6084,Z2897,Z2897⟩,⟨(R Z4097 u78 78),(R (R Z7248 u28 28) u92 92),(R Z4097 u78 78),(R Z4097 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4291,(R (R Z7349 u88 88) u108 108),(R u65 Z30 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5003 u78 78) u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5586 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2955 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4651,(R (R (R Z7650 u28 28) u92 92) u116 116),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z5244,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2249,Z5684,Z2249,Z2249⟩,⟨(R u126 Z3305 126),(R (R Z6534 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z535,Z4820,Z535,Z535⟩,⟨(R u126 Z1544 126),(R Z5378 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2500,(R Z5762 u106 106),Z2500,Z2500⟩,⟨Z3547,(R (R Z6843 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z775,(R (R Z4926 u78 78) u102 102),Z775,Z775⟩,⟨(R u99 Z1792 99),Z5489,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2751,(R Z5852 u127 127),Z2751,Z2751⟩,⟨Z3828,(R Z7103 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4377 u102 102),(R Z7419 u108 108),(R u65 Z62 65)⟩,⟨Z1067,(R (R Z5019 u78 78) u106 106),Z1067,Z1067⟩,⟨Z2055,(R Z5612 u106 106),Z2055,Z2055⟩,⟨(R u57 Z3021 57),Z6292,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4738 u78 78),(R Z7697 u88 88),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),(R Z5704 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3352,(R Z6588 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z564,Z4847,Z564,Z564⟩,⟨Z1590,Z5410,Z1590,Z1590⟩,⟨(R u121 Z2547 121),(R Z5779 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6903,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z4945 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5513,Z1829,Z1829⟩,⟨(R Z2821 u102 102),(R Z5872 u127 127),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3875,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4460,Z7507,(R Z164 u20 20)⟩,⟨Z1121,(R (R Z5041 u78 78) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5640,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3079,Z6400,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z422 65),Z4775,(R (R Z7743 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R Z1340 u92 92),Z5327,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5720 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3422,(R Z6674 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4868,Z620,Z620⟩,⟨(R Z1656 u88 88),Z5435,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2611,Z5800,Z2611,Z2611⟩,⟨Z3670,(R Z6986 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z882,(R (R Z4965 u78 78) u127 127),Z882,Z882⟩,⟨Z1871,(R Z5535 u102 102),Z1871,Z1871⟩,⟨Z2858,Z6032,Z2858,Z2858⟩,⟨(R Z4065 u78 78),(R Z7184 u108 108),(R Z4065 u78 78),(R Z4065 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4565 u106 106),(R Z7582 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5664 u106 106),Z2196,Z2196⟩,⟨(R u126 Z3200 126),Z6476,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z469,Z4799,Z7782,Z469⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨Z2428,(R Z5741 u102 102),Z2428,Z2428⟩,⟨Z3489,(R (R Z6738 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u46 Z665 46),Z4889,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1713,(R Z5461 u102 102),Z1713,Z1713⟩,⟨Z2669,Z5830,Z2669,Z2669⟩,⟨Z3776,Z7059,Z3776,Z3776⟩⟩,⟨⟨(R Z940 u20 20),(R Z4985 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5563,Z1928,Z1928⟩,⟨(R Z2925 u116 116),Z6112,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4108 u78 78),Z7259,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4212 u102 102),Z7298,(R u1 Z10 1)⟩,⟨(R u84 Z947 84),(R (R Z4990 u78 78) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R (R Z2930 u88 88) u116 116),Z6150,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z268,(R (R Z4588 u106 106) u127 127),Z7599,Z268⟩,⟨(R u71 Z1172 71),Z5218,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2226 99),(R Z5669 u106 106),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3208 126),(R (R (R Z6494 u28 28) u88 88) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4804,(R Z7808 u108 108),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,(R Z5365 u102 102),Z1479,Z1479⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5746 u102 102) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3503,Z6764,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z4895,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5466 u106 106),Z1729,Z1729⟩,⟨Z2678,(R Z5837 u127 127),Z2678,Z2678⟩,⟨Z3789,(R (R Z7072 u28 28) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4320,Z7364,Z35⟩,⟨Z1032,(R (R Z5008 u78 78) u102 102),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5597 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6224,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,Z7659,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5257 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z5691,Z2254,Z2254⟩,⟨Z3322,(R (R Z6552 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4829,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1558,Z5387,Z1558,Z1558⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5767 u106 106) u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3564,Z6855,Z3564,Z3564⟩⟩,⟨⟨Z801,(R Z4932 u78 78),Z801,Z801⟩,⟨(R u99 Z1799 99),Z5496,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2766,Z5858,Z2766,Z2766⟩,⟨Z3841,Z7113,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4397,(R (R Z7447 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z1075,(R Z5025 u78 78),Z1075,Z1075⟩,⟨Z2074,Z5619,Z2074,Z2074⟩,⟨(R u57 Z3032 57),Z6328,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4743 u78 78),(R (R Z7725 u88 88) u116 116),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z5709 u102 102) u106 106),Z2339,Z2339⟩,⟨Z3373,Z6606,Z3373,Z3373⟩⟩,⟨⟨Z577,(R Z4854 u102 102),Z577,Z577⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5421 u106 106),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2560,(R Z5784 u106 106),Z2560,Z2560⟩,⟨Z3613,Z6926,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z5518,Z1834,Z1834⟩,⟨Z2831,(R (R Z5990 u28 28) u92 92),Z2831,Z2831⟩,⟨Z3884,(R Z7143 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4513 u102 102) u106 106),(R (R Z7522 u28 28) u92 92),Z182⟩,⟨Z1127,(R (R Z5046 u78 78) u127 127),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R Z5652 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6428,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4783 u127 127),(R (R Z7758 u28 28) u92 92),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5339 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z5727 u102 102),Z2401,Z2401⟩,⟨Z3430,Z6688,Z3430,Z3430⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4873,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u1 Z1668 1),(R Z5442 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,(R Z5810 u127 127),Z2635,Z2635⟩,⟨Z3708,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z892 84),(R Z4972 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z5542 u106 106),Z1893,Z1893⟩,⟨(R Z2875 u127 127),Z6056,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R (R Z4080 u78 78) u102 102),(R Z7211 u108 108),(R (R Z4080 u78 78) u102 102),(R (R Z4080 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,Z7326,(R u1 Z18 1)⟩,⟨Z958,(R Z4994 u78 78),Z958,Z958⟩,⟨(R u7 Z1992 7),Z5577,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6166,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4624,(R Z7635 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1186,(R Z5224 u102 102),Z1186,Z1186⟩,⟨(R Z2238 u108 108),Z5674,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6514 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4811,Z7836,Z514⟩,⟨Z1498,(R Z5369 u102 102),Z1498,Z1498⟩,⟨(R u46 Z2458 46),(R Z5755 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3521,Z6800,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4900 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z5471 u106 106),Z1754,Z1754⟩,⟨(R Z2691 u20 20),(R Z5842 u127 127),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3805,(R Z7084 u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4347,Z7369,(R u1 Z39 1)⟩,⟨Z1047,(R (R Z5012 u78 78) u106 106),Z1047,Z1047⟩,⟨Z2036,(R Z5602 u102 102),Z2036,Z2036⟩,⟨(R u121 Z2964 121),Z6244,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4720 u127 127),(R (R Z7683 u108 108) u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z5268 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2258,Z5695,Z2258,Z2258⟩,⟨Z3327,(R (R (R Z6562 u28 28) u92 92) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z550,(R Z4838 u102 102),Z550,Z550⟩,⟨Z1563,Z5397,Z1563,Z1563⟩,⟨(R u57 Z2518 57),(R Z5772 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z6872 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4937 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u99 Z1808 99),Z5501,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2771,(R Z5862 u127 127),Z2771,Z2771⟩,⟨Z3860,(R (R (R Z7118 u28 28) u88 88) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,(R Z7457 u108 108),(R u65 Z71 65)⟩,⟨Z1082,(R Z5032 u78 78),Z1082,Z1082⟩,⟨(R Z2078 u102 102),Z5628,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3047 121),Z6356,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4747 u78 78),(R (R Z7733 u28 28) u92 92),(R u1 Z389 1)⟩,⟨Z1320,(R Z5309 u127 127),Z1320,Z1320⟩,⟨(R Z2346 u110 110),(R (R Z5713 u102 102) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,Z6628,Z3384,Z3384⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4861 u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5788 u106 106) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,Z6940,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4956 u78 78) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z5522 u106 106),Z1838,Z1838⟩,⟨Z2840,Z6006,Z2840,Z2840⟩,⟨Z3988,(R Z7163 u108 108),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4524 u102 102),Z7531,(R u84 Z187 84)⟩,⟨(R u7 Z1135 7),(R Z5052 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2143 46),(R Z5656 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6440,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z446,Z4790,(R (R (R Z7763 u28 28) u92 92) u108 108),Z446⟩,⟨Z1384,Z5350,Z1384,Z1384⟩,⟨Z2413,(R Z5732 u102 102),Z2413,Z2413⟩,⟨Z3445,(R Z6710 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z653,Z4881,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2656 99),(R Z5816 u127 127),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3752,(R Z7007 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u84 Z903 84),(R Z4976 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1911,(R Z5547 u106 106),Z1911,Z1911⟩,⟨Z2884,Z6068,Z2884,Z2884⟩,⟨(R Z4088 u78 78),(R Z7234 u108 108),(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4276 u106 106),Z7337,(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5000 u78 78),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5581,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2951 121),Z6184,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4644,(R (R Z7646 u28 28) u92 92),(R u7 Z315 7)⟩,⟨Z1202,(R Z5234 u127 127),Z1202,Z1202⟩,⟨Z2246,(R Z5679 u127 127),Z2246,Z2246⟩,⟨(R u126 Z3302 126),(R (R Z6526 u88 88) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,(R Z4816 u106 106),(R Z7845 u108 108),Z522⟩,⟨(R u126 Z1535 126),(R Z5375 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,(R Z5759 u106 106),Z2472,Z2472⟩,⟨Z3530,(R (R Z6839 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨Z770,(R Z4921 u78 78),Z770,Z770⟩,⟨(R Z1762 u106 106),Z5486,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,(R Z7093 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4369,(R Z7394 u108 108),(R u1 Z43 1)⟩,⟨Z1058,(R (R Z5016 u78 78) u106 106),Z1058,Z1058⟩,⟨Z2044,(R Z5609 u106 106),Z2044,Z2044⟩,⟨Z3018,Z6276,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R Z4735 u78 78),(R (R (R (R Z7693 u28 28) u88 88) u92 92) u108 108),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z5274 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,Z5700,Z2262,Z2262⟩,⟨Z3339,Z6572,Z3339,Z3339⟩⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨Z1580,Z5406,Z1580,Z1580⟩,⟨(R u121 Z2541 121),(R Z5776 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4941 u78 78) u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5508 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2809 126),(R Z5868 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3864,(R (R Z7128 u28 28) u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,Z4440,(R Z7475 u108 108),Z141⟩,⟨Z1108,(R Z5037 u78 78),Z1108,Z1108⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6380,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4768,(R (R (R Z7739 u28 28) u92 92) u116 116),(R u65 Z415 65)⟩,⟨(R Z1337 u92 92),Z5313,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5717 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3412,Z6664,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4865 u106 106),Z599,Z599⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5430 u127 127),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2607 u116 116),Z5796,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3658,Z6965,Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z4962 u78 78),Z864,Z864⟩,⟨(R u99 Z1851 99),(R (R Z5532 u102 102) u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2854,(R Z6014 u108 108),Z2854,Z2854⟩,⟨(R Z4056 u78 78),(R Z7169 u108 108),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4556 u106 106),(R Z7561 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2154 46),(R Z5661 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3195 126),(R (R Z6456 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,Z4796,(R (R (R Z7768 u28 28) u92 92) u116 116),Z456⟩,⟨(R Z1391 u92 92),Z5355,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2425,(R (R Z5737 u102 102) u127 127),Z2425,Z2425⟩,⟨Z3470,Z6725,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z659 46),Z4885,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),(R Z5458 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z5827 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3757,(R (R Z7043 u28 28) u92 92),Z3757,Z3757⟩⟩,⟨⟨Z915,(R Z4982 u78 78),Z915,Z915⟩,⟨(R Z1921 u102 102),Z5556,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6092,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4099 u78 78),(R (R Z7251 u28 28) u92 92),(R Z4099 u78 78),(R Z4099 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4292,(R (R Z7353 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R Z5004 u78 78) u102 102),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5588 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6200,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4660,(R (R Z7651 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),Z5245,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,(R Z5686 u127 127),Z2250,Z2250⟩,⟨(R u126 Z3306 126),(R (R Z6536 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4822,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1547 u78 78),(R Z5379 u106 106),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5763 u106 106),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3548,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z777,(R (R Z4927 u78 78) u106 106),Z777,Z777⟩,⟨(R u99 Z1793 99),Z5490,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2755,Z5854,Z2755,Z2755⟩,⟨Z3829,(R Z7107 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u106 106),Z7428,(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z5020 u78 78) u106 106) u127 127),Z1070,Z1070⟩,⟨Z2061,(R Z5613 u106 106),Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z6304,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4739 u78 78),(R Z7699 u88 88),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5291 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2300 46),Z5705,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3353,Z6592,Z3353,Z3353⟩⟩,⟨⟨(R Z569 u28 28),(R Z4848 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1600 u79 79),(R Z5411 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2548 121),(R Z5780 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z6905,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),(R Z4946 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5514,Z1830,Z1830⟩,⟨Z2825,Z5964,Z2825,Z2825⟩,⟨Z3880,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4468 u127 127),(R Z7508 u108 108),(R Z165 u20 20)⟩,⟨(R Z1123 u88 88),(R Z5042 u78 78),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2099 57),(R Z5642 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6404,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R (R (R Z7746 u28 28) u92 92) u116 116),(R u65 Z424 65)⟩,⟨Z1341,Z5328,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5722 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3424,Z6680,Z3424,Z3424⟩⟩,⟨⟨Z621,Z4869,Z621,Z621⟩,⟨(R (R Z1657 u88 88) u92 92),Z5437,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2612 u116 116),(R Z5801 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3689,(R (R Z6988 u88 88) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z884,(R Z4966 u78 78),Z884,Z884⟩,⟨Z1873,(R Z5536 u102 102),Z1873,Z1873⟩,⟨Z2863,Z6040,Z2863,Z2863⟩,⟨(R Z4068 u78 78),(R (R Z7192 u28 28) u92 92),(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4567 u106 106),(R (R Z7591 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5209,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u35 35),(R Z5665 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3201 126),(R Z6480 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z480,Z4800,(R Z7783 u108 108),Z480⟩,⟨Z1461,Z5360,Z1461,Z1461⟩,⟨Z2429,(R (R Z5742 u102 102) u127 127),Z2429,Z2429⟩,⟨Z3491,Z6742,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),Z4890,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z5462 u102 102),Z1720,Z1720⟩,⟨Z2671,(R Z5831 u127 127),Z2671,Z2671⟩,⟨Z3778,Z7060,Z3778,Z3778⟩⟩,⟨⟨(R Z941 u20 20),(R Z4986 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,(R Z5565 u127 127),Z1931,Z1931⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6126 u88 88),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩,⟨(R Z4109 u78 78),(R Z7261 u108 108),(R Z4109 u78 78),(R Z4109 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29524 ok29524)
