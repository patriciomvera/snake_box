import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s23724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 622603) (lf 57349) (lf 57349)) (node (lf 1351106279510458404) (lf 128655746220096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 774698310208405636) (lf 98966515908636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405331) (lf 1117012562409111628) (lf 3691405331) (lf 3691405331)) (node (lf 52232909905995) (lf 909820588183601184) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 118209782145171) (lf 1116987273641558060) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 1080987064327864416) (lf 12953559213) (lf 12953559213)) (lf 15369789635) (lf 3359063)) (node (node (lf 8338730055520019054755) (lf 1026919679543509044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1103489672657010736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177957) (lf 85767007469579))) (node (node (node (lf 1597579) (lf 15033524320) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9150639008433912496192) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 7453250294686092181516) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 206716307161176)) (node (node (lf 1433759) (lf 8633977032190565351452) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 14362329174) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7674737338654227218470) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 5972959241) (lf 8855419034664868462636) (lf 5972959241) (lf 5972959241)) (node (lf 12953575583) (lf 1103464381204840456) (lf 12953575583) (lf 12953575583)) (lf 61029808365607) (lf 3457383)) (node (node (lf 12148056197) (lf 12214435894) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 134703462678598) (lf 48933703852103) (lf 48933703852103)) (lf 69826438324303) (lf 981879282806915079))) (node (node (node (lf 10000375941) (lf 1008923973335646294) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 7453250299084138692628) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563509310)) (node (node (lf 14027202705) (lf 8855446047466539712540) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 131956697071716) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708973726) (lf 122058139484248) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375413)) (node (node (lf 10477894764999764770828) (lf 105565196386356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231151792) (lf 1103472078591655956) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16175128777) (lf 3473779)) (node (node (lf 12282290339) (lf 963870384271835190) (lf 12282290339) (lf 12282290339)) (node (lf 58829979623499) (lf 6124994647185017716744) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 900819985864507403))) (node (node (node (lf 1138699) (lf 1117019160485757030) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 1080973870188331080) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 101165136805910) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326211)) (node (node (lf 3556941829) (lf 9150404810258172526636) (lf 3556941829) (lf 3556941829)) (node (lf 136902151184565) (lf 8855464093750886432854) (lf 136902151184565) (lf 136902151184565)) (lf 140752589668560) (lf 3473729)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1103490771363348516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098538) (lf 3441023)) (node (node (lf 1400875) (lf 8043681241621995257920) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (lf 2023669) (lf 1116998268757737483)))) (node (node (node (node (lf 548899) (lf 125351037075467) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 8412679173491640680512) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 999873890375893000) (lf 53331750395977) (lf 53331750395977)) (lf 8523800663)) (node (node (lf 81605370723245044590002182) (lf 100066027552796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1080987063388209228) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244874) (lf 891820483057057824) (lf 122060489244874) (lf 122060489244874)) (lf 3277077)) (node (node (lf 963870385950048390) (lf 123156845821996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 9150639028225121796196) (lf 12684992669) (lf 12684992669)) (lf 15504007331) (lf 3277151)) (node (node (lf 55528894341157) (lf 105565330604086) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 134702926594110) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 1008892084880637963))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1008916274136842312) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7453340366678639755276) (lf 6107619411) (lf 6107619411)) (lf 16712130745)) (node (node (lf 2214731789) (lf 963856087936237596) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 128657491050586) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451407) (lf 909820589123387434) (lf 69825364451407) (lf 69825364451407)) (lf 3260715)) (node (node (lf 1269787) (lf 9150620983040286703660) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1103478674856214536) (lf 864796144030826654) (lf 864796144030826654)) (lf 13208400238163494748198) (lf 3457387)) (node (node (lf 125906229502117) (lf 1116992771199696950) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 134705073340504) (lf 44535120437257) (lf 44535120437257)) (lf 110620845065368920025317422) (lf 1053936877918584843))) (node (node (node (lf 13221666949) (lf 1053962166686400523) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 8855419050058031251528) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 101165002588180) (lf 52232641372183) (lf 52232641372183)) (lf 17249018049)) (node (node (lf 10134659219) (lf 9150620974244193681436) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 131956831289446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 891817185730150462) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 846763051944411276) (lf 8043681235024925491252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 1103489670777962516) (lf 5033730115) (lf 5033730115)) (lf 1892553) (lf 3408249)) (node (node (lf 8486322024707295297670) (lf 8634103147273783115830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 7305586267904576503816) (lf 981897982089117834) (lf 981897982089117834)) (lf 1657386792661942320) (lf 1026920777309929483))) (node (node (node (lf 614411) (lf 1117024658043895920) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 15033172044) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288983) (lf 891795195497594902) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 99516339626117) (lf 8855301941074556616748) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259547) (lf 1117010363788755030) (lf 12819259547) (lf 12819259547)) (lf 17181712592) (lf 3162439)) (node (node (lf 4362346513) (lf 126455917625396) (lf 4362346513) (lf 4362346513)) (node (lf 11953832472922519257092) (lf 1103512761596231716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 130307900137643) (lf 105562176487435)) (node (node (lf 11611234467) (lf 9150485886046581620800) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 2023651) (lf 13422362635)))) (node (node (node (node (lf 1204357) (lf 8456339467) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 8412697187890150195264) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 666609716570521612) (lf 123709085573321) (lf 123709085573321)) (lf 7986667575)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 136347898544204) (lf 1466531) (lf 1466531)) (node (lf 794715) (lf 130849266401312) (lf 794715) (lf 794715)) (lf 3522845)) (node (node (lf 1543675913) (lf 131952938975276) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956087) (lf 9150639029324633423974) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3375461)) (node (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 134704134553680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574823) (lf 1116978478555529244))) (node (node (node (lf 4630585349) (lf 16107233392) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 1117002666804346952) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 828744804740546580) (lf 6107586579) (lf 6107586579)) (lf 2105533)) (node (node (lf 5435957257) (lf 119857237147676) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 104465953390654) (lf 123710025195735) (lf 123710025195735)) (lf 3440941)) (node (node (lf 120407060603027) (lf 7379517383576880857140) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 1103490769484300296) (lf 175926223028256) (lf 175926223028256)) (lf 16577781959) (lf 3375473)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 5534689829625983565832) (lf 114912455614661) (lf 114912455614661)) (lf 131407411994831) (lf 12080701492))) (node (node (node (lf 319495) (lf 123153758814219) (lf 319495) (lf 319495)) (node (lf 62125695672337) (lf 1026930674659786824) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215052822) (lf 101165136347158) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1157561459784024256)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 136355146301546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 8781587035567761784900) (lf 53332690018385) (lf 53332690018385)) (lf 3473719)) (node (node (lf 4228128799) (lf 900818889976905780) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 134700241453078) (lf 13624713411) (lf 13624713411)) (lf 2040037) (lf 3506553)) (node (node (lf 1368201) (lf 9150620988537844842550) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 882780298318970888) (lf 44535388921925) (lf 44535388921925)) (lf 17248952529) (lf 900825487650652224))) (node (node (node (lf 1663115) (lf 7379472334386467536924) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 16107044940) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 7231862351899992031258) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 98966046916740) (lf 8855337969871575646252) (lf 98966046916740) (lf 98966046916740)) (node (lf 104466222497946) (lf 9150593986731289870426) (lf 104466222497946) (lf 104466222497946)) (lf 6778806339) (lf 3342663)) (node (node (lf 2885984291) (lf 8412679166894570913844) (lf 2885984291) (lf 2885984291)) (node (lf 109964384813188) (lf 1103492970520854566) (lf 109964384813188) (lf 109964384813188)) (lf 1071986469458690250) (lf 9060728843)) (node (node (lf 15771984035) (lf 981890277923455040) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 7231979435594699227144) (lf 7449862223) (lf 7449862223)) (lf 1859763) (lf 1026930675263766600)))) (node (node (node (node (lf 1204359) (lf 14630469643) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 9150611986836148224064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353681) (lf 7453178237092054122508) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943)) (node (node (lf 1695883) (lf 900805692481929244) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 126458199326806) (lf 169328347856932) (lf 169328347856932)) (node (lf 794653) (lf 101166210547750) (lf 794653) (lf 794653)) (lf 3309861)) (node (node (lf 5972877321) (lf 8634040091381441675308) (lf 5972877321) (lf 5972877321)) (node (lf 69823216672799) (lf 1117021358905032810) (lf 69823216672799) (lf 69823216672799)) (lf 195719848296484) (lf 3539301)) (node (node (lf 125906229436579) (lf 8633977046484216512566) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 134702925807678) (lf 1646665) (lf 1646665)) (lf 69826572574767) (lf 900814492534374444))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 81369766297620) (lf 14430134419) (lf 14430134419)) (lf 140753864851644)) (node (node (lf 9731940489) (lf 128653330300956) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162911) (lf 1071964475802632260) (lf 123710025162911) (lf 123710025162911)) (lf 3211569)) (node (node (lf 1286173) (lf 8412535051706494795828) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 1103512759717183496) (lf 141300197744817) (lf 141300197744817)) (lf 16711999717) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 828743704423596040) (lf 14027399365) (lf 14027399365)) (lf 8855513644349823500462) (lf 1080962874132037643))) (node (node (node (lf 1368199) (lf 1080989262411497483) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 8855491107652069310536) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951430) (lf 747680007421476886) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227907)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 16644030584) (lf 12953526455) (lf 12953526455)) (node (lf 6510288929) (lf 999913472794493008) (lf 6510288929) (lf 6510288929)) (lf 3350935)) (node (node (lf 10671579287) (lf 1026919677798481972) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 16443179040) (lf 14161600707) (lf 14161600707)) (lf 2040009) (lf 3416479)) (node (node (lf 1515697) (lf 1080963974583681078) (lf 1515697) (lf 1515697)) (node (lf 5436448837) (lf 738665111585325064) (lf 5436448837) (lf 5436448837)) (lf 974899) (lf 12885426187))) (node (node (node (lf 81000834017446539126980612) (lf 8486276978811053899804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1117010363385823308) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8781541976481743814682) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 5838659603) (lf 963864884029259820) (lf 5838659603) (lf 5838659603)) (node (lf 1548469) (lf 8855473103149164445786) (lf 1548469) (lf 1548469)) (lf 7181459523) (lf 3342667)) (node (node (lf 12013838499) (lf 8486484157588052852788) (lf 12013838499) (lf 12013838499)) (node (lf 125357748953220) (lf 134702523826218) (lf 125357748953220) (lf 125357748953220)) (lf 1071985919098699946) (lf 819740897712504843)) (node (node (lf 26941055131661) (lf 119859653066816) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 7674728314962298044424) (lf 16040730831) (lf 16040730831)) (lf 2007269) (lf 1117002667811340360))))) (node (node (node (node (node (lf 286725) (lf 119852807847943) (lf 286725) (lf 286725)) (node (lf 1351106279510458380) (lf 131954281152576) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 909801897425715208) (lf 16040714439) (lf 16040714439)) (lf 8121147479)) (node (node (lf 774704907278172292) (lf 8412526031313100505116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 119855223881804) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066955) (lf 96762929217568) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 118209782210711) (lf 94566456328236) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 9150621013826612281444) (lf 12953559197) (lf 12953559197)) (lf 15369789603) (lf 3490135)) (node (node (lf 1351717) (lf 1035926878798266420) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1103490772168654896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177901) (lf 10469212167))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 9150666030031676768320) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906933904) (lf 7453277316283856453644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 25233924214)) (node (node (lf 1695903) (lf 8855337961075482624028) (lf 1695903) (lf 1695903)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701915) (lf 891803991590617126) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 1261056276323024916) (lf 1008900882987483180) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691372703) (lf 134699301470216) (lf 106115691372703) (lf 106115691372703)) (lf 61029808136231) (lf 3359083)) (node (node (lf 15369412773) (lf 981884780365316150) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1103512763877933126) (lf 44535120453641) (lf 44535120453641)) (lf 69826438324271) (lf 1008900880973791243))) (node (node (node (lf 11074117765) (lf 1035945571099918422) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 792714904183635988) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884026638398)) (node (node (lf 936845489248239752) (lf 9150593952646429409308) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 136354743648356) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 130854232637528) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391797)) (node (node (lf 86322065875085) (lf 8043645206227906461748) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119024) (lf 1103473178103300116) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1974503) (lf 3539315)) (node (node (lf 15503515811) (lf 8412697182392592056374) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 6493929528659879837704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849) (lf 100064618446902))) (node (node (node (lf 106507) (lf 126452897923174) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1117002667207360584) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 7305793441184017317910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 29139004465157) (lf 7379562415175108132908) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 1035945570495938646) (lf 16711622837) (lf 16711622837)) (lf 15101313232) (lf 3522881)) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1103492970386636836) (lf 1613893) (lf 1613893)) (lf 1630363545428901930) (lf 3473791)) (node (node (lf 10994466657705893576714) (lf 8486403099391829803072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 747672310840082440) (lf 5436465223) (lf 5436465223)) (lf 2007267) (lf 109956263641095)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974611979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8486466149786613104704) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1071931485487562760) (lf 62127843418185) (lf 62127843418185)) (lf 8523800631)) (node (node (lf 1187979) (lf 8633895967397272535068) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 1117015860944044108) (lf 1499315) (lf 1499315)) (node (lf 122060489244826) (lf 107758045659168) (lf 122060489244826) (lf 122060489244826)) (lf 3490073)) (node (node (lf 963870386419851398) (lf 125355869110316) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3318163)) (node (node (lf 55528894275589) (lf 7896071254737473241142) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 134703329247300) (lf 127008023044291) (lf 127008023044291)) (lf 62129856929895) (lf 1026906483658555403))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 1035937872303718472) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 675621310113693716) (lf 5839151171) (lf 5839151171)) (lf 1153058410315284664)) (node (node (lf 3288473613) (lf 1080949679992700956) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 131956025983066) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 101166881636400) (lf 69825364418591) (lf 69825364418591)) (lf 3309867)) (node (node (lf 10671595675) (lf 1035922480751755308) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 134702523547656) (lf 1581121) (lf 1581121)) (lf 15504007367) (lf 3539307)) (node (node (lf 125905692565637) (lf 117659958689846) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 134706147213400) (lf 48933166948361) (lf 48933166948361)) (lf 132507192090855) (lf 94566456066059))) (node (node (node (lf 1105927) (lf 1080983764853276683) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 9150566955237920948296) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 882786896731209748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248952545)) (node (node (lf 10403094675) (lf 9150638988642703196188) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 136354877866086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338137) (lf 7674737355146901635140) (lf 6510338137) (lf 6510338137)) (lf 3359031)) (node (node (lf 103364630315148) (lf 8265042163909842763828) (lf 103364630315148) (lf 103364630315148)) (node (lf 5570601027) (lf 134700107235348) (lf 5570601027) (lf 5570601027)) (lf 16175112393) (lf 3424633)) (node (node (lf 1368229) (lf 8855464076158700388406) (lf 1368229) (lf 1368229)) (node (lf 1053955576127045770) (lf 7674521149379438624776) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 202317723467824) (lf 1035927978913873974))) (node (node (node (lf 1155211) (lf 136347898544135) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 15301640268) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 8191246163922941165590) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 810733704834072708) (lf 900814488574951468) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819194011) (lf 8412724223781565628506) (lf 12819194011) (lf 12819194011)) (lf 1859683) (lf 3211591)) (node (node (lf 6510092321) (lf 128654940913716) (lf 6510092321) (lf 6510092321)) (node (lf 125907571876035) (lf 1103478676869480486) (lf 125907571876035) (lf 125907571876035)) (lf 131407411962027) (lf 117656804573195)) (node (node (lf 129204227498147) (lf 900825487046672448) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 936849886690279432) (lf 7449731147) (lf 7449731147)) (lf 2023635) (lf 963880280480464968)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 8634058116775067467840) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 675616915825278988) (lf 132506252353743) (lf 132506252353743)) (lf 16712130775)) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 119861129461846) (lf 1466515) (lf 1466515)) (node (lf 745549) (lf 101166076330020) (lf 745549) (lf 745549)) (lf 3277089)) (node (node (lf 5972877333) (lf 136350985551916) (lf 5972877333) (lf 5972877333)) (node (lf 69823350956079) (lf 9150666050922397696102) (lf 69823350956079) (lf 69823350956079)) (lf 195719848542276) (lf 3391845)) (node (node (lf 12148056227) (lf 900819986133090358) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 16443179096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129856897103) (lf 85770362912779))) (node (node (node (lf 1409392645) (lf 16107044875) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 109959619117128) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078690807826) (lf 7305586274501646270484) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2007277)) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 891820490707484740) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)) (node (node (lf 14698127515) (lf 100067638165556) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 1103492968507588616) (lf 175926222913568) (lf 175926222913568)) (lf 15503777959) (lf 3408241)) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 666607513789169672) (lf 13490512069) (lf 13490512069)) (lf 131407411994799) (lf 12080021515))) (node (node (node (lf 581639) (lf 1035953267681312868) (lf 581639) (lf 581639)) (node (lf 62126769446929) (lf 8634112164368642523208) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976631495) (lf 82469277925398) (lf 122609976631495) (lf 122609976631495)) (lf 3162371)) (node (node (lf 12013723795) (lf 8043591158634331406380) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 15704506474) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018337) (lf 1071964470836396100) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 6375612447) (lf 12080218164) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 134701180551200) (lf 14161584323) (lf 14161584323)) (lf 1876169) (lf 3539321)) (node (node (lf 1450149) (lf 1035927978309894198) (lf 1450149) (lf 1450149)) (node (lf 5436448843) (lf 891787497707929608) (lf 5436448843) (lf 5436448843)) (lf 16174948529) (lf 105558217064459))) (node (node (node (lf 1155085) (lf 774704902915325980) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 16643981388) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288969) (lf 7453250302382673575962) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 810733704834072708) (lf 9150485875051465343020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103366039781530) (lf 8486529214475047567450) (lf 103366039781530) (lf 103366039781530)) (lf 7181492323) (lf 3457353)) (node (node (lf 2886000675) (lf 9150548929844295155764) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 134701315194918) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1071986469458690218) (lf 774704900767711243)) (node (node (lf 8633859947400709554314) (lf 1080969471202000960) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7305766411889671651336) (lf 14027448523) (lf 14027448523)) (lf 1728691) (lf 1035937874518523976)))) (node (node (node (node (lf 1597575) (lf 15033171975) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 9150620994035402981440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670280) (lf 909804095509102604) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577650871)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 128657222615126) (lf 169328347856916) (lf 169328347856916)) (node (lf 630813) (lf 7305793449980110340134) (lf 630813) (lf 630813)) (lf 3162407)) (node (node (lf 2214764553) (lf 8412697176895033917484) (lf 2214764553) (lf 2214764553)) (node (lf 11732417495893667069982) (lf 1117024657439916144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15369543845) (lf 3359079)) (node (node (lf 12148121765) (lf 8855337975369133785142) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 1103490773510832196) (lf 44535120453701) (lf 44535120453701)) (lf 69826438324327) (lf 94563100622859))) (node (node (node (lf 9463472261) (lf 1106046) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 738671708655091732) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 131951865233436) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 15033417824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 936857586492899398) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 1946378261) (lf 9150404814656219037748) (lf 1946378261) (lf 1946378261)) (node (lf 869299194305118384) (lf 1103489670241091596) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504023753) (lf 3359091)) (node (node (lf 10847144912192639614982) (lf 12214845494) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399305) (lf 7305577260705321746440) (lf 14027399305) (lf 14027399305)) (lf 1080995317913600174) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 125352782102539) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 9150639012831959007304) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917328870719638) (lf 792716003695263766) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260675)) (node (node (lf 3556941843) (lf 8043600165833586163756) (lf 3556941843) (lf 3556941843)) (node (lf 136902151184567) (lf 8855419057754612645974) (lf 136902151184567) (lf 136902151184567)) (lf 6510223393) (lf 3375425)) (node (node (lf 12819095707) (lf 1035926877187440692) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 16442392608) (lf 15235342531) (lf 15235342531)) (lf 1117024664420122824) (lf 3359103)) (node (node (lf 1450121) (lf 1116992771602710582) (lf 1450121) (lf 1450121)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 1035933474257108999))) (node (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187619) (lf 1026940568519524428) (lf 3557187619) (lf 3557187619)) (node (lf 6376087635) (lf 90165859352608) (lf 6376087635) (lf 6376087635)) (lf 3244301)) (node (node (lf 5838725143) (lf 981879282807177260) (lf 5838725143) (lf 5838725143)) (node (lf 1548461) (lf 8855491117547673960538) (lf 1548461) (lf 1548461)) (lf 7181459491) (lf 3178833)) (node (node (lf 11476983971) (lf 8855419039062914973748) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 134701583630378) (lf 1630279) (lf 1630279)) (lf 16175177963) (lf 864776894657298443)) (node (node (lf 24741897609229) (lf 123158187999296) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 882780299661443080) (lf 13893198023) (lf 13893198023)) (lf 2007221) (lf 109960223506504))))) (node (node (node (node (node (lf 548869) (lf 123151745384455) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 136352327729216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 936823495189987336) (lf 16040845519) (lf 16040845519)) (lf 8121147447)) (node (node (lf 139271) (lf 8486313007608072929308) (lf 139271) (lf 139271)) (node (lf 1482931) (lf 1026943867054456908) (lf 1482931) (lf 1482931)) (node (lf 122610245066907) (lf 114361557975072) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 117659287601196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 1035953267077333092) (lf 12685058221) (lf 12685058221)) (lf 15772475619) (lf 3178845)) (node (node (lf 55528894275619) (lf 1116991672091082804) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 134701986283568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676909) (lf 10470088732))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1116998269160849472) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898621072) (lf 101164465717260) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 206716307161176)) (node (node (lf 1695919) (lf 9150485866255372320796) (lf 1695919) (lf 1695919)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 936839987864404006) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 1261056275651919880) (lf 8634103141776224976940) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292335) (lf 1103472077786349576) (lf 12819292335) (lf 12819292335)) (lf 13208400242012121219142) (lf 3391851)) (node (node (lf 15369281669) (lf 1026920777310109750) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 134703731114058) (lf 48933166964745) (lf 48933166964745)) (lf 69826438291535) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 1026940568519524363) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 13422805064) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 882806691967041556) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097)) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 15301853284) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 7305793463174249873470) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424565)) (node (node (lf 103364630364308) (lf 900818886621462580) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620096901296) (lf 1103478675661520916) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16711999689) (lf 3252619)) (node (node (lf 12282355879) (lf 8634058111277509328950) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 828744803935240200) (lf 129207314800843) (lf 129207314800843)) (lf 202317723713616) (lf 12214255627))) (node (node (node (lf 221195) (lf 1080992560946429963) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 14362001484) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 882787996242837526) (lf 53332287348809) (lf 53332287348809)) (lf 3482023)) (node (node (lf 10182836931262867980292) (lf 105564659515436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 9150639020528540401750) (lf 16711688377) (lf 16711688377)) (lf 17181712606) (lf 3547567)) (node (node (lf 4362346527) (lf 123157382692916) (lf 4362346527) (lf 4362346527)) (node (lf 55530236715075) (lf 134701180977188) (lf 55530236715075) (lf 55530236715075)) (lf 1630361895557480490) (lf 3506559)) (node (node (lf 10994736874783047434250) (lf 8633977051981774651456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 792708307113869320) (lf 6376005711) (lf 6376005711)) (lf 2007251) (lf 109960223096904)))) (node (node (node (node (lf 1106053) (lf 131950455947340) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 8855401031261475225664) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 666609712812425228) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679)) (node (node (lf 1187975) (lf 9150404801462079504412) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1053968763756265548) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 108857557303328) (lf 122060489179290) (lf 122060489179290)) (lf 3391773)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356211759) (lf 1080989263351119972) (lf 35738356211759) (lf 35738356211759)) (lf 15772442787) (lf 3490145)) (node (node (lf 10773132750418740527108) (lf 8412580088802280210486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 134703463465030) (lf 127008023109831) (lf 127008023109831)) (lf 69826572574827) (lf 1053928081825431563))) (node (node (node (lf 1409359877) (lf 15704342539) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1053952271081635912) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 6051207677487115059220) (lf 5839151123) (lf 5839151123)) (lf 2105589)) (node (node (lf 2214731785) (lf 1116978477548535836) (lf 2214731785) (lf 2214731785)) (node (lf 9002857884217955877012) (lf 136354072559706) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 891809489148756016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405)) (node (node (lf 120407194837147) (lf 9150666019036560490540) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 1103486371437723656) (lf 35738356162593) (lf 35738356162593)) (lf 16040911047) (lf 3285391)) (node (node (lf 125906229436549) (lf 119858981978166) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 5460866824533992112136) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831) (lf 900818886352863239))) (node (node (node (lf 73735) (lf 119855223881739) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 8486511190180933402696) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 891794095985967124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248952513)) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 15436071014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338129) (lf 891820484265033796) (lf 6510338129) (lf 6510338129)) (lf 3408183)) (node (node (lf 1302559) (lf 8486403092794760036404) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 134702523662358) (lf 5033746499) (lf 5033746499)) (lf 1974501) (lf 3449251)) (node (node (lf 1450151) (lf 9150611981338590085174) (lf 1450151) (lf 1450151)) (node (lf 1053962173398212746) (lf 675614716802023432) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16175194321) (lf 1080963973643681803))) (node (node (node (lf 1269899) (lf 136348502573176) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 15435874380) (lf 12953460881) (lf 12953460881)) (node (lf 5973401673) (lf 936831191771381782) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 85771907383428) (lf 109962706092076) (lf 85771907383428) (lf 85771907383428)) (node (lf 104466222563498) (lf 8634085152666482901082) (lf 104466222563498) (lf 104466222563498)) (lf 6913040483) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 131953475846196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 1103489671985922086) (lf 125907571875973) (lf 125907571875973)) (lf 131407411765419) (lf 131950455947275)) (node (node (lf 15772000427) (lf 12885524544) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 101164197281800) (lf 6375989319) (lf 6375989319)) (lf 2023603) (lf 981894675969933323)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 8634103152771341254720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 6272586616372495335436) (lf 132506252353737) (lf 132506252353737)) (lf 16712130743)) (node (node (lf 1302667) (lf 8855301932278463594524) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 745501) (lf 891802892078989348) (lf 745501) (lf 745501)) (lf 3178789)) (node (node (lf 2214780937) (lf 11543756844) (lf 2214780937) (lf 2214780937)) (node (lf 69823350956063) (lf 1117019159881777254) (lf 69823350956063) (lf 69823350956063)) (lf 195719848542244) (lf 3424613)) (node (node (lf 15369281699) (lf 109963377180726) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 134705074077790) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129856897071) (lf 810742494416699403))) (node (node (node (lf 2483134469) (lf 16107266160) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 675621313871790100) (lf 14698602707) (lf 14698602707)) (lf 2007229)) (node (node (lf 5436088337) (lf 125354795368476) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 128657893703776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195679) (lf 936856486981271620) (lf 123710025195679) (lf 123710025195679)) (lf 3522861)) (node (node (lf 14698111123) (lf 7896026217641687826484) (lf 14698111123) (lf 14698111123)) (node (lf 106115691421881) (lf 134699301928968) (lf 106115691421881) (lf 106115691421881)) (lf 9076870067985174806694) (lf 3441009)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 6051198663690790535176) (lf 14027399367) (lf 14027399367)) (lf 1080995317913796814) (lf 981883684142137396))) (node (node (node (lf 1122439) (lf 1053967664244621323) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 8855473093253559795784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 738672808166719510) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 14161207443) (lf 7379517379178834346028) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 136355548954736) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 936857580050448454) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 6375596055) (lf 963869282075770932) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 134701314785312) (lf 15235326147) (lf 15235326147)) (lf 2040049) (lf 3187075)) (node (node (lf 1515685) (lf 9150639002936354357302) (lf 1515685) (lf 1515685)) (node (lf 5167996997) (lf 936823494652723208) (lf 5167996997) (lf 5167996997)) (lf 9445818464107209818288) (lf 12885426183))) (node (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827497320592) (lf 1032268) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967257) (lf 8781415875692177211418) (lf 8120967257) (lf 8120967257)) (lf 3326217)) (node (node (lf 98966516703364) (lf 900814491930394668) (lf 98966516703364) (lf 98966516703364)) (node (lf 104465551409306) (lf 8634103167064992415834) (lf 104465551409306) (lf 104465551409306)) (lf 6913024067) (lf 3195211)) (node (node (lf 3422871587) (lf 963869284760207412) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 1103503965637296166) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1071986469458493610) (lf 810733703893778460)) (node (node (lf 1417261) (lf 105561572606016) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 855758701897170952) (lf 14027448519) (lf 14027448519)) (lf 1108019663920054450) (lf 1053952273028038728)))) (node (node (node (node (lf 1204363) (lf 15033491552) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1035933475868033088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 76971719786508) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1117028512710705334)) (node (node (lf 1433735) (lf 8265042150715703230492) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 131955757547606) (lf 169328347742228) (lf 169328347742228)) (node (lf 1567305452923486236) (lf 7674728331454972461094) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3211559)) (node (node (lf 5972959253) (lf 8486484153190006341676) (lf 5972959253) (lf 5972959253)) (node (lf 12953575607) (lf 1103458883646619656) (lf 12953575607) (lf 12953575607)) (lf 9003074083391570215076) (lf 3408231)) (node (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 134703328460868) (lf 48933166964805) (lf 48933166964805)) (lf 61030076833871) (lf 11543085063))) (node (node (node (lf 10000343173) (lf 1032203) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640414)) (node (node (lf 14026940557) (lf 136349911810076) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 126459138850916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245099679) (lf 108863999901766) (lf 122610245099679) (lf 122610245099679)) (lf 3260721)) (node (node (lf 2214830101) (lf 819754096684089396) (lf 2214830101) (lf 2214830101)) (node (lf 9445602264933595545776) (lf 134699570364428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1892581) (lf 3391859)) (node (node (lf 10847144912193109417990) (lf 8043744286519220420662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 936859236700815496) (lf 666607517547266056) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317645164718) (lf 1116991672963498036))) (node (node (node (lf 9740205138888510980100) (lf 1053968765702455398) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 1053952272424058952) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 891813891356016662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293443)) (node (node (lf 29139004465171) (lf 8412535047308448284716) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (lf 12986944728738332016672) (lf 3408193)) (node (node (lf 14966579355) (lf 1116991671688069172) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1103486373316771876) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 3383707)) (node (node (lf 1515657) (lf 900825483691229248) (lf 1515657) (lf 1515657)) (node (lf 5436448781) (lf 7231871349203642138632) (lf 5436448781) (lf 5436448781)) (lf 679987) (lf 1035933476472012864))) (node (node (node (lf 95118293049477) (lf 774704906270769180) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 1035947767908483148) (lf 3557187603) (lf 3557187603)) (node (lf 6376087627) (lf 101166210138144) (lf 6376087627) (lf 6376087627)) (lf 3162383)) (node (node (lf 5838921751) (lf 1008900880974053420) (lf 5838921751) (lf 5838921751)) (node (lf 1548445) (lf 1080983765792981082) (lf 1548445) (lf 1548445)) (lf 15504023779) (lf 3277139)) (node (node (lf 12013887651) (lf 981883683269722164) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1103512761998884906) (lf 56630687899719) (lf 56630687899719)) (lf 15906726117) (lf 900805696441352220)) (node (node (lf 26941055082509) (lf 125357211287616) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7674737322161552801800) (lf 14966972619) (lf 14966972619)) (lf 2023543) (lf 622599))))) (node (node (node (node (node (lf 286727) (lf 123151745384459) (lf 286727) (lf 286727)) (node (lf 97318390292621) (lf 12885934144) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 1053965465221333068) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 12348751904) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 963857191810515078) (lf 119858310889516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 8855491123045232099428) (lf 12685058205) (lf 12685058205)) (lf 15504007363) (lf 3162463)) (node (node (lf 29140078338053) (lf 7379562420672666271798) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 1103512762401538096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080994218402152620) (lf 10469212171))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 13422395464) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1071957875780075532) (lf 1728595) (lf 1728595)) (lf 25233924184)) (node (node (lf 7600842271574581133446) (lf 10469605404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451415) (lf 101166478983210) (lf 69825364451415) (lf 69825364451415)) (lf 3244331)) (node (node (lf 1261056276323024904) (lf 9150611975841031946284) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12819292319) (lf 1103473177297993736) (lf 12819292319) (lf 12819292319)) (lf 13208400242012121219110) (lf 3441003)) (node (node (lf 99517413499013) (lf 1053942375476985910) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 134704133767248) (lf 48933703852101) (lf 48933703852101)) (lf 69826438291503) (lf 1035922481355735084))) (node (node (node (lf 11074183301) (lf 1026940571136852058) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 8265105225299742343240) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470487) (lf 936849887495585812) (lf 52232641470487) (lf 52232641470487)) (lf 17249018081)) (node (node (lf 5570207763) (lf 1026906485403975708) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 128658296356966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1004422578034032798) (lf 882809986475393086) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473717)) (node (node (lf 103364630364300) (lf 109963242962996) (lf 103364630364300) (lf 103364630364300)) (node (lf 4765294659) (lf 134702523645972) (lf 4765294659) (lf 4765294659)) (lf 2040039) (lf 3375481)) (node (node (lf 15503646887) (lf 8855419040162426601526) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 7231799291609604079624) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713584) (lf 12214951990))) (node (node (node (lf 352267) (lf 128651317035019) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 14630469708) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 7674737329858134196246) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 99516339626131) (lf 8043645201829859950636) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 1080981566769725526) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 140752589668560) (lf 3178821)) (node (node (lf 4362346525) (lf 125356405981236) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 1103503965503078436) (lf 55530505183301) (lf 55530505183301)) (lf 131407546245347) (lf 3539327)) (node (node (lf 11745468587) (lf 8855337980866691924032) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 2007219) (lf 13422878792)))) (node (node (node (node (lf 1138821) (lf 131948912148491) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 963875881829974080) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 828743704692031500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798647)) (node (node (lf 1302673) (lf 7379562406379015110684) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1117019159478976588) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 114355115524128) (lf 120410617757850) (lf 120410617757850)) (lf 3440925)) (node (node (lf 2214780949) (lf 128654404042796) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211743) (lf 1117018060370149476) (lf 35738356211743) (lf 35738356211743)) (lf 8634112179769926238370) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 8633941017687197483062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 134703731900490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129856929871) (lf 1080949679992307723))) (node (node (node (lf 2483101701) (lf 16107044871) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 1080973869248512072) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 6124994653782087483412) (lf 6107586627) (lf 6107586627)) (lf 2105581)) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 14630764634) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105785658228184424664121374) (lf 882809992917844030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391789)) (node (node (lf 10537361555) (lf 1116987274044571692) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 1103489669972656136) (lf 175926223028272) (lf 175926223028272)) (lf 16040911015) (lf 3342703)) (node (node (lf 8412526040113556504708) (lf 123157516910646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 630578720528236552) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 132507192090799) (lf 98965106819124))) (node (node (node (lf 188423) (lf 1026943867054456843) (lf 188423) (lf 188423)) (node (lf 62126769446957) (lf 1008916276150272072) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 936830092259754004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248821441)) (node (node (lf 14161191059) (lf 7379508371979579588652) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 131957099724906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338081) (lf 936856480538820676) (lf 6510338081) (lf 6510338081)) (lf 3424567)) (node (node (lf 2214846487) (lf 8855337974269622157364) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 1103489670912180246) (lf 13356277955) (lf 13356277955)) (lf 16711983305) (lf 3473785)) (node (node (lf 1515687) (lf 1026920779055136822) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 101164196823048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177937) (lf 1116992772206690358))) (node (node (node (lf 1400971) (lf 136347898544139) (lf 1400971) (lf 1400971)) (node (lf 16174817457) (lf 15704342604) (lf 16174817457) (lf 16174817457)) (node (lf 8120901719) (lf 1071939182068957206) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 98966516703378) (lf 8265042159511796252716) (lf 98966516703378) (lf 98966516703378)) (node (lf 104466222563482) (lf 8855446081551400173658) (lf 104466222563482) (lf 104466222563482)) (lf 7181475939) (lf 3293511)) (node (node (lf 2617548835) (lf 12080627764) (lf 2617548835) (lf 2617548835)) (node (lf 125357748953282) (lf 1103490771497566246) (lf 125357748953282) (lf 125357748953282)) (lf 129207851638955) (lf 136348502523915)) (node (node (lf 15772016811) (lf 963875879145537600) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 1071957875511640072) (lf 7449731143) (lf 7449731143)) (lf 1859795) (lf 1008916276754251848)))) (node (node (node (node (lf 1138823) (lf 14362001419) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 8855464081656258527296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 7231817308207136849932) (lf 123709085524113) (lf 123709085524113)) (lf 16577781975)) (node (node (lf 1433739) (lf 864776898818342940) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 125358687682646) (lf 29140480991253) (lf 29140480991253)) (node (lf 794701) (lf 8191147093527231856678) (lf 794701) (lf 794701)) (lf 3227941)) (node (node (lf 5972959255) (lf 8043744281021662281772) (lf 5972959255) (lf 5972959255)) (node (lf 69823216672815) (lf 9150666053121420951658) (lf 69823216672815) (lf 69823216672815)) (lf 1603336999258325028) (lf 3457381)) (node (node (lf 125905692565667) (lf 8486403093894271664182) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 134706147819630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574799) (lf 819749693805658123))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 101165002129428) (lf 14430134467) (lf 14430134467)) (lf 1941693)) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 131956428636256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 107764488273988) (lf 123710025162959) (lf 123710025162959)) (lf 3178801)) (node (node (lf 8043492070650799079562) (lf 8043600170231632674868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 1103503963624030216) (lf 141300197744825) (lf 141300197744825)) (lf 16175128805) (lf 3457393)) (node (node (lf 10846928735012479320070) (lf 131953610063926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 6124985639985762959368) (lf 13490512009) (lf 13490512009)) (lf 1080995317913796782) (lf 1026919677798285323))) (node (node (node (lf 1237127) (lf 1080989262411497479) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 1035937873914544200) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 828753600967917590) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 14161240211) (lf 819749695282135084) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 16107159664) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288977) (lf 999907975236354118) (lf 6510288977) (lf 6510288977)) (lf 3309887)) (node (node (lf 6375858207) (lf 981883680853688372) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 134701985955872) (lf 13624729795) (lf 13624729795)) (lf 1974473) (lf 3219847)) (node (node (lf 1351817) (lf 9150666024534118629430) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 74772696530952) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 12886007872))) (node (node (node (lf 81000833945388945089052676) (lf 8043555121041219354652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1053959967663112268) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 101165405241370) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 1237015) (lf 11543347244) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 8855464095949909688410) (lf 1581245) (lf 1581245)) (lf 6913024035) (lf 3244363)) (node (node (lf 11476967587) (lf 8412697181293080428596) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 1103512761730449446) (lf 125357547602052) (lf 125357547602052)) (lf 1062978719843958954) (lf 810733698323546123)) (node (node (lf 26941055131685) (lf 117660629778496) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7305793433487435923464) (lf 14966989007) (lf 14966989007)) (lf 2040053) (lf 1080973870792310856)))) (node (node (node (node (lf 1335435) (lf 15033171979) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 8855491103254022799424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360086160) (lf 8781388846397831544844) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2039929)) (node (node (lf 1695879) (lf 8486403079600620503068) (lf 1695879) (lf 1695879)) (node (lf 101716973740181) (lf 136353804124246) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 882796792335859750) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 5972860937) (lf 8634058105779951190060) (lf 5972860937) (lf 5972860937)) (node (lf 12953575599) (lf 1103463281693196296) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3424615)) (node (node (lf 15369347237) (lf 900819989488533558) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1103512763743715396) (lf 40136939708425) (lf 40136939708425)) (lf 61030076833839) (lf 11543085067))) (node (node (node (lf 13221568645) (lf 981902372551442443) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 747678907909849108) (lf 1761367) (lf 1761367)) (lf 1720444884563640382)) (node (node (lf 14026940553) (lf 10470015004) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 128658162139236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008928926708973774) (lf 114361558040656) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309873)) (node (node (lf 1946329101) (lf 7379562419573154644020) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 134700106776596) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16712081639) (lf 3424627)) (node (node (lf 11745419427) (lf 8486466144289054965814) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 675614713043927048) (lf 1663051) (lf 1663051)) (lf 1076488969238724782) (lf 900819985864507399))) (node (node (node (lf 900799099506311300) (lf 1080990363466727526) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686383) (lf 9150666034429723279432) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 936849887629803542) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3318163)) (node (node (lf 3557007381) (lf 8633895976193365557292) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 8855446079352376918102) (lf 12953526453) (lf 12953526453)) (lf 141302345490641) (lf 3440961)) (node (node (lf 12819095703) (lf 98964502839348) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1103489671851704356) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098570) (lf 3408255)) (node (node (lf 828759099600830600) (lf 109964048269376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167947789) (lf 7305658325498614562824) (lf 5167947789) (lf 5167947789)) (lf 1666396739890462770) (lf 1116998268757737479))) (node (node (node (lf 702640716170477700) (lf 7379508363183486566428) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691405347) (lf 1053962166686400588) (lf 3691405347) (lf 3691405347)) (node (lf 6107586635) (lf 91265370996768) (lf 6107586635) (lf 6107586635)) (lf 3211535)) (node (node (lf 47832447049751) (lf 1035922479140929580) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 8855464099248444571744) (lf 12953559221) (lf 12953559221)) (lf 15772459235) (lf 3342675)) (node (node (lf 15235113123) (lf 8855464075059188760628) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 134702523875376) (lf 56630687948871) (lf 56630687948871)) (lf 15906726061) (lf 900805692213133323)) (node (node (lf 11068262641749675245580) (lf 126456722931776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 891787498916200456) (lf 16040714443) (lf 16040714443)) (lf 8523817079) (lf 1105996))))))
set_option maxRecDepth 524288 in
private def p23724 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58c67c4d9d8b7a16ec6cdc5050aed36661a383808b5b16b40534d978cca1bfa6cac35506e9364e2028d7299f3090c67c4d918802115c1ca4d8f89fe15da6c6c3f5071d174614c86c30dba0cba2e7c3f50839084e2e885cf0c71084610982110c7135f619b86389ae7090c2de4d7181ce064c014472d88aa1cb26b6c05d1a7e34da6a7c403069e0e42681c5fb0bee0b9a3aec6fd0d811bee2bf82168433057c0648104842b086431b8214881f1bec20747598046034c15481ae8eaf0d3c1ba4755817a107a3a6c57f04351d16371833086ab0d541a985f48e87090c19447418d961b02167c2cf020d1cee02380f0859f186c16542c9859217b416747399a9e0e0a397c0511ad906f602881bc8e5b016c6814729807a03c232ac0530ca91c8e02d8d7c8e3f0f8c6b9405d809a01720dbc051036d01e60318078870b014c1c2438380a60e0a1c0c05307010e1e0298386837701440dd43c380d20f0a03bc06300ed079603381e48d171d3434547158e9a1c7a367c74d0d9d1c3e3a687148d5f1d64357468d8eb21a3232cc7450cb11a5e3a286968dcb1d546b846538eaa194a371c6e50dc51b2637286c88d6b1b9435a46918dca1a42386c70f0e191c8639c87288e371ce439046f38e721bca38bc7390e2d1bf63ae86fc8e171d7439146d98eba1c6a219c6d908651c2636c872e8d331c2c34c46618e5a1982382c72d0e111a4e39686928caf1d5c32b45df8e86177a37fc7410bbd1bf639d85de893b1c1424e44338dfe10ca330c6fd0865002e330800a8cbb1974005465b8cb6002a32cc6590015195e32b800a8ca7194c0054d3780a234da11cc06f04710f2603883c8810701ac04142ab8bf60aaa156c5fb05590f2e03883ca839301640e441f380de07ca1c8c05b0721041602b81048217015c085410d80ae043202fc05500bd042602b8108820f015c083451d8bf21472154c5fb05510abe2fd82ae854f17ec153462b8bee18aa06bc06d01ad04de03681368727016c1c9439580b60e521c7c05b071d33fe2fd8cfe99f70d5c67d4cdf80b2337a6c5c50b005136261028d878d8e1ace39c86b29b0b010403f4d838602085a35cc22701660cb412a46a58d721a926c0c03b017201fa1cbc05b072d1be626184c50daf10d424743438e161b5a19dc3430c620cea341c6d90df101d603180ab03fa00d403a41b980a206e2044c683011135fe01d80b91a8935f606083f5014d35ee06083f7014d35e612e80a684bf097c05346898e5a1a226bbc6e90cd919fe04486f50cfd06f60de80889a6f08a469b46eb8dd61bd63ab86f49aeb01bc11880a6879f01c41e743cd80e20ff41e64d73809a0e8c1c146878d0e022233ec0890cfa1d54336805c9ae319f40444d6f84de0d026b6cd3903711cf63ac873d0bbd352633886ba837b35240de46d58e5a1b526a0c00b0112350432b46ab8e161aaa6b5c0c91aa51bc636c86f09ad319fc0444d679aca0cca0f1c06703c535963a586de9ac725ac6b0c0df11711d961da841e8e971d343a546858d0a0222381c7030e1e1d926afc10f053535762a185be9ab707641654d299a520a626acc609094a19026abc5ff0c451d6e3ae875b1a5935561fc80a69aa7015c0af82c102091a7e3a2869e8ce31d143384d519a52188a695cd2b0c4519e63ab86788d6f1adc12b408180d60202335c66b0eb619026a6cce70e2135266a4869e810302f40404d4780a23532350c07107991a6e05581fd04ad197e03883f30799195634d86a10caa197c33686ef1a8d1a0634080889a8f351c02e46ed8e8a1bb26a7c6a10e161bba6a6c1730371352e33c86b98eae1ae26a4c7450d011afe32f86be9a8f00141c14d4580d602021d8c3b106e501fe035807e9a7f34fc34d4d438eaa1a6a374c7550dd135063ab867e9a7f1d543364d3d8cbe1a8269dc75f0e4b1d643924d398d42022432f86849a6f05cc0db473784aa1ade04486b70eaa19f2332c6650e6d34d647a85c50816240a699c5ff1a4e18fa698c1a31a1133ae20084c68da717fc67546698cd21b4a693cd270eb534be30086209a5b17fc3204d2b853634a63a486c38eb21b0a691c5fb1a45198e3a586630dbe0cba693c66b0e8e1892692c245065d112e306837d0895348e14182a885b718542fb864905b618aa690c5ff0c49347e30586408db71b6c365c75d0d951b1636283310cc61b7a68ec75b0eba1b0268dc27905351cfe07e82b88d171cfc2ef46678cce1a2a68cc41909d1345e33186cf05711c063ae87009a2b0bbc178829103e509ce3a686c484c309cc13080a69a27008c012850e847308e40f94d118c7a1714212c75b0eba1cc220dc41b01261092687c60b06220ada686c011004a0dc20bcc17902ee0bca685c2ef05e601bc0bb823b03e534262fd82df05fe0a9a683c2fb05e5341618086389a070e44680c52b0a6217d267fc2f9050a0a9a67ec099013e00a267dc05b07f60e3a67cc405014d1c1e3aa870699ef032407644c187ee108a230c2370b79116e23085eb08b512fe26080a3097d33d621b84390be617941538199835a06640144cf3860618e2678c6230a2a33be3a487138eb21c4a676c411082e029a675c6230c7e33a63a38ce78eba1d6a672c60308de189206bc0d7026d338e302862499c3093c2e54cdf82f608e40e44cdd849e080266dc40b081a2a2a1d7c37d075d) (q (ReplayFast.packedGroup 6 0x160c31c4c079aa2346a600c399013e023402d8055181230041d08c0709ca192c20f4ebf82660a2c17747ff8ffe0d9c411440988122072758c61b1d61334e3a486c31a351f461cc801b001a0dc226ec6fd0e8d102626484dd0fa2102476b839900aa3afc602470d8bde17a422f44dd88120e6476f83a519a6189c3a8870d09ba027c046841d00ae04546364cd39dbe0e942048399013e023466984231ccb015c63f4cd39dbe0e941cf840907321f4400d800d0a8621847708375199e39946694ee1874a0e6404f808d00b2148c20e8ca49dbf1f4476b8edd80b6323402d8057022a31a276dc64d1d093b56361829c9d9b0e7c65a480d87323afa204ced507520eb47668409081a0e6402d8ccd003600341ba880c986b045461a4ed98bfe18f276ac7d11daa3b5e23888369dab3b3402a805b17fd3b4e0b7872e9d9b10347668409101919fe33f83c29d9b0e6c1d183a100aa3b345fd4ed1869a0f0a766c01b001a0e641bac54d06e93b2636182989b7313b4289451983121462004ccd717d1000e00480031b71335e1d183a91965323e2c286388fa33b3464787d11d92016c02a8c090746335a3e8c5591d9a015c02a8019001a30dc17282e30fa2314c5eb811101e230e2766c5591d99174613c85d08ebb1d7414c4ecf9bea3822763c05b00aa302c2918bfe9a93352412b4c8f813e023402b80550ab215542118ecd180a31fe6368115191d31ee04f809b00b6015c2628ec7098530be62a8bd9022a31ea5e0c05900ae01545f18c59022a31fa5dbc05900ae01545db8bc1023e30ba5dbc05900aa04640898bb69d9b207423987e69d97181c2c88d109d93027c04d805b00ae131426186131d8f10d422f4c3780ae30dc763811902423142763cc3700ae3b166308115190d30de61b805700aa3b0e5f6811717893b060878bc4986f01545e74c31986e045408d8c30986f30dc0888c509d7f027c046841c9d7b084c21147dd8fba0c444314ebb8622347c75cc32f1d6f1b8c3b34eb585fa1fbe09981448fa31fbc0b587d09d670bdc1a04eb185160b42757c585035237ce6f982a69d5b016402b82830599399604f808d1cc91cbe112872e8cab19540dc4eab8bde17cc0c04ea985163a9e17d82ee9d4b0d1c1ce83809d4705bc750c22f0371021e1c18087037100ee01d80b900bd3a7e20183909d3b14142bc45bf812602442df4e9b86a20f2274cc2fd0c713a5e02781550d093a5621b835f0be93a4e6e686269d232aac2498a709d1f0b6419f4e0b85ee382a746c96701be22d2745c01b001a37a41b94e898f0a037c3d84e878e921c4c2894e8585ee18e2741c61b0be934163278d049d03185416e862a9cff13bc2894e7d86ce144a73dc5d90c45369631b81471b4a051273cc61b08b1191627786450abd39de2c584f30abd39d61b5836d005139ce18883309b3701c40378d9a9ce30cf4737c2450b8d39b638787349beb37d438c4e6b80d601bc2c281a9043939a620585c49ccf01c4036848c9ccb17342114e6399ce18fa730c5770af215ec2de4e5f8b1218fa72ec60519e1396e28a87170d8d39663a486229caf09e406f829a9ca301ac03681488e7f0c0c72846118c221cfa72ac4ef0a29345e68b87609bcb17ec6f246d780e201b436b4e538606051a728c06b00da051a701c6130c5505fe1808e0282fb05f40bf85f49c9f17d40bf82f29c9b019c11186849c970204184807e9c9301440b786529c8f08b40ab86809c8b05bc0c64e43808202ec1038d449c83181c31f4e3f996e0ea465f4c45988e0ea46224e3d88060e5271dc5d307ea107a3adc75b0e8d38e628c8e3799de188a15ec057057938d621a8dd88a2f13bc28b4e339c46029c03682f29c632aa4717c49314dd38b66e185609c57171c714c6650e9d389e6e68ce2857b016c22d42b5856a176415e4e25875a0ea46324e2380de08ec0534e21846a0ca270fc2930051387632b866e9c37141c70cc6190be91a9611182550d4a078a70bc15901a2043270ac401072937de1fd8df69c270a0c18382a89c231584707c30b03c20bb2706c2e91b41083e10780bb1a89382e18e828b05d912a625485a10c7935ee1a28d7b09d1382627685149c0f149c702c6d90e21365e6cb85c69c07098c1a24e0183360a9a6ffc6490c7103d621a848a81df03d400880ee9bfb163431f4dfb84760ca26fcc57b0c7137de1ab83908c8b144c387872686f3191431c436f86de00541bc4df58d920a626f9c5f10a3937c614282f29bdf06a41564ded8c9e13826f5c64b0c7137a6325841509d1379e13c83110571379617f86389bc70a0c1554de185fe0aa2356c70b0d59377e0f68d068ac716342b14ddd89fe15c26edc30b05dd3766099848a9baf193413783449bab1d243124dd38c9a18e26e8c5030a0200a26e7c2fb0c7137366b283308407093c1014dcb83da15ca6e4c1ed05d9371e0bb81f29b8b01a40338dba9b871d2c3934dc184c60cf26dfc74b0c4936f620c80a69b7713bc2b24db9870635de6bb805c9b6f14142b84db58d0a0d0c18d4db3897636c621a8488890b121406b4daf886a12c42444d8f8afa363a6d6c0451a89362e2868d8a86b70d6c1ac85f49b570c1c1534da986aa0dc26d3c283054d36960208d449b4705840824da186520bf46d04d379a7a34da6d0c28b05e5367e19080a69af708d40b18d7a99f3) (ReplayFast.packedGroup 6 0x229c24b88b29abb126424d8a68882b3c2417d8379077e10546ae8edd1e2a3c4c17d8f19114e22fc24b88b31e1e179c2fc82ed1e2e22d278cc2fb0932126c5348a751e1e179c2fc82ed14d63c5e18584ef1aae192c3a487530e4a1b8c2af832f0b1209142ea821704361064021807e882b3c241df81e105f60de476e84151e2b22f424d8a729e2727b424d88909dbb29bc24d88b8882b3b7445384971166192c78785f9116a13bc6dd87270e1e39f444d841509c13b7624c849b14d229d478785f914d63b746dd4f1184ce085a786c3f309c13576326826b1e1a085c10d804300fe024405e8d5c8d8b0c443624a0f8c06283a787c64b1b9d3c361f983ff0ba93c2e1ab83fb07953c2617d81330916317421e835d03d20f2c67e807d028d3c1e69687458e8a1d9a703c3511c0d3c164d68311155d3c0e68382ed02b604da780c2791a5135766ae83c29dff185c29a4ea19d42189277ec12f02913bee05183289b7f17fc6df4ef9860237fa77bc7270e1e39fa77ac04b0ff1389e1888e269de7012c3fa4ef18bee191c31c4eef886e00a26b3cd670c493bb6133821e9dd7182c188863e9dd304ac0a34ee78c9e138420385c49dcb185c22c44dd89e6180426e4ee39daa391e72387609dc316446994edf9a52189a362c6c51a353b762ff8be90e4d3b5e39287330b893b5630385910c793b1e7638ace988b31145dc4ec78b222b1a762c273053929562c6859b14a93af62c6859b15913abe233847114693a8676a87489d3f10e42fa4e3f9c7e2fb21bcc5f706f13a5e32584e69d1709a410f4dff8bee37fa743c58b15991d6e3ad86249cd70df429244df8b1a137a52cc1770a39294e5298a589ccb339c7224e4d8b1a34ca693cd271ab1334e6698ce29c971c843b1863e9c8f1d2c6ab4e458b2239021e1c26b078538ee122821e9c0f067c28e4ddd8bfe33c26b8cdc30ac535a602587e69aa73484671893c9a8f06846b8475981921d62054c607015134f60288e468edf15fc3b74079806a01e21ebc05107ad34e60178e4487c3030471d434987c20d22675c3111a3d33660b1874297ab0a145ea4cb38afa3772646c3051cd5322e3238e02890b05742424c898f12126c4034c6b981231ac6a2417982f2010c0d74c7f8d420f2c1ae8dd898d7004c00a81f3014a0f2a001c5230005319e099848c98cb18dc631c13318bb122c2f982f29813024404981f3004e0f2a601c1890409300660087a50afa1ea2600c5850afe21525f4c74b0c452f6614582ca97ab0be41764bd39b8618925e8c5cb1c52189a5e5c28505f20bba1c2c347070919560fb86b88adb0ffc11e856d0b71000e001865497931834301860916292f1e5298a570b162972529c5910b1a294a5e2c45319d521060b7822d036d1426284802889bf17fc26f43c38c9a17521a4c34907a20f0a406c32905ee0bca11cc52d1d3d05ee0bd82388fa303446a94771860a3aba2dbc3090c96302215fc0c9057e04122dac5b5014a16da3b7c1ed042d1db62c8863f0ec21b3c38a82b70bb6149a3b5c4ed1c121644703476988d211bc55c47098c0213b4743862289bb137431146f58a463a82376c67b0d2e063a26fcd270c7913560f186ab1c99134604f808d1d79110e34c818e8813093c19943d780ce05cc32b407983fa01e21c3c74f0c4d0dd60b781b681531644292409d8b220c44720409b81362fa41d58cb281370e941ce8be68097012c24f82bd00b2015c02a83d7070e0dd404e844307da10245f28c05179a2f8c05b822508921dac0ea8e9717b234f40b781b705620acc5fa80a901361382204c443093e0af402a83a10882138c20488408887016c02a849f057a015c5fe8bff1792134422184e31081027602d8057013a3b741d6811918cd02761d283a31cc9026e04e809b0c9e0ca21c3c80d0096127c1c3864b09c9134e32784e48813134c5ea43d780ae01540ec83d7178a2fb408b8bce87af016c02b83d7197a046462e43d780ae0e94762437580b60f5c1ba83a5074632fa1baccbd075a32ea054c49f057a015c02a8bd7180a2f3426a84491081012e0258409015213a402584df074a0e7c02b83750b53322c08a8c6489bf102402580a909be13a2114c2291a8d137e025805700b6137c63481151919137e02583ab08120e1c26f805b00ae322408a8c6289bf15347454387811a0e6404f841e8153192c1cc809f011a02a41d183a5070e107c66c438780ae137c63f40a9870e016c08a80a8870f016c02b8c6918d60eb426f8c6681530464646404b8812016c02b80550152012c1c38bfe80970f5c02a85a9180a0f8c0ea8bd909d2016402a8be302de015c5e6809d0136012c327864b0c8e07645eb8be5029e02d411286ed17ea0ca415881b70d3e1a043b787710eda170c69946ed844a053c02582b3065a06dc3b48d388b53015402b83a11796045c5ea44c78eb6355a1ebc05b00aa2fa45f683a117d502a62048c0101521f4402b805507ae2f1c08b8bd087af015402d8057073a0e1e5e4811717a502a60468399013e107c2e084df0136016c02c805700aa012c00d8bff166a2f345f18bd7029e392c5d7806301520dd45fd83470ba617345f28ec7181608941f786811ad21a1c37686f50e120e1c2d4843f0aba131c1e5847918060f5c1e14375811a0e6404f841f003600341ba4e4b811a003472580811813))) (q (ReplayFast.packedGroup 6 0x3c3423982d712c911ce2388d151f5911a6239846914693abe04081469a2b0b5c78644d78c063aba16bc2fd050a04cc26b8d0b19fe0bcc5e585f918120b5c32886391a2a3f027e1c09309893f06246854f98d6051a16bc54f05ad30260998321066e3a146d2809318121be46334fbf88e6290a7dec6650dc1135e2c0854b09ad3eee18581e117a934c61428d309f7310dc2fa4fb78b1a3dda16bc28505fa342c26b8cff05ae3e62238c29508e13ed6555824f120d3ece02281489ebb2aac48389f90b1a3d727d8c58d1dd53e666fd808f1b4937ee1798dfb05dd3e3612785c69c23004c0118f8c8db31b643984247849a091c04444718aa211c2321c7330e621c94673863d0c86175c7084f6d8e661cc43928ce70ac6383c7b644719f3211c47d64d1585fa3dcc0a38da500d602440498d151b4231ac37c4fad892e254a7ccc96508e311c45e8cf99157111c6786847117a2127c2a68fad05fa04cc7878faf892e29bc53a8a7113423dfc13c875f0d863dac14d4fad9e1a153455a8ab717a22aec24f8e478b1a376e7238ed888e311c47cc8dda9f570ca468a4f99892e29ca6edc471157129661fe83ca89af0bcc177823b14b111c67868bd1093e11c42a58ddb092e29bc47b8a7513da29c42ff858d049e3b643b087630e96199431284d70b91376e0998dda9ed30f2c2474ddb85fa2aec4848ab513f6152c55b858d049e3b6475d8767135e1b8c1458ddb065d11c62388f0c97a304cc7b4848c88e33e642a68fa1092e11c447b89ed17a229c27d4c49714dd3e6617e81331576242455a89fb1f322adc7bdc58d1ef53e6655d85371aae370c55a8abb1f322acc185859b09e60bc47d3c1e10ac13e962c685c494b329640f98fa38026009c1b84e198bf213f470c4fa1944e125c51c4f9f893e37527cec24f0cc538b671686228edb182c3b64f9b84f2181415b4f999f322aec559859b15693e360788f8c9f331b4c55d4f73812a3dca7cac3fd09893abe279858b1e71005e03680171f1111967ca8eaf08c93e5e70f82ec9f2b2a5455c846b14713e4e036801f15d5119654f846514853e462ff86050c02274a7c0c3fd1f013e3e279858b0ac13e3617e81449f17125c24889569f130bbc178806f1c3d3e1e0978aea948f11bc23b8a469b5b024c6d64e1f8522387a4c5c6050c06262a7c2c24f065d3e0e11881f29f030d441e54f7f8b1a3b62720c4f30b3638447204f7d9d7218fa7bdc24f1eed3de62c687490e8e1c94673856308fa3b627bbce2b1aad3dd62c885c49ee702840b18d149ebb26b41278f051e6513ee0f08f5c895316343058d570da61d243a78747062e0c64392866519ce158c2af85c70b8a12a427d80b709a93dc6253863c9edf124c47e4ec59d8a1ac27b6c58d0abe175c31f4271863a382c30d82709ed703640a24bd1849e10345e84f699e2e318a7b3c37d01513d9620686070b2212946884f63831217fc7b145d1849e06242e84f639aae3b2667887490bb63b226fac1891c7214642ecc5d91be9373e0828462950f2a1c576c497092229fa543caed09262a1a578c5831b9d2a2e24b849114f51b1606f81670d892a06540849309222a2a540caf1092e2a027b0c17b05d92bae17982ef047607ca541c491092e2a0a542ca8509262baa7afcf590a293d7618582f09eb717c41764f5999de18821b9c04906e5230e30b85f4915b3d64456849711853d6624d849915153d5e0598ed29eab0c446718e270e8e133c6738d1e9ea7256424d88829ea3166c78c8d3b1c81296652c81f29e9f26b424889ae9e9b124c4534f4b9342124c4d643c38b060f0a331c6630c453d264fc8f3f892627b232fc32905d9105620a865f1e7d3d1e553849314d93d16557849314e93d0e552849314d53cfe20a8f0c9e530c442e84e379c6e39fa792c49314e53c367868493092229a2786ca67092e2a8a784c9631d2f124c4a946a19e1a1a8252cc50314b1197e32f8e969bab166c303863c98cb09e439e8dd4917b071c784453f83e60bb220ac4150b06319476e8f3f082a160c6328f25117e3ca445e83bf0b0222d42c18875031214fa794c5ff0b0222d4277858310ea06246784f259e4a126c7944f259e7e10542c08f4309363c9c7928a749e87160c7a0c49b11ed3cfe20a858318ca3cf64a9849b1101319678b8c649e730df42358f390c493cee36c87469e731d3c38d85249e6f0624796c4ed0c0233c229fc4ef0a7e145479688b69a4b0c2c6924f3584de0cf2799ceb91dd53cc630c82cc9e5f10d473c4f2d8e221c2c78c4f2b83123c067808ce29a5309e4694862497a72f4c6dd4f1b85fa04cc78d427182f60b645ec425f84e2097a1c4c6170712116272dce5b1e3d3c9e24d8a6a8a2f180431144158a9a105428b8c631e4e21d444088b5031222fc76e8ddd0aaa22f2793c54d082a145c24d8a7512a623dc6318edd1e4e3ca62aa8a729e4f29ac792c1891bbb13bc6ee4f2389de33c2041c04301053c860c48f1f84f20a62631c2fd18c53c7617b8dfe9e3313cc2cd855e8a2f10541df81e10a9a3c7478c8f170a2e22e278bcc6b1e2d145e43a88a7116a06246dd87270e561c3c35a851707be081278ec13909363b7447b895314d613bc6dd81890e4e1c3c28a4f1b8916179431c4f19882a31ac4408f1785fa04cc0a34f0f85ee0a2c18e82ee9e1318645ec4d5d9aba) (q (ReplayFast.packedGroup 6 0x124c47b4bd3831209c235ac23b0dae0bf409982ef05e62f4c18581e100e638d435a8ad7122238444b64e3592d6243c5698e11831217fc75046b59c9a25bc35a891484771b5c11d8f451e9238c474884df9a421d3c33287490e4a13bc26f858d0b8e157c23e8fb49b7f2bb41534d1986220cba48cc58d1c563482254c9f91406281c25485ff0b1a348467785c70eb707dc7bc423b85fa3e4c0998d0b05de0bcc153823b12320b547d546d782d60bf43ad85e70dae36fc325863905ae192c0998d191b4936fe3ad86d70bce0bf42c3863905ae30260b5864f051617cc17e81331bb2123c25a84b300e230226dec0911a8934b614585f302d60bf40998dd9091e12d40388fab01223692694c00f01e23942693c58b1cd51d6e3ad86d702d60b5c63fc4b11c692f4e17e81468a13182c18885088bbf06243058f211faa09e4364847b0bbd2ab67ae8aae8eb71b5c3ad4aa382660b5a541c16b0c9e248e17e8922937b0bf40b5813312472bac0098718923305ac05184b518fe319a3adc2d715a22b6454f860905fa05ac09982ef15d60bcc185801303c2392c2c68ad50c961c6675784e88e170b547cc46d782d60bf47e38ef08c87124c53245d983960b32284c58d09f7093c7be44a98b1a190c23e8f6c89230c443a28eea85af3c945564261882636f20b5c16b05ae2ac47e5816b84c205ac55a42bf89de319426f8481095105ae78682bf1fa209840b5828b092206244d784ef1cb912460b585f30266123c1df8dd9093e3f4413082fd124613ec6ab42bf84c205ac142896484c33c34099816b0be6123c2488e35097612f424f86d70a123f4414585ed05fa176463d81451e16117c15f8faf0c9a09841a24703892e26822ecc16b050a3eb227dc7490e8e1c946738dbb09f634b2248c5d902d617cc38c8fd105161c0c24889068e0712444de8d271a5117660b582850be61c647c545098a123f440b5828b0bb22a0c2488bd28bb314240b582851f1514267e7816a8a0f176428a44d98c2e17d40bec5070a1105ae786816b052a04cc708416b82d605f455a446782660bba0bec16b12ca3f44233816b1f0e0bf47c984d902fa1c0c16f82a703061c2a0bec4d91fa2119c0b58f8705fa3e4c0be82a703061c0c385ce550e22339c3858e410bf620745598fd915d905f67e8846702d605f423c84ef0bfe3dbc16a89fb1aae33c43a487470ea63d3c3928ce70dc60c44675832f08fa07dc2b2417d82d60bf40be82a71a1604cc551417d89b217ec7e8816b0e062a8c17e8133086a2f2c1778aeb05e60b0c0be470388de2a5226cc4671fa23c342ff82fd02660bbc179830b03c23da2233c16b157508a6381844c82d712440b5417389de157c6dd81e104560bb41858f9b02e6078c353869f0cb208a40c58e08870f17fc3ad4271870e14520b5cfd108ea136423382711fa23f742ff816b08ce24647318d29120d356611380b70e6d34a60c48d291e9d24667318f8a8ebb0b643ae446789b2119c786475d8c9a3cd2233cfd11fba17fc0b582fd02661c6478782ef05e6109c7d6891908ce3c1c4d58a9b031213bc3ae491986163dcc79189191ab236fc3b04f2383c20c2c0998f231a413dce2ff8189092e33bc5374f698c4a3c8e3a487470e4a339c6dd8d2d077e127c24644d989b23f440b58fdd1cc63e2c48385ff03123c8c55444d99fba3da426c8f0c9a4f119c54944d99fa20bf409982ef0616136478385ff1a4e2412783c4671209136609985ff05fa0624750846709b2132c78389f69d433dac7504f6982d63eb25e9c90703122f4c7a789f909963f525e5c2fd02662f2c71a4f1782660bcc6fd8f731e2d3d561278ce109b60cca731c2fd02663da45754bcb897a37ea4dec6030c0a26f2576c193034200a20b5cbcb15da05ac7e88fdd08ea17fc7ef416b97962bb45e58fd11fba17fc17e8f55092227e40b584750c4a1d243a387530e4a339c3718e4106622a9c18586191cc53d5623a8bd389223d3c7aa89f897973f447ee8bcb05fa04cc6858cff17a628040b584751c4e0b544da4bd385fa04cc6858cff05e607842ff8bd31ee60b546fd4bd38266123423a83bf17a53f7e67781831a113f7624b8a749ed304cc0138e35086a12ec7b44fcf82660bf42f9828b0e32376424786d7097612f4604cfab01223f3a5e5c2850bf60bf40998bcb05e6342c6048cfe9fb71abc36e4fd9886e141c4614e1b886e386a7e8cfd117a10e1e38b83869def3bdc7e944d584461352731c2d51ec131963028c6499df18846778e548e63398c3984f3386221634799408981121c142564f6185163d845ec475d84f21d7275cc24f1d713e1e17e80231f0d3f467e88f0c9f330bf47cc4fd7894e33aa7e8c5f705fa04cc7e886131c6a10d472784bb097a1be414582931fad3f3e1e580151f9d3f160c48fc49faf04143098f0b08bd2b6e6a68e54894b128c2528ada9fab33ac68e8f1e9c97392c7e9c4ef0ac13b160c48ec504091ad60c482050d6a39527e8c13305fa1c642f98aeb05e6004c78b8f73098a024c7e7cd45028d393e7278aea9e2f04cc78b848c8e3304cc17e8dd9091e3dcc7ca45198312146410286b58d6a1c627e6c24f19c23ef41974e1185fa38445754fcb85ae3f2624b8a6a9f8f15542c34fc584f23b3a7e0c9b101fa2a5a68ac5870c7111ce0a2814708e3010407842d788e2) (ReplayFast.packedGroup 6 0x367c5ea8d7506793b2617b848b091e0ff41a88d9f1f11141e76485d70a0d3b2676486229a9302bc6a4805ca01f0be4156463d8c02166c31e500d8bde122c247835f14b1402e23a89089ca339444894e718b2238246a6871306161ccc738500988160d9c736c5c51cda144a803c58d1c6e0afc1e885c4a00b16447048e6d0b8d36d60ab83e51b6935661f281571ab1400e18581b10595400638d87629ff70bfc7fd4fff85fe068c7fd4ffd878e12226a6ce451a9a3822169c2d31a453fee1698da69ff302dc1f287369fcb13bc38b87211fca14527fbc58d18720d041228f769feb0c04135864d06813b5e76b855e8e83182c3a04d178c16345c68f41ef83de079c0b54ff3828604da33ec04d0cf93a961f68ea49fe30f9c1a683809fdf13fc2b94fed815e01727f5c5051b953fa609985f305dd06d60da85269fcf0bf4177473987de05bc39c4e299c52188a70ece1d00b93f967e9818303c2085a6e4c2fb1b913f8e6e581ed1eb5372e2bf8dca8ed7181c3b5475b85fe1d6a3b7c2fb0edd01e605580789fc3191c27243e1876a0f82572c2f915c91ce629187390de909a67e8816a84b709a412d80a6807b00f402f4e01860a38027efc3050c713f7602483709fb3079c1784dcd9b9a188a4d3c88b0936269a745c07b1d153f560368071091d3e66080845f1f3211727c3cf6f1f0d368616185f48df301b403880950df2399a00bc2fd00da01bc04a80971b42005a0e0c1c103013ee6181814a9b6712242478db302ba029a39dc14b028e032c39d4f8b809203c2760c029025e3e225e4c61b1f712b8e5e48ae2835b06b47c54c3188ea29a25dccc31179e3b045dc4fd185fa37aa74fc6171d3d3f3e036806f05e53f2e318814a9f8f3f7455d4bd780e22f5a7dfc16305dd31ee24b89ec826304c463d4e83886a3a0a7dac231046e15ca61cc30b0da530d60ac810695cb0a141544add82b20344082423b95ba08ec5724bd786a200a25decbd7187230d45de4c5384d6087a5ebc111179a046c6294111821e04445eb4faf86ba0f227d5c2cd0596057c0834f8b860e3e2a7ccc4010721379e3058de6859f0b3c1644f93887a04c47c98a59091d3e4e244848b079604c467e47419e3e1d046f3412d825a122a7c5c1991ee6039c1544a4788ea291a06ac2cd01aa17d27c3c61b1d3d3de607380289ee70a1c14480289edf0a341478028883b0fdc20e4f6d88ea28e2783c10508b52ae67df8ab888973c1c50244398c3610e414785f4885310a4253844a875f102c1d74cb1996232ac1968c869e9f1b3c3b040cd819a033c2fa4e0780f6051a63dc43d09152b8e3008ae298bb0c2427f857f03da15cc63d8e0702663174178824302c6368263dc4ff0afe07b42b9857707fe01c42fc8f351e9e17b47ae8c7b1c0f07b427f857f0aee15cc1ff8e070791367e18f8d9e98f73cd4184813318ba0bc463d8cf89ed304ac1784f5d8afe34127a7c0710612341c176812b02660c7c053801b07913cd6184807b04d2086a795caa108da291272ece5d1bf93c8e12984d49e0f11bc4fb4eaf88de2a4a750c58d1d2f0c443694e818e2639fa735c477128d398e23b88ec9a5311dc51f401d803a34a2728c46f120938ce2378a9a9adf241423588ec9aa728fc2358a9a9a5b277c23589f69a2b2a4c2358a3698132a7c2368a429507117c6d1845894f325244ecc493128926f62778e7c922317fc3018ae68f6317fc30289d88e1704cc24746d78926257a35ac6471d0112a6048808f065112061a783928863104c20c8e32857f13bc2af423b878229e20b9c23b057e12a44de81730d6a1b5a15fc23b181205cc36b870b0d6909867c8862082e705ac11d817304c20a4c142864f05fa09bc23982e9068109860b5823b0c9e0bf40b985e71a2905ce0b5823b0c9e1b5c17e89bd15060afc2548261122a17fc27789070f3a1e7c46888d918ca10bc218862504de1d243a383410e261c9467386cb061605cc240864084c32a0c7c3816b0c9e0bf41308910895305ac32782fd095109866968e630bfe1cfc32782fd1e561ec4239826f02560d04312830b063e1d1c6738641093e09842734d2d92de3cac4dd49119cd612a618e8d6e857f08ec4de8a830dae3024254890712221e7446888d9057e2452254c4a91d4130260b58aad8c9e0bf418e8e8e895312a44998aad137512a63028f2b12da25bc2548d52955b06242ff8cee950704cc54149bd84760bf4385875b85be375a385c23b02d6177e32785871bc912a648c875b19dd08ee36b823b050a0a2c25486b489bf03f463044a984760a2c14285e70dae05ac17e84df0c9618e42548d2d1cd6241a254c4a91c21137e36b823b05160a1472885e705fa161c31c8c0909be2ab448885df136d08ee11d870b137a38c25e9c1331c611c2e11d86d70e1626f471a84ef0dae3a845e98e969d4313bc5e989628bbf13bc2498f450bbe254a735c9631e5626b2728c94111ca3cac4c449bd82d6192c4de470b82d6192c17e85fb0c721c2c17e8f450bfe39443124e6389262682728c7490e8e1c946738e410a863d1a385c2fd0266342c38582a68d6b25ac4878f2b136912a6249895303123c044d0423b8d6a3a4435a86d704760bf472884a89cbb383c7e94e5189be25ac4878f6315a5137e72884df1229394627784df17a625ba254ca010952239271ac9071c23)))) (q (q (ReplayFast.packedGroup 6 0x76c655400582de1bd434f86bb045e060c0d880051956077c05b85c320e635fa002c5231d46350c33686a3000a41c45fc46a38a463a8c35186f10e3e2fe60ed8bec97ef2fdc60283a507420e745fc4bf799762fdc1d583a717f92fde66583ad17ed32ee6f78ccc8013002465d43b1869e0ec22cac24b0b2a171a091c0fd0245426e181909aa1730c241bc50b78b12376a85ac6470c5535ee32783031af639b2715ce2b0c4542ce2c886d2a1630e6c85740fb8b22181c39840f981f603e46a04c8f8bf2323a26fc46f09bd42be27685249bdf37bc66a5025a04a2c4c2cd8b16a04b16342c88b108cf32c5458d858b163101d634e8679204a01d2856c4f30b36149a855c15302a20e1a6d9cdb3078a029c854c4bd025940062768ed51bcb4004054423d8aee15c411e85bc97cb193c6f247318e62171254ac59117c928e623b846f146911a62348a3908da2a52853c1f10301429624b88eaa1470bf40998aeaa143077c11f81c89ccb192417f82e1054e17b431547119cca1c4236dc6db056d427e2c88f769d4f125c47b4e938afa3a9a265c4c70996133c749505183121c4c36190510a29397e27585d71cbe15ca84ec04f009a049a84dc26d06892ebe08a8117175d42661ad838ea12f004c01180eca12b03a4073817ca12722dc06f89689d0b193c7424eef8b1a3f4a6bbc39f1aed05260a380410289010e0238043029135de6bb8ff0819f033c7774f0385f607b482d8c5d1e053be62bf8ef8a123032c09b4199887a10ec0cc508f8c9637e2846c4b50259422e2bf81ed05f608720d3c0e9034d3bb62c1819d1dd93476074900e8b5f3c7c68e8eea8b5b16bc2d642d385fe3fec02382d295fb059c74941238c4e048c3338750955f17fc5574ae7860a066c6d341a7834e403a54fc8bb01be25b23b4c769153e11d454a4a9f8ed22a7a250c4a115cd2bbe57784a515f90cfe17b833e9cdb193c181833e9bdf30141d48bfe9b0f160c20f4be589da39b25e7cbe5179d0a26182828901ce37ba0ffc1ff1b0e0a627efc5fb1fbd42262c585c4a10f161428e50858b123fba7cac2fd1f29420e05986b69cdf15fc81882170b1239ba7cacdd90e163efc7ca508182c6131219bc57f03da15da161c2c3066e0ca283fc5f10bd20b2a83ec3e502ae1b926e9c3031ba53fce0658ff2a0f70c0c1a0507985fe0b4a83bc5b50b7a0ffc2bb500f850a403a83ac031075202c2839c1f504ad41c61d180b09a7f05bc01780b1031e1a6433941bb837600bc69f4ea789fe14721d9c34f076508de06082369aab3a9c0f94237846e3552608c01500bd303e1cd8d98981b0acc4204bad981a303c5d64c0d98220484606410d82be0432201c2430472100c01080a69a7f34fc02e4f6d876a3632058c0b100b90f3e0f6841507fa0f3a607c1dd181d05b635c832d02a205b21d9c3b3047130166028bfb0746333a602c39b073e301255ccab908ee3db2691c2a71a46011c076506f88ea2ac2628c58304ce09f25e7cc87179e04646284c2b99c6273a08fc119023e0484615506985f641a2836cb29065a2cb2835c87501be234200fc01f04391d5e0228756a0d3341c0ad82eca0cf357c19844c389861be40535065817e00f217ac49b14d901b6038806f00da0bd482fc5f3091d007e007801f20bd418e05b901c9c5338a4675506180d601bc3a6505f84ce06ba37cc0990df13a76038806f1d3936766ce8574a0bb01bc036828b1a0d398604c809700e201bc7304dc1860237027cbc06f00da0bec1784f8985ee0bc26f8c06f00da0be46f843798b060de27accf591cfd081e17d8207046a0bcc0ad80a6826b0bec09a81e91f2d04d601481351f11416e27f802503da0a4c6e58d8f1a0e0ffc09a83c8a0b301bc0388d8e853707b417d876f043a02ec03f427d860a066c10b40dd84fa037414d50578c5a13a282ac2430ae5414e29a855a82eb05bc0ba8298837705bc0dd4d518c0a354478f50518bb60a62373c1331e1d194e05e83f3083d0da61a5865300161b9c219849306d1413e3b78d60a09b0d2c219800aa097047408f8b5903ba2c8a824c16f208f08940dc4b9b874a0dbc5cd504586de2e2a821c4b909c9410631684e4a07f17e41b7503d8c0a37323abc5f90ead40ee1b78b2ea06b40d431684e509d212e46765039892e29b281bc5e70c6a3f3a81ac5e10bca015c02d845ea06718641684adb95b637f2818c57f0a0a15ca716c4f30b1638b2817c2e51b810f3e1ae8483079d40b60c48506a05707a46834f879f0e00a27dfc15d1f7d3ebe21a8faea05318dc0a34ed989463b62114c60904521902813c58d0ac116ee20285baa04b126c03c4db7808202026d3c2d51b4d16ae2d58db680070fbc0014ec387ea0e5275bc5dd089d38a675b8e728ddb38a42e546bd85ee0d12349c03503fa1bb403c45bb848616ea0b6c16d0d261af25f2cec3024204546304bc39786048408a8c5a97872f0c08b8be490ef124c43b502387fa3a6a1a6c34d07ce0e0a810c08f0146107a80fc3bf091105860b0810a982b019c0328c14a03b05c40fb86a48447019c11181f70e6d406e184857f1de140662ac803a986b191c27440d181a230d280bc10b0212023c008805e872f0fec1ab83969fdf15f47f75015809e014415d43498b8a0d2415f50138076077a6c1c5831b05404606481089aeb057c0854bd585ee) (q (ReplayFast.packedGroup 6 0x1fde17e85b7211e05ca3fac89b0936289a3f9c4d11b951fc62fd83071bf11fae82887328fcb127c6f647cf944e1f0e2498a368e870bec3a147bb83da3d6c19b47918ade0bca3c2c2fd1fd21c2a3bec5f30e151b1e00682f902661b1c6ec80e920a51dd63998f8c8e7300347c98ffd00511b1e17c87ee8ceb319c78d856918c513460068d8a8843069c04f4377801a36fa0ddc4091f7a3e32091c07b0e9903ce0f0908481d715fc31c409f801a318c6ec81e91f25023600680e91ef1016e0648106801b35a42ac800c80b30e7c64e401b89e6349a006c01b03b2003400d801983a633fa006c00d003203c43f240578c9e13a202ac3470e71012e23781228037012c268801b00b235a42ab8d670376193c269907b093e0c2c263805b00ae015400c800d01e220545de405b8376134c2588f4480b33bd400d84070376027c04685570a9221a4430842109a6127c765886c8097134400d84070376016c02b80550032003402c87910f7603ac5dc80df05b2012c77a877d0f9e19d42ab8e5710c221a436386650b8a148c5dd8c4d023230ca02cc4d10376016402a80f303063a240ef8d6905b20ddc3ba8055030601640ef81bb05b21e1431187490d86346c3e140f389a2003400c80f300ae01543f581d51d122ed461d811918591fae006801901e61f9602b8055177113460dd82ff05be13442fec64f0689134600d883700aa06ec16f805903be060c0d184d10a9217f43f586210e921c4c3f247eb88ea20723f2c8231c1220a2268c1bb05fe17ec26847cb8352087a2fec5fd1d5a0dde30286010a921f2a00dcd6900b601543f283bd003600341bb47e58aa635a23eec64f06060d123ebc49f09a51e9e06f8d2a8f332f341598bf48efb01645db8c3e8e1b162c7c646f185fa3afa2c7cd430cda3fb21c0c3e3070111260ea900e857b09e430583111dd61d7c3b084910d861b3c6af82b88377012c04f808d0efa1fd438681bb0fe619d420f858e83771f5c61b804b0efa1fd4386855903aa152441588610b1e101c15e88430c06339423786ed0e9e1d1c12582530cca339c2e281bb1782218c263859719d60c540de41bb80b6015c02a81bb17fe11245e641bb80b6016402b86f1194631a464a80fd03751bc602c80570006112462c42bd857a127c431805900ae1bc2386c7f70a92217a33ac5470a921fe22c7c04b0efa19d42c787990f4e1c342a487fa8f4f15243f5470d80b6015c15e870d093e41c23ccc05900ae210c15e849f10c61bc6263830b0fba3ac43e546758a7a154c3f9458f8b1e30dc30186230ea61b8c0ec8675217630dc0ec877d03aa15243d3876f10b919d661b86030c461d4c37181d900963bcc0ea90bb0ede1e622c7cc370c06188c3a4871303b21df4025805b00b2015441887f108de395471b87e50b1e32b41a383830e721bc45f18ca50cea41d23f2c6230e9e19943f285c49063016c02a83bd06c638dc2a488528fcb188c3a4872500961fc42778e371e9a1f923fac77d0096150c2ab87f28efb1df441b85591ad11f9e1e986448efb1f9c41d8831217a30dc0ec81d500961fc43f286010c461d4c37190bb0f3216143a4872509361df4184821703c23e3c3b787f4a17b154c3f38822a1771f5c02b8055049e2f0c204483b8fce012c2ab854d0fe11f9e41d87e6a16f11bc0b381228fcf145c3a4871309da144428988310aae1f9a41dc5c10a22187c28f855b0a2e1d2438984ed0a260d8c3a7866500b601541de84071eea20ea6b3c09f011a10823d7c6010b1638aa3bac77509361eba3e1c49b0f8502b605680af1acd42b61428466a0e7192c7ef481588de2052702c4ed06fa144c70280a88fff060c67f47e78ffe1f9a7efc5831fbd41c602d8059216e3bfa829c5f31f2640be0f882f29f6701247d9474383da377c17885f10516058c3a18dcaa04b072c829501d8b163ebe7a685c487f70fec7d78cfa9833018c0348c1899ab0bec1764cad99aa170c65649c18c062702610c06700c601a46104f8797923e1a7f8c5f51f2710f421d80289edf126c5384e2d8c02162c28b88ab1e5a38ac3a7901d0cca02dc2e24a898e261c9473f83d51ced22ae3008e2c8bab0cdc1ff8dca883310642ea474d85f607b43a64241848222ac24c8a889e9b0f442af4ce999c633a47754dc39a5e370c7c74ed1893629d2760c49b14c93a964d5846f13713a8e70f8dfa9b433dbc6d0457981320f14246848f19f217bc2bc40059986324c65f8cbd000a3262604c62f09d119e681286788dd730243758ff09c270b5470947458e8a3912745c19f210d39f62768e7c838307ac28681c09a97426429a46db8db60cc2231c39108c501e603c8d4b0d3537be1ff83c89763045c5d84d65866235946ab4d83917e037c4b74ccd832206740144ccb9e9a22c2460c43508b9090624b849b1181072666f81c904823fba65dc4b109c9270630285ff1381314e30390ac982b0c04817471f80461c7a607c3031d1505ce288817298130f9c7684c0587c6303a5fec26b1b052fe62208ea4801f008400746f58c3e1bd2351c5830d4516ae2bd85aa95c7018c60a428f85fa3b0206ac28f01a91d663018f388e3f00447c9411180221d6200bc1130221003e00780168deb17fc57146a38602314a20aca39181100d62ae8414800b00d40028c24806b05bc37a8d430cda00d48388bed00ea) (ReplayFast.packedGroup 6 0x5bc11681b90d3a195c27c842b0df93f0e2c68ce89f533ea455a4fbd88de2992312c279105618146d98f0119a6189401b87490e8e1b2c80a8a9901b603f430882bb02de08b40dc869d0cae13e4215873c8e5f09fc3974fbb826637ea7d6c59b19d120ee258883a9f3f21946e288588bbf0b7c3ee82630bbd0e1e417838715ad121624285f4830307a40c04f9b886a12c41c44f9988de2a727c9c475135d332e665849b092a299a61fc1e9187d3e1e1c38ace9ef308946a44eed861201f47764f739f7e37ea4dfc601137d3d6e1428e409ba716042fc8dd29b9f3eb44b247038e0626ba6bdc2af0342064c7ad483b9af610d40988dce88cf0bf44188466855f0c1c6d582af01d220ea7b7c08d05593d6e183808d10760aa26e3ced1117d2f5e14282f919fe371c1764287850e2f5a4f9c9a1093622224dfc6030c0a26fa44ac9f3093622524d2c9a50926270a7a6c5ff0c7d3cbe7b788ba9e4f0b7c4364f11862237f2760cec1115d168e4d7849911110e1e1888ce90b460e1a77ac3111c9533e62748cf9028d168e2d18ce30ea61b8c67483f11c4e34640a990829de7124c4834ec98612323a75fc64f19e5369e0d18da69d63098c3ee4ead85160bf472049e39b5e3c2c4f14bff90da2ffa755d03915653a8e0d28195005135f624f901e8f9716143e54335866a35f2744c3071bd539d64a28e23893621fa70fc08d1c2510e62fc84ff087137e630d8f989ba32fb4624811b190d20562df88149a27124c552495b9a260332442c8850936256a6dfc46f152d36d679388b49b6711bc54c42f585ea22da6d2cd1308713686133876e9b3f05ac2858bba8ebb0bdc18e875c9b1705246a28e529af710d48544d799a8e0b326b4ce8d031241aa6b3c5ef091135960478fc29a970c9419380a69a8f0a0c160810701920aa2684c46f12c130e62378aa097ff03bc6244be58d76095a524c163014d279e55b849714e127963fc84e893c712c4797433f863a0cfa4f0cfc91561276606882d093373e7c244494f86161bc24a4c28320f2252406482cc929703547d54949906e3fea478c2fb1fc5230e16f8ae5050a34240c981a1111e17ec43888690a0a2282438c0cf11851f8e0f090268f7f10dc26c43d187a228ec52287e30f7e23c47b1894e8f7f1f8c52283d114761e143df8871093623b47b189448f7f25247b187bf192925263df90a5129521c643f8f6310e1228e3a38ce70e921c947778fbb1bf9228614282f71a120b7c0d08d0b15ca227606580ec8fc73e841e887850fea2f9416f87dd04da1f3c0998da48f7f193c2ff87d709d20c2c2038ce5048a1bb21e8c94911462524522899f0e8e339c3a786650e921c9438981f514761e1419587bf0fc60f44516849b11411f8e3a786650afe22743278d0513b2266a1e8c5ff0b1a391c71b8e551dde37f415f85c70b8a0f940b88319016e0f443f184d493b30bdc7f585890b8e1b4c122830b0681266e0f682f70bce178c17685d51b960c7c2de49498f0a29144a48fa0932f418c2e2494984c6238e67287c186161f5a3dfc99b0f7e1f044cb85c70da6376c2e28227016e36d244fc5871d09223e14282df1c011fce2c48c388f0b1e1444789950f0a29144518d570ea61b8c18886d30b1216442c68d651a32093c4768167113e3fac450478593c228ec52289950fe604cc17e86051aae1d24392894913ce24fc7b188e313b20c2c3c282f1077e07840f68dbb13c927666ab874719ce1b4c7228dfd0b12278c7f589e492931d1c67387490e4a1b0c099800f05fa33ac24f8dd918c6319c2f981e1077e119c6fd8dbb17fe052406c800d1a3625aa3f9c7f31aae1d1c3658ce70c0a0c447758ceb07e2276452489490fda02746a886631bce3e6c6b28253029e3b4a4ecc9d91aae349e3a383110d961d243618c9d9a36379c0878d6493c328ec00782fd050a1f3c0998d268fe732744f041a7850a069c6ef812f0fe5349e8568999179637ec20a81630d8e05ca4ccc13305fa0a14856842102c637ea4cbc5890b2216344cb8feb1331230625888c099f305240404cf5878e15c2335c66b0d8133b60f0858306123c42672c64f20f521b639f886d09a51f5e3eb84c6933f188c6ab8605133d28be5228a4113be23b42d9c24f1a3116c62d885b3014d228e51788a29453059c204489d913a126c24c8a28913b227424b8898999b096413280a6945f126c51748a59462126c452488f911e126c4ee425b8256096a656c4931495327624989dc99072f0c641494b929640b44774c959296125c4a24c3f83863aaa61bc24f1c5530ce56e8144985b17bc2f98d4a97ff056c0a24bd7a12e0ab2430c26d10c10036006905297ab00347f84bc1801a3e4a5ddc00d1f0d2ee60068ccc8af300342bc4bb7801a36825dac00d1d452bb60068db290db00346bd425f801a097a0ccc00d0331033e00680ce82fb00340be44d9801a1362434c00d212916b600685ac880700342014237801a08da103c00d040d04d6006813490c700346e844c3801a130a430c00d1af1096e006825a90bf0034764485d801a2f52147c00d051d214e0068bd6835b00340d64843801a367a41dc00d1ee510c60068430906f00345764831801a387a414c00d1ce9208e0068e22903b00346a34815801a33e23fdc00d19e9029e00680a68ff300346764029801a00a238ec7250e39))) (q (q (ReplayFast.packedGroup 6 0x3d640c28c650696002c5328493086500de4b089051cae40b44578a970b023f4200dc005003604041cc85570aa600da025c835155500de17c803719c61d24302804b10562af41428cef09de3d640c1873d00720ab4140827f01b21c1a025c60501fa338c3a38701089a113c1f687510cce1d3c38d81b5005a13744198ac104ee33bc7ac818300720ab406c8124806f0a5467187470d9618142ee842d202a00dc4158abd19de222c7ac40378c0a03f467187470d96177415d842b085a1d44333802d036600dc4198ac110be33bc01780ad0e5d00de0168ac10c0a03f467187470d96177415d81b30e9e1c6c2ce8611061a4054215842d0ea2199c3a4872519de3d646e28039024a196c34480e48037152400283990aae338c3a386cb0c0a006c016882b006e25a2016c0fd19c61d44333874f0cca1c6c30284f3036a167438688ab0b161ebc844852704a601440d984d503c60594353804b024e19c401680b0803703f44b68de715ad00164c4861f000a006c08082e7055627da00dc9f713161884002874f0e36137c4ff8a030036277a26fc54d13fa27fc4ef84ef1e72166c50342ab911e405c26f40059312152400285570aa627fc2dc84f30aa6262c310874f0cca1c6c3a4871305560774501858b21121494203837b0b3e0ef2155c4df111e042480880d303ae0aaa002c5570aa6001450585b9941238b450640058c3e0b9c26f888f02160eec0e881d7076e028405185b90009223e26f90111ba122262fd8e888b3f0d8c73f89fc82d3162c73b83d30b89049607e804b024a05940b4867c8b3b13cc2ce837f0a4906d6279859f03691c1e31087510cce1d1c38080fd0096113c0928169068e1cba33fc19f10b900de3a486c30e8e3c7c01b8d1a895f085c10f8cdf20250fae0c18dc502ce2bf4199909d061e0c341f5900f111223e224ec4f3099222a41be80fd0eb23a84228844f0b361674187847b095e1c1c24e43eb849a07dc6dd8fd307d619fa444c0d90095217e0b38afd0566049a42ec4f31156162c3d781e10a4e091410a81b12025119e2c590b1211101b6036846687a3187c1e841a79be2069a04fce67013d1b1e73386c68843399c21044198c96106241dc3011c0d20d617e90ac8f770bec3dd482f8c92305238fc0250e3d1ec60328c1881f3013c07c47839faa217a397c04d1c391a761418d22840f01ac103465f9be22172289c43515d913e60188d7682db02cc0b6429b8afe0a6a117cdb31595000e1178002826b3e5c09a401b8c1a006a0d6c1ad055d13c6184861f05ce0a5c630836f09d632da1b2c9bd12a50a5e8088c32806f00dc3658279202a1a72138c36509e2144a09ec10101de187c173851f189214f47468d6309de03bc30f82e71892189c13887490e8e1c946e2813b052e04f46434297852e00dc45788890f06036c30184f8827703bc62488811266258409d84df15ba31da2efc64b15e112e617d84b889b311dc4ef42b58bd630b2080c1010336403c44782851be22b9c29e85fb0a8615242ef8d1d01ce21a426c861f082a37c40fa899913823d247a186271e8a1d243a3872519ce0ad445189b515363f5c55445df8202150c573888f02f916860b38e7289d70d9c27589a089b321c461f84d889d703f453244b9a0d2197a1c5cdaf1e1620ea15acf9f105e3e1c4db42419382187c7cc8c391d4a38cc788844a820314f4080417d89723cba080c543020104466da8a6b1796344a083cdc717963d12080c38b0482186414181c705aa0b2c166815f02020bfc7fd8d47022220d40be410184820a0c30c82d5038e0b2c166815f06160e2c2fd81011a8e041c4a58307019213ac6f181831f3224447af8a1715fa2312120c38b0a3e237c15a88a10bbe090215ac7b11f3218843a487251f3e1d4c37187470d9622540b98b0d160e272c50b8ae119d2389c1888d1901fa168485581690c221cbc15a48959f32227c44a48df91be230e6f888c291bf0e2c30f88df0a920f4423b81731581237e30f88950a920f4423b889f917626dc57e831115ad09060b58240911700e427c45a3911629121c5c89f0b4505f67fd819305a641e406782d30506186416a81c7059625240be838b1cf216ec77f41018506186416a81c7059a17ec08088dd9c3637c47fe489f8506186416a81c705960b340af8df105f233fc6a388378506186416a81c7059a17ec0808e1b106d222e2358aa08b47269c2a4861f07a217ec2d18477142a227c4e08621124a1d4c37188dd131e272446f81730812059c44548dd8e9e19942c688a3131a3e3446e4a158c3e0f4423b8a291e4e22822d1c9a70a92291c0b588a1145224942d149a78a92187c1e88df1118611dc5148925136205cc7f489a6924b34842ff8925114634843a986e30e9e1994500890f1d6e3382492cd210ea61b8c7f889250b662852514c9bb0c0a18843a986e3158a05cc5148a069fd33fa446c503982d6357280fc9ad092a22227fec2f906ed1da627487689fe33f0c4fe4fe993123dec4dd49978c0a18843a786650e921c9467784ef0b1a24644cb90269fc728044518a06945322fc51489149d6f34642e18ce89d4303f475b8610951703f454d44b993e63b747898ea11b8d070e32784d309d212e425b84170ff2210c12e8ce48303070c0c04a8595162a1234ec0db09f1195e7e18ac489f31b2c07e86110576) (ReplayFast.packedGroup 6 0x1b0c4b5890f1e422afc29e80b0827704ec08080e1005a044430286210e8e339c058cacf01622b1a09dc605005a18843a486c312d6346c06c800505f604ec0b8cc7f1c6104ee3f78a86822300b476e854d000a04ec0b88173022105c609d8605005a18843a486c312d6346c6b0890f1e422afc2fc858104d104ee016813b020215342ab86050c421d2455f8713158e29bc73e8a3e827b256c076413b85f6181401686210e921b0c30f896b1e3e060c005c54300150386500802d805a04040b8813d02e23c4a016c02d0276078c070822a83c7187c0b8802d033e14f417d800b02f905c600280e102e2078c08082231f860a1408341e382e2038401681e3045714f430286210e9e19941118fc3122a1c34566422395ae3eb456441e38c3e0b9c0b8860501c218843a986e30e9e1c6c016819f0b0a14f417d8553095e09143028d19159a217456b41718c0a18843a38ce70e921c9409d8101060e281c7ad89fe82770384016813b0a7a1814310874719ce1d3c33287490d86281c4728a030faa25044ff89191c9a3dfc18c825104f20a646e1908907ca088a0b2c5b5198504ee30f82e70c0a0384310874f0e3600b40cf853d0aa6280c42e89fe81c3153401640d38072162c45590890a4a05c40708c0480170b9c2ab800a805b001401680d302230a1408840d3805a034c09d8173020204f66e38fad05e904ee4fe81731e25034e016810101a604ec09e8165157a3eb4562416599c61d3c332871b0e921c4c18286051eb226f4536846714e2099c2c18fe50b3629d209eca3d1f5a291209dc02d0202034c09d85570cae2b0209dcce30e9e19943a4872503ea040430284ef1b8a3d642ab83871f8629d480e8acc824b390453a901d15ad034e30289fd13fe13bc31087490e9e1c4c39286651cfe27b44de89df0aae4074501402d8c0a001431087490e8e1d4c36186cb0dc600b409280d312ce346c5628de7021e39ca069c6050c421d1c36587490e4a1b0c389843f1cfe395406981731102059c713896e81a73c84069412593fa23947908940805b181431087490d8600140168125087e181431087490e26395473f81f50e8e1b2c39286c3024e034e01c8dc509de181413c8d1b030a319480a834b018e197432d86ab0cc211fc15f8dbb0456078a016c02d0c0a18843a486c301a604964b38d1b1d1a3f247a18c7f1561034e1cc86050c421d1c36587490e4a1b0c389843f09de371473f8e5501a6155c4b68fc312dd034e01c860504f2346c0c28c65202a031c1b4402d8c0a18843a4871313fa27b44de89df0aae280c4cb8a068017099c2c184ae800b002c00289b4801700140058101137e18843a3802d19ce2804563854d159e02c604e8ad2805b002c08089bf000a18843a48713005a2afc5008a9b158e38240c18173201e22e406c90b6805b002c0808005005a26fc31087470e021b2c3a7871b157e2a6c51f8ac715160df48578ea108a218ec569402d800a002c0808a01073226fc31087510cce1d3c332871b0e921c4c0cd8abf105a2a6c56384ed201e03642ab8acf0b2a36e47048039024a0dfc2c98524801700144da80050c4e1d24361896b1a36358406c8a6f09263ad45544005800a002c016853d0a9a26544d589b309ae26da056c9331362012e81688d8805b002c00286270e921c4c4ca89b1004726f44d04005800a338c3a986e30e9e19943a487250e26181430f800b015a040409d80b101fa0aac0ea81dd03b2073c2ad8023005a034c156804b1e5d034e564890d0812093c80790111785012e67187470d961c043a786650c0a0ab41be8a711d42124c185804a805b28f40168a4080470a540fa858504fa078409e81090216385c6ba80d3004602846aa413d98aa316c62c8bcd02de089469c80af0d2a1a5c6a186bb037222ac12b413b8a9a001409d813d015a04040058ce30e8e1b2c3a487530dc61d4433387010e4a1c4c3028db505ea1fd46ae8ccb19de26f4138849d08f20faa09ec54d027602b408085fb19c61d1c38086cb0c0a002c09e8173152e2af47a1837d106a0c2c750413d94761fdc7d0413b815a040462881e1027641cc6ae413b8b06338c3a4872511123aac27985610b363f1a056c00519c61d3c332871b0c0a187c00582e7015a059409d80ef027a31242ad90930cfe0ab209dc00b000a187c17380ad02ca338c3a786650c0a04ec13f853d052e0ab6279870d0b1623b479c890484ff05cc13f413b8016187c17380ad02ca338c3a7871b0c0a04ec29e819f10ba0a5e312896882cb0aac54e413b815a187c00582e707a213c413f40ad8c3e002c00282e719c61d1c365874f0e361d2439286050b82150c2a6827f19de13bc7ac8dc5007205940778c49212604ec0da8279030a40b46328d69202a0d2c06382670cba32ac35f82570d3602b4612803b17d9059630f82e704fe05940b9427f85562a5a0b2c61f05ce0dbc65b8b930b6e0c247d0829718c213ac7e0412786ca251a00dc49b1341002e00589ab0c06002c2ab89b70036154c4d8401b8c4e1d243928f5913420f5415f858d1375002e0028ce30e921c4c392874f0cca006c00580e58202155c05840e1831a1a6437740b1953a2a64279870d11561ebc48281e1048a09f45328585203a39fc54b400b8036338c3a486c312c23c7c68d80e101b6002c2a98a968017205c409860509de)) (q (ReplayFast.packedGroup 6 0xd9416f87711be206b400a8027070e015c232851105fe0aec0d1853d1d2637cc13e821b041e07345f68cbf1926329c6128c9903f634fa15dc2df070e015c15d438786ca3c9c3ad841a84c31d6c1c383890ab60b7c130864f05760e2e1e88a428713193c20d438785fe0b7c1bf81d306890b26787831d055703441644261838e0aaa10dc1f301220284052865e83c709840f1409b8136086a1b2c36506ff0b7c67f43698c92151c13e436585be0bfc0e985fd1ab90cf666d8ad48647328c64f839b19490c3e83b8572861b0c1423090770a1633f2182c5730aea01c426842e185fe0b8432483448577119471f42ad855a2f8a13fcd5315a1016602c827e81db009400a80ec855b327c1cf8ca285570bfc141861905960c8c14186191af10a5e298835b19fa426213fcbe117ba0e6c5ef405980b20ea41d18c9a80b301646504261978e098213ed0a1067909a61fb84e4845716343984009801208ac7668bea84af05bc03a90468483090412b421b843632da130ca5514c1095e56f8b01094e2bba120c4a509422bba115ccd707362f9a111c2a70552011c67b421b97da0e7c65e41e394a629720becf3b0c4505c67a0887482cb13cc2cd8dd50882149209dc13305fa1c2c0a48bc0824b049424d8876824b21cc24a88fa82273c646be8dd481b712c46d7843501b504460c18204820f060c28340e580de01ac10e401f8b0601bc035801f0435036e7858ee481a72a742358a40806f23dc75a8ef2806b0c3c07f82b8805b022c04b8274801731ec4fd4005801626d40058005140222e40b3903d06222b4a002c02d000a11d40058171156900b6002846f1536002e00580050c3e11dc01a8ea513123e4c4ca901f096210d44dd8389005a26ca01ac0050016187c4c48ea51f2626ec01689b30c2e0e2c7a5402d9aae1d1c67387490e4a166c78c8dd50da60efc23e8daf1e09002e0028477001600b401a87f51bd205f201ac6050c461d4c37184751166059c7398aba805b3c4c005c00508ee00b430286230ea61b8c00580350a9a28ba01ac0d3005a1814311874719ce05ac0058035006e31fc14281071dd6166c058c53b1e8d00de30286230e8e1b2c3a486c3000a31fc0588110806b002c2fc802d000a034c0b586050c461d4c371846f006a241430f841514ca124c75788350616152c197824f1f3100d623789050c0a188c3a986e30e921b0c68480371a3600d47cc400b800a1814016846f01a6036c0b580e50c0a188c3a986e30e8e339c3a487250e26002c8168e371caa04440898a751dd6166c63f81011e8d044e24983d51b7607dc197830b106a3c12088c953092631fc4b140e5a01631fc71a40db8c461d3c33287490e4a1c4c30f8415120a36fc81680e512c1034e00284750c3e112c4fd80ad98fe3d2201ac11d081100b60568035000a11dc01686050c461d1c6738f13020215342a98a3d148202745224035800a11dc01686050c461d4c371803501a6226c2d08a4481a7001401a86050c461d4c371846f015a00b406981671ce63b42069c6230e9e199438d829503ea22d42778e3719e204042ab88b701a622ea01ac0db015a00d44fe40db800a11d401688b3093630c2056c02d000a02b430286230ea61b8c06d888102ce39cc4b740db8c0a188c3a386cb0e921b0c13c8d2b1cae044c6f388be815b18144a0889104f21e9a016c0ad0c0a188c3a38ce7000a11dc016854d0aa629047888a44805b181401680ad01b6188c3a38ce70bf6177c0888ac11e222b12088c0ad0c0a38dc31187490e4a13bc01680db0e8e339c3a786650bf60c2414285df020204945668ebd1dd5036e142800508ea188c3a38ce70e921c9418481011566390455d40ad800a00b426c847513f600d42a989fc806b181431185fb0bbe3f8c501402d806a17e4002802d0c0a188c3a486c30e8e1b2c0568ce70bbe090463f80db12de3c444b640db8c0a188c3a386cb0e921b0c058cd1b0226379c7a240ad88ea259468d81131bce2aea01ac005005a187c17380ad08ee181431187490d8600d41e889470b6e412c68d40358c0a188c3a38ce70162342463f896312de0c446758dfd093e25b44a980350b6e0f045c740b188de181431187470d961d243618d1b0226412c6f385df016231fc7a240b18c3e3ef454e8a971512152411740ad88ea11bc30286230e921b0c8378965103e206c2778e3719e209e468d8039030a1cf406d8c3109264132016c00503ea181426c87d90faa155c5018a070c4616343a78f771bb61b4c33280b080471c7c0998472801731fc7a14005805a26d401689f3005a001409d80050016040401682610e921c94011819b0b0a0c1c67f81d9042e07844db8f8f1365008e1308f91136e26c445189ba800b00140058111004600b42a680ac804717ec2db400b805a002c011813b9fd226da056c1730275008e2a6802d015a002e30f82e7005a0bec313874f0e36002c011819f0b0a14f42a984af048a26dc7c8885d1232274a011c111000a00b4005861f05ce008c09dcc7f1349008e31387490e2626dc09d802307a104ee4dd858d0a920592088c02d0e05002e31387490e260bec30f854d0016060c72a89b081c3163448c8e4d1efe02c66ac85c4805b02c40168edc8163038401681110c0a18843a38ce702760404058413b8276038401681110c0a18843a38ce70e92) (ReplayFast.packedGroup 6 0x1433c8399052a0a7c58c8b1510de2c3c4358a2513b613cc7e98ef70c1e1c9c392870f0d9e1c543998e09036a149429390890b8e00e41a383e302de094c0c686950dd239243728381050200d214fc019074a0b8c0c082a5045a02440f081f5050a0be46f880050cf20c641f583fb052e0a7c0fdc31103f50a7e3038e4b053e1d121fdc9d11622182c77a43eb96122c0c4e684f31f6234ec81340918336403c14282f9003212e4179809104b208540a18d84863300145108a1b143226443ef87e106321d7c3b187130e4a19947048f8f21120e3e83185c6863339047228ed50e4a0c6418b873321123fe42e3422d850a0be40028679045a0e3c58b8b131446275c58d860709220c440b38e4b119a078455182f2871f08b4002838f16322c544978a250e1a1ccc5448a90871f0a1417c80050cf20e3c00283eb1e2e0b5a1f5c03b07d6232c446887b1f62109438643eb9226059c0dd438f800a28121c5c32f0662093c0b3887c859b0bd42c88f2e854b0064152833d059a006419e8345874a0b8c16b433d850a0be40998f730d8d0b360c082bb00323d147c886230ea61b8c3a38ce71d223d2c7a48d19013a093c77988fe85770a1400c819b03da1dbc12c84b8855b429c0f881bf04310a9e56e8dfb02be0bba152c181074a0b8c00c8dc71e2a0a8e7c886230e8e339c17a8f2f1e2602744f942a1800a2b0a14fc16711950a5e4cc82d6845b0014116833d1616249c4e68b0f14323ae4775421985da0ca40dcc2ed02b60bca0d4cf9915a906062a48075874a0b8c03a855a819f37dc6a7857080eb0e940ee836f0542066c80783a503720a84151819b03b2073c00c800505c6039c074829f060e147c2fd8df104322664434818110e2105414b838f080e119481081a905de3fcc067807505590a861c583a500320a9417182a70576101c15041a9859a06a2150c00505420d1456c42bb853e17ec00282bb071f2fdc52142bb8a620d6c15d838f0802138a15dc2bb1a010a96152838b88920e92152c3eb03720e9414f82a500320b8c0ec81cf01ce03a41c58505060e17ec6f890a710e20a5c20a82ad0432147c6db846500ea033a1f5c1b9074a0a7c152801905c607640e780e701d2141418385fb1be208648538871052e10545fb83d114be27a4479824f19050cf650c89cd06222c3a052c0a5084614fa151c2851be214140cd876f1b9607b413290690b610a864898ad51f9a2812116c2a1161507ee446849b135106e61d281d5201e0e940e782a705c600640dc4075845a01d20dcc2a3053e17ec19e8f1480eb30bc0fd8c8302de01d40dc433d84320fac07680050f0a0cf48108dfb2122114c231845b08ca10541fd44658952108c20f44638a6223046c644538f0a0fdc258841f082a3db425483fb855a033c1fd85a917f50fee4f9879905660e7c634433d8a0a2fdc29685310bea0fec6048570854f0e94171855b074a07741d281cf03aa006417185fb08362ae41b782a717ee14ac2968531067a001474e8285201e429c1ad808d1ab90cf619e82d3199d0fae0768372874b0be41f5421b8a1a086a067c3a508a6033a230c55106dd0e966628bf1074a331a229c3ab073a2fca228c3bf0c89086e268821b00de0c12226d0a305ad09863fc8260886f419427443eb850a2b9467f81d707d510ce099843b078e123a216c2eb2051108e0528efa87d708645e7436986d23af476343c1957a2b142c88ac0877b068c749421b8b6a13442b58567012e086a1bfc1d717ed0da656b8e8715a50d961279004868b281417fc31113710b8656a858d15b10b4e1698ac285bf001433c8b1514363bac4e842d386ce29ca166c78513d226741888a62855f001445642a99bf6028c7df8462854f1e14521408f8142023c13a421995ba086417740cf97ea0e7c664401985fe0b7c06780190bf90a86587858d16110a261858db51e5e0bd46a68dc6819f0b7c0678ae484c3075c1de42419cc22eea10dc50b060a33f42de40cf86fe37c415081a1032635740678f0d17823e520d6c4bf0359033e1bf819b1be2064c6ae808d0342033c0b58f0d078e1c2a0d6c241198100ee547849b1191008601d802105fe0b7c0ed85fc80770b7c6ae8df11af60054012875b004206b417f803b00be02441368345067618bc67f8147033605ac46182eb09a20c3a0d4c2611339008616f836510da1d6c0d48fff035206b416f828305a63fec2fd821b0c3636540458099084600847d08bf70c36072c39682cc843706a41698283035a0d9416f907901ce3fec10d83c083530d9416f886d06ca0b7c0d682ff054e0b8415481a905121dc464687fb1b560abc1a785ed15050b863268fde855337c4153836505be06b417f8d7b033638041318027004a10dc2f68368854f34c4153864d05c20d92153c36505fe0b7c14282a901d2039c1538df1035a17ec1e086131bfe207421b85f50a16161a1e0c5fb0ab61efc6bd436986d2077c54185330ab50e261b38a6884fb366c13e438787ee107a170c7f102d509865318a5b04c2297a15dc45309c509f62828e9f0f7e00a211ece9b04790986305822a835b0b7c0d681d719fd06b60d68e650437074c170420f98da38945e641ad85be06b41b7851b035a3fec6868109179d07ee6098baf183906b613082ff1b4e09841b282df1be206b428081fb0c5e068c28e41fb84c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c24f86651dcd068600c8f3c833707dc47e41138afa13fc66f81c9037e0c3a082c4ff0afa08f405181050226116c2028cb2832735742be85f91d0a0602022c29b008a422a0c0c53d0a9a0a8c6e3413d88ee2902092cff71871044e11e902301463c1a073cd210e8e339c6658edd13360bd206ac4771489028632786388083218c5ea40358bde15c200cc5fb008200d46f8828519fe2b946bd8e01032606840738019074a02846458d9e8033006402082851c0233fc0c98035089a00d4020801903760b5a065c55517a1028630a81cb1f5500d602082f919fe00d405083a481873e3409240a18c2a0a0c11185d8812315cc2ba850b079100d678a801980322b9c01a40198032068c06a40198032150c06180350082028400c80cb05f2186c7b08325050633fc0c9809102d6192c21884e88197028401a82f90082030c30d8ae519fe0a0c68580cb1be206840c980290bf63a540c08daf1ab9030e050803505060be40208cff032602445728d0b019606840c180190c3e030c0b5819b0c960c9421887690225030e02080350032028414182f919fe064c0488ae51a16032c6f881a1005217ec0c080831782155c1b78d5d0426342c32584e11c2a121c259836104be17a47b081d70186352a089c6f5027a3d0c37a86210e921d1c3928ce7027a2af4562882702262afa09ec6210e921c4c6778e09158d040615582ee8143040405080188203010400c857b0bf63f440dd8f0c81d316b42b940d5808233fa01dc30500de134467a8028803300d414180410bf6006430c81c70202141406a88dd1295006607480350506010430f80190bf600ec0e2861b1be20be467f8ae51a163d846d28377034204f4095832506aa0d6c0b582610ab507ce6a690030ed507163ff81c4807703a401a8283008200642fd8df119fe060c0c981a1038a09042858d7b0075071630f8c391b7e112c7288f9906ca08ba0ddcdf1086635ea01dc04119fe060c01d419b85060be467f819301222f5c0e282ce81d300d4141804103360c1c6d580e90c32071c79882cb02be351c6f8883681d300d41418041033636ac0c981831c2603a407380190bf637c470f81f302e606ec3a78665158227f448583c11f1907ce268843317761bd431087491e861c4c7048f46837734846978b0482272f04089419b806a0a0c020819b038e3cc417c8222833700d4141804105f233fc572869d0306032c14482ee831b06c4052c4ed0a4d01d62c88f8c80830b5401a403b9b6a3cb417a4035874a0b8c01d82bb003200146f882970076066c80782f9006a160c133821f00820aec03a818d00fe16fc20c403b806a153401a80a50bf600ec0b58019074a0b8c15087f7050a155c20a8bcb003200ec0028344807700642fd80a505f200d42bd8deb007506e61f9857081db116c20a40a580ea00641d2803505c615340ea80a1031a192c807828505f217ec076828715d602940c0850f079636bc109861d090a13820c6c3a505c6006401a80a1055d060657580912121028617c85fb211e3572048c0a103e606e203ac543006900ee19e8f0c806b063401a81a3201e0a1417c83a505c6006403a80050076288c58d89d7162e16d433c8b131dd613cc3af872503023e9c04841819dd61d9c371875f0e4a0c4458b892d0ac212440f0832f02ce0bcc0fb81f9119a050c60f403b806a154c00c8075000a0e941718ad900ea006400283a505c600ec6f8829700320e94171807503020634002867903f60bfc00c800505c606ea0fdc00513a20b7c49483111d7100ee01d8075003200141d282e315b100ee01d8553006900ee0c080350346403c14282f9003201d41d282e3031a07ec0248005113a0bbc179830b03c200ec722875f0ece1c943718f8f13aa168446541fb80ea006400283a505c606040fd80350346403c1d280ed05f201d400c800505c6063433c85b503020a1415381d903ba08b484387cb0bde17a4020889d055210546488c0b022a31ba116c0050cf200ec0ddc6071c8a1cc43b186651f1a23cc20589008077001401d418d8a7a00d20c0c019074a01d400282e3140901d61d282e300ea2b5403a8ad7003200d41de855303460be427f8285055a01d40c0833d1d2106068078049050a0be40c681810da5063680780490b1232cc686885280eb00d41de81a3201e006417c84ff050a0ab415d85530a7a0e94171807515b200641d282e3006a14f41de855303460aec80782f909fe0a141568075054e07740ec818d045a0a041278bc303750a0600c83a505c600d429e83bd0576068c80782f909fe0a14156855300ea063411688f31252238404e87630cca39a4480422d809216242c88cb310a6039c01d418d80320e9417180350a7a0ef42a981a30576403c17c84ff050a0ab403a8a0483030c2c44e82ee80eb01247c886230e9e1d4c33286e300ea281c0c08853196616247c68d3483030a1417c80e701960bbc185838a80eb3e44311874719ce1d3c332807503023e3477588d51cd2235a0c0cf9100ea188c3a986e300920a1417c85890b2232cc42980cb05de0c2c197824f121901d6024828505f2416403a86d306160bbc065802901da10cc7a440758b2227fa01ac18100320a9400283a505c619e4116809103c200d458b8b131616288c4eb8b1b0c0e3bd201ac019074a0b8c03a8181054a08b404881e103ea) (q (ReplayFast.packedGroup 6 0x3e4431087490d86052c2ab85830602006400980a101de0dbc01581351b062d240618a748057193401585890b9a376c24f84e68057052c2c1830101422ff466f826f0d4636042ab801306de07d42e083c30832104c03f801500560e440b2814b04de006479e89f305ea334c2cd904e82cb2ce45c38b9f17462ddc1cf8f788297052c00c80130aae05920bac71302e9052e2ab80131b6a3e4431087490e2600640a58175833641440ba419b92be260c73e8950829700640a58f9120d623646038f3c829700640a54175925623d473e890282cb03547318db502973d8c79e4135918e260472b89ce80d715fc3b7908b181e01ac03e8135108617542f884d1025e377a09ec8b9117622dc0f68e6e826b07b43dd8f8911e20ffc12d41258afe07b46e590690b620c3a076c58911e1039e2c68fae81a740b448140cfa05a2452061c367148901b63fc87e4807f04cc78d8cf3093e179c263830b1fcd004e29e861f0026049401f854d01861944764816a808b0a2c4ec82ee8027154c01f80130612049407386f50c461d1c67387490e4a030c036828b001e034c0228d530b4639047a3404580260114061803f00da0a2c092800f01a604d2022c03f0186004c036828b024a003c06983090a9a039c37a86230e8e1c04673874f0de61d2439283631e8e3d140678e410089034e1848133201a341c84381e903463ecc5e04013824a030c2a680e70dea188c3a7866501a600fc036801905160bf400980ec81a7034c69683691f1a35ba009c2fd05161c7c09990a3002603c40a240e780da186c2a680c3007e049414582fd001e039c2c2816506d2052c84385ef0a0237e409e80d510c601f471d8f768297052c01f4165807e31fc073806d0c36059409acf45210e1404281854d024a00fc007806d02ea0a3c18581351d2105d62c282fd00fa052410e821f05d607640df4165807e0bf4036828b029717e41aa8da91fba01f40a540e7807e31fc09282fd00da0a2c2a680c301ce03b67a286270e8e339c3a487251e8e390471840e79a52136409e80d51ef6398a06bc26909d1030e2be85f9007e0bf431c8c5d09fe153474980190aa634340618f8b047a36b47e540cf89263a443e783af1525030e2198fdd1d6901165168a8d14fe10a453b403f81861bd4311874f0e8e1c6c673803f008a3b0476e82f502ca371a01fc0c30dea04942a686230e8e339c3a786650e361d2439286c3007e07d400c80451d823c4c79e8edd1e5e0bd46e3819b02d237f46e18c530b3a094c3fe831502ea1352022c045007d030e6ae806d007e033c022c0451d2500fe092803f01ae039c2a980c281cf035c30f80e70a961052073c0d7007e01b476e82f51996189c3a4874f0e8e371c392871b19ce0a2c2cd8c531e3218f469981b1077e127c18580e7091a17ac4ec40d7807e01b46ae80cf93c6332a061c61f0dea084c696827f1ade168c069858d186d00fe6ae8553024a187c2a681b9024a035c2a6806d064a0a2c7498fa30afa13fc06790590bf2187c7418bbb047a00fc04984b704ea030c07682c103f1030e313874f0cca3c4c7978dc7059a030a06bc06d024a153474984ff0afa17e430f80d70373105410940d78516186c74185f5047a028c06b82ef0c6213a41fc81b884271bd4310874f0cca3c4c7978dc7059a3e340b841fb8e7e1fe402b41018c360402092c5530249071602b81c509a507e616281de83930c0c6c541c581820e1a0cdcedd1e5e24646e341258336098c09241bf8a3a073483f41a3891e3e042454125833604940368e0b1f063e8c281851d05b218bc19f419b80da060616c831d067504d67708f46824b01b408281250dce3c32092cd5d020b15f42fc8e8480db01b4082870282270784455410580da060408280050606193c2a689b713763fdc4da410580da1c0c03681f91e9501b60828f0d00da06040898005020a16146078309026604d480690871f660dc41a987828227060462e806d8032041403681810a7a00146e986050c461d243a786c30e4a19946e78f1f13ce3ea475587af1156044c0fb8ea682271ebc4558169033501b62be81050c3e06042a6806d0ca217e474c406d80da0414786406d8302153408285f90afa0c0c31c8e9320b204cc2198fb3106201b40068f95022609f419a83390392394c6bf81de820b17e40828585038a06fc082c181020a15340928605000a015c2038e910dda0914672830b0fae3d12082c605030217e42be8ebf0a9a188c3a986e31d2604940d185531a1a041469685a31ade16cc06941058afa3a4c2a984ff0a7a033c0824125834615340c081f9000a0c0c32784d3096238cc0928f98838b341400241bf98ba06020d1c1a303020c242c285f90142317400241a3830207ec002864f0a9a1814310801903463a440df83030e921b0c68d80d91e8a05147fb8bd2837f0c0c4b581bf1fee1b5a0d1c1fb030200140e281a2822713fc853853d022507ee2be81810bf23afc2a681f91d221814310874719ce3d247a2809d0a7a3d1a0fcc57d030217e482c8e931d7e0bf409984331f6600348468bb4838b05ac1818133205205240408056826b1c7c37c8133201a421c1b6836b1052027c09a883103d2058c18f880c837f25ec7fb897c83773fdc4a841a38bf23afa0c9c5850bf234120c0c54d1aba3cbc0c981811b8e3b742c68d571bb6) (ReplayFast.packedGroup 6 0x1c6c38a87630e6a3b542e3849f048a04c405d807d043d0ab62ac836e855715444f042a98bee18546ae830920ba04cc14582f303d240340a48bd4854f056c85c8d5c854b226c06f8946854741f420742a18e86318a116c3cf18c508ae6fe87630cca392c56d838f0455069e2fc822c82ff0b640bf4137826e372412181a6841f18242c68f70830300644b5410987ee2922049c399012612041c98ec3004a042410740e18302073416c80e082030c7417b8e8e81c30c7417b828b0202038214fc16310450a6e17882ef0ad2417a14bc60b056e3d3c68f428d85023542144c19f00250a1e8288774850717241e9855e8503060c009427f8c46355c3008a5684fb06ac0cb802884eb08941ba41af807e00120bbc0191b9d010e0218177003206ba135d08d1f75047e0c18d50802f2ef408f826b002e04745df426b823e2ec45d9426994a2030c5194093872a0e4c0498c10808f011c0ef42678aa22f42130c2d9059207340c0425f8e4614d212dc49f1a21090670a839707260d64244423d8c2a42d2116c57d1d7d088e38e856084333ed4186421389de16348044125831239c2074c28b04ce160c3a68dc91bbe07b403d8327042603a2091c28b1b92377c1928213024a099409142138a1604bc2688bb900fa422a0cdc28d0335081e2768ecb1afa3b5a0fcc7111b7107061458dc8837f0d9c1c48a751eca29920dacdcf0312056a0cdc1910381011e02381ae82eb17fc507415583d601aa076c36713d9038618e8bd8819f04bc179403f803200fa035c1310175017e1ea8dba807f017c7e38175007e017c067847500fe2adc5348d570e8e339c3a48713060620840708ab50afe01ac0f681831e6a382428a8e5f15660c2c7f58f690b6103866ab874f0cca1d2439285ff200d033e0cd817504c6017c6ab874719ce07d401f832b00fe06d40df849701c2033c18584c70da6391424f84a30b1229bc7f5815514f9033e6ab874719ce033c5338a6f01da3b62070cd570e8e339c3a786650e921c942ff8fb719de3714777818501c2021435240cf8606033a0dfc03f13cd06d66ab87470d96339c3a487130bfe07d403f8303065626bc13c9015156e06fc2bf906100d607b40da81c583060c2c72f8514837f355c3a38ce70e9e199440f80e1156906d66ab87490e260c0c2bf806b03da23c40c18f3505e2382409585b11565066e02f8dce82eb017c0ba400d826637640a4800c82ab0c0c099813108e5033e0998fe7052611ca02fc03f00fe017c1318ce506160c0c18f84d3093e131c06780231e89033e39f857f1eba07b42f385e31e6a0492036cd6b0fa2051202fc05f00fe033c0368e6d03b23392036c73f06160c8418f806d098d017e01f81c500fe339418587d7019d00fe2ab81b500fe066c0aa861f157200fc4b789bb0c0a09e4310874f0e8e1b2c7fa830b0572184407b8ff51dda160c326805f21360754607405f864214441b7858304d60c0c02f81bf078616242018fe517ee29720dfc5cf083a116c550403f8c9a01fc0aa8583007e3c340dac07f033614441818155003e09ac2ab8ce5036a03543fb8321063e179c21883c31bda150c40a41b584d6238a0cdc15500fe0c0c03581d51bad05560aa8de902eb373c816815b9d4e24220aac15502b605ac03f415b82b6150c0cd415b80fe09bc47141558aae0552067c0cf12dd055603f826f0a863e440ba81550af6193401f8f0c82ab33943f983030af637ac2f18ce50ae6106417581c8827b060c0aa413783da0862083c807100a1a1a03fc01900fd034e083801080ff0044015c1830a0e3cf2008c1bf003235746e38011027a034c01585ff1aae1d243a3872519ce3cf47898edd205a141c0b8818505160bec72082f50ffa150c797858d1c8e3edc6fe8eef057e055c1f48f228023034c79e902d02e20a2c845829b1bbe37243b7807f0022056c09b85d509660f146b341559b9234943b7414b86160914331413d8032126c79e8dc7205a355c0b887490e9e1c4c3928665027a3b742778e7f137a039c44d85571e5d04f66ab874f0cca0bec2ae8da10ede3cbc09e8245213d034e069802b036a06840a5851f1e5e27cc78986050c461d1c3a98ce70d961b8c4008154836b052c00c802b0936147c79789f31e263cf43c386050c461d1c3a98ce70d961b8c0aacdc71aa209e474b8de71a320c446758d0f0b2e05547ab903c8297371c01582a281a700ac0028da1029606d400c80d312bd06d600c81b51e79052e2a1814b005600146d080190aae066e7c8817582ea39620a5c02b000a36842a180190aae355c3a4871302963d8c0cd88ec8297052c442402b805635720e1c4ed1ecd06fe0098db4837316443ac41b59ec605c20cdcd570e921c4c7b1849b1cfa21e20a5c49b1cfa21fa015c0131b6a00ac0da814b033506d616c864f063a37020cdc02b1ff63cf20a5d02d02e100ae009802b029636d400c8f3d0a0e06140c589f31dba181413c84ef0c46301c6658e370e921d3c3a384790e4a1cf433286cb1b8a031c1a590150cb21bdc1a4858d1b8d052e0098db5034240b400c89f30c0a301c0a5906a805700ac797414b84c61dba015c02b199503d64b38d1b136100ae2a1814b0aae160c68285e1005628e446084b115ba03d20a5c5430295059630781b4826b1cfc0e140bb9cce1ce2050c0930af101fe05d82068057))) (q (q (ReplayFast.packedGroup 6 0x6a40b486490a8e380c16d855112e228ec03cc0fd06fa11b40498c692022313201ec0b1004b00942aa86490ab215440d48e03007a3cac520846d024900f614a816917fe00942aa864901360a540b4862b0bd6151c70181ad007a03c4624403d8ab229046b28e1509820dfc5fb81db03a2406401e8c4306462eb46258c4f1876089403c40f19bb203ba04dc555013600942a88ac0813714441564025804a156423040258ab2151c3248e0304fe0094078809b1d8638f471f8bef075632e2078c00b10da1fd2012c27f03520a542c88a4502d219242a38e0301360e4c7618025002a03c4622427f83b6192435e41a98016151c43682f482d306a4324862b0bda03646f0854702d2424a0d4c5550c92380c0d485590c5617b406c8de10c9225845508551024b2a7451a8a9704560c2c6e0890505ee0492107c49f080e37b20d4c00b0c9215442ac85550c5617b406c8de110da2a7c1528e8d04fe38146c1416990da002a073c551127102c600c896c80af002c05882a91c663ef461c85ff1aae1d1c67380e71b7e15347cc858d1bfa015c18586f10009039e61c8d570e9e19943a487250bfe187c20a8e3309de38dc1ea80e71e3206a42a08db28163002c155820f155e0abc55486230e921d3c39286651a2a3d0c7488a6702d202c2107c2ab1c5e124c7a182b50a9a180c53886230e8e339c1078f44855738c4277800b056a180c3118e370e921d3c3a387250cca339c1558f44856b190c54942ab88d60aac74882af092637a451342af9bd23452155c20f01ce299a154ca390552154c6da42a980223b746e381831bb901e61ed8078854f00644b442a3a0a21b743998f5481d70c2407542a180320b9a14dc60517d108ae1158e44845b355c2c68fb70e9e12643698ddb044e126c332822d0b8909fe7468367114e037c4a942678bca0ad212dc3f50ec906d630081b48437141410d41e38c8e32ea0c8c28b03223c0a0d1c6050622198a020c9951476154412d8083051617e43fa82fd1f9e078c51882670926292c09981a30bd60102133ca3105163e8c8518cac83c70a2c3fa80130512065413340839476265412d85510536020c0cf80131149020e2a6853d0b6a078c452801304fe060c0ea80830e9232e461386c307be0a7409f8898853728ec14d81950026290a14dc29b0512290a14dc28b04cf428c3e74265805e163c13a425b8aa2290c009819f034a0654009818320b213fc2fc828b177615345208a350c060384476820713bd08b605b83e5054508ae27685910ebe1d843b187130e2a19946dc80a907361712111c60f0b22088a0c6c7150319088e18884fa840f188c3a4874f0d5e1994079ccdd01e63e320e1c59103861b642e2405780ae134c203825a83d3038401f41df9086352c00241bf89e6088c29241b58c0e183457441b186423aca0d5c1330b1a3bbc15f81e1077e1df4179419d82ae0c6a0cdc5810bf23b6a0cbc5b11fd502060a38149017a02020c8c4ff066e065c0d5905b078e00a20bec2f703ce0c7c17841778c0205f429340819b0e02020b2c51b07720dba065c45719f501ae63e80cb00d630f408e8c9880d701ac5ed81078192006439440cb9932045c62b406b82423262005c107001601ac00c8dcf02ee1c0c06589e7049e05947948fc682cb05945e8801900d607d40da82aa82cb00640b28dce8197032c00c8dcf00d640b42a689e082ef00646e7810700163c340358d5d02ca2f442aa89e7049e05dc4f090510dba253c19741778032373c13381659e1a01ac6ae861f205a05944f0874900261b0c0c1829d02b7036475a410781c200646e78107007e1c0c14689e0820f05dc13389e11aba0c0c0838dff17a1041e5e8806b03123c346ae8303020e15ec4f3813305360c2c7e38d4d0a8e3aaa083c06b03ea40e2035c06b02b63f1c6ae81072172279c77c8fa90b1a0644381860b0606192464789e1065620bc185822a83230b6c083cbd11e1a3574373803f0e0627840098019030635446e7406b9aba01ac0ad8bd11e1a041c0b2874719ce1bc40528fc706163ea42ff84c71bfa127c4f38dd918ce108411640c38a92030a0b2cbd1025b355c7e341079e1a01ac5e8815b1aba0014052c13303da0a82035c15b1e1a0a9c0354041861204cc1458c5d05e61c7c80681e9008206ac7d9908680d7279c0358fa90a8e3aac27980a50e0600646e782791f8e0da423c812d1f42154c4f0819b093e064438b871b0e4219946dc80a902ca157c1a490890b8e05a41f186eb0d06133405b84ab020d06463058d5d0dfe109c6ec412d8732151c03585b506d202947d48fc71d56106c279812d086a15444f0819b040e127c2068db107121142096ceab0aa20e644f0836f037e4024668840d14d101ae05285510a8e35740d8812d02aa06740c8806a82ab15fc184821f0df601f40aa412d8df200646ae8245025a109c4f089e70e06373c7e38eab0c1609e42c884ed1b2d04b6244812d078a33320d8c49f033727844f387031f8e3aac7658ed50ebe1d9c38986e31b720f6453489ed09b639ca052c0190c2a0b742a880a50306151c4f089e71b9e3f1c75581f304ee3b3a052c5471aba0aa47e389e70aa2278437c819b1d56164430382af014a06c40ef824504b209942e385130e661c4c6dc81bf0ab23e820efc57f05ba0c2410f901903bd0abe2c8857f0612) (ReplayFast.packedGroup 6 0x16242e284070012171c124819d1e2501662a980410472075c0e5805880130ac41ab83510aa607540eb80090105067607090590aba060c031876105623a8c21c81750c461d243618299053a09ec06c81e50d521b540ff8f4d033a376a0ffceb51e89018e139874b00c50186030822c81f3018407c41f180c241f2044c061011107ae0308d4083c7018433e41c380c2091a0dfc0611da506f60308e48835b018469e41a980c21a020cdc0610d090666030865c832f018432c419180c206f20bcc0610d6d05b60308736812302445c94169880a42020a1c94702730d9c4a941378312396a095c97b124240b457b4125849e2abc715411180260b5a06fc0191e11036e2038c348123412c5a3406988e603ba033c52d0ab501962ee822880c30194030874901b5018603080db00c9018e73d829880c3200403186c30d5e01a40328061104a004c0c181390f3e00643d98f1f03221f12031c74719ce1abc088806500c6019c06f807f0f8a20f4775858901221e7c6018136812301a4088832b0afe07b447880a50121037e03481110656018403180670516083c24d8787014a10cc17e81331d6a1e7c17980d91d8a07c404687b280d320b403280691b8a1c9c3a580db9aae20f2034c06910aa036c2a6886481b701940348855002604444338d570e921abc03180670406067c3d4406980ca01a4393874b1aae188c313860100ae20ac4088493109a125c06d885080d30494415806901be14f442d4069824a20ac0348537104901a6032811106560014092882b00c201a40338859101e17e427e8013030615942ed849310960a2c7418e1900ae066476f87b8824b01a403384f30ac904460328111025601943ec8125007e044429e80651aae216a095c517105504463ec81110256050c03288250eba00fa0a1c06503d22162095c0190e921b0c070819b00ca1ee40b687cc82231f640928749022204ac032803f0e8e339c0a187c910aa216c30281ed02f20c2c0b4884f092e20220bcc63f1c8a1624818882a82db0a0478f414380ca0a24088412b8602019401f872500d2019c2b1885b191e193c095411180ca00fc3a4872500d2019c088856310b6019400981830e4a019c03485630f561abc09cc06300ce0812088c065007e04443d28c010bf21e6c24b8e850f45044609c8019022104e6032803f0e921abc0318067040a060c09c81430d5e019c03182050306019401f86c30022004c18187c91a3604cc7b5414380ca004c422413980ca124c00988088223019401f87490d5e018c03387b70222004c032412581c21f6206fc06500d2019c6b88d5680cb06a4032816d02710196092814300ca00643ca40658286049409c806509321e8a032c1430272049441c806500c6059c06f81410d1e09cc72b86b50f2d050e09b81391072018c033816701be050c76281c2827304e400c8777024a1dcc41c8197027206b43bc806303521dec092877300ce20e42aa878f04060b740df86b30dc20cbc18588bd10561ac43878e0902f106fe09c81a90ef604943b98839049e15543c741ad827200643bb81a90ef604943b9806300ce06b40df8d891e3d06fe127878f031215343c541ad827204943b980190eee09e441c806300ce07fc0cbc18902f315443c5409188460242092c12502f2126c4084179824a04e43c9413780321eca092c137093204e40928137826e15fc41c813905f63bc46444137827205e40cb8137035a0bec41c813900d2019c2b1858d0e561a440df849b0f12191c647878b09de40242ac877e837f04e403280630f0200640b387b301be05020d6c78d0936202a0cbc2fb107217dc0cb81ad100e177c40741ad907204e41bc849b0f1d065e09c813682f304e40d4877b02db126c3e94139907204e4005414380c6019c0d6412b90a2125c408402780f601f4052812b025e07b43b78197004e086c10c413980ca01a4033817906123bc409c820d02da31cc0a18c4119020474654416da036191c0df901b06123bc410690b91fc2121c033806502da15142da836918e905b63298c348273406c09c8ae30266308432381be8273018c03481e30f620c247788209184607d4264813905d630a40b68c1a83c70c240a3901b0c8e04cc0dfc3cd0d4105e60d480190ab21ecc17e8ef102f206fc2a6857d0a72078c41581eb041f124c40c41bf80c6019c40088250f3e1fa41b3851882f30bf40df880100ca018c249836f0f3e20943f4881903120d9c0998c7102f2305a0dfcef100ca15342be8539105607ac0df88170fd220cc416813304820df42c585b518f107ae03180670f361f4c407880b04061ab47c741bf80ce124c3f6883f1092212c1be860d0b1606fa0e1c5550aa221620d6c2031fb610220d4c025107105a67ae85e71b9104de24c8125892e1e02078c0191281039e142813681372ae45c9406f80de01c404b80991b39009e013857f0a1a07ac04d40b1805220c4815409b8ae637bc2bb4093968e18e203cc84305dd00961728024807b087c2168214804b155400c802505b601e4073803d004a0b6c03c893d03521924701893500161564498837d0386083c8004079804a06a40b485470c92380c16d8559012625d403c895081270b6c3248e030a8e05a40d4803d0ab2024c04d8079001600944368e74813706a42c884ed004a19247018a3520122552049c559004a)) (q (ReplayFast.packedGroup 6 0x23b4069801f05f63bc4005404181b604f45208591024e04bc069801f1e3a049c09e8a4101b6261c145801f0c2a010416e818903e504be1438040824f034c00f8f1d003224fc30380db027a29042c8824f1efa0c2c498828b024e04bc51d4127803e185452085910c0e3e3416e8735031a0b2a06dc127025e28ec00c801f1f8a036a09ec555003d049e00f8223024d036e012893e81a7007c093801901b6034c00f82dd047a3252069c0d301b624fc3178931027a25ac2bf88cf12a225141278ebb14f2126c24f867510fd04f606d893101a624fc31b862f027a28ec64788cf049e3ccc06d8950827b036c49880d301b624fc4a88fb10ebe1c9431b894514f2126c0d5887e825f154400f40db803e036c2a88a3a81b7007c093812f027a23d406989eb003e0a8c8288a4f0e66036c670413d81a604f44ee801f024e04f409788eb050e04f42c8801f0a8e28aa09ec01f024e04f424b812f003e05b416e854702e605d40bbc591050d05d600f823d149905ce00f823d11dd05b609788ed049e06247948994827b034c4ef412f801604bc35a801e825f18dc00f8379148215fc069812f132628cc51689dd04f23ec4188813d0ebe1d9c36186e320cd04f67d88f4f1bcd04be31b801f09261fd451b8c091fc20fdc0998080824f155452040d3804a007a030c07b00fa07041458d4b1bbe175409784d0803f290c00f801900c228ec01d87490e26034c093896a81d3015c0b940d39486007c0308a3b01d2034c283902d11da17fc0c18a3b00761d3c33287490e4a1c4c51f8e7f144e401c1ea8a4119da36ea074ca3b00761d243898a5d04d239fa030ca43003e002c0308511051a0102030c54d148200643d6896b01d221fc030895081d300644b5854d148203a43278303037503a600c8289119e25ac2a68a41127e093c3d7853d129901662c68170803f290c02c801f07a2038402c801f14860f44145803b0ea61b8c00c8a3b0066251c8168507027a23b200fc0591476290c2bd801f007e002c03f816d0bca179c51387c305fa09aa00fc7f5148601640ba801911da0c2400f80e882eb00ec3a48019147641444a34059948600640ba819b00b21534520405980761d3c33287490d5e0164009818301e605da0cdc175056214440208a4300320a24467417781c224fa0bac54d02ea29040bb8a43132a093c30286230ea61b8c68c8a448333027403b4177948600644ca80130306067c6a888ce82eb290c00c899502ea1d2436181770026060c78f8c9482ef265400981831e3e24fc4a281a71c4505d64cf8a4282e31c9c3b08e5c82db28ec0058fd100fd02ae05581fd04a905560e78b92827f0694009412d852240ba08fc073123903c67848f4320a238d2076c4f709ea110c0cc40c38a4601aa05dc1d503a60cea056c0950132131203bceeb19d60fc418882790dc61b24334832f06623c7c68780b302a606fa019c03313fe14f4789800b13fa27b405d8a0500761d3c33287490e4a01dc01989ff140602b44fb860301da280471b9007018503b60418f3f014a27e205dc0330a8e27fa041c03313fe151c04189fd11ca281481680f0810700cc29e89fe806702ec4fe811f00ee280c07688e5006600644a080bb13fa162c5008059010503b605d89fd01da0a245024033806603b45024113816e0f940cd4033940e020c158807714061f5401d86d30e9e0c2c332828b006623946e48cd502262802019cee302ae427c7ba822704a20f94019831a81db02ec2a889fc8177281c04180771406034450280bb0ab2277a068c59109da0ac401d81771dc6427c79686d30e9e09d438d86650d3e02a47ba83e3016e06b205dc4ed00ee280c2c880d0810702ec4ff812d13fa020c4ef8077140627b4076840b152a281a096c0d5023f154450240d58106277c05d89ff1312183c31187490e2627b473e89fd0032004c08f89408177020c4ef8547140a03544fe80ed017623946fa80f0817701dc50180d513fa020c4ef8547140a262430289ed08161bb412280ed1c72060c03f8a07000a02ec24f81551e9103560788547140a0a344c440d1a01227b2041c553010502ee6ed85891fd5020e2ac8a0513fa281c041854913fd020e03b8a0313121814311874719ce1d3c33287d51eea3b54722909f07ca02dc0ab8317003205b479b894080ef155c4ef8555140a15344fe854313fe03b43844073838e03448194037806e05c201dcd570076188c3018aa080b30024009403b8c4618046ab8acd1aae04b47a286271aae3e6c06a40338686066a004c18300c61ac439a80f309fe41642fc8195034a038400481e10402081412482510076170c1ee80331d460a2c4fa8bc91bb627bc24f84a7017627c2019c0e10306018c3b0843902ea188c3a486c305320a742ed827b027e00cc02c403b81c206940ca857d0306018c39a85c50b1214f4039803b1e9101ce03980630e6a10e40ba86230e921b0c14e80d9027e020c7ba8077112d020e449807785fa3bf202cc0e1087205d4311874f0e360ac42e183dd00ee19ec33b869f036e149c29e8a1d0fb63d340f88dda8013060c03186b10e6a03cc0709059205a0ac47f78d8f0b12171c2e2824904a2101c0048ea3087205d431187490d860a6414e827b010608141ee813f006601dc33d869f036e146c02c40838306018c358873501e603848168d8f1fde) (ReplayFast.packedGroup 6 0x5aa020c2fd1dd100e6205801e806302cc0bc402f94ce126c458402d803201fc00881831aa23d4a013c00503da15fc17d82f12116009c008401d8166054c0bc4003800600c40838003005a00bc00e85e10bee17940ee83b70a9207445cb8b8d08be030c117403180060774048402d805a00bc001862d0bee2ae421b8090805f000c0ee8b92805b0774001401d80060774005905700060eec1fc8003017e107c2e68b91172600b400e8b8c805b000c1d983b717160e9c00f401d8742155c00f4003803a155c001401d80d2000c05e801d0a86364200ec01d003e00b41d585f906de04645a7402d805a2c8400e801f00d2000c2fc85f706de2cbc1ce82d31662364406584570b56015a016c01d022e2c8a00ecb350bf2036c00f83a9174e01a40558003003a2d6c22b811516a100762a18ec2800704bc00180310822002a001c04900620e6401c8003005a2d941dc83b5173a017400e815516e50076017801d170a3fb433686e917420d1c33880af009a17842f2822504ca01540de82b1175603146c98ba908b20fb408681a91b3203fc5a8402d809200c401c800300b6023c1dc802d01360e64033866d0dd2350c0498399003a01045c18b6b17020d1c0434041873241240358b6d068e0d341c28bf907062dc421f8b7507de01c40208b76813701240e7812116b1019e7f6806681270e645b08b5f068e0d341c28bf907062d8c21f8b6707de01c40208b68811f0ed4018405b8016000c01c803100920ee4016805b07320c2c20385e30c66105c8208163104615cc81b81090442077c31985e30ae6007431a82170a3e17dc33c8b8716d22df40fb8d4901f624ba02dc51f1ae5012601883b500922cc459a85e30bc217dc31985e507e60fe41fb8b330ae22cdc22c848900ae110411d404980620ed41dc800300720e642a48d731672040c02d4031800600742fc85f7003e156c28f803116522cd4592903f165e0e7459883f50a662c9c12b8755163900c6001801f0156024c5b283ab16be00c4024808e812717e42fb801d0ab6147c055853301de024c01887570092412c0518b448127007c2fc85f70ab6147c055852d0a6603bc1d585e30c66034c04d86530ae2024a077c3f5003a2e145b982570eaa2cf2055c01f0bf202ac0774103839e2caa035c01d170641245b74039807215240354067803a019a02ec3990a3e007459a8b8517420ee401780af173a01741a3866d0dd2350c1c183ef175614bc5b9808782de021a035c06b017b17e400f80bd166a03be5d0839f01b70dbc5ce40bd803e17e40558b31073a40ea055c01f0bf20eac5cd406b800617e41da801f00d62c945b283ab16be0d3c1b9808e80d700e42fc83b5003e14cc1fa851f00d6107c1b780bd0156034e00e8b2907562e02055c09b07562c9c12b8b1c81472d0c12b8bac81372db412b8b3a812717dc1d58b9f08ee0b84568406b803a00e4299851f170a2dcc12b8b3d017a096a01cc03900d34104005405b965e2cc45928055164d00e602d8003005a17e42fb855b07320ed403480a3003a026c0358039165e2c8c5968b31164a41b402983471656073c593816f01261aec34f81971082303406282b11b462c82049c2270d7202ac0fa8db7163900e600e86350c5a0d0404985f90bee156c1cc801d0c6a18b41a0812116b2073c5aa803904c9028e5b28b3517322e845ad80af044e054402e81e30ce60fbc1f386bf17562e9432a856d16f5026e8258b3502362d6a049cb5d16a60cb4019406b967e2c7c0908b4a80d300745948b8500cf04845ab40398562340a016c02d165e00e4592405b8bf217dc1dc855a808318b4121816313ca05a2001c1d5000500c62fc83b08007000c0b28b8a80072cac01881cb00d6000c1da801f07562e4a001c01d16fe02bc5cb85f90bc617842fb9025171a0e640014031803a072c02085e10bce2dfc595806b171a02bc0188225073e0d1c00f8fed0a9219b43378b930dd22fe45ca8d9305962e2402d856d16f235b41eb82b3018a368c5a6405b97262cac1cf8031003a2dfc0578b8f07ce13e40f1843f029a11140858b4c808317e42fb83b500cd00b6018802f16bd007600e81d903b601045958b590c6a18b431985fb005a046c0ac8093019201a2020cb590c6a18b43198b2b005a046c02d8092805b049c5a6401d839a076c016825d003a152400f809b0132028c1c6804103b2034a04dc02d0bce18d404d8fcf10c1026e00e854901de17dc0ec809a811f412c5a0402d803a150c00e85e301b600b404781cd020608dc1f08efe820700742a4801f03b607645c88b2b075a2e4a06dc10301b604f40b1815f0bc2179422e413d84b20ca2081c1d901b6040c5c4813d0bee28141888ad8827b179c09e41038bce040c09ecdc90009040e2fb89b881b7036c081801d0bc2179c2f281c72066058c22e40db8bc2179c06d82350466356a06dc0db0a86007206dc01d038e152406d812fa0ae002a06dc0c10082026420f40418bc6178411b825e803b010400e800a8083179c31a823504620bb200ec5f70bf2036c0e9801d008240d42ad40ef8c5a410a00ec5f70bf2036c0ec855b0c6a17ec12e809101de002c00e9034824f2cac08a8b5881b7076c0ec85f91656174c2ab8b91003e0ea482240d396562e441d18b8c808318d431980e50059007e0208547003d010651e8a450082)))) (q (q (ReplayFast.packedGroup 6 0x2b12026c64f06060064131809b00ba339401e804d1d6201b4050871f08e2005a050ceb105ca0b5a04dc1dd1d61024e0a48028812304cc0f680a51f1220ec0508842811f16341978f7d0dba1b842eb87250cca0a0a043c493005d0176184805d0e75000e00180ea8103000c6f540778006177a03ac0031d7d01ce00185b680d7000c5db40698006423a033c0031fa1018e00180cc80c3000c727405d8006084202dc0030c71015e00185f4809735444dd402794e2081c47b40218032000c02b805d0bfe008402d800b00fe0014030804b12661f1c2db802680c3000c30f801f00ae01746ab87470d961d24361836f00420a8402d800b00fe0c440308e6b0272254c657842309521fdc4b6841f081632d2030c3111939017602b802100fe00144b78a75205a124c48a80a5005d009e01385068097012c499405b804200ca02bc0210032015c01689b080af27f44b3800500ae0bf4001800b13622b14485908f0c0a0c447ce8ac080af000c002800f001626c42db8605004e3542022c01912cd008600f8021008a11dc02ac055007e3d0a02ac03f00aa1d2436180571362056c66940579d1a03d202acd21185501360018f5c808b002c0108045007e24e4302801f12fe11dc310874f0cca2604327804d0606256420585cb048a1f041a0404d804200fc7a94045807e002c001826f0c9a00844c082f712b2126c4418deb19ca06c4185831f098e127c273843108260ba4040402f808a00940178f4880930bf42bf81ed038201840e2821c805f00647848049005e1534552402f805e01240228539154900be024805b005e3d145558aa7044626b2024c049009a00bc7a28aab02ee2a9a017c00b00ae00bc48d80451e8a013448e8049124201542c884ed201223ea026c547008900be02b804d005e1564022402f8006007c02e80450c8e00bc0758555003e3d140318311138e268c10989c480c7007c0228f450a8e2aac1158f4680bb000c0228647005e03ac7a28af5138629ec305831100ba160c57b858d08161cc202ec045005e0c24778405b809a2a1402bc551008901562ac801e809b1ad402240498aaa01167a282d7009201147b180de808b01142a68f428093241c001802f008a16dc005404585ae01341448049008a00644bb404585ae3d142ff804900761d3c33287490e4a011400c897b200e255a022c049008a0602024ce91008a2aa4024804505ae001401d874b005e01341848f450bfe01547db82531e86013416b8f451f6e17fc01d874719ce37f43a786651f4a3dfc0ab83e503ea1d243928507030a401c777880309a901565088a130b1a0a2c0b8404d85ae0114026805700b6015448f8f4500ba3eda02ac2d7009240b4508805515e9016e02d8f45008a013416b806700c63eda033c2d70092001401d87530dc61d24357802f1426247c7c28cdd05fa0a2c707406385ae17fc0248045000a00ec3a486c300ae01343a38ce70e4a00bc02e824f14260a646fe82fd0516176c18587e305d9017616b85ff0092001401d874719ce1d3c33287490e4a00bc47387a1123e092c1298dfd1f4a3dfc17e828b06160c541f284cd011239047f3843f023d016e14082d680af013416b8049008a00644a1896b11a601561278fb71e890136026801912f5013616b829502560a0416b804515f600ec3a38ce70e921c94361802f053209dc17e804d15f239047a2404d85ae0a5429e812a804f060c01340459d2201247a482d7009a01148168f451aae1d1c673874f0cca1d4c017805d031606140cc805511b61e84068891d0516015c36985c51bb6171c1858313062a02dc1f284cd1fce022421f807280af000c2828619051617d421381c71aae1d2438985ff0b12165c2cc85350a920dec00f827100b60c2c263866304a6015a02dc28b0c32071c1688fe708aa01ca02bcd570e8e1c042ff863b099637340a9808908d603e4227405580b600bc184857f01ca048c16b8f45005e0c2402d857f01ca17fc02480278ede052c013404585ae3d146ab874719ce00640248943008a015c49b8e97013a162402a40579e8a011400c87b5024600ba022c003009200644a182d71aae1d4c371874f0cca17fc01788d3049e01d47ce8f8d1a3225e41858589126e14140e3828b0c320bf42fa853505a21154022404d9e8a015c42382d7005e355c3a3875319ce018c091804c80c7000c16b8d570ea61b8c3a7866500922844017891b049e3e14204812500ea338468c830b06260c5431d85890b2e2bcc05a89c3117a14140c882fd0c32071c14581d9192e17d429a8fbf1789017616b8057005e35442838847138600ec03187490d621b7c361829904ee0bf4091891b19ba383c7c2405b8306015c00c82d712c6141c7a1405780923d245558111032a060c16b805700b63d142ff820700060b5c27f813f20b20a2446d803b0e921b0c14c828b0bb62eec29e8917123a06e42a9801e80b70a2400c88d300761d243a786af0cca0a0407940579e8a0b5c00c831100ae25ec14d86df06620a043a081171e01015e16b81a305ae0a2400c824f051a234a02acfeb12f101360178309138601245088f4501ce027403b89768093038416b803f1e8600bc02481a70015012602682d7003201242a6864f12f6040414689c6809b002c16b8f45005e0c0c3278ff7003225ac080828d1389012616b802f0512) (q (ReplayFast.packedGroup 6 0x784185809b00ce009400f854904cd0096012851c8057002403a82fd002200bc0068147029231ac6de802a805f0024016808d079500b617e8011014a003401085f3015e153c179400985fa016c008816b005a002405780210166101401a402d85fa07bc17982f10be24152004c01102d6008c17e812d028e05140a4828f106200a41798009010e032414f8163016602e42b7806305862f3a011c08d015602ca008c011000a024200fc04500ee01bc03481b51c96009a008c00505fa051c005804d001e0bf403e807b005a029400f80a30021007e005804d001e01f401680a500f60bf40b180231a96007c5da402d8012003404680b080470efc005804d001e008c039807705fa1d0c0528a590b76058c0228f0b1a960a7c1af80a709de37ec017823f0bda00dc016853500d23b5c1ec8644805f0c2c022809105fa0bcc2f985ed0be20a2c059800d077e3c2c0158cd91ea208fc29a806e80470014011402b85fa0bcc17881631c19008e2a6802b001e0bf40488023191e194405180a50292051c03d80a703ce01fc17988630be60a4405988531d1500ae17e804d00560244011817d1076323c01780ad00820ff405985f3011a021c177827d01620ce403e803c8083008c026809102fa20ec01780ad05fa029c03c8843008217cc2f8829305220bc40a4820b0166214c843402f813e0284261402b809a017a012c5531f45008e04882fd0042002400680710bde0d742c280b104fa3ecc28e4021812200ba00fc08d0165005e2698025002e013403640178032009402e82d9093e00ac1858163063e005c0248023008e126c0108493013607ec02c80fd003e019200bc0bb00ba00ac185802505b2127c00b8081009600b4305866b1a35020617b864f0926024467c402b804a00ac05b405d805600943ee806c80570094269802b00da0064024805d04da02040ae886109260292015c02509a607641368017017a09e468d86c119ce1b2c24f826d00da1cfc0408e6d02ba0c2c4308d1f0c2212dc01540bd80da02040ae80bd0096030e2498090802f009400b806c80cb019468b401789a60364181814502ba005c05ec73f05b21f7443084b704c1005e06c8303028a01347dc8add1afe005a05dc02500d902de672806c803f11b400f40b586fa007a017c48d005d02ce247802e815f0f1401740ab878e00ba052c4b3005d028e25a802e814312ec017409f897a00ba04dc4b1005d0246099802e811b10ec0174087887a00ba041c3071edd01e617b8078810301340e4407f85fa0a4c067405f88f2017a002c0051e4901de0028ac280df0014565406d800a3c52034c0050cf1017e0028a8080bb00143de4059800a25ca02bc005140901560028a72809700144d44049800a2572023c005127501160028ad0807f00144dc403b800a244a01bc005163500b60028a90805700145744027800a2b62011c0051309008600288868027001456a40119fb2029a006c48b005d0026098802e800b002414480048013003456285ff0016004c0028077007600440068ac1004200cc3a3875319ce06644d8800906161bc47a140138042003400c8033000a0044746802d116a26c40b3803b1b9a34ac3a48753061609ec34686c30dc63aa414e83330252126c3498140801300ec3a38ce7001a2b142ff80051bfa1b4c8598abf0b123fac55e40058016004400289150046153456b8013032a009c004828b1b8e428c7a240278046004c0c1800500960042002c023000a00cc08280230a7a001401980230a9a0da4369830b0176004a002c0230a9a009c011853d1aae1d1c67387490e4a0cac0028369006e00ac79740378da60c541898ddb1aae1d3c332871b0e921c941958005056217fc7c68e2b0b8a1e74486890f022613cc6298d370ac100ae5648ead159d009e011854d0046004c0c180110bfe00ec01387490936124c361802f053a036401b82071d6a22ea011c011001a2b142ff802113fa008c4d88d270c45008e005800d1b6a00ec3a986e30e92003401089fd1216006417e802b1f0a2b04034802301e100ae01d874900320c2c37880f08043002c010800d1b690086006801100322ab401081351b7e0152008c1a1003225bc005801900560a24468801112da00fc4b5858d1f6e1b4c122824f06163394019403f803200444b6802b051223440d38083049e427c29e82a6805700640068966802300342a68044801b00ac008807f001a002c0d78073007e03544d08a7114ea3a5c2c885891fd629b2015c01100fe00340d7800b00e615fc0378091010d0046008802b14e229d40688a6d0bfe00ec3a5800d05f60a2c02c8a6f03821fcc7f5402b80fe00ac0068309092600bc09986f10616011c56984c7093e052404f404785160034184813305e6078401d87490e4a1c4c02f8e7e8057003482e803b0e8e339c3a48713009202447a24011803200342c1800b00ce00ac00680110612160c040800a801b07a4005807f001a31fc036400d80fe003c074805d0a2201b414582fd02661bc40068433025a0bcc0a2813b0292051c04684830ade390c6bf805700d60b1c023405d80fe003c17e80e91382026c099800d096a37ec149805c8137188c3a48511003203c2036c019005e38448168f0880bb0bf40998433025a024a006c2fd001901360c984d3093e098c672830b0c9e05fc02684c7007e) (ReplayFast.packedGroup 5 0x1dbc4788dcb03da003c2f89068800316440008007802e004c017400184f216442d38607062200d40278001000e021480a87410d9e063c36f869717ca0cba01ac591007e00ec01a831104f216942d38607003a343c6f3852101ee010424f80310dba1cf4213845c80630cc4018832e807f09e42d285910b4e181c009803e808338a40188eba807f005c1888857003a184201dc013002e2b8201bc59100262a72018c14f0061007633486cf0ece1b7c3208331003a0cba012c4ed04f20c443038011056e0a5c0a986d10d9e1c6c36f8529065e014c0184005806e0012010c1d5000b007c01280210026001401980130076010401280210086107a01dc03b00260094010803f083500ee0128021008e02fc009803a808f011c6588bcf02c200f42344047804a008400980c10077106c20f803b01ad0096203802500150016002841a808b00ec005400f801e3882002c23d0009010e00784228083003c254403f9916001201ecfe1000900ee3238004806f18a400240358c260012019c00f006500be0078a16805b003c50f402b801e23a2014c00f000a191c01989b7005223643f58ce0805327cc00189b50b1a00244d04027801e00cc1888932804b30d40024021990a00940108bea804b00646428cbf022e047462f8c4701921ca2010c121197d006e76880230036001401085551e5d008600780050042008c00c85510aaa15642a3802500660bd418880b5013a1644111876d0ebe1d842d780510d861c5468d80dd0152038c27680ec804b003c019893312da25a44b380b5013a13b46f24023800a1ad400540218936002c24a8a65000a191c04d84e4803f156400240178aa2001200ac5470009004e2aa8005800a003e00b800a801313bc00485c51dae1ccc1ea8e8080130f643f3400580da00140078581001201140108015004e004c019803f00aa093c145801e801b02440064015804e01b4002800f0b0200840048057008a1424009401184f2182c36d4009800a15f4007400580160054002801105fa02440048023025a00947e782f30ad2010c0598083010e11ca012c2fd012204b401185f3052602cc0388092802b004417e80050122002431780250be600340598a59002a1c62012c09112450086008803a803f0bf4047830b01860bba007c0050013024400480710116025404b8099001e008403a84c280130bf40048075003e04b40118025010e024a012c2fd004a008c0968011028e05140a48d7f1a8a0a3c01484a9019201ac5e740258bde17c43c880b2803f004417e801f0bde17c42f48060803f0024016806705fa00440158021016617cc17782f31a162bac2dd801102f6))) (q (q (ReplayFast.packedGroup 3 0x169c3038279000213b40038005001a0c440128051003a379c07b80410062127c36e873d084e111c22e8036801b001c158859b0b221624009802d0056008400740079f8a00062c88007002e000430385a70b221694008803504e6014429081b3005e379c13c868b084e357c714849f08f600343628013118900d630385a70b4a00040288521036600bc6f383110dbe1d84198832f19d609340a98279099e043c68d86c10dfa111c23d8088805f0c4413c86cd0cd21b3c361873d0ece1b7c78f8d1b018e33ac198832f030e054c12681c303d61c14215842f099e12b2008c31104f2004414b849f099e004c01e8afe801f) (ReplayFast.packedGroup 2 0x240008013003e005c01180070066002c15e80048013004c0228017000e2b1401184ed001204dc4dd40098a3e371c48a800314ea2b4c1b48008800f25bc00a89690046005c009896712da009c0fc801f028500164d089b1007200a2000c0230002164400989b68003000400c8591002625b2000c5a50b22)) (q (ReplayFast.packedGroup 1 0xaf4009803300022b344d98311157a001c56483690ba224340228002800b006c00a88b70003008c0098005136e00cc0038013000a2b5c00082bc800b) (ReplayFast.packedGroup 0 0x19002e00540028001159a00cc00380231366))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23724 : (runProg 6 (evenMask 217) (s23724,get4 s23724 0) p23724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5613 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z296 u102 102),(R (R Z4942 u42 42) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1251 57),(R Z5730 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2306,(R Z7428 u80 80),Z2306,Z2306⟩,Z3385⟩,⟨⟨Z535,(R Z5266 u102 102),Z535,Z535⟩,⟨(R u126 Z1541 126),(R Z5851 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2541 121),Z3716⟩,⟨⟨Z859,(R Z5407 u127 127),Z859,Z859⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,(R u126 Z2809 126),(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4564 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5648,Z1129,Z1129⟩,⟨(R Z2080 u102 102),Z6976,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4998,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1322,Z1322⟩,⟨Z2402,Z7613,Z2402,Z2402⟩,Z3505⟩,⟨⟨(R u12 Z564 12),Z5289,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1582 93),Z5962,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2626,Z3789⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R Z6638 u108 108),Z1823,Z1823⟩,Z2839,Z4221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R (R Z5669 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z7112,Z2194,Z2194⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),Z5039,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R (R Z5776 u42 42) u106 106),Z1373,Z1373⟩,⟨(R Z2450 u127 127),(R (R Z7763 u28 28) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3563⟩,⟨⟨(R Z673 u30 30),(R (R Z5342 u42 42) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1656 u80 80),Z6114,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u116 Z2698 116),Z3839⟩,⟨⟨(R u84 Z945 84),(R Z5480 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1879,Z6751,Z1879,Z1879⟩,Z2878,Z4323⟩⟩,⟨⟨⟨Z194,Z4702,Z194,Z194⟩,⟨Z1217,(R Z5706 u127 127),Z1217,Z1217⟩,⟨(R Z2240 u108 108),(R (R Z7253 u28 28) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3327⟩,⟨⟨(R u12 Z454 12),Z5220,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1433,Z5804,Z1433,Z1433⟩,(R (R Z2501 u108 108) u110 110),Z3617⟩,⟨⟨(R u71 Z749 71),(R (R Z5373 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6374,Z1706,Z1706⟩,(R (R Z2741 u54 54) u61 61),Z3883⟩,⟨⟨Z1023,Z5590,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4531 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,Z5619,Z1106,Z1106⟩,⟨Z2041,(R Z6878 u108 108),Z2041,Z2041⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4956 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5735 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7461 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R Z543 u76 76),(R (R Z5270 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1546 126),Z5858,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2548 121),Z3754⟩,⟨⟨Z882,(R (R Z5433 u42 42) u106 106),Z882,Z882⟩,⟨Z1799,(R Z6534 u28 28),Z1799,Z1799⟩,Z2825,Z4095⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4570 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z5656 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7003,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z336 7),(R Z5003 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1337,(R (R Z5764 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2415,(R Z7674 u108 108),Z2415,Z2415⟩,Z3522⟩,⟨⟨Z599,Z5305,Z599,Z599⟩,⟨(R Z1604 u127 127),Z5986,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2637 u52 52),Z3806⟩,⟨⟨Z908,(R Z5462 u102 102),Z908,Z908⟩,⟨Z1831,(R Z6690 u108 108),Z1831,Z1831⟩,Z2848,Z4239⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,Z5684,Z1186,Z1186⟩,⟨Z2207,(R (R Z7133 u28 28) u108 108),Z2207,Z2207⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z415 65),Z5049,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5780 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2454,(R Z7778 u108 108),Z2454,Z2454⟩,Z3570⟩,⟨⟨(R Z703 u110 110),Z5355,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),Z6138,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 (R u84 Z2702 84) 116),Z3859⟩,⟨⟨Z969,Z5495,Z969,Z969⟩,⟨(R Z1919 u102 102),Z6757,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2902 u54 54) u64 64),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1222,Z1222⟩,⟨(R u12 Z2249 12),(R Z7274 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3339⟩,⟨⟨Z483,Z5244,Z483,Z483⟩,⟨(R u93 Z1485 93),(R Z5816 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),Z3642⟩,⟨⟨(R u12 Z775 12),(R (R Z5377 u42 42) u106 106),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1734 u42 42),Z6398,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2755,Z3923⟩,⟨⟨(R u93 Z1054 93),Z5596,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121),(R (R Z4475 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4551 u102 102) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z5626,Z1119,Z1119⟩,⟨Z2061,(R Z6897 u108 108),Z2061,Z2061⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4981 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5752 u102 102) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7485 u80 80) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3458⟩,⟨⟨(R u12 Z548 12),(R (R Z5274 u42 42) u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1560,Z5864,Z1560,Z1560⟩,Z2560,Z3775⟩,⟨⟨(R u84 Z891 84),Z5441,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,(R Z6550 u28 28),Z1814,Z1814⟩,Z2830,Z4114⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4578 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),(R Z5661 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),(R Z7043 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z5013 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R (R Z5768 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2428,(R (R Z7737 u28 28) u108 108),Z2428,Z2428⟩,Z3530⟩,⟨⟨Z632,Z5315,Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2647 116),Z3826⟩,⟨⟨Z917,(R (R Z5467 u42 42) u106 106),Z917,Z917⟩,⟨Z1845,Z6731,Z1845,Z1845⟩,Z2863,(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1198,(R Z5697 u127 127),Z1198,Z1198⟩,⟨Z2214,(R (R Z7192 u28 28) u80 80),Z2214,Z2214⟩,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z5198 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5784 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2459,Z7811,Z2459,Z2459⟩,Z3577⟩,⟨⟨(R u7 Z713 7),(R Z5362 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z6218 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u84 Z2707 84) 116),Z3863⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5501,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,(R Z6785 u80 80),Z1925,Z1925⟩,(R u116 Z2921 116),Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4925,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z7312,Z2259,Z2259⟩,Z3353⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5255,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5821,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u57 Z2515 57),Z3651⟩,⟨⟨(R u1 Z817 1),Z5384,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6426,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R Z2766 u125 125),(R Z3971 u127 127)⟩,⟨⟨(R u93 Z1067 93),(R Z5600 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),Z6848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2962 121),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4559 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z5641,Z1125,Z1125⟩,⟨Z2076,Z6926,Z2076,Z2076⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),(R Z4991 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5756 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3495⟩,⟨⟨(R u12 Z555 12),Z5281,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1572,(R Z5871 u127 127),Z1572,Z1572⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3783⟩,⟨⟨Z899,Z5450,Z899,Z899⟩,⟨Z1818,(R Z6586 u108 108),Z1818,Z1818⟩,Z2834,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4583 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R (R Z5665 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5017 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R (R Z5772 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2434,(R Z7747 u28 28),Z2434,Z2434⟩,Z3546⟩,⟨⟨Z652,Z5321,Z652,Z652⟩,⟨Z1641,Z6026,Z1641,Z1641⟩,(R u116 Z2694 116),Z3830⟩,⟨⟨(R Z940 u20 20),(R (R Z5471 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1856 116),(R Z6738 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2874,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4683,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1209 84),Z5702,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2236 u108 108),(R Z7223 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3321⟩,⟨⟨Z440,(R (R Z5212 u42 42) u106 106),Z440,Z440⟩,⟨(R u84 Z1425 84),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2467 46),(R Z7843 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R Z5367 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z6310 u28 28) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R u84 Z2712 84) 116),Z3875⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5507 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u46 Z1935 46),(R Z6802 u108 108),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2941 57),(R (R Z4431 u42 42) u106 106)⟩⟩,⟨⟨⟨Z270,Z4932,Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5723 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z7382,Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u12 Z497 12),(R Z5259 u102 102),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5829,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u57 Z2524 57),Z3670⟩,⟨⟨(R u65 Z845 65),Z5392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6454 u28 28),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R Z2771 u125 125),Z4063⟩,⟨⟨Z1079,(R (R Z5609 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4521 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5614 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z6870 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z298 u102 102),Z4946,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1265 121),(R (R Z5731 u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2332,(R (R Z7440 u80 80) u108 108),Z2332,Z2332⟩,Z3386⟩,⟨⟨Z538,(R (R Z5267 u102 102) u127 127),Z538,Z538⟩,⟨(R u126 Z1542 126),Z5855,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2542 121),Z3722⟩,⟨⟨Z864,(R Z5411 u127 127),Z864,Z864⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,(R u126 Z2813 126),(R (R Z4081 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4566 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5650,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2081,Z6986,Z2081,Z2081⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4999,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1326,(R (R Z5761 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2404,(R Z7614 u108 108),Z2404,Z2404⟩,Z3506⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5297 u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1585,(R Z5970 u80 80),Z1585,Z1585⟩,Z2632,Z3801⟩,⟨⟨(R u84 Z905 84),(R Z5456 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,Z6650,Z1825,Z1825⟩,Z2840,Z4227⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R (R Z5670 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z7124 u108 108),Z2196,Z2196⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z386 u80 80),Z5040,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1374,(R (R Z5777 u42 42) u106 106),Z1374,Z1374⟩,⟨(R Z2451 u127 127),(R (R Z7765 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3564⟩,⟨⟨Z683,Z5344,Z683,Z683⟩,⟨(R Z1657 u80 80),Z6118,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u116 (R u84 Z2699 84) 116),Z3841⟩,⟨⟨(R u84 Z947 84),Z5482,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6753,Z1893,Z1893⟩,Z2888,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5707 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,Z7265,Z2241,Z2241⟩,Z3333⟩,⟨⟨Z457,Z5235,Z457,Z457⟩,⟨(R u84 Z1435 84),(R Z5810 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5374 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6378,Z1712,Z1712⟩,(R (R Z2743 u54 54) u61 61),Z3884⟩,⟨⟨(R Z1044 u29 29),Z5593,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1984 7),(R Z6814 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121),(R Z4469 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4539 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5620,Z1108,Z1108⟩,⟨Z2042,(R Z6880 u108 108),Z2042,Z2042⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z318 71),Z4962,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5736 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7464 u80 80) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3437⟩,⟨⟨(R Z544 u76 76),(R (R Z5271 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,(R u121 Z2550 121),Z3756⟩,⟨⟨Z884,Z5434,Z884,Z884⟩,⟨Z1805,(R Z6538 u28 28),Z1805,Z1805⟩,Z2826,Z4099⟩⟩,⟨⟨⟨Z35,(R (R Z4571 u42 42) u106 106),Z35,Z35⟩,⟨(R u7 Z1145 7),(R Z5658 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R Z7038 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z337 7),(R Z5009 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1338,(R (R Z5765 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2420,(R (R Z7693 u28 28) u108 108),Z2420,Z2420⟩,Z3524⟩,⟨⟨(R u93 Z628 93),(R Z5306 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1606,(R Z5990 u28 28),Z1606,Z1606⟩,(R u116 Z2642 116),Z3809⟩,⟨⟨Z909,(R (R Z5464 u42 42) u106 106),Z909,Z909⟩,⟨Z1833,(R Z6698 u108 108),Z1833,Z1833⟩,Z2852,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z88,Z4639,Z88,Z88⟩,⟨Z1191,Z5685,Z1191,Z1191⟩,⟨Z2210,(R Z7148 u108 108),Z2210,Z2210⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z418 65),Z5052,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5781 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u46 Z2455 46),Z7798,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3572⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5356,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1668 1),(R Z6154 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2704 116),Z3860⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5496,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1920 u102 102),Z6759,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4729 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1223,Z1223⟩,⟨Z2250,Z7275,Z2250,Z2250⟩,Z3341⟩,⟨⟨(R Z487 u76 76),(R Z5247 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u93 Z1487 93),Z5817,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2507,Z3644⟩,⟨⟨(R u12 Z777 12),(R (R Z5378 u42 42) u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1741,Z6406,Z1741,Z1741⟩,Z2758,Z3939⟩,⟨⟨Z1056,(R Z5597 u127 127),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z6843 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4553 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z5628,Z1121,Z1121⟩,⟨Z2064,(R Z6913 u108 108),Z2064,Z2064⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5753 u42 42) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7527 u28 28) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3472⟩,⟨⟨(R u12 Z550 12),(R (R Z5275 u42 42) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1562,Z5866,Z1562,Z1562⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3776⟩,⟨⟨(R u84 Z892 84),(R Z5443 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1815,(R (R Z6554 u28 28) u108 108),Z1815,Z1815⟩,Z2831,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4579 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R (R Z5662 u102 102) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2105 u42 42),Z7046,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5014 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5769 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2429,(R Z7741 u28 28),Z2429,Z2429⟩,Z3531⟩,⟨⟨(R u93 Z635 93),(R (R Z5317 u42 42) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6006,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 Z2649 116),Z3827⟩,⟨⟨Z932,(R (R Z5468 u42 42) u106 106),Z932,Z932⟩,⟨(R u116 Z1847 116),(R Z6733 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2864,(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4674,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1202,Z5698,Z1202,Z1202⟩,⟨Z2226,(R (R Z7198 u80 80) u108 108),Z2226,Z2226⟩,Z3317⟩,⟨⟨(R u65 Z427 65),Z5200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1421,Z1421⟩,⟨Z2461,(R Z7814 u108 108),Z2461,Z2461⟩,Z3579⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z6294 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u84 Z2708 84) 116),Z3864⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5502 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z1926 46),(R Z6786 u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u116 Z2923 116),(R Z4427 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z4926 u102 102),Z247,Z247⟩,⟨Z1228,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1228,Z1228⟩,⟨(R u12 Z2260 12),Z7337,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3357⟩,⟨⟨(R Z491 u106 106),Z5256,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5823,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u57 Z2518 57),Z3656⟩,⟨⟨(R u1 Z823 1),Z5388,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),(R Z6434 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2767 u125 125),Z4055⟩,⟨⟨Z1072,(R Z5605 u102 102),Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6849,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2963 121),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4561 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,Z5645,Z1126,Z1126⟩,⟨(R Z2077 u102 102),(R Z6940 u80 80),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4992 u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5757 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7605,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3498⟩,⟨⟨(R u12 Z557 12),Z5286,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1574 u29 29),(R Z5872 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u116 Z2602 116),Z3784⟩,⟨⟨(R u84 Z901 84),Z5451,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z6602,Z1819,Z1819⟩,Z2836,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R (R Z5666 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z7091 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨(R u71 Z363 71),(R (R Z5018 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5773 u42 42) u106 106) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,(R Z7749 u28 28),Z2438,Z2438⟩,Z3547⟩,⟨⟨(R u46 Z659 46),Z5325,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1653 u80 80),Z6070,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u116 Z2695 116),Z3833⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5472 u42 42) u106 106) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 Z1863 116),Z6741,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2875 u127 127),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,Z5703,Z1210,Z1210⟩,⟨(R Z2237 u108 108),(R Z7244 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3323⟩,⟨⟨(R u12 Z443 12),Z5214,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1427,Z5793,Z1427,Z1427⟩,(R u46 Z2469 46),Z3614⟩,⟨⟨(R u71 Z745 71),(R Z5368 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z6334 u80 80) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2713 116),Z3880⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5508 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,(R u57 Z2946 57),Z4449⟩⟩,⟨⟨⟨Z287,Z4935,Z287,Z287⟩,⟨(R u57 Z1244 57),(R Z5726 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2296 46),(R (R Z7407 u80 80) u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3375⟩,⟨⟨(R u12 Z500 12),(R Z5260 u102 102),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5832,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u57 Z2525 57),Z3689⟩,⟨⟨(R u65 Z849 65),Z5394,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z6478 u108 108),Z1765,Z1765⟩,(R u126 Z2800 126),Z4071⟩,⟨⟨Z1082,(R (R Z5610 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6859 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4525 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5615 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z6874 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z303 7),Z4947,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5732 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2334,(R (R Z7448 u28 28) u80 80),Z2334,Z2334⟩,Z3388⟩,⟨⟨(R Z540 u76 76),(R (R Z5268 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1544 126),(R Z5856 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2544 121),Z3742⟩,⟨⟨Z873,(R Z5417 u127 127),Z873,Z873⟩,⟨Z1789,(R Z6518 u108 108),Z1789,Z1789⟩,(R u126 Z2816 126),(R (R Z4082 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4567 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z5652 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u102 102),(R (R Z6997 u28 28) u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z5000,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1328,(R (R Z5762 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2407,(R Z7623 u108 108),Z2407,Z2407⟩,Z3519⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5299,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2634 u52 52),Z3803⟩,⟨⟨(R u84 Z906 84),(R Z5458 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R Z6658 u108 108),Z1827,Z1827⟩,Z2842,Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4627,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1182,Z1182⟩,⟨Z2198,(R Z7129 u28 28),Z2198,Z2198⟩,(R u126 Z3301 126)⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨Z1384,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1384,Z1384⟩,⟨(R Z2452 u127 127),Z7769,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3566⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5352 u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),Z6126,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u116 Z2700 116),Z3854⟩,⟨⟨(R u84 Z948 84),Z5484,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z6754 u28 28),Z1911,Z1911⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4331 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4711,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2247,(R Z7268 u108 108),Z2247,Z2247⟩,Z3335⟩,⟨⟨(R Z465 u42 42),(R (R Z5237 u42 42) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1438 84),Z5812,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z3620⟩,⟨⟨(R u12 Z764 12),(R (R Z5375 u42 42) u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1715,(R Z6386 u108 108),Z1715,Z1715⟩,(R (R Z2744 u54 54) u61 61),Z3885⟩,⟨⟨(R Z1049 u29 29),Z5594,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),(R Z6835 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121),(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4542 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5622,Z1112,Z1112⟩,⟨Z2047,(R Z6886 u80 80),Z2047,Z2047⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z319 71),Z4964,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5743 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7470 u80 80) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3452⟩,⟨⟨Z545,(R (R Z5272 u42 42) u106 106),Z545,Z545⟩,⟨Z1558,(R Z5861 u127 127),Z1558,Z1558⟩,(R u121 Z2551 121),Z3762⟩,⟨⟨(R Z885 u20 20),Z5437,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,(R Z6542 u28 28),Z1808,Z1808⟩,Z2827,Z4107⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4575 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z5659 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z7039,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z339 7),(R Z5010 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1339,(R (R Z5766 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2423,(R Z7714 u108 108),Z2423,Z2423⟩,Z3527⟩,⟨⟨Z629,Z5310,Z629,Z629⟩,⟨Z1614,Z5994,Z1614,Z1614⟩,(R u116 Z2645 116),Z3823⟩,⟨⟨Z910,(R (R Z5465 u42 42) u106 106),Z910,Z910⟩,⟨Z1836,Z6713,Z1836,Z1836⟩,Z2854,Z4265⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,Z5688,Z1196,Z1196⟩,⟨Z2212,(R Z7154 u108 108),Z2212,Z2212⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z421 65),Z5054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1391,Z1391⟩,⟨(R u46 Z2456 46),(R Z7799 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3574⟩,⟨⟨Z705,Z5358,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z6194 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 (R u84 Z2705 84) 116),Z3861⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5497,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1921 u102 102),(R Z6760 u108 108),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u116 Z2910 116),Z4359⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u12 Z2251 12),(R Z7283 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3351⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5248 u42 42) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5819,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨Z782,(R (R Z5379 u42 42) u106 106),Z782,Z782⟩,⟨Z1754,Z6418,Z1754,Z1754⟩,Z2761,Z3963⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2957 121),Z4483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4554 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z5639,Z1123,Z1123⟩,⟨Z2073,Z6920,Z2073,Z2073⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),Z4988,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R (R Z5754 u42 42) u106 106),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7548 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3488⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1563,(R Z5868 u127 127),Z1563,Z1563⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3778⟩,⟨⟨(R u84 Z894 84),(R (R Z5444 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1816,(R Z6558 u28 28),Z1816,Z1816⟩,Z2832,Z4191⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4580 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),(R (R Z5663 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R Z7049 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z5015 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),(R (R Z5770 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2431,(R Z7743 u28 28),Z2431,Z2431⟩,Z3534⟩,⟨⟨(R u93 Z644 93),Z5318,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1633,(R Z6014 u108 108),Z1633,Z1633⟩,Z2665,Z3828⟩,⟨⟨Z935,(R (R Z5469 u42 42) u106 106),Z935,Z935⟩,⟨(R u116 Z1850 116),Z6734,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2872 u127 127),Z4284⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4679,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),Z5699,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2230,(R Z7211 u108 108),Z2230,Z2230⟩,Z3318⟩,⟨⟨(R u65 Z428 65),Z5210,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),(R (R Z5786 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,(R Z7823 u108 108),Z2463,Z2463⟩,Z3610⟩,⟨⟨(R u7 Z723 7),(R Z5364 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z6298 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R u84 Z2710 84) 116),Z3866⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5504,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u46 Z1929 46),(R Z6788 u80 80),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2928,(R (R Z4429 u42 42) u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z4927 u42 42) u106 106),Z268,Z268⟩,⟨Z1232,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z1232,Z1232⟩,⟨(R u12 Z2261 12),Z7342,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3359⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5257 u127 127),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5824,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u57 Z2521 57),Z3663⟩,⟨⟨(R u1 Z825 1),(R Z5389 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),Z6438,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2769 u125 125),Z4058⟩,⟨⟨Z1076,(R (R Z5607 u102 102) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z6852 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u121 Z2964 121) u125 125),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4562 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z5646 u127 127),Z1127,Z1127⟩,⟨(R Z2078 u102 102),(R (R Z6942 u80 80) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z328 71),Z4995,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5758 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z7607,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3500⟩,⟨⟨(R u12 Z559 12),Z5287,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2611,Z3786⟩,⟨⟨(R u84 Z902 84),Z5452,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z6614 u108 108),Z1820,Z1820⟩,Z2837,(R (R Z4213 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),(R (R Z5667 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5019 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),(R (R Z5774 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2440,(R (R Z7750 u28 28) u108 108),Z2440,Z2440⟩,Z3548⟩,⟨⟨(R u46 Z665 46),(R Z5326 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1654,(R Z6086 u108 108),Z1654,Z1654⟩,(R u116 (R u84 Z2696 84) 116),Z3835⟩,⟨⟨(R Z942 u20 20),Z5473,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1866 u108 108),(R Z6744 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2876 u127 127),Z4308⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4694,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1213 84),(R Z5704 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2238 u108 108),(R Z7250 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3325⟩,⟨⟨Z446,Z5216,Z446,Z446⟩,⟨(R u84 Z1429 84),Z5794,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2479 u64 64),Z3615⟩,⟨⟨(R u71 Z746 71),(R Z5371 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,Z3881⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5587 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u46 Z1939 46),Z6810,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2947 57),Z4450⟩⟩,⟨⟨⟨Z290,(R Z4936 u127 127),Z290,Z290⟩,⟨(R u57 Z1245 57),(R Z5727 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2297 46),(R (R Z7413 u28 28) u80 80),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3382⟩,⟨⟨(R u12 Z503 12),(R Z5261 u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5836 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u121 Z2535 121),Z3703⟩,⟨⟨(R u65 Z854 65),(R Z5396 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6490,Z1773,Z1773⟩,(R u126 Z2803 126),Z4074⟩,⟨⟨Z1088,(R (R Z5611 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018,(R (R (R Z4513 u42 42) u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4527 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1105,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1105,Z1105⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R Z5734 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2336,Z2336⟩,Z3390⟩,⟨⟨(R Z541 u76 76),(R (R Z5269 u42 42) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 Z1545 126),Z5857,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2547 121),Z3750⟩,⟨⟨Z881,Z5431,Z881,Z881⟩,⟨Z1791,Z6530,Z1791,Z1791⟩,(R Z2821 u102 102),(R (R Z4083 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4568 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z7000 u28 28),Z2083,Z2083⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1336,(R (R Z5763 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2413,(R (R Z7648 u28 28) u108 108),Z2413,Z2413⟩,Z3521⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5301,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2635 u52 52),Z3805⟩,⟨⟨Z907,(R Z5460 u102 102),Z907,Z907⟩,⟨Z1829,(R Z6674 u108 108),Z1829,Z1829⟩,Z2843,Z4234⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4628,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,Z5673,Z1184,Z1184⟩,⟨Z2202,(R Z7132 u28 28),Z2202,Z2202⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z396 1),(R Z5046 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1385,(R (R Z5779 u42 42) u106 106),Z1385,Z1385⟩,⟨(R Z2453 u127 127),(R Z7772 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3568⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5353 u42 42) u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R Z6130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 (R u84 Z2701 84) 116),Z3858⟩,⟨⟨(R u84 Z952 84),Z5485,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,Z6756,Z1914,Z1914⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4332 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4719 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z7273,Z2248,Z2248⟩,Z3337⟩,⟨⟨Z472,Z5239,Z472,Z472⟩,⟨(R Z1443 u76 76),(R Z5815 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R Z2504 u80 80) u110 110),Z3632⟩,⟨⟨(R u12 Z770 12),(R (R Z5376 u42 42) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,Z6390,Z1724,Z1724⟩,Z2746,Z3886⟩,⟨⟨(R u93 Z1051 93),Z5595,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2953 121),(R (R Z4474 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4543 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,(R Z5624 u127 127),Z1118,Z1118⟩,⟨Z2052,(R Z6891 u28 28),Z2052,Z2052⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),Z4979,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5745 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7479 u80 80) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3454⟩,⟨⟨(R u12 Z547 12),(R (R Z5273 u42 42) u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1559,(R Z5862 u127 127),Z1559,Z1559⟩,Z2556,Z3763⟩,⟨⟨(R Z887 u20 20),Z5439,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1813,(R Z6546 u28 28),Z1813,Z1813⟩,Z2828,Z4111⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4577 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z5660 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z7040,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5012 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1340,Z1340⟩,⟨Z2425,(R Z7733 u28 28),Z2425,Z2425⟩,Z3528⟩,⟨⟨(R u93 Z631 93),(R Z5312 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 Z2646 116),Z3825⟩,⟨⟨Z915,(R (R Z5466 u42 42) u106 106),Z915,Z915⟩,⟨(R Z1839 u52 52),(R Z6727 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2855,(R Z4270 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1197,(R Z5692 u127 127),Z1197,Z1197⟩,⟨Z2213,(R Z7163 u108 108),Z2213,Z2213⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z422 65),Z5196,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5783 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u46 Z2458 46),(R Z7808 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3575⟩,⟨⟨(R u7 Z710 7),Z5360,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2706 116),Z3862⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5498 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1923,(R (R Z6783 u28 28) u80 80),Z1923,Z1923⟩,(R u116 Z2916 116),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1226 84),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2252 12),(R Z7289 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3352⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5251,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5820,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z2512 57),Z3649⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6422,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,Z2764,Z3967⟩,⟨⟨(R u93 Z1064 93),(R Z5599 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1996 7),(R Z6847 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2961 121),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4555 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z5640,Z1124,Z1124⟩,⟨Z2074,Z6924,Z2074,Z2074⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z325 71),(R Z4990 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R (R Z5755 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7585,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3491⟩,⟨⟨(R u12 Z553 12),Z5277,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1571,Z5869,Z1571,Z1571⟩,(R (R Z2585 u54 54) u58 58),Z3780⟩,⟨⟨Z897,Z5449,Z897,Z897⟩,⟨Z1817,(R Z6566 u28 28),Z1817,Z1817⟩,Z2833,Z4195⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4582 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R (R Z5664 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5016 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R Z5771 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,(R (R Z7744 u28 28) u108 108),Z2432,Z2432⟩,Z3545⟩,⟨⟨Z647,Z5319,Z647,Z647⟩,⟨Z1639,Z6018,Z1639,Z1639⟩,(R u116 Z2693 116),Z3829⟩,⟨⟨(R Z938 u20 20),(R (R Z5470 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1854 116),Z6735,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2873 u127 127),Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4681,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5701 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,(R Z7217 u28 28),Z2233,Z2233⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R Z5211 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1424,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1424,Z1424⟩,⟨(R u46 Z2465 46),(R Z7827 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3611⟩,⟨⟨(R u7 Z725 7),(R Z5365 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z6306 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R u84 Z2711 84) 116),Z3868⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5506,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1931,(R (R Z6789 u80 80) u108 108),Z1931,Z1931⟩,(R u57 Z2939 57),(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨Z269,Z4929,Z269,Z269⟩,⟨Z1235,(R Z5721 u102 102),Z1235,Z1235⟩,⟨(R u12 Z2262 12),(R (R Z7358 u28 28) u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3372⟩,⟨⟨Z493,(R (R (R Z5258 u42 42) u102 102) u106 106),Z493,Z493⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5825,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u57 Z2522 57),Z3665⟩,⟨⟨(R u65 Z843 65),Z5391,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6446,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z2770 u125 125),Z4059⟩,⟨⟨Z1077,(R (R Z5608 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6856,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4563 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z5647,Z1128,Z1128⟩,⟨(R Z2079 u102 102),Z6958,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3071⟩,⟨⟨(R u71 Z329 71),Z4997,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1317,(R (R Z5759 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2401,(R Z7608 u108 108),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u12 Z561 12),Z5288,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1581 93),Z5958,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2613,Z3787⟩,⟨⟨(R u84 Z903 84),(R Z5453 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6626,Z1822,Z1822⟩,Z2838,(R (R Z4215 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R (R Z5668 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z7103 u108 108),Z2189,Z2189⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R (R Z5775 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2448 u127 127),(R (R Z7759 u28 28) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3550⟩,⟨⟨(R u46 Z670 46),Z5340,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1655 u80 80),(R Z6110 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u116 Z2697 116),Z3837⟩,⟨⟨(R u84 Z944 84),Z5476,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,(R Z6749 u80 80),Z1871,Z1871⟩,(R Z2877 u127 127),Z4321⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4698,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1215 84),Z5705,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2239 u108 108),(R Z7252 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3326⟩,⟨⟨(R u12 Z452 12),Z5218,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1431 84),Z5799,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2488,Z3616⟩,⟨⟨(R u71 Z748 71),(R (R Z5372 u102 102) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6370,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2740 u54 54) u61 61),Z3882⟩,⟨⟨(R u84 Z1017 84),(R (R Z5588 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z1942 46),Z6811,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4461⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4940,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1250 57),(R Z5728 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2300 46),(R (R Z7419 u80 80) u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3384⟩,⟨⟨Z512,(R Z5263 u102 102),Z512,Z512⟩,⟨(R u126 Z1539 126),Z5840,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z2538 121),Z3706⟩,⟨⟨(R u65 Z856 65),Z5405,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z6494 u28 28),Z1782,Z1782⟩,(R u126 Z2807 126),Z4075⟩,⟨⟨(R Z1097 u30 30),(R (R Z5612 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6865 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3019 57),(R (R (R Z4514 u42 42) u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23724 ok23724)
