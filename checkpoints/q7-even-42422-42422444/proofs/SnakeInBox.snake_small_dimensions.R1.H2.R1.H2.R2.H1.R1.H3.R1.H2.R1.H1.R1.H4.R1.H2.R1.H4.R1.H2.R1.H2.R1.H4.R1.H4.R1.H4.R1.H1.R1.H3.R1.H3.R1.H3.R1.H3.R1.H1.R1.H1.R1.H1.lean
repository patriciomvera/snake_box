import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 137998104870924) (lf 90117) (lf 90117)) (lf 169328347742228) (lf 61030076604459) (lf 1053928082765594652)) (node (node (lf 614411) (lf 16844668960) (lf 614411) (lf 614411)) (lf 12101532535098123534344) (lf 2007269) (lf 15301804132)) (node (node (lf 954848892909928580) (lf 1103492972534120516) (lf 954848892909928580) (lf 954848892909928580)) (lf 122610110881991) (lf 3211553) (lf 1035940071326974024)) (node (node (lf 1335331) (lf 8191020978444014092300) (lf 1335331) (lf 1335331)) (lf 1843297) (lf 3457387) (lf 1008926171352268890))) (node (node (node (lf 1204359) (lf 134700106776596) (lf 1204359) (lf 1204359)) (lf 14161584323) (lf 15906676909) (lf 589876)) (node (node (lf 7526974222789667537028) (lf 134701180649508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 182524098150412) (lf 2056429) (lf 8634058105779951190060)) (node (node (lf 32437539397651) (lf 1103500669518282826) (lf 32437539397651) (lf 32437539397651)) (lf 48934106603593) (lf 3244337) (lf 123153356161096)) (node (node (lf 125355869642914) (lf 1044917583901622294) (lf 125355869642914) (lf 125355869642914)) (lf 15772475619) (lf 3219847) (lf 123153759010912))) (node (node (node (lf 2483134469) (lf 134700240994326) (lf 2483134469) (lf 2483134469)) (lf 117111747289221) (lf 131407411994799) (lf 12483280954)) (node (node (lf 1433735) (lf 1130514568285077542) (lf 1433735) (lf 1433735)) (lf 15101173905) (lf 3219847) (lf 112158239719476)) (node (node (lf 18143888236557) (lf 5682227753418909384712) (lf 18143888236557) (lf 18143888236557)) (lf 52232909840411) (lf 3260743) (lf 1026932873280389196)) (node (node (lf 24741897609229) (lf 891820483057057840) (lf 24741897609229) (lf 24741897609229)) (lf 9003074083391570215076) (lf 94568469331996) (lf 1103473177297993736))) (node (node (node (lf 188423) (lf 1130534358420930582) (lf 188423) (lf 188423)) (lf 127008023044291) (lf 1666396739890462770) (lf 119860995244116)) (node (node (lf 1812127763) (lf 138004682096682) (lf 1812127763) (lf 1812127763)) (lf 14430134419) (lf 3244303) (lf 8456306742)) (node (node (lf 2080595991) (lf 7969885227341442498568) (lf 2080595991) (lf 2080595991)) (lf 14832804045) (lf 3473749) (lf 1053958869091172436)) (node (node (lf 16040452263) (lf 8560262138778398425162) (lf 16040452263) (lf 16040452263)) (lf 9076843046387410583718) (lf 1035913683047727132) (lf 1103509461182251016)))) (node (node (node (node (lf 286727) (lf 1103490769752735756) (lf 286727) (lf 286727)) (lf 1414162721943142426) (lf 9224444023324234498250) (lf 11543150636)) (node (node (lf 1155085) (lf 138001997414432) (lf 1155085) (lf 1155085)) (lf 99739700883462732043010058) (lf 8121147479) (lf 15436071014)) (node (node (lf 14429708439) (lf 1103509465208782916) (lf 14429708439) (lf 14429708439)) (lf 118211661586583) (lf 3195173) (lf 1026937269984591944)) (node (node (lf 11208532131) (lf 7305604284502109274124) (lf 11208532131) (lf 11208532131)) (lf 15101321437) (lf 3342703) (lf 1053962168028708954))) (node (node (node (lf 1335435) (lf 1130494775867523092) (lf 1335435) (lf 1335435)) (lf 15235342531) (lf 69826572574827) (lf 16107044916)) (node (node (lf 253969) (lf 1103492970386636836) (lf 253969) (lf 253969)) (lf 130305886871693) (lf 1941725) (lf 1008900882987483180)) (node (node (lf 85232590957989897410068490) (lf 1103509465611436106) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 66526426882121) (lf 3391797) (lf 128651317035080)) (node (node (lf 1368103) (lf 891803990382395424) (lf 1368103) (lf 1368103)) (lf 57731139264581) (lf 1138760) (lf 131949852033136))) (node (node (node (lf 4630814725) (lf 1130494776001740822) (lf 4630814725) (lf 4630814725)) (lf 954875284410613892) (lf 131407344877742) (lf 15033172040)) (node (node (lf 1140957193) (lf 1103509463195516966) (lf 1140957193) (lf 1140957193)) (lf 15034056848) (lf 3416479) (lf 116556688949300)) (node (node (lf 86322065875085) (lf 666607513789169672) (lf 86322065875085) (lf 86322065875085)) (lf 122610379350171) (lf 3490121) (lf 1080976069211586636)) (node (node (lf 15839109284) (lf 1071965570347876400) (lf 15839109284) (lf 15839109284)) (lf 61029942616103) (lf 125354795368476) (lf 134699301601288))) (node (node (node (lf 1237127) (lf 137999044395034) (lf 1237127) (lf 1237127)) (lf 1035945575395639430) (lf 2007251) (lf 14228111444)) (node (node (lf 10403111059) (lf 138001997414448) (lf 10403111059) (lf 10403111059)) (lf 1531270608053633044) (lf 3195157) (lf 116556688949302)) (node (node (lf 1302683) (lf 8560262102494514708488) (lf 1302683) (lf 1302683)) (lf 69825498701915) (lf 3359067) (lf 116556689244244)) (node (lf 11216124826914795126800) (lf 57731273498697) (lf 1035913683047874588) (lf 1103463281961631756)))) (node (node (node (node (lf 548875) (lf 1103500665357533196) (lf 548875) (lf 548875)) (lf 1532063) (lf 16175177963) (lf 119858310889516)) (node (node (lf 81000834017446539126980612) (lf 138003608223776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1053954476615417994) (lf 8523800631) (lf 16107159664)) (node (node (lf 1237129) (lf 1130514570432561222) (lf 1237129) (lf 1237129)) (lf 9076798002144061571270) (lf 3260711) (lf 1008923970718318664)) (node (node (lf 15235080355) (lf 8560172032700990390284) (lf 15235080355) (lf 15235080355)) (lf 1859683) (lf 3506547) (lf 1026943868396666976))) (node (node (node (lf 1597603) (lf 1103500665894404116) (lf 1597603) (lf 1597603)) (lf 46734412161093) (lf 69826438324327) (lf 16107044918)) (node (node (lf 647215) (lf 1130525563267301412) (lf 647215) (lf 647215)) (lf 8707854107422429315212) (lf 1040497) (lf 94566456688684)) (node (node (lf 120409073885339) (lf 1130525566756962392) (lf 120409073885339) (lf 120409073885339)) (lf 66526963769417) (lf 3408183) (lf 8265096220299510841420)) (node (node (lf 126455045701766) (lf 7969876235535350530084) (lf 126455045701766) (lf 126455045701766)) (lf 1603336999258325028) (lf 1138808) (lf 1103464381204840456))) (node (node (node (lf 13221568645) (lf 1103489670912180246) (lf 13221568645) (lf 13221568645)) (lf 1630279) (lf 16175177961) (lf 983112)) (node (node (lf 3288473609) (lf 16844718122) (lf 3288473609) (lf 3288473609)) (lf 6107603027) (lf 3260681) (lf 123153356161076)) (node (node (lf 120956816408724) (lf 891787497707929608) (lf 120956816408724) (lf 120956816408724)) (lf 9224371956933029675162) (lf 3260747) (lf 963886876543598676)) (node (node (lf 1433647) (lf 8560181070686570725444) (lf 1433647) (lf 1433647)) (lf 131407277777095) (lf 774704902646890524) (lf 1103490769484300296))) (node (node (node (lf 1188959098322862084) (lf 1130512368456482842) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 57730333745223) (lf 2023635) (lf 128657491050586)) (node (node (lf 1220629) (lf 134705073340464) (lf 1220629) (lf 1220629)) (lf 9003002018649834406084) (lf 3227927) (lf 119855223881782)) (node (node (lf 1826975) (lf 6051198665889813790732) (lf 1826975) (lf 1826975)) (lf 105785658228184424395685918) (lf 3277151) (lf 1008923972329013334)) (node (lf 3959857203) (lf 62129454227529) (lf 918820093944234012) (lf 1130488178260787212)))) (node (node (node (node (lf 1138821) (lf 1130531059214909452) (lf 1138821) (lf 1138821)) (lf 5033730115) (lf 16175177957) (lf 128654404042796)) (node (node (lf 112710479093893) (lf 138004682096672) (lf 112710479093893) (lf 112710479093893)) (lf 1679437) (lf 1693419988264484952) (lf 94566456148012)) (node (node (lf 1777813) (lf 1103509465343000646) (lf 1777813) (lf 1777813)) (lf 9076798002144061472918) (lf 3195179) (lf 119854821228616)) (node (node (lf 10773348923200854310916) (lf 882786895388737556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15504023779) (lf 3449251) (lf 1053965466160939104))) (node (node (node (lf 1409359877) (lf 1130531059751780372) (lf 1409359877) (lf 1409359877)) (lf 117111747289283) (lf 110620845065368920025317422) (lf 126456320278586)) (node (node (lf 1433745) (lf 137999849750566) (lf 1433745) (lf 1433745)) (lf 6375989319) (lf 925793) (lf 117653516124212)) (node (node (lf 8043618171440365453450) (lf 1103512765488545886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15101272279) (lf 3350935) (lf 981896877006602316)) (node (node (lf 90068884532267569981440010) (lf 8191246172719034187814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 130307497435301) (lf 981879282806915079) (lf 134699301470216))) (node (node (node (lf 11074183301) (lf 1103503964563554326) (lf 11074183301) (lf 11074183301)) (lf 98531217785703672605851654) (lf 974899) (lf 131955086458956)) (node (node (lf 1187977) (lf 138002265882666) (lf 1187977) (lf 1187977)) (lf 14295916739) (lf 3195149) (lf 131949449314356)) (node (node (lf 1302559) (lf 7305793433487435923464) (lf 1302559) (lf 1302559)) (lf 14832853197) (lf 3490125) (lf 8634085149367948017748)) (node (node (lf 3154468903) (lf 8781560015069509140550) (lf 3154468903) (lf 3154468903)) (lf 131407143526599) (lf 85769960456220) (lf 1103500665089097736))) (node (node (node (lf 79174032212100) (lf 1130531060154433562) (lf 79174032212100) (lf 79174032212100)) (lf 48933166948361) (lf 1859795) (lf 15033368672)) (node (node (lf 14295408787) (lf 134706147213360) (lf 14295408787) (lf 14295408787)) (lf 1761367) (lf 3244315) (lf 131949449314358)) (node (node (lf 1297089471455674396) (lf 7231790286609372577804) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 123160269373654) (lf 3457381) (lf 1080981566367072342)) (node (lf 102266595197074) (lf 15638249700) (lf 981870488727535644) (lf 1130493675819008012))))) (node (node (node (node (node (lf 155653) (lf 134699570036748) (lf 155653) (lf 155653)) (lf 1396180759362289702) (lf 1630363545429098570) (lf 1053928083168247836)) (node (node (lf 1155211) (lf 16442064928) (lf 1155211) (lf 1155211)) (lf 1663051) (lf 2007253) (lf 15301853284)) (node (node (lf 1237015) (lf 1103500669115629636) (lf 1237015) (lf 1237015)) (lf 122610110881943) (lf 3244321) (lf 112158239719496)) (node (node (lf 2617548835) (lf 8559955859918876213260) (lf 2617548835) (lf 2617548835)) (lf 53332690018337) (lf 3506539) (lf 1008926171754922074))) (node (node (node (lf 1335431) (lf 137998641659924) (lf 1335431) (lf 1335431)) (lf 15235326147) (lf 15906480301) (lf 13690830900)) (node (node (lf 7527046280383705464964) (lf 137999715532836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 13758980293) (lf 2056413) (lf 981879284820557868)) (node (node (lf 50031738724379) (lf 1130522267282505802) (lf 50031738724379) (lf 50031738724379)) (lf 66526426882133) (lf 3260721) (lf 123153758814280)) (node (node (lf 125355399856260) (lf 882790193923620890) (lf 125355399856260) (lf 125355399856260)) (lf 15772442819) (lf 3416479) (lf 1080992561483350122))) (node (node (node (lf 4630618117) (lf 137998775877654) (lf 4630618117) (lf 4630618117)) (lf 125907840311429) (lf 131957436268774) (lf 13690830920)) (node (node (lf 1433759) (lf 1103500667102363686) (lf 1433759) (lf 1433759)) (lf 16174915729) (lf 3252619) (lf 112158642372660)) (node (node (lf 15944730714125) (lf 630578716770140168) (lf 15944730714125) (lf 15944730714125)) (lf 1558297154224275530) (lf 3293511) (lf 1035940072937799756)) (node (node (lf 26941055082509) (lf 1044942872669356080) (lf 26941055082509) (lf 26941055082509)) (lf 9003074085041038983332) (lf 10469408796) (lf 1130494775062216712))) (node (node (node (lf 319495) (lf 134700509429786) (lf 319495) (lf 319495)) (lf 117661100425350) (lf 2023669) (lf 123159530176596)) (node (node (lf 10403094675) (lf 134703328297008) (lf 10403094675) (lf 10403094675)) (lf 48933972254741) (lf 3260687) (lf 112158239719478)) (node (node (lf 6375596059) (lf 8191246156226359771144) (lf 6375596059) (lf 6375596059)) (lf 14832803997) (lf 3490133) (lf 1053958869493825620)) (node (node (lf 1958063) (lf 8781695132953935151192) (lf 1958063) (lf 1958063)) (lf 9076870067985174806694) (lf 85769960472604) (lf 1130531058946473992)))) (node (node (node (node (lf 548871) (lf 1130512367516958732) (lf 548871) (lf 548871)) (lf 12550824091) (lf 1126030764565946594) (lf 11543314476)) (node (node (lf 42334217805837) (lf 138002265882656) (lf 42334217805837) (lf 42334217805837)) (lf 99740291179273090748661770) (lf 8121147447) (lf 15704457322)) (node (node (lf 963857191810515078) (lf 1130531062973005892) (lf 963857191810515078) (lf 963857191810515078)) (lf 135804653068487) (lf 3162407) (lf 1053958868151468104)) (node (node (lf 12013838499) (lf 882782497342226444) (lf 12013838499) (lf 12013838499)) (lf 15101321433) (lf 3482023) (lf 1080983765390327898))) (node (node (node (lf 1597579) (lf 137998641741844) (lf 1597579) (lf 1597579)) (lf 14161633475) (lf 62129856929871) (lf 983092)) (node (node (lf 647185) (lf 1130514568150859812) (lf 647185) (lf 647185)) (lf 15906480325) (lf 137455329968348) (lf 1053936879261270060)) (node (node (lf 102815008792731) (lf 1130531063375659082) (lf 102815008792731) (lf 102815008792731)) (lf 53332287332425) (lf 3473717) (lf 131949449314376)) (node (node (lf 10847144907794593103878) (lf 108856349163552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 57731139018789) (lf 15435874315) (lf 1130480481410842632))) (node (node (node (lf 9463472261) (lf 137998775959574) (lf 9463472261) (lf 9463472261)) (lf 1026937276495052932) (lf 1974385) (lf 15301640264)) (node (node (lf 2214731789) (lf 1130531060959739942) (lf 2214731789) (lf 2214731789)) (lf 16107798672) (lf 3178761) (lf 117655797940276)) (node (node (lf 121506572230797) (lf 7305577260705321746440) (lf 121506572230797) (lf 121506572230797)) (lf 122610245066907) (lf 3162443) (lf 112158642733132)) (node (node (lf 15839109260) (lf 7453376426261984362564) (lf 15839109260) (lf 15839109260)) (lf 57731273252903) (lf 131951865233436) (lf 137997836484616))) (node (node (node (lf 1368199) (lf 137999044444186) (lf 1368199) (lf 1368199)) (lf 48933166964805) (lf 2007219) (lf 14362280022)) (node (node (lf 12013723795) (lf 134703730999344) (lf 12013723795) (lf 12013723795)) (lf 1531272257522401300) (lf 3227925) (lf 1008923970718318646)) (node (node (lf 14966579355) (lf 5534689831825006821388) (lf 14966579355) (lf 14966579355)) (lf 69825498701911) (lf 3440987) (lf 8412697199984778100822)) (node (lf 1369155862660497424) (lf 62129454243913) (lf 1053928081825792028) (lf 1130484879725854732)))) (node (node (node (node (lf 286739) (lf 1103503963892465676) (lf 286739) (lf 286739)) (lf 12483674270) (lf 15906726117) (lf 123156845821996)) (node (node (lf 95118293082253) (lf 134705744511008) (lf 95118293082253) (lf 95118293082253)) (lf 1053962173263995018) (lf 7986667575) (lf 1032312)) (node (node (lf 14563860617) (lf 1103500669249847366) (lf 14563860617) (lf 14563860617)) (lf 8191327264458147414166) (lf 3309863) (lf 1053959967663112264)) (node (node (lf 1351717) (lf 7453376395475658784780) (lf 1351717) (lf 1351717)) (lf 6913040483) (lf 3252619) (lf 1026943868799320160))) (node (node (node (lf 7158066364012550996100) (lf 1130522263658627092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 55530505183301) (lf 61030076833871) (lf 983094)) (node (node (lf 81605370723245044590002182) (lf 1103509463061299236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5302214727) (lf 1040481) (lf 8053506100)) (node (node (lf 6862900449933387776138) (lf 1103509466550960216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12691792317210438565960) (lf 3359035) (lf 954875279242330188)) (node (node (lf 58827831877675) (lf 8560172045895129923620) (lf 58827831877675) (lf 58827831877675)) (lf 1603338648727093284) (lf 1106046) (lf 1130485978969063432))) (node (node (node (lf 10000375941) (lf 1130511268676403222) (lf 10000375941) (lf 10000375941)) (lf 56630151028807) (lf 132507124990184) (lf 1032264)) (node (node (lf 3288604689) (lf 134703328297002) (lf 3288604689) (lf 3288604689)) (lf 6107619411) (lf 3293449) (lf 123153758814260)) (node (node (lf 120956816408716) (lf 7231862342004387381256) (lf 120956816408716) (lf 120956816408716)) (lf 9224362949183415074970) (lf 3293515) (lf 963886876946251860)) (node (node (lf 3288719403) (lf 8781541999571487998020) (lf 3288719403) (lf 3288719403)) (lf 131407277777063) (lf 8043555121041219354652) (lf 1130512367248523272))) (node (node (node (lf 9740205138888510980100) (lf 1130514567479771162) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 48933166964745) (lf 2056419) (lf 14630715482)) (node (node (lf 46732801187861) (lf 138003608223792) (lf 46732801187861) (lf 46732801187861)) (lf 9003002018649834406036) (lf 3277079) (lf 123153356161078)) (node (node (lf 53328528777233) (lf 6124985642184786214924) (lf 53328528777233) (lf 53328528777233)) (lf 123710025195735) (lf 3318163) (lf 1008923972731666518)) (node (lf 3959873587) (lf 66527500738633) (lf 918820094346887196) (lf 134699569905676)))) (node (node (node (node (lf 1204357) (lf 1130534357749841932) (lf 1204357) (lf 1204357)) (lf 5033746499) (lf 16175177933) (lf 131952938975276)) (node (node (lf 112711552835717) (lf 1130494776941264932) (lf 112711552835717) (lf 112711552835717)) (lf 42336231399437) (lf 2056427) (lf 94566053642284)) (node (node (lf 1777801) (lf 1130531063107223622) (lf 1777801) (lf 1777801)) (lf 9076798001593970114710) (lf 3326251) (lf 119855223881800)) (node (node (lf 125905692565667) (lf 891794094777696276) (lf 125905692565667) (lf 125905692565667)) (lf 15772459235) (lf 3506553) (lf 1053965466563592288))) (node (node (node (lf 2483101701) (lf 1103512760522489876) (lf 2483101701) (lf 2483101701)) (lf 125907840311491) (lf 132507192090855) (lf 128655343566906)) (node (node (lf 1302667) (lf 1103489671985922086) (lf 1302667) (lf 1302667)) (lf 7449731143) (lf 3162371) (lf 123151745351732)) (node (node (lf 8043618172539877081226) (lf 1130534363252768862) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15101272277) (lf 3547567) (lf 8412724216084984234060)) (node (node (lf 1417261) (lf 8781541983078813581350) (lf 1417261) (lf 1417261)) (lf 9003074085041039229124) (lf 119855828107354) (lf 137997836353544))) (node (node (node (lf 13221666949) (lf 1130525562327777302) (lf 13221666949) (lf 13221666949)) (lf 98531217821732469624815622) (lf 811091) (lf 13691191372)) (node (node (lf 1204243) (lf 134704670638122) (lf 1204243) (lf 1204243)) (lf 14295916691) (lf 3244301) (lf 131949851967540)) (node (node (lf 2214846491) (lf 7969876220142187741192) (lf 2214846491) (lf 2214846491)) (lf 14832853149) (lf 3375445) (lf 1008922872817385556)) (node (node (lf 7449468971) (lf 8560262136579375169606) (lf 7449468971) (lf 7449468971)) (lf 135805726941383) (lf 85770363109404) (lf 1130522262853320712))) (node (node (node (lf 106507) (lf 1130534358689366042) (lf 106507) (lf 106507)) (lf 57729259970569) (lf 1859763) (lf 15033417824)) (node (node (lf 10537312389) (lf 138004682096688) (lf 10537312389) (lf 10537312389)) (lf 52232775720983) (lf 3277083) (lf 131949851967542)) (node (node (lf 10625756950164884652048) (lf 7305577262904345001996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 123160269373598) (lf 3506533) (lf 1080981566769725526)) (node (lf 169328347856932) (lf 16108036326) (lf 981870489130188828) (lf 1103473177566429196))))) (node (node (node (node (node (lf 286725) (lf 137998104920076) (lf 286725) (lf 286725)) (lf 1531963) (lf 13355938164155175485482) (lf 1080949680932519964)) (node (node (lf 1269899) (lf 16844718112) (lf 1269899) (lf 1269899)) (lf 58829979623499) (lf 8523817079) (lf 131956831289446)) (node (node (lf 10256777031044682629126) (lf 1103503967650562116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 119311441649815) (lf 3277089) (lf 963886874261880904)) (node (node (lf 2885984291) (lf 8781316788803793485836) (lf 2885984291) (lf 2885984291)) (lf 6510338081) (lf 3285391) (lf 1026940570264436826))) (node (node (node (lf 1597575) (lf 1103472078591655956) (lf 1597575) (lf 1597575)) (lf 13624729795) (lf 8855504637150434525356) (lf 14630469684)) (node (node (lf 7527046286980976582794) (lf 1103489671851704356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 13758980237) (lf 2007277) (lf 981879285223211052)) (node (node (lf 50031738740763) (lf 1103503968053215306) (lf 50031738740763) (lf 50031738740763)) (lf 53332287348809) (lf 3309873) (lf 125352379449416)) (node (node (lf 1026915284114751620) (lf 891797393312579610) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15772442787) (lf 3383707) (lf 1080992561886003306))) (node (node (node (lf 2483200005) (lf 1103472078725873686) (lf 2483200005) (lf 2483200005)) (lf 125908377182341) (lf 131957436268718) (lf 14227767368)) (node (node (lf 783713206245867654) (lf 1130522264866586662) (lf 783713206245867654) (lf 783713206245867654)) (lf 16175079569) (lf 3285391) (lf 1008922871206674484)) (node (node (lf 18143888187405) (lf 7305541231908302716936) (lf 18143888187405) (lf 18143888187405)) (lf 1558297154224275482) (lf 3342663) (lf 1053954471044661324)) (node (node (lf 130303739076749) (lf 909835981346619440) (lf 130303739076749) (lf 130303739076749)) (lf 1892455) (lf 10469425180) (lf 134699301552136))) (node (node (node (lf 581639) (lf 137999044313114) (lf 581639) (lf 581639)) (lf 126457193447558) (lf 2056437) (lf 125358553464916)) (node (node (lf 12013707411) (lf 138001863180336) (lf 12013707411) (lf 12013707411)) (lf 1531272257522516036) (lf 3293455) (lf 112158642372662)) (node (node (lf 6375596055) (lf 8560181037701221892104) (lf 6375596055) (lf 6375596055)) (lf 14832738461) (lf 3539285) (lf 1080980466855444564)) (node (lf 1369121227842879504) (lf 1908841) (lf 85770363125788) (lf 1103512759717183496)))) (node (node (node (node (lf 155659) (lf 1103492968776024076) (lf 155659) (lf 155659)) (lf 137451504287898) (lf 1126029664987136202) (lf 116559775957036)) (node (node (lf 80999653353768227677749252) (lf 134704670638112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 99740291233317385855918090) (lf 8523800679) (lf 15704506474)) (node (node (lf 10134659209) (lf 1103512763743715396) (lf 10134659209) (lf 10134659209)) (lf 122609976533143) (lf 3211559) (lf 116556286296136)) (node (node (lf 15235063971) (lf 891789696731185164) (lf 15235063971) (lf 15235063971)) (lf 15101305049) (lf 3359091) (lf 1080983765792981082))) (node (node (node (lf 1335443) (lf 134700106907668) (lf 1335443) (lf 1335443)) (lf 15235375299) (lf 69826572574823) (lf 1032244)) (node (node (lf 385055) (lf 1103500666968145956) (lf 385055) (lf 385055)) (lf 13758931085) (lf 8523735135) (lf 1080958476622889004)) (node (node (lf 120407194837147) (lf 1130534361910591562) (lf 120407194837147) (lf 120407194837147)) (lf 66526963769429) (lf 3506485) (lf 131949851967560)) (node (node (lf 95668720124038) (lf 891820483057057824) (lf 95668720124038) (lf 95668720124038)) (lf 1603338648727339076) (lf 1106040) (lf 1103463281693196296))) (node (node (node (lf 10000343173) (lf 134700241125398) (lf 10000343173) (lf 10000343173)) (lf 8412670172895966150788) (lf 62129856913457) (lf 15435874376)) (node (node (lf 3288473613) (lf 1130534359494672422) (lf 3288473613) (lf 3288473613)) (lf 16107962512) (lf 3211529) (lf 119854821228596)) (node (node (lf 121506572181645) (lf 693629111553441800) (lf 121506572181645) (lf 121506572181645)) (lf 122610245001371) (lf 3195211) (lf 8265105231896812109908)) (node (node (lf 129753983254668) (lf 7969885260326791331908) (lf 129753983254668) (lf 129753983254668)) (lf 61029808136231) (lf 10469965852) (lf 1103489669972656136))) (node (node (node (lf 1630343) (lf 1103489671180615706) (lf 1630343) (lf 1630343)) (lf 57729259987013) (lf 2056439) (lf 14362329174)) (node (node (lf 14161207443) (lf 138002265882672) (lf 14161207443) (lf 14161207443)) (lf 117112149942421) (lf 3162391) (lf 117655797940278)) (node (node (lf 1302679) (lf 5682263784414951669772) (lf 1302679) (lf 1302679)) (lf 69825364451415) (lf 3473755) (lf 981902374564741206)) (node (lf 1466419) (lf 66527500755017) (lf 85769960620060) (lf 1103464381473275916)))) (node (node (node (node (lf 548899) (lf 1130525561656688652) (lf 548899) (lf 548899)) (lf 1597507) (lf 15906726093) (lf 125355869110316)) (node (node (lf 112710479126669) (lf 138004279394336) (lf 112710479126669) (lf 112710479126669)) (lf 8634058123378647646346) (lf 16577781975) (lf 94566053478444)) (node (node (lf 1777815) (lf 1103503967784779846) (lf 1777815) (lf 1777815)) (lf 9076798002144061571222) (lf 3326247) (lf 117655797940296)) (node (node (lf 55528894341157) (lf 7231817312605183361044) (lf 55528894341157) (lf 55528894341157)) (lf 7181475939) (lf 3375481) (lf 1035951067651424352))) (node (node (node (lf 1089541) (lf 1130525562193559572) (lf 1089541) (lf 1089541)) (lf 55531042054213) (lf 69826438324303) (lf 1032246)) (node (node (lf 1187979) (lf 1130534359360454692) (lf 1187979) (lf 1187979)) (lf 6375989323) (lf 991345) (lf 8456159284)) (node (node (lf 8043492070650799079562) (lf 1103512765085892696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 123709622509781) (lf 3391803) (lf 954875279644983372)) (node (node (lf 90067113590792198824411146) (lf 891803990382477350) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 128108474425509) (lf 1032203) (lf 1103466580228128776))) (node (node (node (lf 11074117765) (lf 1130512368188047382) (lf 11074117765) (lf 11074117765)) (lf 56630687899719) (lf 974947) (lf 116561923440716)) (node (node (lf 9731940489) (lf 138001863180330) (lf 9731940489) (lf 9731940489)) (lf 14430150867) (lf 3326217) (lf 128650914381876)) (node (node (lf 990878240020267148) (lf 74770012258312) (lf 990878240020267148) (lf 990878240020267148)) (lf 15101305051) (lf 3342667) (lf 981901275053113428)) (node (node (lf 3288719399) (lf 8560262135479863541828) (lf 3288719399) (lf 3288719399)) (lf 135805324288199) (lf 774704905868115996) (lf 1103492968507588616))) (node (node (node (lf 9740205138888510980100) (lf 1130522264061280282) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 57729259986953) (lf 2056403) (lf 14630764634)) (node (node (lf 46732801122309) (lf 134705744511024) (lf 46732801122309) (lf 46732801122309)) (lf 9003002017000365523092) (lf 3293463) (lf 123153758814262)) (node (node (lf 1297054836638056464) (lf 666609713483513868) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 123710025195679) (lf 3514795) (lf 1026938371241181270)) (node (lf 12550824099) (lf 66528037642313) (lf 954848890963263516) (lf 137998104789004)))) (node (node (node (node (lf 1335429) (lf 1103464382010146836) (lf 1335429) (lf 1335429)) (lf 13356277955) (lf 16175177901) (lf 11543707692)) (node (node (lf 112711552966797) (lf 134701180600356) (lf 112711552966797) (lf 112711552966797)) (lf 182524098199620) (lf 2056411) (lf 954857687056285740)) (node (node (lf 118757323341960) (lf 1103512763877933126) (lf 118757323341960) (lf 118757323341960)) (lf 1777753) (lf 3178801) (lf 1026943867054456904)) (node (node (lf 125905692565637) (lf 7231862348601457147924) (lf 125905692565637) (lf 125905692565637)) (lf 15369789635) (lf 3539321) (lf 1080987063925211232))) (node (node (node (lf 4630585349) (lf 1130534358286712852) (lf 4630585349) (lf 4630585349)) (lf 125908377182403) (lf 132507192090799) (lf 131953878499386)) (node (node (lf 1433739) (lf 1130511269750145062) (lf 1433739) (lf 1433739)) (lf 7449862223) (lf 3187075) (lf 8053653556)) (node (node (lf 1286173) (lf 1103512766159634536) (lf 1286173) (lf 1286173)) (lf 123159866687700) (lf 3162439) (lf 1008918474770874444)) (node (node (lf 26941055131685) (lf 909834881834975274) (lf 26941055131685) (lf 26941055131685)) (lf 9003074085041039229092) (lf 128650914381831) (lf 1103472077786349576))) (node (node (node (lf 13221798021) (lf 1103509462121775126) (lf 13221798021) (lf 13221798021)) (lf 98531217821735768226848774) (lf 811059) (lf 13691240524)) (node (node (lf 1543675923) (lf 138003608223786) (lf 1543675923) (lf 1543675923)) (lf 14698602707) (lf 3162383) (lf 8456699956)) (node (node (lf 2214846487) (lf 8560172030501967134728) (lf 2214846487) (lf 2214846487)) (lf 15101305045) (lf 3391829) (lf 1008922873220038740)) (node (node (lf 7449468967) (lf 8781650087062056714310) (lf 7449468967) (lf 7449468967)) (lf 131407143297191) (lf 85766739247132) (lf 1103503963624030216))) (node (node (node (lf 221195) (lf 134701180551200) (lf 221195) (lf 221195)) (lf 57730333745161) (lf 1728691) (lf 126459138850916)) (node (node (lf 14295474325) (lf 1103490773510832196) (lf 14295474325) (lf 14295474325)) (lf 48934106488855) (lf 3473693) (lf 1008908579166224442)) (node (node (lf 1297089471455674384) (lf 7453151215494289850380) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 123160269340830) (lf 3539301) (lf 117656200872022)) (node (lf 169328347856916) (lf 16108036324) (lf 1008892086491807772) (lf 1130494775330652172))))) (node (node (node (node (node (lf 548869) (lf 1103489670241091596) (lf 548869) (lf 548869)) (lf 172627285393434) (lf 131407546245347) (lf 85770363666460)) (node (node (lf 1663115) (lf 134703328296992) (lf 1663115) (lf 1663115)) (lf 58829979639883) (lf 8121147495) (lf 15436021862)) (node (node (lf 14429642899) (lf 1130525565414785092) (lf 14429642899) (lf 14429642899)) (lf 122609976631495) (lf 3293473) (lf 1008922871206674504)) (node (node (lf 2886000675) (lf 7231817308207136849932) (lf 2886000675) (lf 2886000675)) (lf 6510288929) (lf 3309935) (lf 1053962167626055770))) (node (node (node (lf 1204363) (lf 1103473178103300116) (lf 1204363) (lf 1204363)) (lf 14161600707) (lf 1957999) (lf 15704342580)) (node (node (lf 7527046286980775231620) (lf 1103490771363348516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 112713566560397) (lf 2007261) (lf 1008900882584829996)) (node (node (lf 85232590831888008332066826) (lf 1130525565817438282) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 66526963769431) (lf 3375413) (lf 128650914381896)) (node (node (lf 125355869642884) (lf 7453376403172240179226) (lf 125355869642884) (lf 125355869642884)) (lf 1876069) (lf 11543085067) (lf 128651317149802))) (node (node (node (lf 4630683653) (lf 1130493676490096662) (lf 4630683653) (lf 4630683653)) (lf 1026937276964839618) (lf 131957436235950) (lf 14362001480)) (node (node (lf 1187857) (lf 1130525563401519142) (lf 1187857) (lf 1187857)) (lf 16107962572) (lf 3318163) (lf 116556286296116)) (node (node (lf 1279038238836817932) (lf 5682263782215928414216) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1558295504352788506) (lf 3408201) (lf 1053954471447314508)) (node (node (lf 11611177100) (lf 999907975236206640) (lf 11611177100) (lf 11611177100)) (lf 61029942616135) (lf 10469572636) (lf 137997836435464))) (node (node (node (lf 1122439) (lf 1130494776270176282) (lf 1122439) (lf 1122439)) (lf 126458200121478) (lf 2007267) (lf 14228062292)) (node (node (lf 14161191059) (lf 134703462531120) (lf 14161191059) (lf 14161191059)) (lf 1531272257522515988) (lf 3326223) (lf 116556286296118)) (node (node (lf 10671579287) (lf 8781541966586139164680) (lf 10671579287) (lf 10671579287)) (lf 53332690034775) (lf 3342681) (lf 1080980467258097748)) (node (lf 11216124826914795126800) (lf 66527500755045) (lf 981870486714122268) (lf 1130534357481406472)))) (node (node (node (node (lf 286731) (lf 1130514566540247052) (lf 286731) (lf 286731)) (lf 1532079) (lf 1126030764498763978) (lf 117659287601196)) (node (node (lf 81000833945388945089052676) (lf 134705073340448) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 981896882577490058) (lf 8523800663) (lf 16107110512)) (node (node (lf 1237141) (lf 1130534361507938372) (lf 1237141) (lf 1237141)) (lf 135804116066455) (lf 3227943) (lf 116556688949320)) (node (node (lf 12013854883) (lf 7231862344203410636812) (lf 12013854883) (lf 12013854883)) (lf 123709958095064) (lf 3424627) (lf 119855224127578))) (node (node (node (lf 1597587) (lf 1103489670777962516) (lf 1597587) (lf 1597587)) (lf 1613893) (lf 62129856897103) (lf 15704342582)) (node (node (lf 647199) (lf 1103503965503078436) (lf 647199) (lf 647199)) (lf 15906480269) (lf 1040505) (lf 1080958477025542188)) (node (node (lf 102814874558611) (lf 1103503968992739416) (lf 102814874558611) (lf 102814874558611)) (lf 66526426865737) (lf 3522869) (lf 8456699976)) (node (node (lf 1035923583015338118) (lf 1044942872669356064) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1603338648727339044) (lf 983051) (lf 1130484879457419272))) (node (node (node (lf 11074084997) (lf 137998776008726) (lf 11074084997) (lf 11074084997)) (lf 1026937276964839556) (lf 16175194345) (lf 16107044936)) (node (node (lf 2214731785) (lf 16442064938) (lf 2214731785) (lf 2214731785)) (lf 5839167571) (lf 3227913) (lf 119855223881780)) (node (node (lf 86321998758028) (lf 7305604282303086018568) (lf 86321998758028) (lf 86321998758028)) (lf 9224371956933029675210) (lf 3244363) (lf 8634040113371674230868)) (node (node (lf 129753983254668) (lf 8191246189211708604484) (lf 129753983254668) (lf 129753983254668)) (lf 128108608643271) (lf 10470015004) (lf 1130511267736879112))) (node (node (node (lf 1122313) (lf 1130511268944838682) (lf 1122313) (lf 1122313)) (lf 40136939708425) (lf 2023651) (lf 126458467762266)) (node (node (lf 14161240211) (lf 134704670638128) (lf 14161240211) (lf 14161240211)) (lf 119311307415701) (lf 3211543) (lf 117656200593462)) (node (node (lf 14966579351) (lf 666609712812425228) (lf 14966579351) (lf 14966579351)) (lf 69825364451359) (lf 3490139) (lf 8412724221582542372950)) (node (lf 3691421747) (lf 66528037642341) (lf 85770363273244) (lf 1103466580496564236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103509461450686476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4765294659) (lf 15906726061) (lf 126455380754476)) (node (node (lf 95118293049477) (lf 134706147213344) (lf 95118293049477) (lf 95118293049477)) (lf 1053962173196812426) (lf 8121147481) (lf 94566053494828)) (node (node (lf 1220745) (lf 1130525565549002822) (lf 1220745) (lf 1220745)) (lf 9076770979996205891734) (lf 3162411) (lf 117656200593480)) (node (node (lf 10773132750418740527108) (lf 7305604288900155785236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7181492323) (lf 3408249) (lf 1035951068054077536))) (node (node (node (lf 872488965) (lf 1103509461987557396) (lf 872488965) (lf 872488965)) (lf 55531042086981) (lf 69826438291535) (lf 119859250413626)) (node (node (lf 1302673) (lf 137999849701414) (lf 1302673) (lf 1302673)) (lf 7449731147) (lf 991329) (lf 116553870278708)) (node (node (lf 8043618172539944263818) (lf 1103509466953613406) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14564384981) (lf 3506491) (lf 963882478497087564)) (node (node (lf 90068884478223274941366282) (lf 7453376409769309945894) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 128108474179749) (lf 1138814) (lf 1130488177992351752))) (node (node (node (lf 13221601413) (lf 1130514567211335702) (lf 13221601413) (lf 13221601413)) (lf 98530627489893313900199942) (lf 974931) (lf 125358016593996)) (node (node (lf 1187981) (lf 138001997414442) (lf 1187981) (lf 1187981)) (lf 14698586323) (lf 3178765) (lf 128651317035060)) (node (node (lf 120956816359564) (lf 891787497708060680) (lf 120956816359564) (lf 120956816359564)) (lf 14832853205) (lf 3457357) (lf 8412724220483030745172)) (node (node (lf 7449485359) (lf 8191264204709729747014) (lf 7449485359) (lf 7449485359)) (lf 128108608413863) (lf 774704906270769180) (lf 1130514566271811592))) (node (node (node (lf 1188989885118226438) (lf 1130525562596212762) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 57730333745221) (lf 2056371) (lf 125359358771296)) (node (node (lf 10182981046450943836164) (lf 138004279394352) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9003002018649834291348) (lf 3195163) (lf 128651317035062)) (node (node (lf 10625756950164884652048) (lf 666609713886167052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 123710025162911) (lf 3391845) (lf 1053959968602800214)) (node (lf 12550824083) (lf 132506789404901) (lf 954848891365916700) (lf 1103472078054785036)))) (node (node (node (node (lf 1597573) (lf 1130488178797658132) (lf 1597573) (lf 1597573)) (lf 13624713411) (lf 15906676941) (lf 11543756844)) (node (node (lf 6346382602072256233604) (lf 137999715483684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1495237412451287052) (lf 2056379) (lf 954857687458938924)) (node (node (lf 1269787) (lf 1130534361642156102) (lf 1269787) (lf 1269787)) (lf 53332287348821) (lf 3211569) (lf 1053965465221333064)) (node (node (lf 94569074278532) (lf 891795194289324054) (lf 94569074278532) (lf 94569074278532)) (lf 15369789603) (lf 3187075) (lf 1080987064327864416))) (node (node (node (lf 1409392645) (lf 1130488178931875862) (lf 1409392645) (lf 1409392645)) (lf 125908377247941) (lf 132507192058031) (lf 12483231802)) (node (node (lf 1302663) (lf 1130512369261789222) (lf 1302663) (lf 1302663)) (lf 16175079629) (lf 3195139) (lf 8456306740)) (node (node (lf 18143888236565) (lf 5460866824533992112136) (lf 18143888236565) (lf 18143888236565)) (lf 1794139) (lf 3227975) (lf 1008918475173527628)) (node (node (lf 26941055131661) (lf 1044953867785797674) (lf 26941055131661) (lf 26941055131661)) (lf 9003056068993060733092) (lf 128651921129578) (lf 1130493675550572552))) (node (node (node (lf 73735) (lf 1103512760656707606) (lf 73735) (lf 73735)) (lf 98531217821735768159698950) (lf 679987) (lf 117661971955796)) (node (node (lf 1812111379) (lf 138004279394346) (lf 1812111379) (lf 1812111379)) (lf 14430134467) (lf 3211535) (lf 102262634922038)) (node (node (lf 6375612447) (lf 7453376393276635529224) (lf 6375612447) (lf 6375612447)) (lf 15101304989) (lf 3424597) (lf 1026937271326900308)) (node (node (lf 1433767) (lf 8781695123058330501190) (lf 1433767) (lf 1433767)) (lf 9076870068535266394278) (lf 918820090991263772) (lf 1130525561388253192))) (node (node (node (lf 352267) (lf 137999849668640) (lf 352267) (lf 352267)) (lf 12101532535098123534404) (lf 9224480056518695862450) (lf 131956697071716)) (node (node (lf 14295408773) (lf 1130512371275055172) (lf 14295408773) (lf 14295408773)) (lf 52232641372183) (lf 3178785) (lf 1008908579568877626)) (node (node (lf 1297089471455658000) (lf 7969660049559096819724) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 122610177982622) (lf 3441003) (lf 8412724223781565628506)) (node (lf 1387137825643986964) (lf 1925227) (lf 1008892086894460956) (lf 134699569987596))))))
set_option maxRecDepth 524288 in
private def p16951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294e0ae816110c9294646083cd122113662d084d889ef127424d886710e60f344fc8870895b12b43c4410d8102137c031816d114623740b1810d1441137e0698880821b05b445188dd0682058c0408063034e06ec26080b3018e034406687c71002043448744c183760204031849f09be138426084c309ee153428781ab0026005450c8213024e0a2405e813d0532022c0528800949f168428c4a4d80c62872525c8c10fae28740688264921f020c025809e821b128c08644c78a16144c25e84c70996150c4874a4989c202ca523c0b309ba138425e84c3099614fc487c90f00e928ae2c9853e943b061c0d54a138106127424d8a2a91471274186837e913f127424d82b70576203e47689f911d1069e04281a68ff301fc0df80cd0011060606d80e1146621a2005c121001606022e9c87113f221ca027c04f13e114c602780788993287405941ad810e03120c0c55103be01ac251849f093a126c10981ad017605640b88169006206040c48153052e1324298888510d6201445188d111e623b40a083410382174a298c061119a227c4078531037a06fc3fc480f83ae222c4078873124e034c0a082bd108d227e2518153093a200444f88691102236446e81c302820d042e944c982da02ec264884a8017077c0358a13001529062c984f0947313c42c984e0943b13940f48525898e1492504ca0910ee059441f4a0982c2058c42d490f800e0962004c1d7093a126c0f28a210a3a00240308065097a212c42a851713f206dc2008856919b01f403f8868916b21a40b0884a9157167c276484780c228e2350c0610076033c317c07101662874265400b801616e60ef853580d606b2298c1db00fe127424d82b708021a840db85190982137c05980d310ca0d0444844c9805a28cc018849d093605c40b68297109e211c41f885710b606f420083410d41002e00581208407127c0d98641086218e20f9c49b0c32187c2188616801700b45198031003a12840ef8083039206a424f849d0936286410980a3013e05640b8816d053204f414b800b109e212c421885b108e20fc42b81d700fe034c15e8341037a16e4510400b8942072424d80610016080c20081f30c5d080e0ed807f11da22ac4458927037a034c15e8a2083e7127c24e849b0802186431d86710d1a07cc24882030a62132429a8207068222c40de88f280172204468886911ba236406981d700fa038415e8341001520f602589f08243048445a84a1039114f60ea80631441048645a81bb11c223ec03f81d3024205640b8816d1276218444c861100c2034c5104121893e048425dc1df0425048652088b511f620f43f380d111c223340c38063141204f448f887b00aa14f404180a103a601fc0dd81e50a3a12f415682a50976145c487892d036a00f410c8121002d20f6504813d123e21ec08b8899027e20f2504ca091131289601c8070941328dc0ef88cd148e1f9c03188fb01a6289447081d300fe1274088817510c213fc50484bd09ba13b405981050c220be41bf893a948f238451b81df119a061c47d81d300fe094a522c50b097a14740f24a438b3e142a520c551116928fe2d084f68aa312840e5453d916a128406b81ca89f7167c29e44c58b42137a005c12709ee13ec26084c509be1544059800b051128f627f8176947705d451ac0b3143a13fa086c10d02a1247e24f849d026f021409b48b591f6238450781bd116a06fc40d80550106247c44c8a350fce28ec09e8a19013d28ee02f80d3144a074c03f8a3702e205b40b4893b10c221ec3088a3981c202cc26e84df09c212f426084c309fe13dc2788177024e0d9c0824a37893e084a51ac0550106128c06a819f013e00b408b8151146705a4501491f941e238403f84a3017202f406181d103be233447d8187037a06fc45a881b00aa027c09e889904a61f9c0cf8117005a280c0a8425381a62894031817509fe140c25e84c309ba142c26780b3035601dc03883c504a600f448f89f3121d28c62768a2f8b3e132a516c50109d316842744a2b854a0a4a504c0db01c22822514c087052d289e26385129447144c05984c709c9069e24f849d144506860d0801d034d28960ac849f093a056c0ae887b10c20214511c0e9027528860f280b3143f147450ec59f09b9286e029809e8c23127424d82b9056a247c4fc892c8c1f127423a846d0c3e18441b683690c1e184c19c83149433127c50bc0b70172084a50ac06b03be284e0c481ac942301ac0ef8189035d283e30e84af0c3d283600f8031033d282e02889f0941321ec501c49f093a14ce042813a8323280c299418f831e064423f45298b4614a20c6c18d0065281e07e8150940b120c16a833706c603f41794a038b4a149a2c7c2c5018915be2c784608abf16642af45378ade15d429b4a018ab615a62d2856893ff0c8416782e493fb006c01782488317062c10649fb844a0a3a4fcc087044a0a5a132c1e70a16167c28e420d893e0832131c06d04ca125413149f78a820f562c284f2879f0f3c1ea847e831b062c0c6847e88e301b4132431980da098a03cc06700f10a3e043828e86270c64238831287130e2425549f58fae0d043ef49ed810e087c4f649f380da087413249f180ce036403c49ef80ce09924f6c2a3051d27ae1b284aa8aef168c2bb49e9850a0d1a4f3c0ef0269279616c82db0065) (ReplayFast.packedGroup 6 0x56402f84f309be246c28e88190566284c49544f38302074c22584cf899e164c29081ea89bf02dc05d805f00ee1fc4038827511fe00d4307880a8303060426f42538302094c26fc17111b9094e25081a90396284c0c0844b03a605c400480c3093611241ee8169119a056402f8917124e0acc2644181801205a406184a3093a128424d8181057a0ad415c84f30c22130c2248a5b07ba244448d8a1313da295c0a981cb11fe05040df827b0ba1060622580090016002452d80c3093611241ee8169119a056402f84df02da056402f806f10960604129853c8a3b237c26fc1d309bd144e4668869030e12b2279c49d09360ad415c85d289cb034444244df8166287c0f5400982da0022217c07d117a1ff401e8141011d0026004842f109512b651181aa885f00240b8885b146a21242178169107e01f40ac80c300be126c0ec84ad10c211241e281ab0a2615cc27284de895b002442481d902e2216c51a8169107e127424d84f310ae0d0420084ac89e705a441f807d02b202ec02f849d093627e414b8855042a087c1e6885304de096429f859309c2137e05980cf108510be0c3884a82eb127424d82b7057628ea004c00902e222440ba842f03b22202217c16910ca01f40ac80c300be126c44280d1085e22642248445078a112c0f585210b26143c50e8880885f221415e84bd110105d643f800982e205d44638a59019e0564061805f08e611b424d88b90012112430488cb07c2094c03b80710fe209f401a8037007222f446287fd10520ab410e82ef0491094e26584cf0b3e164c2768503020a299c0be417582e2033c02f81750a0614142c98585099e13c428784e30a4601c40ac805f0006041417c80bf00be094c46888f303b2287417f83c504ce23a2129c037000a000401a80cf02b2030c02f849b03aa206c0f580b3035604f4225842f088a094a0bac0cf02b2017c0ba813d09be13b4279859f0b0a132c28e84e30a2201c401a8001000a00dc01e881f1037056405b80c30176126c0ea81e503d602cc0d581bb089610bc04f84451035207e05b80bb100a298c47244df82b2033c0ba813d02fa20d40b88169016e02ec02f881f01c2050426f81050a42299c2c988151162133c02a80a100e200f41568906903f21dc1c18a6710ea041406e8119103d20d6067816902b2017c53284cb099e167c2c984ed0a0614840be817509be21ac0ea81e5037a21a226fc13d02e20564070813f0282041453388f3102a20d40ea81e50376137a533c49d06ce0dac33a4a6580be00ec0384a63855a0282530ca1311b1297e1ee84488fe3017c3f84a5d89fe05d252dc0c309360f4c2244a53857a184251dc88b13f2222251ac49d09360ad415c885713f2215227cca4109f1139e273825d0a8b14e42a24a2f895e17ba512ca2502e9286e44d84da93eb0d9c3c941b580fe06d2498c3d704cd05ee51a817a921f002445c48d789ca02ca439c49b0b4721cc346455d8b461572439c4af0d15208e0f881fc840f07c410347a5896a1e923fac1f103f51fc613d803d00e9069e0b381a68c1f0ab405146098936078c22784448baf21a420088728bab27d43db436f824a0dbc43b45a783a6075445b453d80c21f1c46f88d704ea01da232c0e3146506a60d4800903c6128c24d8a3702d205b40b88449088a11940a880fd02320e3c306861d0c1e184c196893088cb169c05b80bb08ca137c29e85d50282183c44845d58c1e21da29ec60f1029137e05b80bb14351196251846508da11d426f809f121e029402b811d05ea0afc19e831b07ba21fc433813f1051137e26f853d0fd604fc3f8453d828a050440f44df904621940a187f48353128c23284750352078c29e811b022e0bcc51b80b702d2054448785a709be033406987f489bf183426f860901e620aa2d3c5d7095e175229ec1a903c6127c1098a5502e205b426f860f11b9137e0f181d500c6126c2248445078a112c1328a1c8353137c0d4853d02b2280c0178085093a069c2d38121093607cc20082970c33222c0ae88568b4f126c30c453d822214620d4c49b0c32137c09081a903e51466529883f02b6210a0f9c1591102056c0ae8869034e212a0d4c1d50352018c24e847308da126c20081f30c3e0f141f1842913f2292a26fc61f024207540d48063093a11cc236849b03e618642d383e3085210d44fc84c909be034c200888a898b06dc05984c50a31145e2cf85168987127424d88d913f2235a25ec06303ae02cc27084c30a1e137425e851d0936287429e83c504061a3421681ea9067164c287443782da10dc0888a54886f069c46684371102069c4348111021e04543e3882b10661fe4512c5031137164c2674437834e226c088810f0f6e10dc40f8a2f0ff1226e088810f022a10dc25e84cb09fe20cc3dd87f9104520ce24e817502fa04fc1c0883306f60e0c41a443780c6075c24d84dd0a1602cc50e8433086e1a323fcc0631449002609081d70016296c3fc889b001205b40d3886710fe056c088810f0f8620a402f813f1475226e03f88b68ff3034c43f4009801622dc005884900c2048452d81d700fe21fc069815d0166137425e84ff14321fe400487fd037606f4041889b00aa027c09e817494b7127424d82b7057623044fc88be94b3036c0708a3310cd295e24e849b010e27e414982a51015295606980d10f75)) (q (ReplayFast.packedGroup 6 0x152228ec58b0b0114662c585568a27162c2bc44bf8b4a12fa287c5390b11142e29c85668a1315cc2c345058b0a15c227bc5850a09005e2d0801689e7168428444618b22118225fc58d08c1005e25f801684d3033c02f8268814f020c05340a38106028a1dec48107790a460438290852b021c14a440b8936102a0d8c06b036106be03581ae85e7120c1794351893a0d42206c49b08190d4e24e8352869f12741a7410b80d2042a050c0830141027e041809e814b020c05243bb89020eea1e1c48107850efe24083be878312041e042f789060bda178c48305e10bd624182f4881f126c207440989361022278c08513cd04d60428134826702140994139810a04e2133c06d04cd13b6112831889cb00243f344e380121f7a270c0090fb5137600487d6898700243e944c180121f3a25ec0090f95110e00487c6886f00243e1443380121efa217c0090f7510ae00487b2885300243d7442780121eaa1d1c0090f6d0a5e00487e28507078c0624269944a01c2101c3a3006507ce06887f88303034c0f2413b897205f2090c06d04d1043629c855481671b8c03ac4af0dc9009600e89f08017138c05940098a1e002424e849b093e002c043813b021a21a4086849b093a002c4fc828310e611cc236860f02420f8c27b82030c2e284c2a8400b8302069c3078121001621cc0f984010c31002e004842709ca01d4012800a80eb109c0438009093a126c24f8075027704ec017829680eb109c24d849d13f2043402f886710e221ac0ea807502420aec1e68512884f143c2728009093e109c0e88212884f109c439805f00de127c2148121086e0aec15b8433085610d426186410366292a214c49d093e060404280090276008448f846503c610a2213c42700fe020446c442790e606043fe81e3086e048402f80b309ba167c2658427080212f446041818012127c304818080eb126c24e89f9021a002402f842f005e087c501886f10d621c44338869007a09bc06880750996167c2858a1d078a0f2c221844f10f110de47688d1080223ea214c0c50946035c0ab4427893a127c04280090276038c41587f9116d0606086818082eb13ec265410d89ca05d408680b10c1e04840058427057610a42794427913e23ea086c175086e183c090800b084e0434214c05f00de1274239846d0936127c31b86750ce210c40d98401085219bc52589f907c50436307800b084e048421b817500fa047c004805f093a11cc236849b116e19d43388431085219bc1f182510986043445a80b30982132225dc06b126110de0ba849d0936183c47d84bb086e234420086708977002c45c88fb093a11cc2368251079a0f8c3374437893a126c40744278a7a04821b7c05f06dd01de02f807686df132c03b42938b42153212bc087052505d62728009093e12ec12b849d06de00241bd838106fe0be408f849b0ba2109c29e838b086e27e44518519121e13840ba851d01c2139c276859f0a45138603e805f01661374270859f0b26132c27885d3097a01c442580030209174e42780e109cd10de2368475117e2224474831702b610da2e8c60f024114fe0598a390209095e12b850f801600240f08a3684af09441b7807d00be11cc236849f0a1e04841f182bb04ae14f429f859309c202cc0ad812510fe0f3431c450f84a2078c239846d0936174a12bc2bb04a21274004837f05f20dec02f8257042a086c2178a510a1e0972217c49d093628a212bc2bb093a00241bf82f906f6017c12b825f04e60f34217453d83ae077445c402583c20092291c4ff02f9143e139838b124510be1c588c486df127424d860f085e0dbc4fc89170a4614f4400893b0012127c28781db057601f402f8187079a12b229ec0c90a79148e21788dc86df10bc1b780cf11210dbe307842f1276249c15b8009093e2374200836f0a1f12ec463436f8c1e10bc49d88dd00fa047c24d849f11e61a3425e836f0c7510be307800b0bae1744291860f0242076c24d849d0bae27e40438a5302c601f402f80b309ba13842cf859309ae202c50989ed05260a5c14c82150a1e0f34217887e9017048445f84bd11d1148e004849f0976183c47088b703ba175c043849d09360a5c10f85228ba3284c2e84805806e02422ebc3410c1e294c0b1807d125a1ff446c81df0bae033c44545d7918212f44764025810e127424d8297004a175c222480182b622422e8c0d101922012287c05f0a7e143c12c826f143a22f2291c34102c601f402f85230986235406480370572174226fc0d105720f2c26f45d184de174405945d7893a126c04385d705251ff60048a368c2306f40d4460f8012127c304c1e30425175e16180c48ba71114224844f07c11746270889b00e914f650988148a472374400834114c1002600484e5819e139228ec861056e215a279c4c3056e2382273c05f0209060643985d710f50026004816902b2030c02f849b030221ac0b681710016213c479844914b6139c07083c511ee23a413a82b905fe04144fb825c89cf126c52f44df84ea017c523418189be0024061849b08920f741e28a5b030205a4466815900be05c44408895111222440e9816d04ea0ae442180b305fe139a26fc00b0011060600480c309360604222800a830300240c0800a84a71374059418184a606040df81bb0012296c061849b08920f742258169119a) (ReplayFast.packedGroup 6 0x280417241918f5606443fa44058afe0e5c2188404833b06741e047a38f4a12c425787a28f4b1e943d3457f8a9215fa4e6c4af096a1b6a4b2c965096212d436e498d8f2612bc3c8498986560cb43924605895e18124b2c6db095e1b6238ac0e302010c7e195832d063e1c524aac75b095e1d722ffc4af0bfd253625786d2918f121424586b48b270cac19686bc85170adc145456d86be15b2048c0cb0b2501060208090802f018c00b48c5918a231a2e1c16b0b85241e0b5890691bb00fc46e42dd86b60b722aac0c90aa904de24e849f02d204da204c413081103be0b580ee89e305ac2784949879a05d24a3c4d109ee0e140bb4943803e0a424a0c1890a6924ee016801b034524c61cd84130779103e207840a898f03440ba40a581ae02920bac175098d24b60b8837a925701640804927846e157a321c35d05e50fd61f883f50d010d2e11b82350c8503be077834a92470834109491f87a211c22e4c0cf00e1170e1a6837a8b8317042e481950b8522e61af88b889f300e40688070825313e4094487f879a21fa48dc36502ad245e0ea862e863711a4231831a92230b441724593807e164a487c1831109241e1a6813491ff0c6c19e48fb87160df247bc15d01a614fa479c19f0781030606080bf146d23b61c68481095516ce2d684af0b6523a61c684aa91cb0bfc08248e184f623f246fc0cf02f923760a288dc802f01fc0c3801691bb032c0474593828a164a46cc3bb11ab11e417a48d183aa07644aa409183860242466c0d103aa094c29f84cb000601c2465c4cb00e109c6138827712b1231e46389cd04fa2742463c27904f6276a462c26f04ea09cc4ea48c1830e12b245fc1d9149922f64b2826b12b922e620e84aa8c231844221459b87160472006c54114560f54524800d0209148e291859a916f0d843e348b592de05744b548b1806e18ba451c0cf099f133c03844eb828a13aa44fc89f134a050c4c6489f828a04fc4c4428984360a22415c1611055226644c8949127e05044a348999132250c0a1894c9133051409f8940912b06541d944eb811e13ac07b4891883610441484175802a00140ba488b88320eea2b8c57103f520163eb880491130d6c255488583aa12b2263c4c7035522060c1887f83ba06aa2a9c0b908910d2e1a585328a13063c29a428b851610e428485528adb054c12c80e30a65149e28e856c8753149c29784bf0b3a0ea424c487b80d606bc01480c4909f127c25543ad872a0eb222bc45708b2213a43cc4a902a6054402980a290ef14e42bd47db877a0eec02e87da90eb108c04e81ca90e70e541d787d78fae15f2438c483095521be11b886b88c221a629e82e490cf10642554865875e2186289852a90b7020c423485783de07f242ac35d066a1f1a2dbc4af0b6d214e1ca83ae9093021c04283571091213e173884b83fa14bc2b2484985ae0d4a423c41d039518661598618817b02ec05e82129087020c042835f02a5195633286550466191241fc189035d20d615b821b079a097a415c0e10a7d1eee04082b504a51cb625a84af0e590b7616e87ba8abf0e541d8450b8abe15fa207c40f082a0a3a26ac50b09a920a61a08288903f1004145481b882a102a40cc0dd01c225b229fc0610a7d20560e98185037a06da407c16701d2042a27ec30104cd051e04582a109fa051a405c365013a055a402c393075d20061af838e8ffb0d7417847f985ba0d423f3c2d705e11f8e20884aa849f08942384247848e007c12747df81ae028a153c057054e1f6e10f82488faf14bc0fd47d386e60e3a3e7c35705ae0bca22dc55d0aee0eb422d82e48f970b5c17a422188f20ef41dd805d044209223e3c2d505e51f0e11f83c08f7f06444114409873610223ddc13106a11ede1cf80328f670e7c1ce80328f5f03f417947ab83e20822350c2d1068d13f628c84fc801f018c2a18a2b144e292400781aa8ce3020415b82528cdf006c0cf463b843a0c6231cc057014118de02c81a28c33086c13a81748c2f12040d1460f807a034413d80728c130e84204425986be055a0bac25902ea01ca278c34b09e1162e028807887b7104c2c54203874a080a1ecc3d907b611fa282c3630955089e114822708fd0dc628283708447088c12445d78a7214b22eac06902da03122e9c481034117464558a3c8423084406245a582e20a0a2d0c05d0491167e0b68069050516661e284708b2705dc047859189b214022c6c1d50792113421c458b87361032275c4eb09b51626208840c8b0f0c341334585806e01c22c0c30d0631114622884aa84cb07541e4844d04ca06aa0c5c18b033d15e60f184468aeb0814109457386c212aa2b8c4bf0a4d15be44d8076813f035c04f456781ae0ab40514563843a092a0f2c4d30a4a0792111c223044211fa0e2c1c5095515660b18846895b018c25644df83aa137a263c065098d155e0ae86a089cf0574273455580f620122a6c0090ba9152e02c819e80e3017c038407380be01ca048c07b012106de03f81b6824f01f4093412980fa04a212dc06504b509660328258811b01ec046428b81020a2a12fc06504bd0976032825c8357018c0d5410580c20412144c08105110a36040828c811f01ec04741b980fe06e22a4c5990add13ae2c984ea84a7167c129453b8b3e152a297c53b0a5d14f62ba85628a7315d42ac45238aea))) (q (q (ReplayFast.packedGroup 6 0xa7e1ca85948257062c1af849f025607b423582a910d212ac14f82af059e1a2c1ca867305a20b741a2886b032a1ac4248869685bb08dc3ce42cf8d821b5435986cd0dba08dc1ca82d1092221aa14fc18b06be1a743b087330d8e06541ca82af0eaa0a1438682330abe0a7c0788570855f04c41628878855304ac235818b06be127c29e82a90eca1e8c0c582dd055e1184168848f046a0eb41a281950d590abe36a86d90d9a0b9435e42a988d607b423e818b06be127c2558765041a1e8c1ca879f0dda1e2c24b84bf0ab60b9c07882af1235083609882a906a504ae0c58771041a16fc09587a2841b199c249820d0e42196a106c66709260b3c0c582dd0ad61dc42dd878b02570b14106812b041e031229ec42509550b761b982dc8927062c24982bf0f45124e362818b09260afc23082d1091e08d41d683450d5a065436c449383160afc3b2448f8e5e12c439544618f161e3a1a2c79712210b9616883ac859f14f424986c508c21ddc3a287a70f0e0b3c11b836d05ca156c2b48711068911860c5835f072a15ac2308721046e1a8c3b685490d99118639c87370d82125c1b6848f08c21b8a2b5c78f0e421d2a249c53d0ea21d843998395041a047c0988755092e27a42b586e709261b1a2a4c2cf032a152229ec18b057e1e8c3cf87a9092e14f425887788a7b0e540c5835f091e0db43b284b112ca1be4230c49303de15ac23083450a7a047c2bf82e68f531b143c5c4b10f151e7e3be87690f520b3c1d6872e8ddb123c24886ec875b08d41f883ac8f3b08d4381449785a20b4c3a842c1858203120c5c4970316249c4c645718112055a24bc9ed0f5615c4493849703da276c25787f50d52296c0ca873f0dd61c1e11987228dd71e740fd457193b61eac493849708d607b425789550f3e1aa4434819514761cfa2afc1951406157a24bc9ed092e28143d584af124e1aa44ed81950f560e5449386c50dd612bc3b987070dea0b4c2b847d78fae0eba24bc9ed0f56276c4938395146e1b1425789550e0e125c35482d1032a15c437a4a37872a1eac4ed89270d8a12bc4aa870705a21bd42cac48b0b29249e25b87ab8cf212cc349453b846e249c3d5891089af14ec26b459583de12fc43583a90b2a07ec1d584988ae307bc2b8486988362942433c1950c3d1e9629e89108f3b21842af47978f56157a2a4c869124d026604c891a892707bc249854885530aa40a9475b832a21ca350c10f02a1149e35084038a4e100a3a6c19514791c8614282370f4a1c4608f820c844f089c09047078f0612bc53046f386f60c52362c13104191aee1428a348317062c25c835b093e219a2bfc0f102a115961cc83be858f10644e8422188320f0a0c5c9db14d21b140c584b714c2088416884b3096e27b4397832b046229bc35d82e4844312dc511418b8d8a29a416385650de60c943c0879903de1cf4142872104621e8424884b10f3a10640c581f70afe295c4e883f7092a01741108a71033d15fe3ca857f14a5062e20c828505ca1e942b0811f0a3a294c52b89d100ba062a2b2c4af0f060b4425789ed0dea1c8c2c9879f03de122c19789110832156c2b284bf0a5e0e5c0fd8a370f2d1b161638954853b0b44142832b04620b9414e86bb8a32158235bc01d006209222c9c73f04621c8a193c75d06621c3a192c78105a21d6a18fc31f0d7a1b4419586c6863f0c7c2c983310d6d0c7e35d832f0d8902d605a82cc83ef0c9418f832703ed0c96383871106491c1e3a6875b06521c1a388c323065e1c423b8c08504190c9639083210ee107de3a883250e1907d60fa81f700650556042808302a928b651482b08aff0e5c2bf46eb8912122c375417781ee28b40bb48678902219a539c23f13a929c6240849f03ea0e7c23f42c78902127c1b184ab083229a41634a6f8e9629b6142829c94d703f40ab43e186320f82534c481083e2942116c22d0775299e242848b0ded1f5e22c87d694c71074427453786d214da309c1950c2529863c084b30f1d297e1b683690ee1296e241841b06c2213a3b7c36d0edd296625785da928710644a14a5788320e641fb83ba8bff17fc2af4a538f4228d43ca48f3883223ca1d6c3ad10d321a42bd4a51893e27aa4edc94d13b5293602e824a88b708dc22d4a4b857e095a523c2ff1301212e42582ea8f6f1b0c25786c084870f0c1de82430f6d28f60f781fa8bff218410045fd8902213a1d8c5ff0bf90a7e14f8877076128ee3eb892694731ac425986a6946f064c4e848f38062007c4794a35872e10c4201494d896e2532512c4af0ec5180e25786028bff12dc2ff41ff83de07fa511c73d09661d2a108c20f0421287e29c829e9287250c148803111e708b410f88f2943b01540504a0390c207fa500c05501ae02824aac95513ef12cc25b876893db279c3d384b30f31279e25b8607895e19ea2fec607096617f24edc6dd09661b424eac21f052127461cc83f707791dae11282908cfb0fb433e4767892a0f8a29bc36b0ed5082629b82088ecb1d9c25884af0ec91d9e3b384b50ed112e625c87f58f3e12c4257879c8f3f12e43cf84b50f4112e625984b9096e1ea2246c01f034510161cb848d08091eae29e857a8e3f0ce41884705865a0cbc38f445f88f211bc188416782ce03a409a41fd8b2e14a42ae81fd08be0b9a193c32706621c123d2c2d10d42) (ReplayFast.packedGroup 6 0x11a4332831700d2129c0aa83e50902192c14f83e70d5a1932332c4a70c920e3c0ab830d0cc916b624086810b5a1a1c1f486508b5b0c74322862b01e617342d685b107ca03c4240865107ea1a3c356c4a702ae20f408e8109094a035c062843f08a5199641e811c8c8b120424186650cce0fcc322465f8906197a282c4830a09029e18084ec80a7014c05346ab86c208fc17846a784fe151c48840c1894203020f2c1e514c905de241849d06ae12aa051c0dd02ba05da025c04b0145053e1d0814e8d4b070c0668a448d47107c1e146a18876182234fc4a702a11a7615d89488d371a6c43181450fdd1a6e0a1813f0fe51a5e34b8143027e262a34bc987028a268a33dc97b133605044cb42cf8d020b3c31543f18ca21a041f8868e8b23032c0a288dd0b2205fa222c1e3088919e61ae887085df190c17782ed0ae119be0ea81aa8c87282c1794611816e0b2a179c85506ba0cec1c7811d05e605bc076810a86f705bc1bd45bf844a0482008c011002a12b22c9c4130b2516ee20e81c8898f03cc42b445588aa1f5a093c1d5098d037e06f815b024d165606c838b0591164e1cd840a8a8f15742a3457f81a201ca2b8c3630f5d15ae20e8452829f10440a74569883e1f0a020c0cd00810c9e1aa832687db10841f6456786ae1f9a006c061001913ae01f84ea8ab705741f045598a22134403880050355147e03e882a89c30afc21d82908967016c12444978676190a247c33b071d11d60f683730e0a1c2c198875886a3020c04382b081ab23144ad835112d1028e06a80a2847b0e7411e83ba88cb1df439783210ed1109e1e183bd073a0922174ca3f09990b4616882e885b70b5c16d853287db0e7c0cd83bc86d7297c1b58780864f0dcc3fc418b897a062c213429d893e0d1214ac52f0b3a12620f4c23d05b20bd20d4c3ed0d11053e21d840a808f01741dd4017802e1064023835f029d011e00b804708320d8c0a7418b835206fc221414f89021012023c017083212042028017008e10640e5414d82d214ca023c18b06ca0d6c0f4814f01f6067c018829d052a092452b8047029a12dc37f875d0d520c9c3cd8593036626f20c8c1b30321053e1ad8365031607a400b814f081a14cc214c0b705911036016866e8317005c20c81cb031508363b6820d0eed07a600b8419090207a4202c4ab02a611940ab41e986ca0d6c20c8017039e27440c581e9091e011c0a68325896e19ea023c4b3095e1e6437e86a70da20c9439e87950f0206cc0f8804687c30374082418b83160d6c1b2829d8736106420681e991e60a3a0a6c7690f421e9c397874b053a1e3a023c2850809005e41e84190902005c1b184ab008e03020a4c62d095e18aa023c017008e120420c8363095611cc236849b08ea285407e841905ea21541db823d07c2124c22940478902106400b83630956281c02a847506c605242a482f5033e08fc0234017802e05341af836501ae0b220a6c419107a120425580c1886612f40e48610802f20f420c813d090205341af8345018210bc239844314ae005c1dd81490746056c217838100aa05e45088501086e113c24b8a13149e07640c384e5037613740dbc401036d053602a883d029a03041b282490062011c0cf40c1876e030423e414d907a106424081e9029a0524255849d08da11d408c86a109c207dc3798171062907a641e801706ca14f4023c0930591005e02a841908961204255849b093a13042218429008e15640cf81bb013a095c25e84dd03a6285410c843702a2295451981e901b6005c28f455982a215260168a32845708ac147453d80aa1f7a29dc0fd0a5b0cec17b44bf816e0dfa24bc2bf0fbd124e0f1844889230bfc415448f87361064206435184da2582096c12d06a10a9e3288667065619e2060c2a700ae020c20c813d0902027404981c5049227f422980c109ba110c51984bd043a02042cf85a5074629540e984c30856138c21782b30ab111f602b856688c31a6c353832b0d390eb603188cc86d70dac3b643278f361cfc142878281cf0eb40738326875b1cbc3b4832b0f41039e197832d0e45039607280e708fd0ea620b849b068b0d7c25542e58126072a095c12b03160d7c18e838f02e2210c2d9820f058107b60f6832f06461c4a0f6c70b06521d3a098c49507bd04ae24f818b06be04ac24184ab05ca10940f682c510f204c4502834485cb07b424f818b06be120c255838f055605c417882d705aa0b921cac48509161bea1a2c18b06be0e3c173c17106fd0b961bf8800859f065430e42af843a048214fc3f307de193a106c2850e6d07b619d818a8257083414f81ed0256289453384af0dae1aac37b8789032a07bc16882ce853f062c1af849f0d8a11ac2558869055d08363d181ed831604ac1af849f095e08341d481ed08d612ac43482af068a0a7c34c86f10d6a0b9c372429f872a0b4414f82e48753083409584af03161b141a283a90de21c8415f86e48753062c1ca872105a20a7c15f86c2872b1a94367819503de1bac11a871a868b1b24374869f03de1d6c1f9870e8553165c24c420d825612d425786fb02561d9425a84af03160d7c24f82a908fa11ac25586db084a0a7c10682d10f190aa60958765096a12bc36286db05521e32172c2d1072a1ad417286c285cf065429d42e5891621ba167c1fb0a5a0ea43d242a985a2)) (q (ReplayFast.packedGroup 6 0xb2c3b5885511220e8426a436f816e145c4c2817113020ae415a897b12fa08941b7827b049e25e4151842909c20b2a1b7c0ab02e2260415c897b09d60dba28bc2bd0a2305c44c044eb9486008c4b984eb078a13ce45f897489d722ac0b6816902e225bc4b588191302139c15a82f90b7e25f223ac0d312dd10d60ac816d02d205c44b5881911ca26020c0c1d3037a0602195c0d114c900964bc89f312f5008e0b6832b016e007403c896f12d624fc0678025130a0cac0c48971007601c426588ab02b205a401188190209103e0b4896c8657030c29a4025818614d40c4897512e201fc0ed832b004a24fa1ffc4ad04cb094c00288ca842b01b423e80c503a2077c4ba897312ee061c10a81ab01a21454287858d080209944be432b82e225bc2758980804725d40c489710052008c19583dd030a1af44bd432b85f200c4090897b05fe0bf44c0897f02e223ea10ac47d07920a0c4c241c780fe061c44240e7930a02e415d82bd056e25ec4c0897d04c20c044bf80e70742053c20783730599039e180876b13f222dc1b980e7086a11d4393879906561d820ccc1c7037a182a0c2c18501b224fa0c2c18503260f744bd83d313060f14063803b04ea01cc30c84cb099a25f428b84f312ee06f440a819907fe1a7c19641e583a606f40f2419785f2077406c821512f603842d8854281c314342888a4f09e60f54082800301c214c44b88975032e25da2a1c8810a8314c44b8421585f203640ee83cd0576150441a81b504be25f44bc8215054601441248855059115062a0854307aa289c0828013802606aa371c3d708e11b76139838b12fd1b6e47d898083b307644ba46d982ba044c4b546d78172111a368c1d312e91b2e089897e8c2b25d44b88977038e06f430a46bd8b4a291a35cc04f12e11ac64a089708d5301fc460461382b2057c0ae89810c2625aa34fc2a313a9183e069815f0c1d1a6e03380d90cf711f42d24677854625e2307c3c90c1e197e03f89748c1f0754256818712e9099622683c903aa25d40c388bf04ca145452181bd0a1e132c4b8843907fe1dac15189790c1e14c449f4613860623ea306c111022a24fc139897e8b83033c4b745b7830e16dc43f897a8b6f061c0ee81ab0b630f142c8c9ef040f007c4f841b5879a085c15d825e832f06140de8197036a1efc103418f860e0c2c0c7435b947212bc25b86a8825b0d6c096434385a60d0a2abc4810312068a2aac4b70ced100e24084830d61040602d81008107020c20181cc89d70af42ab44e980ae16b226ac7db048d11f62db85b088d7107c2354085810602141b1815288d70d8411f83508807006401481a286870a14201834288bb108c4f542a181160a821edc0830396020c00c80290842068c0e343ab913e19ea196c971075625e2121c41f04850c7e20f83ba85c70d8411f88d50ad109a607e880a810f021c1ed419d884209140ce419b873e066c2b44155895e1dd207bc4af0d7d03d650d8554812f12041fe4069895e1b6a022c4af0cd100fe0aa831d01e2129c2408483007e047402282e300d2025c1c0838f08d603d418680f711262424123829908ba164440b40f58d960cbc35c409780d2120c18f4069808a0b8c18e80f1007e04742538481090603cc07a846b09aa055c34f880f09d20cb423e880b0126025c034830d04d208741264269920a221c3e6815f04d101a6034831d0902118c234831109d6229444387cd11fa068c06788d311c6062413981d30b4a22ec34e890c89d71204241824688fb12040d0847d11490cb60c984a503921204275832d08c113ae309867689d3203c074846b00d2129c1c780d706e608440a644d5808a03cc26a832f145d135607985cc88bb120415682bf07fa2422199c2a110ee0eca0fdc45d03f5011602286d1090627da022c0450cbd03de0b780690902119c23183fd07f2163c22781df07c5011618e80f1007e0474253838f02de0e04034848108ce0c34235804507fa0fe4227876703be163a022c03f02aa224c3f089190072033c139807309aa0cca01fc03f05c6011417180f1094e1204252883d0daa055c50588a501ee201a0b9c1450b8101165058886807f00fc022883d0fe6064c24184a51106073c0e1860c808b1a6c01f811102aa20f4022881710ba032c06c82c901ba0a64275404581e2129c41e815709020fe41fe848303ee064c18e8463094a11a418b83d707a201143f680f7828a073c2e04045889620f4368804501ba156c27784f509d2149407b8173028a1fec35e81eb100500fe36b86d50222211406e855b09de13a441e87f7007e051407b46d589020684252883d03951a6e1c0869b0daa1b5e027887c8dab0364298883d00f21fdc01a81110196051405188448d370c742538a0b01b20e3c0aa86d5032603c425384810906129441e807902ae073c00d85c10d36051448388070562195236aca0b0902120c449888707fa0afc32a46d18906198a367c4af0bed1b3602e81a30d8f00c412546c5854a035c16546bd83ba075447c46b3830619ba358c2ad048d18e606b82ad0c711ab62538377071d1186241831f090211840ca86658ebe26243c845c7865e171a322c71d13121c222e3c3310ead16b624084830ac511ae2358771017905560aa865f0cd60cbc3234155863a19142d6832f065a0554322862101e6171a0aac0f108c6) (ReplayFast.packedGroup 6 0x3449f897700d625cc4b581d508ea008c34e82bb002209cc17c82ff0db625fa05fc97700d625cc0ea800d127e11d402f80bf130a0f3415d85ab07fd02fe4b5897700d625cc006893f01620f2c13a85ab024e137c013c027130101ae0ef806a817702ec0a7869e80d701ac011847d018902ee15182ca816f003449f85c912dd019e03680c5005611c200ec27502e9003606c800d130a11f40338023050500360068983003a0f141e3859112f501ce0eb8a48803b00344c1801d12f6282c4bc826d1416036400689830a620cb432585650c99007600e897308fa019c01181df01b2031200ec0b713020af4006898312de183c4bb400d92ee00341f280b1130a02fc06c8079003e0c643718072801b1b4423a83e50162261405f896b12de02ec4c082bd02ba25ec4f882ff003a01440068979036a085c4b9825f078a06c205fc6cb01762604089804f12e225bc1c1897702fa141c29280be82fb11d40be411392de057c08941818042008c085416182be25ba094c0b9107e25c4083c0c703ca25d2082c4750add00961398279004901ce039897281db0e6c1e040b18162036449f89771306113c082897303aa11d408383c507a225ec076897f07fa04a40ba826f12f20edc4b881830356290c2658a64825307644c08027025103b64c183d112f60f1405880d9127e25dc227810512e607544b7847501da156409384f7015e0582083c0b11306113c36b40b19306008c058897703aa260c4b78475089e041c4bf82cd07f60e2c1e283d1130225ec0ec815f001e0bfc094c11512d5041e4c18107127e03b40944161870e05f2094c0230b5216cc141410793e2046c2c5801f12fe04444bc891f12d602ec4bd831304d60bf432340b1816225ca082c0b907a6111a076c27904e625e44bd821d123d02c60f083d310f502ae299896c805b0e0c0be40278b6611f44b7893f004e25cc01181e30fd61fa4055837d005a170c4be82b312f60f740c781ae805b008c0f1881912da15d401640ab8206166a013c1e3015602bc058802304260814013881912da00b41c0858f02fa15e4075c4f7078a1562016c0af06fa24b417c833f0252139a013c023018a00843f587e90416009c4be82b312f600b41be892d060e0c2c1a483d908fe213c2038552805b163c12c857909e20f62013c5c304b2241a010c023004e008401780ed12f600b44b680eb05760ae41598985130225f41a6828f0b86078c16040eb81d625ac0b680db020a197c4b788f712ed0416075896b01da25ec17e897f020a260417c802311f504164bb80eb12d60594076897b05fe05b406d84750cbe14fa008c3cd001f003c008825e805b00b408f802f003600840138023042607d4491402d820e00b44b980eb12d60584076897b02da0f3415d819681db03ac4b580ed02ba25ba076c02d12e625dc075896b030224fc07683c502da036c01784750ab20f54082419792ee25d423a86a8805b00b42dc418181d600bc05b831904c60b8408d8314820b041417c831881d7065c075810783c62612075c0eb12ed03b6017847081d7065c07581df12e503ae23a8181032e03a44b6807d005e03ac4c082bd01da24fc083897b0b3211d405c890f0a81041e23a83cd121e1ae2076c18100c603a44b6807d02da235c51380ed12f6099443f40ed805e041c18c40eb805e03ac15d858112f503ae03184750302065c074896d00fa03b4075816d005e235c51380b912ea061c2db887f127e06644bd418181d206044b6419980461fac3f48215061a260c1e78120832f008c07480eb124506060ad896e82db25d40e98976822702ec4c040e183b606da05dc0b712f625bc06c80bb12fe1b641c582cd01c225bc4bb80d3089e26140eb82bb009e25c4225806512ea01fc0de84c881c3260c07080d9017625fc1c582cd0b2a106c22940e180ce0364011847d018a074405d897f071625bc36c80b712f607844b9897506fa0f2c45f82f9060603844b540bb92ee282c05d40bf830225d205dc0b712f625e4135804f12e206644ba40b7840e11c405b897307ae260c06c8a0b0a6215941968614816f0c6418680730d362612039c96f12d605740cb402392ee008c4b981d502da260c039893f02b202dc50580790a6225e4196801f12e2060c05d82210c9609b413b897b12fe0c6408989ef05f225ac1e280e1035502ee039893f016e01e400f801b0a6205b44c18a0b065a02fc05d8611048605c632583f50cfd05b64b7802312e625dc0ea80d302e226040ec816d00fa103a0ecc2b906de25ea0b6c02312e6018c0ac800b07aa05b44b5851103b205a440c41d980e624fc0ac810505f6046c4bf4073804625cc031815900e6260c0b6816902e225bc4b5896d10322604067807d085225ec1b781d907aa139c17c863b12ee25e40ea8435807a18ba0ecc073130605c44c0816912de033c214897b06de25b403e802312e6018c0ac81d900150dbe15e82b5130a0dbc4be41d9804607644b9442982d225b403e896f019e05c44c0816d12d6008c4b982b903b212421b7c225123d01ce2e0807312f609d421a8a3100ed01ce039897d0102008c4b9817113020dbc0ac84290fe201c44bc800513e60f140ec84ac8853008c4b9806302b2132c0ec87ba80e7008c4b983e5049e0f142148979007a09ec03984cb148613ca214c4ed049e089405b82a30852)))) (q (q (q (ReplayFast.packedGroup 6 0xb02178c4af096e1bd2160c3e505260e6416389e7141a0b02175c4af0c690ba61f98554847708ec18f42e180aa01640ab42dd847e0c7a039c4b500e50a261df83c308f20a22169c033092d0b3631c81ca85830afc20c888b0b420ef2154ca1d039506a625781a90ca50a7e1aa84aa842b085434141d183a21dfa10ac3e70d1104ee09d82150276192a14ac2d706ae00b40718352852712bc149424186c20b64089803304820bda0b5c37d02d60d4a149c65307e61a0a146c0e302710a2625482f0830b0cd40c24283895e194a13fc09d06ca054a132c4af0dc108ae22080c4841308ac30441b383660822131c055034509760f7806a84130a14169812304120d1a12dc64f096a1942092c16902a103be1b1812501fa0cec1c780ef02a103962d980e483cb16cc0f240338b6600ca055c5b30155090e2d987b2842316cc10842398b661692062c5b30189044e2d989e48177044c05d812a845713b41f1422788b60aa210ac3e70c99080e38682dd0e4905fe2d9820282f308e406340a982fe02a40bc421386ae1f2a105c423039d081e1198332840b022c19941fb8ca21a041f486868267107c11f836111b1039624180e505da04ca0fac39f03120ef20f5c4b70c9105c61f8829f02e1000e14c800282fb12240be41e593ca0bd20f0c4af0be5076e25784b50e91076612a83aa81bf037c17481b483a7105c1d2840a83a31dbc3c941c7890615ca0dcc15f02ca26820dbc8670c5906d601c85c8835f0c844ff854704fd06b635584790ad106ae16a833705e1069614a882283330cbc32941978bee0cbc2f7418f93f608ac18b418d80ba0edc2b1410193fa04020c5c0c90b09061616a87fc83030cd43e9402d805a0d4a0bec48b090a1bba0bbc36b0f1d00ce07c80ff006504ae1d3812a82eb0acc144412988ce04a209fc5510315037e09f80de82db1044350416186ba14b209dc3f30cf904ce02c818c825b27ec1128319064e0b22094c46f08f611cc1134127883a1412057c41d015e073a092c33b0ae1044e211884e820f0d74247410581e60baa076c05d0d8e0692075c07b00be032445840e7892a0c5a063c36105e101fe03f84c4817f103449540bb882a294205cc41301d902de0ca85770a5207ec1d740b1845e03c42af40af908e0682055c2030b1101de3478073895e1a42036c4b10d2501ae1f38804805b04cc09c816b069d000e15b8002804b009432b80278caa0094118864a804b0d2c32a4023856a20a2010c05f122d007620e8176802b12dc39f401386d61e82008c3750259003e24d87e2801b0a9412b4007866e1f1a002c0d300e5000e10c881e800305b4000800d000a25f44b7801512f6003c4b5893f003a25cc00184cb1156290c276824f05f20f1400984e6800b003c4b5800d056e0ad4002400392de00744b9800f12d6003449f8007000200544bd80c700e20044001897913e618ec1e282f90ab20f54273401d800e02e4358800d127e25dc0838006802b003c4b5800d05760ae4002c0271309000600e800112e6197c00380c7001a24fc02f862f007600544b84001801e25ac00380c712ee000426884d309ee14944b781eb02ba04ea000c007018e003449f8071003a0004002401d801e22d2002c977001e25ac00380c7001a24fc02f8253149218bc1d684cb1066001417c8077035609541e2826712f500560c48007017214d2008c00d127e00f405b400f8302003c4bd830512fe25dc00e897303aa003449f8007018e005400880eb00490056006893f12ee041428180118302003c4bd830d13020c144bf8007018e25bc0af802c801f25dc00e897303aa060417c800f099613ec521860d002206ac00a825a801f003449f8977003a25cc0c082f9000e031c0078981060625fc1398076801f075415c8161000e031c007401d8302001c05c87eb0fd200744bd8309061e142200ec007018e02e4006893f003a132c53286b0803b06044bb82f9000e02e4006893f09f618344a0897102520f1412e82bb130a06144ba4007803a001c4bd806d004611f4141401d800e25ec00e83c504ce02ec058830d11690076057897d130a008c05d8975080201ac4b98187003a25dc0ea8021117e143428a8a4f0526143c0dc8439040a112c1658299051a0cfc09280aa817702bc4be8081017625dc035897303aa11d4057897d0102003449f805f003a001c4bd83c513e610d44bc40bb803a25dc035897303aa003449f847500be0ffa057c00712f6089400e800d127e25dc035897308ea25d418c824f078a02ec45f81c712f2290c01e84cb0afe09e44bf8305014e25ac0b28980803b001c4bd801d015e261415b824f12f902be011800712f601b400e8985056e25f40d680e709d9007600e8981000e25ec036867a803b001c4bd806d00460af415a898512fa078c0d640078042008c00e80af000d02c60b08980803b01ac4b98011001a24fc4bb81d5003a11d40ba827312fe184c4b7401d8042008c003c01d000e0be40854011879a02c2003c01105660ae44be8007130100464bb806b12e6075423a800f801e0044058c3cb01622612003c00d127e001c13786dd0cee0b22003c97700d625cc0ea800d127e11d434e898501620f2c4ba88bf0a2a290c2a284cb04b6001c2bf401d92ee01ac4b981d5001a24fc23a896b017e0f1408989850162007415c80268227) (ReplayFast.packedGroup 6 0x441b280fd017202640a88125012a03ec07b812b14b604bc05a80b681f701ac008836500ea03f40a8809901ee04ac52d812f041e02d417440f780d600441b2807501fa054409280b905b60ab417a407580ea279a05bc22b1035026607d809881570674489407580d6004443a80ab00ea03dc3964075815601d405589cc80eb01d42cb80b7058102ae15f801080eb12bc24c848b00ea1a62041c03109190046039806b074e004424183630226298c0cc80ef05910046091804b032600441d380af01120a0c25780830b2e02ac2458499065e081c39a40ab840e1b92041c5770a52214c37b8a3d0c4d00461d3806b0246012c00882c9083a0b92008c93b0936020c1af88b905c211a430b80af0062074c049843d015600441474123874e044e0d0804a820b0fcc141406b895e0c9403582bf00e501d60ca845480d70e9c03581050096076c1f983e701ca0f940d0856b08761c02035c06b020a076a035c06b02260414025819300ea07bc25788730e8d01ae0a78113020a012c0c9807503de01ac25787428227041425786c2820b0414025811303410416257804b020a048c0c984b705e228f429585130e0e0eca091c04b024601cc0d481a08247012c0c981230cd1041625784b70da6012c0d0810512ca012c0d4c41d05fa19e20d2c36d068505e616c817881f312dc07c419d84de240a071c15701c605320ccc0930171060619780e6822712bc0894123846e0ecc2be852f147a0d4c100404b809616ec039401190860042089c3e5042a0394089843b0ad5044e19a8682820b1afc36488c7044d012e022812300960cdc072404b93ce0114082804b095e187c341865d0c6a18b44338113028f08cc16a4105895e19a430f86830cba18d43168237020a218444a411387660ccc2be81130a5e1d32091c045095e1a0c34486350c5a219c12e41138bb6022c361404b81fa012c17941058c3e1a0c3a6862c81f30b34185404b8096045c12c40f7865e1d9205ec1f50f9e159c10f828c81730d8c5354069895e12dc0f583290ee50116039801700d202e4022406980d20cbc05e826481cf03cc07c406981ce02f403482c7068e03dc07c80f30bbe08c42ee40f988ae07f424c40f781ee165c24c8459090e044c2f040f78aba04142e240e7835202f605e894d017a296405e848b00d210641a3848101ce12642cb855d0c461884118829f06a1039e19780f6817b0d1c05e84af091612642cb8529098e173a05ec4af033101a625a818101721d9425a8069096a18141a3848b098e14bc2ce8499065e1cb205cc9e7017210840e440b981720b1c03940b986ba039c19d82c50172162c03c80ff05ed02e6073841909020d74427833b0172250c0fa80bd05e603c407f80f904860d241178147095e173c32e86750246187a0a3c4af0c81048e091814681cf12d41fd833b05960a2406c822f05e603c432c86310c52172c30d88570bae0a8205cc4b506ba0d1c24080b91262104c42781070676282c17980f105da0d5416383950596043c073819d0c520694257825b06521dea0d2c1a50c790d561fd834d889e164a073c34d01ce12fa1a9c0f30bc9062e48885fa81eb03d40c5435192220414312434d87a227ec204434b822a23fa1a4c3bf078210641fd434787ca24c40724337829e05c219ac3ef0d2108262e6865b011618720fdc3a10411066e0fd819a84070c7c101432d8056092c1a843278e4e1c0c14287188023004406243238c8a171c332431f863e1d7c11882350e810c7e11982350e650a7e24e829e82ef27d43c24015944612bc00a401386d6004c0bb83670ef90ba620a82e886171d5c118873a859b08cc11a873082ff198c1b48660816b02d40bf41a793ce1eaa0adc15b02ba0e8c0d3842a84e3278416689be848307a434540d581aa2314138824086130eac44c826f0d2e0004184814113290c264cc826f13350c1e017824a85fb154450c8a1c85f712bc34142eb86c20ac2036c07300da1a3a174c44708150b8e02d824a85af075416942d58ca612bc32842d381a2133a166c40113c50b0625a84af0d5d00e601c80370001090646288bc83d3196c142867283cb1274120419b85c611ac11f8361083e07a4516805503ca066c04f40c7866e0b540634083883a020a113c32f044d090621084811111084e235819b04821aaa0fdc23f042502ee1b280ba827704ec0fd423b873a08ea154c1d50d490a5602f862e8043034401040278532009a149c41d0cf1026e00f809b00b628b2146c29105290916257823d847a1c5c191870e847b0ca4197875283a314dc0e841c7883a0aa42dd41a9895e1ad20cec373020d04c615481c8822703cc42540e5835211f416080e5052610841f283ed073208f40ce811305a6071a072c13101ca1cb20fac2950f9d071e09881ea8367108c0e34181895e1bea098c07301ca04c4160847d07ca15ac1628239020d04c617482cd01cb279c14982c70582120c20c835d109e295c00b83e507320b740728a7302620bac257862d0b9e1904346865d0cea187c0d9866c8263120c1ae884f05ae103417d40e5890610641ae884f14ae09141f2823d058e11f41cc849510aa041c0c0813101ca0a341bb843f08ee248a098c2c708320e6409881f5033d0b061608072859b295c00b8419059906ce0f781b285f70d5401642c18526295c00b8419059a)) (q (ReplayFast.packedGroup 6 0x132204ac06b1441024604881c10386233a048c89d037e2282045c0cb028a057c4a381b4810f02d4315408190860b14108407d8c2215b203dc09d04b101d636085d901161a52035c5af095e16d2034c26107f1019e0c4826280af091c12580570415014636b82ca808b01141948282808b0c740348245020e0044022802902aa003402880bd0c220dfa022c35d0906213c0aa80450772159c1734051842602e40bc819b047e107c07f85670129011e1eb8a10808b06b4022403388d600ca021c03b052900a61af82ef0a75007e035817080371f8400cc91904de242200bca15039100362408419053e021c00d83e500ea007c00b800d0c06189c257876303021ca2006c2bf003e0114162800d042200a400c83db033d003602182bf003e011400b8a0100360b14006825100ea014420c8131008a0edc20680bf02720c2416a4043803e01d400b86cf0036005c15f801f00ea0fdc02185610a3214740f08047095e29b42fd4047846217bc2f386bb0bd1010e02181e1046228ba021c4af032e062a00fc07500360fdc15f80870d0e1a4c00b801f0c0217c42f685f50bf2011c1188a350b0614e4536401f80361a4c03a82bf07ee1a1c043801f0d16199c02182310ca1010e2188397048219cc51a85270086160c0a18a1e80870a14168850b1469007e15f865a801b003400d83f700ea014415f841909020b14133814108e20ed4018802f003e0b7c00b80a1027e23a4495811d02120c3c033847f041e07e2006c01b014a0afc043800d04ae113c03e400d8036113c00682bf010e292c02182411389010e0438a4b001a029415f80430482275a021c07b00be014400d8043010e292c03a82bf001a0fdc34383e50702039c12089d903ae199c2d786510d16196c11881af001610c41b8407b80a2006c02180871496003403a83e5014a0afc1c0895112c6259c4af895701ce075c19381e90102258c3a285bd0f0e1d840bd8341046206bc09e894f0d4e08340b3831d0625010e048895101a6255a006c01b014a0034021844f00fa01ec048c0d1019e26aa03ec07d056a0af44ec407d93ae0adc4ee407b857e011400d83f7014a01ec0488a11137101ee24082bf00a2130c022804300f600341c080a500360edc22780b7007a112c06a80ad01ce0b4c4e3407b80f6020403e8993134e280429e814b0389035601080d503ba2722073c4190902057c0b18165134a267c074814d053a059a06ac05f04a6008427f88df135502461c082bf008a006c0068043089e0fdc508805f136e26a44da8091137502de02f89cb139e27044d689d301a602460af81d70ce213fc46f4043810e292a006c087149601444ab82bf008a01444af895101a6003426180b6801b01444a880a512c6057c00d83b712b201d415f8381071e0b141af8a1d128a010c048800d1296253c02c871480eb029408340478c0217e414285f080370afc20c801b067601d41dd80470492000c05bc41911d901d620c801b08e623b200dc419016e011c052801f073211c422f838f06ba0d7c02882bf003601141108639096604740b381048037106405b8047014a007c1cc847108be0e3c00d835d06be0afc043811300a2016402e811d01aa042c03a865101ca039c25780f304e1011e02383bc816f106405b83bb014a0e3c1ae82bf084e0d7c16280510d6e067c08080fd023902de02880a5071e0d7415f8419084e0b141cf8399010e02dc08e819f01fb216c2cf856a816f152c249856a80a3029415f8419090202dc07e83bd044211cc23d846f00a2041c11140b7816e03f61628530816f029407e846f08320fdc0a084790e3e0e4415f80450d0e021c0ad80b681cf189c0f6870b01ce17aa052c48108320b1415f8389083211cc00b80fd027e04c4052415b8d2610c4345414188e227cc11483c0810f0afc1a6839b010e126c20c848112620eec22982c5068a05041ae81010a62167c1c6811c8283120400741338d0e19ac12a8650824b0d6420d85fd024904be0db8682824b04bc20d8359024904be1618210824b0064424832c812b28a404a41238c3a1a2c31f82cf032218aa048c29b012104360b5837881ef0c34276400d82820032070c1c301e903060a285d10ab502c641c8837095501fe0ad842e80570d94240809d08421012011c85501620612006c2190536008c004c4d7011d000e00f802f005600c424f849d001227c403f844b0b7210dc031800d09ba28640a68081097a110c46880c1030e020c50681bb0006078c11c85d509c6282452a82b50991000e0dd84430942139422980e1076e146c2608017021a000c0e3400d893a126c006813e80ff126c222801f13e2048c21b84e503ba018c25e80f709ba0adc22180c1085e29540c38401141a056c0dd807e81ef139421b849d08e611b424d89f907c603dc1fd8296824700c42dc411385221a7c11641058d0e19442e681d90cd503f620c804f14160f0207dc183055219ba07bc44d07921a12077c0ef03a21dd2079c23d08c903be0e881768187006c18340bb847e1a8a05cc35f01fa08fc29640b78cd61a4c32d8673034a1a2a019c033073e0b72019c23b006604ca05ac0f30ccd027e0bf8668813313b431d82b0812b027c175408580320cb203ac0c3089101ae0a7813a80230414035801100ea09a403a848300d6004404280bb01dd021603a806b010a) (ReplayFast.packedGroup 6 0x2616a80570032120c000800b11c623f41c580d1089e0cf448682f90606075c15d88510a3e21b4471800b089e24340eb844b0012006c169400991c6002c227890d03ae0344000844b0906002440380550ba606ec04e81e70e2a1484417889b09f1002625384a50112170c158400585321204241800511ce0ab440480f50376070c07688a6800b002c15f84830902129425380850002002c16180050472114a002c4830902030c002800100160024092892c8013000449682ad00920a8c241833d05f2120406184a7053211a419f802d027a0024475880d006e023c26d889b06560174454400989020acc10d81750082153a002c2990002002c253846308d223bc15f82a3055a03444908811006e043418b837b067e04940168175027a0022000c00b094e1204231848308d2019416a80c9000200141888057048e0a8c15f834f13ce004a02bc0ab04f209cc47e40058002129c1c78004807312042418247004a240a002c0050002032416a80650016129c240848308d200e402f8225069e019c481805701de08d404f4057800a002c03282d5000200e402b805f090201a2033c2d508c6120c234827903ee0254033831480bf0b5402b844b08c611a418c8471062a0f5c02f8279012a019e087882e80bf240c461803d05ad015e07f80fc8073000406480650902120c12382ad043a0b8c52680570042016c408883101162232010c8ad012a2092002c00105aa01940058481090623bc139827d00de239c47a8247043a063445082bf00ae016a000c4830902001423484630016091c15f834b043a293415681190042019401c833d05f2045402482990192017c0af807101ea132c3f6800111560f8202fc0f50fe5001606480650016001402f82bf0902120c012405f85aa019400580c9000a09ec241833d022a0be408c806700be220c449884110420344227816507c2225c52081d7057a0292033c48302320cf417c846908c60d2c08a82d500ca002c064800504f6129c25280cf02be019c40e882d0162113c41d81d7057a010c0568825008e209a033c0c902be120c19e82f9022a0b54032800b000a09ec02f81b50996226c45583e1109a217422780f310bd0016240848311c6221c0028299057e0cf408a82f902322144417855b09de0f5426c84d111ba0cac0f98807114a019c45d4005910e057c47180d10906001419e811505920be408c885101ae20bc4038385018100160028083057a0ad44868901049e10ec3b54083910e00141628083121a11f40f180c502d221b409689010682037c08c882e8107057c47180d10902075c02188a501060ce418c4005910e057c47182d500be006447e844f057224340028a41022a214417f811907c220ba064c0650016039c42c80c9022a24ba064c8f105aa0194240848304f209cc13e8905122a24dc12382ad031a0a64064881281cf223c0ae88f101d224dc227893903ae112c0738905007a0b4a073c8f103ae1204241824705460ab449280e7102503a647882d50902120c13a827b122a2414274821d048e204c526829901910256241809481cb0c8401f40c981c222ba032c4a708c6120c23480c900ca1f6418a838f03ed01963ee80c901d21ec4241833d01ca1f4417f806481cb120c005833d057e120412387cd04060b5418e825104ce13b40b6817d01ca040424c40e981921f74074831a8203148c14040e985f21ec40b280610f92002c08c87b90f5a0f8427a8a41144e03a422787e501e70af400240e98016129422980e9078a0f743e088bf0f8903a63f08481027501963e882b900ca1f24005848109060afc16a82470f7203ac3e6815f0fc2085c22787e5000a0106515804104bd03262538483022a043c3ec838f0f5a025601f82f903ed024608787ac80830f141fc403b839e02f2013c27704f61f62005c0e90015008604888030fee06f43ff400b8016120401083fd0fc222cc49980590129008616a800b094e120424184a50192017c1fe88f51166034401d80f30032242401280270042021419583c511ea132c2668a4309b21acc02088c9102e077c1ee80d70d8a24f4062892903ae0564338402191ea099c27e8471049e0c1449b8031125206e40d882b500422322079c8f50902120c12382ad0532038440b40c989020ff43f0409585aa1204241827904e623f44738247055a0a64070880880df1f2413c88e280b70b54241806b08c1016625384a505aa03fc31d85ad05f2016c01f80b0809303440648802803703cc3e680490f79002e02e82d5012e006c04b82d50902129407487e111ea017c07f80d101fa068404181bb08e20c6417c8301060a24dc42e816500160f744648059056a24a436281ca80b3075404a400b82ca23d4068805f094e119c23184a5127a0f7c0eb82bd00b2002c05883d507c1017602e8481090612940d08083049a0ab40e5401980de03ac00c40ff84fa09e448440fd920609ec49940f3807a00ec452401b803603ae07588e10fa103ae13682750f99016602c855681d312040b840bd817a0b3a073c2b701d5038e02d856280d70cbc03540dd81ba02d206ac0e302a5015e526805680970afc02540bf801a069a05ec4af025d01ae1988662808701ac02140b980d605ea010c06b004100160358004816f01ac48740b580d623da056c06b0759002e035800a814b01ac52440a180d6))) (q (q (ReplayFast.packedGroup 5 0x414e401b8002213a00cc0010389004e0008450801700041af83a9084601ec22e809d04fe0a7c04d854903460732004c3eb05a9001633984af0ce90006000800514160022002c001022e002c16a8005063a27c4088883d006a004c45087f700422114412887d019a0e0407281450145004e00084a5107a002c0e7800509020b3c025805a8013120404b81710002045c16a8005094e120424184a5121202c41358009007e246418f82f9107a0262002c00101b2013c00084a70902129441e8079039e013408d8005115a2044446815702e50016000811b0009002e36a800080130ca401f4005822e20c2000c001000a006c0b7830d063200bc08540058032001416a801304f2002c15f80088037006400282d5002609f413c831d0016120424182bf00b2091c227806f10a2243444380d102ba006c13384ed063212ec1e289010062047445d8637056e02dc452401b800a0b5400982790902120c00c800b057e091c4288001110e0574037827d00b2113c48681d701a20c7423182f906e6063c48082b7015a010c45d80471149006600282d5090601ac1534013800a002c00987b100320afc04a80908033004c3d8800505aa000400584810906091c3e6826b063e1f442c380f7061a05b40224013800a0c7416a800b0902118c24184a50206004c3e6826b004e1f443f0844f0032099c0fb84bb03f60afc022831e80331f2400582d5000a0c7408180130f9a009c3f0844f0fca075c030800108c60be400d83810d5a0dcc15f87b9031e034c0ae87d5056e02d428f80b901b600643da401b800a0b5408180130f9a12042418323046a1ee41c386628027001418e800b0902118c2418469048e0afc0fb8095062e038c3d64005800a1f64000848300261f4416a801b07160cf418187b1001603ac3f0844f0fca0aec3e481d705f204643dc80dd0f59006e2408483000a100c3668481094a00ec3de40058902120c002801b002623bc481824709d2087414c8811149a038445640138026000200dc0050002120c00d88ef06020e2c19e401b800a0b5413d80010016120400d8299057e00b44998039049e0a941e283d71022230c07d88ad034206ec07a40398002001416a800b00360afc016827b1266113c49a81d705321204490821907f2002c22583c50516100446d402d89060c0419e401b800200140098038803304f409a4013894e11a4053830107160432002c2d5000212042418005048e015c004831f071603e2004c2d50902120c123805700320004005844b11c60e2c164844f110e035c486880703ae00dc451400585aa002c22580050032002401e826f11ce113c48e81d705a5) (ReplayFast.packedGroup 4 0x9e0058415004d002e0058005097100b60088a0f005a0522018c077085a00d2016c19510ca00b200ec01d0062010401b403180da0d7c078800b001e0b140068151023e210c108803c803b03c432181608013002403b401984fa0b5200bc1f103de00c2002c1a7057e069c005841d058a04c2001c01d00320d74149800f0b46000c002841d089606ec2a88017107a28a425e843709ba0754031828714aa01fc0504019817e006406b80ae8033007400c804514b60b22022c005142e24b416481b3026e1544509883d0a99004600886808087004403a40418022021a01fc011026500f600881228077004434340398022082201bc0110b9900d600886928063004436f402f8022196a015c0110c6500a600885e2804f00440958a690d01004625b80110c0e0bec00680728033049c25081c90946127424d849f001604f450a80d5125a027412b8019085e01fc25e843709c6137452a85a700c61eec52e401989460b844f8400b805200ac0058025005600a4005824706be0e040dd813d004e05c41fe89af0152140c280889b09b2006412c89910196023401b811712b90066485883d003225744d9832b138500ae1af8421017e00ac0f2801b00fa024c1654027804e02bc41e84c0805b0654100400180020d12013c0011171003e000800e8043)) (q (ReplayFast.packedGroup 3 0x1b40068005034202f408b8025048e10cc4d88953002600644d9400b80da0afc036800d000a068405e801d004a091c4ce80530072263a003c015001600440038a0f0056007c2d1814903de008c0d34015800a01b2003c06d000e28140058011000600540c2822f141e007400880bd076615ec2be85390a5e005c19982a1008607fc0144017816607fc3db401586b6005401083b1028e0812003c361000e0aac0d5400786c2006c1b0800b0022031c003822f01e201b400282bf06b6276c0108895002e280a010c9db09720654002835a801702fc0364001834e0d7c01080270002003c03640018016127c00080810849) (q (ReplayFast.packedGroup 2 0x1c1fd80050176002409482af077d00161fd80030002001c5068121000a002601d800907f600040038031007e01444ef400580660002001c06d027600ec000800300220e4c016801d034d00060d3806d001a0014000800a800b01b415f800b00da0d7c007800d000a004c0a8811f0079004e005811906be) (ReplayFast.packedGroup 1 0x2a01b4000814f034e01b4006801d0b4602f40a4800d00220afc2ff8147005d000600a8001017e000a000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16951 : (runProg 6 (evenMask 217) (s16951,get4 s16951 0) p16951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h85 h88 h94 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s16951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6056 u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2735,(R Z5052 u124 124)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6304 u80 80) u85 85),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1843 u40 40),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨⟨(R Z491 u90 90),Z6606,(R Z491 u90 90),(R Z491 u90 90)⟩,Z2220,Z3470,(R Z5658 u100 100)⟩,⟨⟨Z811,Z6898,Z811,Z811⟩,Z2454,Z3806,(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6110 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z1694 65),(R u126 Z2816 126),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩,⟨⟨Z295,(R Z6358 u88 88),Z295,Z295⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),(R u126 Z3197 126),Z5288⟩,⟨⟨Z605,Z6658,Z605,Z605⟩,Z2244,Z3547,(R (R Z5691 u100 100) u124 124)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7200 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2544 121),Z3868,(R (R Z5852 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6174 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1756,Z2864,(R (R (R Z5114 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z328 71),Z6428,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u104 Z2071 104),Z3320,(R (R Z5371 u90 90) u124 124)⟩,⟨⟨Z654,Z6715,Z654,Z654⟩,Z2310,Z3647,(R Z5741 u124 124)⟩,⟨⟨Z1082,(R Z7705 u88 88),Z1082,Z1082⟩,Z2611,(R (R Z4904 u20 20) u84 84),Z5978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6232,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1805,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6492 u85 85),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z2125 121),Z3385,(R (R (R Z5453 u91 91) u100 100) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6865,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u126 Z2391 126),Z3712,(R Z5784 u124 124)⟩,⟨⟨(R u71 Z1174 71),Z7838,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2663,(R Z4961 u91 91),Z6022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6074,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1472 u30 30) u61 61),Z2766,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z247,(R Z6324 u80 80),Z247,Z247⟩,Z1893,(R u57 Z3021 57),(R (R (R Z5186 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z526 76),Z6622,(R u76 Z526 76),(R u76 Z526 76)⟩,Z2230,Z3489,(R Z5666 u100 100)⟩,⟨⟨(R u65 Z840 65),Z6925,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z2482 104),Z3825,(R Z5834 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6120,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u65 Z1701 65),Z2827,(R (R (R Z5085 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z304 7),Z6378,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1960,(R u126 Z3207 126),(R Z5297 u127 127)⟩,⟨⟨Z625,Z6666,Z625,Z625⟩,Z2250,Z3564,(R (R Z5704 u100 100) u127 127)⟩,⟨⟨Z917,(R Z7416 u80 80),Z917,Z917⟩,Z2563,(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R Z5872 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6184,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1760 u100 100),(R (R Z2877 u103 103) u127 127),(R (R (R Z5131 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z335 7),Z6442,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u104 (R (R Z2078 u100 100) u103 103) 104),Z3331,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨Z683,(R Z6733 u80 80),Z683,Z683⟩,Z2325,Z3658,(R Z5751 u127 127)⟩,⟨⟨(R (R (R Z1124 u85 85) u88 88) u94 94),(R Z7717 u88 88),(R (R (R Z1124 u85 85) u88 88) u94 94),(R (R (R Z1124 u85 85) u88 88) u94 94)⟩,Z2620,(R (R Z4915 u20 20) u84 84),(R Z5986 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6248 u85 85),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1817 u103 103),(R u121 Z2952 121),(R (R (R Z5156 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z6508 u88 88),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z2161 u46 46) u58 58),Z3413,(R (R Z5472 u91 91) u127 127)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6879,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z2404,Z3733,(R (R Z5788 u124 124) u127 127)⟩,⟨(R Z1206 u32 32),Z2669,(R Z4997 u100 100),Z6030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6086,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 (R u95 Z1582 95) 96),(R u126 Z2800 126),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z270,(R Z6340 u80 80),Z270,Z270⟩,(R Z1920 u103 103),(R u57 Z3031 57),(R (R (R Z5191 u20 20) u84 84) u127 127)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z6632,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,Z2236,Z3503,(R Z5673 u100 100)⟩,⟨⟨(R u65 Z853 65),Z7014,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2507,Z3840,(R Z5841 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6154,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1723,Z2836,(R (R (R Z5099 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z316 7),Z6392,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1975,(R u64 (R u62 Z3266 62) 64),(R (R Z5312 u124 124) u127 127)⟩,⟨⟨Z635,Z6692,Z635,Z635⟩,Z2259,Z3574,Z5710⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z7542,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4184 u20 20) u84 84) u124 124),Z5962⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6202,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1765,(R u104 Z2916 104),(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R Z6452 u85 85) u88 88),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z2089 57),Z3355,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z6786 u80 80),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2344,Z3666,(R Z5759 u124 124)⟩,⟨⟨Z1129,Z7801,Z1129,Z1129⟩,Z2645,(R Z4925 u100 100),Z6002⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6268,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1826,(R u121 Z2956 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨Z440,(R Z6522 u88 88),Z440,Z440⟩,Z2183,Z3425,(R (R Z5487 u91 91) u127 127)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6887,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z2426,Z3754,(R Z5800 u124 124)⟩,⟨(R u57 Z1242 57),Z2678,(R Z5010 u124 124),Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6096,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u1 Z1666 1),(R u126 Z2809 126),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z291,(R Z6348 u80 80),Z291,Z291⟩,Z1924,(R (R Z3095 u28 28) u58 58),(R (R Z5221 u91 91) u127 127)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z6646,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,Z2240,Z3519,(R (R Z5685 u100 100) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z7074 u80 80),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2535 121),Z3861,(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6164,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1743,Z2848,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u71 Z321 71),(R Z6408 u88 88),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1995 7),(R u64 (R u62 Z3278 62) 64),(R (R Z5354 u90 90) u100 100)⟩,⟨⟨Z650,Z6706,Z650,Z650⟩,(R u76 Z2275 76),Z3613,(R Z5730 u124 124)⟩,⟨⟨Z1049,Z7615,Z1049,Z1049⟩,Z2605,Z4221,(R Z5970 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6222,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1788,(R u57 Z2941 57),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6472 u85 85),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R u121 Z2117 121),Z3373,(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z705,Z6856,Z705,Z705⟩,(R u126 Z2382 126),Z3677,Z5770⟩,⟨⟨(R u7 Z1141 7),Z7822,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2651,(R (R Z4950 u90 90) u124 124),Z6014⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6288,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1833,(R u121 Z2961 121),(R (R (R Z5176 u20 20) u84 84) u124 124)⟩,⟨⟨(R u76 Z470 76),(R Z6530 u88 88),(R u76 Z470 76),(R u76 Z470 76)⟩,Z2189,Z3445,(R (R Z5506 u91 91) u124 124)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6893,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,(R (R Z2448 u103 103) u127 127),Z3780,(R Z5814 u124 124)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z5034 u124 124),Z6048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6058 u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1363 u28 28) u31 31),(R (R Z2740 u54 54) u61 61),(R Z5053 u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6306 u80 80) u88 88),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1871,(R u126 (R u121 Z2997 121) 126),(R (R (R Z5182 u20 20) u84 84) u127 127)⟩,⟨⟨Z493,Z6614,Z493,Z493⟩,Z2222,Z3471,(R (R Z5661 u100 100) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6899,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2461,Z3808,(R Z5822 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6112 u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z1695 65),(R u126 Z2818 126),(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨Z296,(R Z6360 u88 88),Z296,Z296⟩,(R u104 Z1951 104),(R u126 Z3198 126),(R Z5290 u124 124)⟩,⟨⟨Z609,Z6660,Z609,Z609⟩,Z2245,Z3548,(R (R Z5692 u100 100) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7299 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 Z2550 121),Z3875,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6176 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1757,(R (R Z2872 u103 103) u127 127),(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨(R u71 Z330 71),Z6434,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u104 Z2072 104),Z3322,(R (R Z5372 u90 90) u127 127)⟩,⟨⟨Z657,(R Z6716 u80 80),Z657,Z657⟩,(R (R Z2316 u46 46) u61 61),Z3649,(R Z5746 u127 127)⟩,⟨⟨Z1088,(R Z7710 u88 88),Z1088,Z1088⟩,Z2612,(R (R (R Z4905 u20 20) u84 84) u90 90),Z5980⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6234 u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1813 u100 100) u103 103),(R u121 Z2949 121),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z6502 u88 88),(R u65 Z418 65),(R u65 Z418 65)⟩,Z2151,Z3386,(R (R Z5462 u91 91) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6866,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z2393 126),Z3713,(R Z5785 u127 127)⟩,⟨⟨(R u95 (R u71 Z1175 71) 95),Z7851,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,Z2665,(R (R Z4964 u91 91) u124 124),Z6024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6076,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u95 Z1485 95),(R Z2767 u85 85),(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨Z267,(R Z6328 u80 80),Z267,Z267⟩,Z1894,(R u57 Z3022 57),(R (R (R Z5188 u20 20) u84 84) u124 124)⟩,⟨⟨(R Z545 u91 91),Z6624,(R Z545 u91 91),(R Z545 u91 91)⟩,Z2232,Z3498,(R Z5668 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z6938 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 Z2485 104),Z3830,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6124 u85 85),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u65 Z1703 65),Z2828,(R (R (R (R Z5086 u20 20) u84 84) u90 90) u124 124)⟩,⟨⟨(R u7 Z306 7),Z6380,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u104 Z1962 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5309 u127 127)⟩,⟨⟨Z628,Z6668,Z628,Z628⟩,Z2253,Z3568,(R (R Z5705 u100 100) u124 124)⟩,⟨⟨(R Z940 u20 20),(R (R Z7437 u80 80) u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2576,(R (R Z4171 u20 20) u84 84),Z5956⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6188 u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1762 u100 100),Z2878,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z336 7),Z6444,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u104 (R (R Z2079 u100 100) u103 103) 104),Z3351,(R (R Z5388 u90 90) u124 124)⟩,⟨⟨Z687,Z6741,Z687,Z687⟩,Z2334,Z3661,(R (R Z5752 u124 124) u127 127)⟩,⟨⟨(R (R (R Z1126 u85 85) u88 88) u94 94),Z7797,(R (R (R Z1126 u85 85) u88 88) u94 94),(R (R (R Z1126 u85 85) u88 88) u94 94)⟩,Z2623,(R (R Z4918 u20 20) u84 84),(R Z5988 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6252 u88 88),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1820,(R u121 Z2953 121),(R (R (R Z5163 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z6510 u88 88),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z2162 u46 46) u58 58),Z3415,(R Z5474 u91 91)⟩,⟨⟨(R u71 Z746 71),Z6884,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2407,Z3737,Z5790⟩,⟨(R (R Z1207 u20 20) u32 32),Z2672,(R Z4998 u100 100),Z6032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6090,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u95 (R Z1605 u91 91) 95) u127 127),(R u126 Z2803 126),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z287,(R Z6342 u80 80),Z287,Z287⟩,(R Z1921 u103 103),(R u57 Z3034 57),(R (R (R (R Z5192 u20 20) u84 84) u124 124) u127 127)⟩,⟨⟨(R u76 Z581 76),Z6638,(R u76 Z581 76),(R u76 Z581 76)⟩,Z2237,Z3505,(R Z5676 u100 100)⟩,⟨⟨Z864,Z7016,Z864,Z864⟩,(R u57 Z2509 57),Z3854,(R Z5842 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6156,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1724,Z2837,(R (R (R (R Z5100 u20 20) u84 84) u91 91) u124 124)⟩,⟨⟨(R u7 Z317 7),Z6394,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1990 7),(R u64 (R u62 Z3267 62) 64),(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨Z646,Z6694,Z646,Z646⟩,(R Z2264 u12 12),Z3589,(R Z5715 u124 124)⟩,⟨⟨Z1032,Z7544,Z1032,Z1032⟩,(R (R Z2586 u54 54) u58 58),(R (R (R Z4186 u20 20) u84 84) u127 127),Z5964⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6204,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1771,(R (R Z2926 u88 88) u128 128),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z6462 u85 85),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z2095 57),Z3357,(R (R Z5402 u90 90) u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6798,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2346,Z3668,(R Z5760 u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7802,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2646,Z4929,Z6004⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6272,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1827,(R u121 Z2958 121),(R (R (R Z5170 u20 20) u84 84) u124 124)⟩,⟨⟨Z459,(R Z6524 u88 88),Z459,Z459⟩,Z2185,Z3427,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨Z773,Z6888,Z773,Z773⟩,Z2428,Z3756,(R Z5801 u127 127)⟩,⟨(R u57 Z1248 57),Z2680,(R Z5011 u127 127),(R Z6042 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z1672 1),(R u126 Z2812 126),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z292,Z6352,Z292,Z292⟩,Z1931,(R u126 (R u121 Z3155 121) 126),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6648,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,Z2241,Z3525,(R (R Z5686 u100 100) u127 127)⟩,⟨⟨Z897,(R Z7075 u80 80),Z897,Z897⟩,(R u121 Z2538 121),Z3863,(R Z5849 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6166,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1744,Z2852,(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R u71 Z324 71),Z6418,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u7 Z1996 7),Z3317,(R (R Z5356 u90 90) u100 100)⟩,⟨⟨Z651,Z6708,Z651,Z651⟩,(R u76 Z2281 76),Z3620,Z5732⟩,⟨⟨Z1076,Z7617,Z1076,Z1076⟩,Z2607,(R Z4642 u124 124),(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6224,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1789,(R u57 Z2945 57),(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨⟨Z387,(R Z6478 u85 85),Z387,Z387⟩,(R u121 Z2119 121),Z3375,(R (R Z5416 u90 90) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6859,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 Z2384 126),Z3707,(R Z5772 u124 124)⟩,⟨⟨(R u7 Z1145 7),Z7828,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2656,(R (R Z4951 u90 90) u127 127),Z6016⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6292,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1834,(R u121 Z2962 121),(R (R (R Z5177 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z477 76),(R Z6532 u88 88),(R u76 Z477 76),(R u76 Z477 76)⟩,Z2196,Z3446,(R (R Z5507 u91 91) u127 127)⟩,⟨⟨(R Z782 u32 32),Z6894,(R Z782 u32 32),(R Z782 u32 32)⟩,(R (R Z2451 u103 103) u127 127),Z3782,(R Z5815 u127 127)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z5035 u127 127),Z6050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6060 u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1447,(R Z2745 u61 61),(R Z5055 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6308 u80 80) u88 88),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1879,(R u57 Z3019 57),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R Z515 u12 12),Z6618,(R Z515 u12 12),(R Z515 u12 12)⟩,Z2224,Z3472,(R Z5663 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6900,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u64 Z2464 64),Z3823,(R Z5827 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6114,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u65 Z1698 65),Z2821,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨Z297,Z6370,Z297,Z297⟩,(R u104 Z1954 104),(R u126 Z3204 126),(R Z5291 u127 127)⟩,⟨⟨Z615,Z6662,Z615,Z615⟩,Z2247,Z3550,(R (R Z5696 u100 100) u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z7300 u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2551 121),Z3881,(R Z5870 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6178,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1758,(R (R Z2875 u103 103) u127 127),(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z6436,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,(R u104 Z2076 104),Z3324,(R Z5375 u90 90)⟩,⟨⟨Z663,Z6724,Z663,Z663⟩,(R (R Z2318 u46 46) u61 61),Z3651,(R Z5748 u124 124)⟩,⟨⟨Z1121,(R Z7712 u88 88),Z1121,Z1121⟩,Z2613,(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6236 u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1814 u100 100) u103 103),(R u121 Z2950 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z6504 u88 88),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z2157 u46 46) u58 58),Z3388,(R (R Z5463 u91 91) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6867,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 Z2394 126),Z3715,(R Z5786 u124 124)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2666,(R (R Z4965 u91 91) u127 127),Z6026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6078,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1498 u85 85) u94 94),(R Z2770 u85 85),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z268,(R Z6334 u80 80),Z268,Z268⟩,Z1895,(R u57 Z3029 57),(R (R (R Z5189 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z574 76),Z6626,(R u76 Z574 76),(R u76 Z574 76)⟩,Z2233,Z3500,(R (R Z5670 u100 100) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z6939 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 Z2491 104),Z3833,(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6126 u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z1704 65),Z2830,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127)⟩,⟨⟨(R u7 Z314 7),Z6386,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u104 Z1963 104),(R u64 Z3219 64),(R Z5310 u124 124)⟩,⟨⟨Z629,Z6672,Z629,Z629⟩,Z2254,Z3569,(R (R Z5706 u100 100) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z7461 u80 80),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R (R Z2581 u54 54) u58 58),(R (R (R Z4182 u20 20) u84 84) u124 124),Z5958⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6190 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1763,Z2885,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z337 7),Z6448,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u104 (R (R Z2081 u100 100) u103 103) 104),Z3352,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z696,(R Z6764 u80 80),Z696,Z696⟩,Z2336,Z3663,Z5754⟩,⟨⟨(R (R Z1127 u85 85) u94 94),Z7799,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,Z2632,(R (R (R Z4919 u20 20) u84 84) u124 124),Z5998⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6262,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1821,(R u121 Z2954 121),(R (R (R Z5164 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z6512 u88 88),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2171,Z3422,(R (R Z5479 u91 91) u124 124)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6885,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z2413,Z3738,(R Z5794 u124 124)⟩,⟨Z1235,Z2674,(R (R Z5000 u100 100) u124 124),Z6034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6092,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1659,(R u126 Z2806 126),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z288,(R Z6344 u80 80),Z288,Z288⟩,Z1922,(R u121 Z3058 121),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z6642,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,Z2238,Z3506,(R (R Z5678 u100 100) u124 124)⟩,⟨⟨Z882,Z7060,Z882,Z882⟩,(R u57 Z2512 57),Z3858,(R Z5845 u124 124)⟩⟩,⟨⟨⟨Z35,Z6160,Z35,Z35⟩,Z1726,Z2839,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127)⟩,⟨⟨(R u71 Z318 71),Z6400,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u7 Z1992 7),(R u64 (R u62 Z3275 62) 64),(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨Z647,Z6698,Z647,Z647⟩,Z2269,Z3591,(R Z5716 u127 127)⟩,⟨⟨Z1044,(R Z7581 u88 88),Z1044,Z1044⟩,Z2590,(R (R (R Z4187 u20 20) u84 84) u127 127),Z5966⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6208,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1773,(R u57 Z2939 57),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u71 Z361 71),(R Z6464 u85 85),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z2112 121),Z3359,(R (R Z5413 u90 90) u124 124)⟩,⟨⟨(R Z703 u94 94),(R (R Z6818 u85 85) u88 88),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u126 Z2377 126),Z3670,(R Z5766 u124 124)⟩,⟨⟨(R u7 Z1135 7),Z7813,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2647,(R Z4935 u124 124),Z6006⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6280,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1828,(R u121 Z2959 121),(R (R (R Z5171 u20 20) u84 84) u127 127)⟩,⟨⟨Z460,(R Z6526 u88 88),Z460,Z460⟩,Z2187,Z3428,(R (R Z5493 u91 91) u127 127)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6889 u85 85),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z2431,Z3763,(R Z5806 u127 127)⟩,⟨(R u121 Z1279 121),Z2683,(R Z5019 u124 124),(R Z6044 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6102,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z1689 65),(R u126 Z2813 126),(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨Z293,(R Z6354 u85 85),Z293,Z293⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u126 (R u121 Z3156 121) 126),(R Z5275 u124 124)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6650,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z2242,Z3545,(R Z5687 u100 100)⟩,⟨⟨Z909,Z7087,Z909,Z909⟩,(R u121 Z2541 121),Z3864,(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6168,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1746,Z2855,(R (R Z5112 u20 20) u84 84)⟩,⟨⟨(R u71 Z325 71),Z6420,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u7 Z1997 7),Z3318,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨Z652,Z6710,Z652,Z652⟩,(R (R Z2289 u100 100) u124 124),Z3642,(R Z5736 u124 124)⟩,⟨⟨Z1077,(R Z7661 u85 85),Z1077,Z1077⟩,Z2608,(R Z4713 u124 124),Z5974⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6226,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1790,(R u57 Z2946 57),(R (R (R Z5147 u20 20) u84 84) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z6484 u85 85),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z2121 121),Z3382,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6861,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 Z2386 126),Z3708,(R Z5773 u127 127)⟩,⟨⟨(R u7 Z1148 7),Z7831,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2658,(R (R Z4954 u91 91) u100 100),Z6018⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6294 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1838,(R u121 Z2963 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u76 Z479 76),Z6602,(R u76 Z479 76),(R u76 Z479 76)⟩,Z2198,Z3455,(R Z5570 u124 124)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6895,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R (R Z2452 u103 103) u127 127),Z3783,(R (R Z5816 u124 124) u127 127)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z5040 u124 124),Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6070,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2746,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6318 u80 80),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1885,(R u57 Z3020 57),(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨⟨(R u76 Z523 76),Z6620,(R u76 Z523 76),(R u76 Z523 76)⟩,Z2226,Z3473,(R Z5665 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6924,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u64 Z2473 64),Z3824,(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6118,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u65 Z1700 65),Z2825,(R (R (R Z5084 u20 20) u84 84) u90 90)⟩,⟨⟨Z298,Z6374,Z298,Z298⟩,Z1957,(R u126 Z3205 126),(R Z5296 u124 124)⟩,⟨⟨Z621,Z6664,Z621,Z621⟩,Z2248,Z3563,(R (R Z5703 u100 100) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7377,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2560,(R (R Z4123 u20 20) u84 84),(R (R Z5871 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6180,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1759 u100 100),(R (R Z2876 u103 103) u127 127),(R (R (R Z5129 u20 20) u84 84) u100 100)⟩,⟨⟨Z334,Z6440,Z334,Z334⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),Z3326,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6732,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z2320 u46 46) u61 61),Z3653,(R Z5749 u127 127)⟩,⟨⟨(R (R (R Z1123 u85 85) u88 88) u94 94),(R Z7715 u88 88),(R (R (R Z1123 u85 85) u88 88) u94 94),(R (R (R Z1123 u85 85) u88 88) u94 94)⟩,Z2619,(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z5984 u85 85)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6244,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1816 u100 100) u103 103),(R u121 Z2951 121),(R (R (R Z5155 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z6506 u88 88),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z2159 u46 46) u58 58),Z3390,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u71 Z742 71),Z6868,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2402,Z3732,(R Z5787 u127 127)⟩,⟨(R Z1205 u20 20),Z2668,(R Z4994 u100 100),Z6028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6080,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 (R u95 Z1581 95) 96),(R Z2771 u85 85),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨Z269,(R Z6338 u80 80),Z269,Z269⟩,(R Z1919 u103 103),(R u57 Z3030 57),(R (R (R Z5190 u20 20) u84 84) u124 124)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z6628,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,Z2235,Z3501,(R (R Z5671 u100 100) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6951,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2503 u80 80) u128 128),Z3837,(R (R Z5837 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6138,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1712,Z2831,(R (R (R Z5098 u20 20) u84 84) u91 91)⟩,⟨⟨(R u7 Z315 7),Z6390,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u104 Z1966 104),(R u64 (R u62 Z3265 62) 64),(R Z5311 u127 127)⟩,⟨⟨Z631,Z6690,Z631,Z631⟩,Z2256,Z3570,(R (R (R Z5707 u100 100) u124 124) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z7466 u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2582 u54 54) u58 58),(R (R (R Z4183 u20 20) u84 84) u124 124),Z5960⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6192 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1764 u100 100),(R u104 Z2910 104),(R (R (R Z5135 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z339 7),(R (R Z6450 u85 85) u88 88),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z2086 57),Z3353,(R (R Z5396 u90 90) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6772,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2342,Z3665,Z5757⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z7800,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2642,(R (R (R Z4920 u20 20) u84 84) u127 127),Z6000⟩⟩,⟨⟨⟨Z141,Z6264,Z141,Z141⟩,Z1822,(R u121 Z2955 121),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R Z6518 u88 88),(R u65 Z431 65),(R u65 Z431 65)⟩,Z2177,Z3424,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z6886 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2417,Z3739,Z5796⟩,⟨(R u57 Z1239 57),Z2677,(R (R Z5001 u100 100) u127 127),Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6094,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u1 Z1663 1),(R u126 Z2807 126),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z290,(R Z6346 u80 80),Z290,Z290⟩,(R Z1923 u103 103),(R u64 Z3077 64),(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z6644,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,Z2239,Z3517,(R (R Z5679 u100 100) u127 127)⟩,⟨⟨(R Z885 u20 20),Z7061,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u57 Z2518 57),Z3859,(R Z5846 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6162,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1729,Z2842,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u71 Z320 71),(R Z6404 u85 85),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1993 7),(R u64 (R u62 Z3276 62) 64),(R (R Z5353 u90 90) u100 100)⟩,⟨⟨Z649,Z6702,Z649,Z649⟩,(R u76 Z2272 76),Z3595,(R Z5723 u124 124)⟩,⟨⟨Z1046,Z7612,Z1046,Z1046⟩,Z2602,(R (R (R Z4188 u20 20) u84 84) u127 127),Z5968⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6212,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1787,(R u57 Z2940 57),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6468 u85 85),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u121 Z2115 121),Z3372,(R (R Z5414 u90 90) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6832 u88 88),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u126 Z2380 126),Z3675,Z5768⟩,⟨⟨(R u7 Z1139 7),Z7820,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2649,(R Z4936 u127 127),Z6008⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6284,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1832,(R u121 Z2960 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z6528 u88 88),(R Z462 u12 12),(R Z462 u12 12)⟩,Z2188,Z3443,(R (R Z5505 u91 91) u127 127)⟩,⟨⟨(R Z780 u12 12),(R Z6890 u88 88),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2434,Z3776,(R Z5812 u124 124)⟩,⟨(R u121 Z1280 121),Z2693,(R Z5020 u127 127),Z6046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z1692 65),(R u126 Z2815 126),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩,⟨⟨Z294,(R Z6356 u85 85),Z294,Z294⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u121 Z3157 121) 126),(R Z5276 u127 127)⟩,⟨⟨Z599,Z6652,Z599,Z599⟩,Z2243,Z3546,(R Z5689 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7195 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2542 121),Z3866,(R Z5851 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6172,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1755,Z2858,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z327 71),Z6424,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u104 Z2070 104),Z3319,(R (R (R Z5362 u90 90) u100 100) u127 127)⟩,⟨⟨Z653,Z6713,Z653,Z653⟩,Z2295,Z3645,(R Z5737 u127 127)⟩,⟨⟨Z1079,(R Z7683 u85 85),Z1079,Z1079⟩,Z2610,(R Z4714 u124 124),Z5976⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6230,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1791,(R u57 Z2947 57),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6488 u85 85),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z2123 121),Z3384,(R (R Z5429 u91 91) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6863,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z2390 126),Z3710,(R Z5777 u124 124)⟩,⟨⟨(R u95 (R u71 Z1172 71) 95),Z7832,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2661,(R Z4955 u91 91),Z6020⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6300 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1839 u40 40),(R u121 Z2964 121),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R u76 Z481 76),Z6604,(R u76 Z481 76),(R u76 Z481 76)⟩,Z2207,Z3469,(R Z5571 u127 127)⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6897,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R (R Z2453 u103 103) u127 127),Z3805,Z5817⟩,⟨(R (R Z1313 u30 30) u58 58),Z2719,(R Z5041 u127 127),(R Z6054 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16951 ok16951)
