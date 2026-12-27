import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 828759099802157192) (lf 131956831969382) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8634058124478226382986) (lf 738675004706947098) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389599349) (lf 1062946276330930224) (lf 8389599349) (lf 8389599349))) (node (node (lf 147337511141389) (lf 1135014318682636312) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318524526761) (lf 131953073455150) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 130849266335795) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 999920069864292432) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393353) (lf 1116985075893731368) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 9371720695450234617886) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 8191048000041778364428) (lf 8657838173) (lf 8657838173)) (lf 9482761497348356702400)) (node (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080989267780206656) (lf 1581121) (lf 1581121)) (node (lf 1639370194860933164) (lf 129749620391950) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375425))) (node (node (node (lf 1138823) (lf 107213927612460) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 1144052853146370172) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 98417297195044) (lf 14966972615) (lf 14966972615)) (node (lf 16443547861) (lf 1062946276331094064) (lf 16443547861) (lf 16443547861))) (node (node (lf 96766755176584) (lf 131954482839580) (lf 96766755176584) (lf 96766755176584)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846119067) (lf 6051225685288554807304) (lf 16846119067) (lf 16846119067)) (lf 141304358985919)) (node (node (lf 8043618172539877081226) (lf 1035935128222482476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124059) (lf 8265006128515753967656) (lf 4094124059) (lf 4094124059)) (node (lf 7315693637) (lf 891789696731414540) (lf 7315693637) (lf 7315693637)) (lf 3211535)) (node (node (lf 95119098552483) (lf 1116998270033264704) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119024) (lf 1117024664419237990) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9298240007368016167084) (lf 792718202181648410) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 125353990381668) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 783713206245113886) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 12013142076) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 122052099571772) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537345157) (lf 1008893187278503966) (lf 10537345157) (lf 10537345157)) (node (lf 1466515) (lf 1144050654458658936) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 74772159889416) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808609)) (node (node (lf 120956816408716) (lf 131953073414190) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143297191) (lf 999876089399083020) (lf 131407143297191) (lf 131407143297191)) (lf 3326241)) (node (node (lf 8412526037914533249156) (lf 1026938372113596502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 74772159815688) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735727) (lf 1153006175592677402) (lf 140203907735727) (lf 140203907735727)) (lf 3277149))) (node (node (node (lf 1122313) (lf 878300893584719896) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 131952670801960) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255893) (lf 135805524607044) (lf 15101255893) (lf 15101255893)) (node (lf 9372081034554964132026) (lf 140746078945348) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 8781641045777941495816) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904001)) (node (node (lf 122058542669974) (lf 131954483036212) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523358271) (lf 8486529190285791756334) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 90165322481678) (lf 1925227) (lf 1925227)) (lf 3326257)) (node (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 990890333708189708) (lf 876635) (lf 876635)) (node (lf 140753663541424) (lf 891802890871013412) (lf 140753663541424) (lf 140753663541424)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 1342130966160048162) (lf 1144040758518464614) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 129757137707148) (lf 98416625942554) (lf 129757137707148) (lf 129757137707148)) (node (lf 8389566565) (lf 990888681219326000) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552868493) (lf 774704907143184412) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783081) (lf 864790094165835828) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255168603) (lf 140754065293392) (lf 8255168603) (lf 8255168603)) (node (lf 1153060609606910172) (lf 1062971565098647632) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738724379) (lf 1144006673658003496) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1080987066475216926) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 7305649320498383061004) (lf 17248821471) (lf 17248821471)) (lf 3318163)) (node (node (lf 15235063971) (lf 1144021520219095098) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 1144046259633373248) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127639781) (lf 1153030364848504846) (lf 139104127639781) (lf 139104127639781)) (lf 3547567))) (node (node (node (lf 1204363) (lf 98965711314996) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 756690508969213980) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 891809487940640816) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 8781641067768174051376) (lf 991351) (lf 991351))) (node (node (lf 11812348040) (lf 1135014318951071772) (lf 11812348040) (lf 11812348040)) (node (lf 8855301943827497320616) (lf 1026943870007279712) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057693) (lf 6493992579054663139336) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824415)) (node (node (lf 6241361947) (lf 1116999921515298860) (lf 6241361947) (lf 6241361947)) (node (lf 137451705688242) (lf 1117024660258488360) (lf 137451705688242) (lf 137451705688242)) (node (lf 59930162274341) (lf 1152998479011217420) (lf 59930162274341) (lf 59930162274341)) (lf 3375385)) (node (node (lf 125906229436579) (lf 1144019867797536832) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 806221308240166920) (lf 581699) (lf 581699)) (node (lf 9298240007367613317292) (lf 9445525683944693301274) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 16107307147) (lf 11074117765) (lf 11074117765)) (node (lf 129754184654988) (lf 963857191340261406) (lf 129754184654988) (lf 129754184654988)) (node (lf 1761367) (lf 120958292295740) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1071977664975962172) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295670941) (lf 131951999672350) (lf 14295670941) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 6420178592157042720796) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825498701911) (lf 990866690986770440) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 4228112411) (lf 1135002772938129454) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311917) (lf 1080987067414741036) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108016365720617126) (lf 8191345237617185357836) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309861)) (node (node (lf 6912548903) (lf 131955758227542) (lf 6912548903) (lf 6912548903)) (node (lf 4765294601) (lf 990890333439754248) (lf 4765294601) (lf 4765294601)) (node (lf 9372026984762366017710) (lf 1062934181703188506) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 963853892469833752) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635831471) (lf 837764098355052588) (lf 130854635831471) (lf 130854635831471)) (node (lf 15101255833) (lf 108863664291910) (lf 15101255833) (lf 15101255833)) (node (lf 70926889492541) (lf 1062971565098647620) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 954855489308098600) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 1080969474154692636) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 792710503452491788) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751809)) (node (node (lf 6509813789) (lf 1135014320561684532) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 7084387492795500675124) (lf 8523341855) (lf 8523341855)) (node (lf 893035) (lf 999895880608120846) (lf 893035) (lf 893035)) (lf 3522869)) (node (node (lf 2751766537) (lf 1144037463741677664) (lf 2751766537) (lf 2751766537)) (node (lf 1794253) (lf 98417296834574) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 1062939679261229092) (lf 2007267) (lf 2007267)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 107212585435160) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 138554572365948) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 98416626106394) (lf 7449747535) (lf 7449747535)) (node (lf 7852433461) (lf 1153018270220582960) (lf 7852433461) (lf 7852433461))) (node (node (lf 7527046286980775231620) (lf 878304192388087836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 1008908580776837178) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 630578719991365640) (lf 14967087323) (lf 14967087323)) (node (lf 70927023726687) (lf 1153052355081388112) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10404369013426366930962) (lf 837764098019508268) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 9372080983420424912926) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 792710504794947596) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 55528357437477) (lf 1008911878976176192) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575985) (lf 1135039062526099552) (lf 8657575985) (lf 8657575985)) (node (lf 139104396091597) (lf 130849266335758) (lf 139104396091597) (lf 139104396091597)) (lf 3293509))) (node (node (node (lf 1597587) (lf 105562781081664) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 837755302262030364) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 96765009854512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 120952453627964) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 774706006654812190) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 1144037460319125600) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441811996) (lf 738665111048454152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106302)) (node (node (lf 4093878285) (lf 878300895061114926) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 6862999537914772619308) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260004) (lf 999876089398984716) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244315)) (node (node (lf 125906229469349) (lf 1026937272601968724) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778691653) (lf 806234502379896840) (lf 6778691653) (lf 6778691653)) (node (lf 13503584176538450182222) (lf 999883785980313626) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539285))) (node (node (node (lf 1543626759) (lf 138548129915004) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 1134993977180651550) (lf 3288719375) (lf 3288719375)) (node (lf 14967038163) (lf 108859637678148) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 999907975236206660) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087250788484) (lf 1134993976845107230) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16443154597) (lf 1080950782456741916) (lf 16443154597) (lf 16443154597)) (node (lf 69825364418591) (lf 1152996279988027400) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361)) (node (node (lf 6375596047) (lf 954862086377865268) (lf 6375596047) (lf 6375596047)) (node (lf 95507501207548606221221916) (lf 9298185928430976794668) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6913040425) (lf 792718200033984526) (lf 6913040425) (lf 6913040425)) (lf 3260715)) (node (node (lf 11342766215) (lf 1026943869671735392) (lf 11342766215) (lf 11342766215)) (node (lf 663621) (lf 98415686041612) (lf 663621) (lf 663621)) (node (lf 9372022478413690945710) (lf 8781650062872800903194) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342687))) (node (node (node (lf 756688309476966532) (lf 1026927927625547800) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 131952939237420) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 999907980940656710) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419772) (lf 1153051255569743940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7895918115861830975622) (lf 1008898684836642856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 1080989265364287516) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 76971182768140) (lf 53332690051153) (lf 53332690051153)) (lf 141303956250849)) (node (node (lf 4362313753) (lf 954870335869190202) (lf 4362313753) (lf 4362313753)) (node (lf 17114341567) (lf 1080969476167958586) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 108856349261838) (lf 15906726115) (lf 15906726115)) (lf 3522871)) (node (node (lf 101716705222821) (lf 131956697751652) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 135802974158862) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 8707755005684329529380) (lf 2023603) (lf 2023603)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 107212988088350) (lf 1138821) (lf 1138821)) (node (lf 7315267629) (lf 1135043454868357240) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 98417297096740) (lf 5302181903) (lf 5302181903)) (node (lf 16712114357) (lf 8781541988576371720240) (lf 16712114357) (lf 16712114357))) (node (node (lf 1216014783430647814) (lf 1008913529384468508) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030833321) (lf 1008911879311720512) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 74770817335304) (lf 14967070931) (lf 14967070931)) (lf 115457138711701987074490430)) (node (node (lf 120409073885339) (lf 954870334929666092) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 8412490009113151242280) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 8707655913298387664908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685)) (node (node (lf 88255274378863047984037892) (lf 1035933476740448320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 9372081019704308629600) (lf 106115624272048) (lf 106115624272048)) (node (lf 139104127590573) (lf 738675005847797786) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 117657408987222) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 131951865495580) (lf 59927477723149) (lf 59927477723149)) (node (lf 1531287651155091538) (lf 12013043772) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2039929) (lf 140746078847036) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 837756401438113822) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 136355549151352) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 792708305771692040) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 10537361549) (lf 954870335063883822) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 134156258156708) (lf 891789697402585100) (lf 134156258156708) (lf 134156258156708)) (lf 3178785)) (node (node (lf 125906229436549) (lf 1117009268907638868) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 98415418048520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735787) (lf 990876586591420442) (lf 140203907735787) (lf 140203907735787)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 4228243471) (lf 864783497096069160) (lf 4228243471) (lf 4228243471)) (node (lf 14430036119) (lf 16576544836) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 120952453726276) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080579607) (lf 774711504212951080) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 105785658223678075989245982) (lf 1062924286098538504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304358969585)) (node (node (lf 104464276209814) (lf 1026927929504596020) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 7084387489496965791790) (lf 1564735) (lf 1564735)) (node (lf 991333) (lf 999883785980035086) (lf 991333) (lf 991333)) (lf 3211569)) (node (node (lf 11745419399) (lf 131956428857440) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 98415686483980) (lf 745551) (lf 745551)) (node (lf 141303419347121) (lf 90164517371940) (lf 141303419347121) (lf 141303419347121)) (lf 3309933))) (node (node (node (lf 1269899) (lf 131954482806808) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681343016) (lf 864786795630952494) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1117015867253227672) (lf 120958292295760) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139105067180253) (lf 1071965570347958342) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253527) (lf 1035920282600914984) (lf 1253527) (lf 1253527)) (node (lf 3825639465) (lf 7895981169550786134046) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 693631312455745548) (lf 6510338129) (lf 6510338129)) (lf 9482770506747171700928)) (node (node (lf 1297089471254331416) (lf 1026927929907249210) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 1080987068756918336) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 108856349327374) (lf 1941613) (lf 1941613)) (lf 3178813)) (node (node (lf 6789194545579406164104) (lf 1135032463510175844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925315) (lf 16576544782) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 1071946878650286116) (lf 1859763) (lf 1859763)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 3959808045) (lf 1117019160754192486) (lf 3959808045) (lf 3959808045)) (node (lf 15906611405) (lf 806234503587856410) (lf 15906611405) (lf 15906611405)) (node (lf 8121131109) (lf 1153018270220517424) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206988891270258692) (lf 1143997877564981272) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783085) (lf 1116988374764159022) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 130853897093200) (lf 6376104027) (lf 6376104027)) (node (lf 9445872513900345131228) (lf 1062970465587003472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 1116999921246863400) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 6862972508620426952734) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 8781343810401557757964) (lf 8657838161) (lf 8657838161)) (lf 3162371)) (node (node (lf 319523) (lf 1135009370007896122) (lf 319523) (lf 319523)) (node (lf 8657575999) (lf 9298185939426093072448) (lf 8657575999) (lf 8657575999)) (node (lf 1639378441399517228) (lf 130849266237454) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408193))) (node (node (node (lf 1204359) (lf 95667176431662) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 1144052856904466556) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 990882084149420068) (lf 16040714439) (lf 16040714439)) (node (lf 16443547829) (lf 1071953475720052784) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731932296) (lf 1116978478823964700) (lf 9731932296) (lf 9731932296)) (node (lf 132504104607913) (lf 1144019868133081152) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 693629113432489992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 1286173) (lf 131952939196460) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1080987067146305576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 76971183144972) (lf 7315693605) (lf 7315693605)) (lf 3260687)) (node (node (lf 99517145063587) (lf 1116999922857476160) (lf 99517145063587) (lf 99517145063587)) (node (lf 140750441873584) (lf 1135043461646352504) (lf 140750441873584) (lf 140750441873584)) (node (lf 8855504637150434525356) (lf 8117360110635189665818) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211601))) (node (node (node (lf 1122437) (lf 125357412974692) (lf 1122437) (lf 1122437)) (node (lf 96768634421388) (lf 810734804009386014) (lf 96768634421388) (lf 96768634421388)) (node (lf 1810645) (lf 7986610236) (lf 1810645) (lf 1810645)) (node (lf 1153058410315284664) (lf 129749620490300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990681) (lf 1026907585788018718) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 1144052853481914492) (lf 1482805) (lf 1482805)) (node (lf 9298154428528259072156) (lf 1071931485487333384) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808577)) (node (node (lf 1302559) (lf 131954482987054) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 9298023798844391161900) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108016365720846534) (lf 1062926485121794060) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 1026938375871692886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 98415418146824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485287) (lf 891797393983979546) (lf 140203773485287) (lf 140203773485287)) (lf 3293533))) (node (node (node (lf 2751668233) (lf 864774700667502616) (lf 2751668233) (lf 2751668233)) (node (lf 104465417232550) (lf 1116985076229275688) (lf 104465417232550) (lf 104465417232550)) (node (lf 16711868629) (lf 130849266237491) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 999920069864292420) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 837761898996252712) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 9445723832432693313544) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358772929)) (node (node (lf 999903581552459926) (lf 1116991672963498036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 9150611976940543574062) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 96761587040270) (lf 7449976939) (lf 7449976939)) (lf 3375413)) (node (node (lf 2751782921) (lf 1135030260728823904) (lf 2751782921) (lf 2751782921)) (node (lf 1486246157188972610) (lf 999897532962947084) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140753663525040) (lf 90165322743844) (lf 140753663525040) (lf 140753663525040)) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 1342130966965370924) (lf 1144040762276560998) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695823) (lf 98416626008090) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 999895880608284720) (lf 8389566549) (lf 8389566549))) (node (node (lf 6346382602072256233604) (lf 878296495806578716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524493969) (lf 1008905282241953844) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376087579) (lf 999920075568562268) (lf 6376087579) (lf 6376087579)) (node (lf 1139548161054703836) (lf 1071978764487606352) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404224882845128286226) (lf 1144021519011135528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 9371954882630858309662) (lf 12416622761) (lf 12416622761)) (node (lf 17248821469) (lf 738667310071709708) (lf 17248821469) (lf 17248821469)) (lf 3416479)) (node (node (lf 1017911383462019235) (lf 954868683447631936) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 1080987070099095636) (lf 8657575997) (lf 8657575997)) (node (lf 139104396091621) (lf 120952453726222) (lf 139104396091621) (lf 139104396091621)) (lf 3195205))) (node (node (node (lf 1335435) (lf 107214464483380) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 774704907478728732) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 891811144321777712) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 8781650074967428808752) (lf 1040503) (lf 1040503))) (node (node (lf 96766755176584) (lf 1144000076588236828) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855234388183685070992) (lf 131956428898400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839366271999406669852) (lf 738665109706276872) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824383)) (node (node (lf 33537051025421) (lf 1135001673426501676) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 7084333445201925619756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681061) (lf 891789696731480076) (lf 130307497681061) (lf 130307497681061)) (lf 3408153)) (node (node (lf 99517413531813) (lf 1144021520621748288) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 98415417606152) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 84666959233050) (lf 1957999) (lf 1957999)) (lf 3375445))) (node (node (node (lf 1351813) (lf 16107724944) (lf 1351813) (lf 1351813)) (node (lf 129753983254668) (lf 1008893187614048286) (lf 129753983254668) (lf 129753983254668)) (node (lf 12618104422856248672278) (lf 122057803939900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 1153051255569743932) (lf 8523833403) (lf 8523833403))) (node (node (lf 810733705035399300) (lf 131954482855966) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11363716797751741530148) (lf 6862900449926877265948) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690001951) (lf 999873890375729160) (lf 53332690001951) (lf 53332690001951)) (lf 70926889394241)) (node (node (lf 6375596059) (lf 1135014320159031342) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311901) (lf 9371954890327439704108) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870067985174806694) (lf 8781641047976964751372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162411)) (node (node (lf 6912598055) (lf 1135024763170685014) (lf 6912598055) (lf 6912598055)) (node (lf 663623) (lf 999897532694511624) (lf 663623) (lf 663623)) (node (lf 8855513644349823500462) (lf 1071941381092147226) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277151))) (node (node (node (lf 6198790635083801870468) (lf 1008889888743620632) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176731410598) (lf 864785696119324716) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711868569) (lf 135802974240838) (lf 16711868569) (lf 16711868569)) (node (lf 70926889361469) (lf 1071978764487606340) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 9298023790048298139676) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 76969840590860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224686305)) (node (node (lf 4362330137) (lf 1144021519816441908) (lf 4362330137) (lf 4362330137)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 909419) (lf 1071953475719790606) (lf 909419) (lf 909419)) (lf 3359031)) (node (node (lf 3288670217) (lf 1035953267949748324) (lf 3288670217) (lf 3288670217)) (node (lf 1925325) (lf 12012978190) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 1071946878650187812) (lf 2007251) (lf 2007251)) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 85771571781660) (lf 548899) (lf 548899)) (node (lf 3288703013) (lf 138554572824700) (lf 3288703013) (lf 3288703013)) (node (lf 5436465167) (lf 990890334647713818) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 891809488611885104) (lf 16980582645) (lf 16980582645))) (node (node (lf 25840603750407) (lf 864776899690758172) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849681) (lf 1135009370343440442) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853203) (lf 8190984947447971807240) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634747998) (lf 9445732885811436437596) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10404369013426501148690) (lf 878304193461829676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 6420241649148895789096) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 7305703363693911605260) (lf 15772459235) (lf 15772459235)) (lf 3178765)) (node (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 1144046261780856928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104396091565) (lf 140746078945294) (lf 139104396091565) (lf 139104396091565)) (lf 3342661))) (node (node (node (lf 1597603) (lf 107215269789760) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 864776900026302492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 990888681219186736) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 122052099473468) (lf 2089207) (lf 2089207))) (node (node (lf 1237139) (lf 878296495940796446) (lf 1237139) (lf 1237139)) (node (lf 434227) (lf 1035953268285292644) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 8117306057544056471560) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099733975230)) (node (node (lf 6241361933) (lf 837765197531136046) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026797) (lf 7084360466799689891884) (lf 35738222026797) (lf 35738222026797)) (node (lf 129757741858980) (lf 1062926485121695756) (lf 129757741858980) (lf 129757741858980)) (lf 3277083)) (node (node (lf 125905424130181) (lf 1026937276360065108) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 806241099449761800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503516619794991923246) (lf 1071941381091983386) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 138551552508028) (lf 2617368583) (lf 2617368583)) (node (lf 7449485359) (lf 1144001176435408926) (lf 7449485359) (lf 7449485359)) (node (lf 14430134471) (lf 135802974158916) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 1062958370958917700) (lf 16980599003) (lf 16980599003))) (node (node (lf 954862087519223940) (lf 1135014319085289502) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1098979476296319140) (lf 9371657643955939688476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105784551419033653416149022) (lf 891787498379329544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002353)) (node (node (lf 52228882915343) (lf 1008905281906409524) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 1080990365949673516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 991335) (lf 84666422083598) (lf 991335) (lf 991335)) (lf 3309867)) (node (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 5436383241) (lf 806229005090111500) (lf 5436383241) (lf 5436383241)) (node (lf 141303419363565) (lf 792723698934480932) (lf 141303419363565) (lf 141303419363565)) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 1035911486507892760) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416622125) (lf 1116987275252531244) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950489) (lf 1112511167039520838) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658288700) (lf 990900775847329862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1117024659453181980) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 999876089398542348) (lf 70925010329693) (lf 70925010329693)) (lf 141303956250817)) (node (node (lf 6510092317) (lf 1008908580441292858) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 5369200654) (lf 16846266603) (lf 16846266603)) (lf 3359035)) (node (node (lf 97318121808009) (lf 1117018061242564708) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 5369126926) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 990882084149657636) (lf 2056419) (lf 2056419)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 92368641548328) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 1135043458626453624) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 891802890870874148) (lf 7449862223) (lf 7449862223)) (node (lf 16980549861) (lf 9445624775231123537968) (lf 16980549861) (lf 16980549861))) (node (node (lf 1216014783430770703) (lf 1026906486276390940) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751766673) (lf 1026926277821235264) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 74771354206216) (lf 16846151899) (lf 16846151899)) (lf 115457101795695841518534718)) (node (node (lf 6862900449933387776138) (lf 1008900883859898412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 1080958479843557416) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8781442889593360089100) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 88255274414891845003001860) (lf 1035935129564659776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231119024) (lf 1080990369707769956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497500845) (lf 7305649328194964455450) (lf 130307497500845) (lf 130307497500845)) (lf 3260747))) (node (node (node (lf 2483134469) (lf 117660831580246) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1116978479159509020) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685304900) (lf 108856349261875) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 13872528070710259515448) (lf 108857020432444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 864777999202385950) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 138554572406908) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 792708306576998408) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841401)) (node (node (lf 14832345243) (lf 1008901983371526190) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504349) (lf 8412580083304722071596) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 1135023667417153620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575865442498) (lf 135798813392904) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140203907735783) (lf 999883785980379162) (lf 140203907735783) (lf 140203907735783)) (lf 3539287))) (node (node (node (lf 13355786375) (lf 711652313336627224) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 1008898685172187176) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 120958292295748) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816699) (lf 122052099571780) (lf 17114816699) (lf 17114816699))) (node (node (lf 5838675991) (lf 878296496611885096) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 7084324429206577840156) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 1071931485487497224) (lf 123710025162911) (lf 123710025162911)) (lf 141304358969569)) (node (node (lf 122056462254230) (lf 1035926879670681652) (lf 122056462254230) (lf 122056462254230)) (node (lf 4362592315) (lf 8412580084404233699374) (lf 4362592315) (lf 4362592315)) (node (lf 8120999977) (lf 1071941381091704846) (lf 8120999977) (lf 8120999977)) (lf 3244337)) (node (node (lf 15503581351) (lf 131956428505155) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 891811141905858572) (lf 876623) (lf 876623)) (node (lf 140753663541484) (lf 891802890870947876) (lf 140753663541484) (lf 140753663541484)) (lf 3342701))) (node (node (node (lf 1155085) (lf 1116976279800709144) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 1008901983707070510) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136353804877976) (lf 120954265763920) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224719085) (lf 1153030364848586822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416393353) (lf 1035935127954047016) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 8264916051025648255006) (lf 3825639449) (lf 3825639449)) (node (lf 8657838175) (lf 693631312992616460) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171569856)) (node (node (lf 1297089473536049180) (lf 131953878720570) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325167) (lf 9150593972437638709312) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478821) (lf 5369266190) (lf 68726792478821) (lf 68726792478821)) (lf 3309885)) (node (node (lf 828759099802173604) (lf 1144039659006836836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 120958292295694) (lf 1925339) (lf 1925339)) (node (lf 1728691) (lf 1153011673150914596) (lf 1728691) (lf 1728691)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 7181131821) (lf 1117019164512288870) (lf 7181131821) (lf 7181131821)) (node (lf 14832738445) (lf 792718200235491354) (lf 14832738445) (lf 14832738445)) (node (lf 8121131093) (lf 891809487940780080) (lf 8121131093) (lf 8121131093))) (node (node (lf 95118293082253) (lf 878288799225069596) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524526737) (lf 1135002773273673774) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241869851) (lf 135805658841168) (lf 6241869851) (lf 6241869851)) (node (lf 1153060609606975724) (lf 1071977664975962192) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 32437673631771) (lf 1134999474403246120) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 738667308729532428) (lf 15101321437) (lf 15101321437)) (lf 3195139)) (node (node (lf 811043) (lf 1135014320964337722) (lf 811043) (lf 811043)) (node (lf 4362575929) (lf 1117024661869101120) (lf 4362575929) (lf 4362575929)) (node (lf 13429788191944845590572) (lf 140746078846990) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961))) (node (node (node (lf 1335431) (lf 95667175841838) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 864774701003046936) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 1062947929356861476) (lf 16040845519) (lf 16040845519)) (node (lf 16443416757) (lf 1153018270220681264) (lf 16443416757) (lf 16443416757))) (node (node (lf 96766755176584) (lf 1116999920441557020) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030800529) (lf 1008923973939626070) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810525) (lf 693629113969360904) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 1946378253) (lf 131954482970668) (lf 1946378253) (lf 1946378253)) (node (lf 138001528610971) (lf 1080989266169593896) (lf 138001528610971) (lf 138001528610971)) (node (lf 6778560549) (lf 990868890009960460) (lf 6778560549) (lf 6778560549)) (lf 3293455)) (node (node (lf 125905424130211) (lf 1135012668542779456) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 1144050660901109880) (lf 1597507) (lf 1597507)) (node (lf 9298240007368015970476) (lf 8191147086930162090010) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260753))) (node (node (node (lf 11074084997) (lf 126453502009446) (lf 11074084997) (lf 11074084997)) (node (lf 129754184655012) (lf 837756401773658142) (lf 129754184655012) (lf 129754184655012)) (node (lf 2007253) (lf 16576544828) (lf 2007253) (lf 2007253)) (node (lf 2056315) (lf 130849266335804) (lf 2056315) (lf 2056315))) (node (node (lf 14295474329) (lf 1026927928028200990) (lf 14295474329) (lf 14295474329)) (node (lf 11363464596172608782372) (lf 1080987066072563736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9298167940976408625308) (lf 891787497708224520) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023611969)) (node (node (lf 2080595991) (lf 1116988374428614702) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977629) (lf 8265105209906579554348) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846502) (lf 1071933684510752780) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 1035945571368353878) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436399685) (lf 135798813491208) (lf 5436399685) (lf 5436399685)) (node (lf 140203773452463) (lf 990876586591518746) (lf 140203773452463) (lf 140203773452463)) (lf 3342685))) (node (node (node (lf 9740061028098481635332) (lf 878307490654584856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731410598) (lf 783720902826508332) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150809) (lf 130853897093188) (lf 14430150809) (lf 14430150809)) (node (lf 70926889607277) (lf 1062970465587003460) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14429659287) (lf 864783496760524840) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 8781650052977196253192) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751857)) (node (node (lf 2080612377) (lf 1116999922052169780) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 9150620984139798331438) (lf 8523341883) (lf 8523341883)) (node (lf 7315742819) (lf 891809487940616206) (lf 7315742819) (lf 7315742819)) (lf 3391797)) (node (node (lf 26940786647049) (lf 1135030264486920288) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695949) (lf 1062947927746248716) (lf 1695949) (lf 1695949)) (node (lf 111830139851395718072385586) (lf 990882084149559332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3309953) (lf 548871) (lf 548871)) (node (lf 1342130966965354530) (lf 136355549110392) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436465223) (lf 891811142845382682) (lf 5436465223) (lf 5436465223)) (node (lf 8389566517) (lf 1062946276330995760) (lf 8389566517) (lf 8389566517))) (node (node (lf 7526974222789667537028) (lf 878300893853155356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849705) (lf 1135006071808557108) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586587) (lf 1062971569863491678) (lf 6107586587) (lf 6107586587)) (node (lf 1153060609204256988) (lf 1153043558988234832) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10404368998033204142098) (lf 878297596391964716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 1080989265498505246) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 8707601870102859120652) (lf 140752589668572) (lf 140752589668572)) (lf 3547567)) (node (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 1080987070233313366) (lf 70922862534705) (lf 70922862534705)) (node (lf 132507057823949) (lf 122052099571726) (lf 132507057823949) (lf 132507057823949)) (lf 3227973))) (node (node (node (lf 1597579) (lf 102264246198330) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 783712106733486108) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 96762392371248) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 108856349327420) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 1144021518205829148) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 1117015862554853472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12839492374438441861148) (lf 738665110243147784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 51129237069837) (lf 1135014320024813612) (lf 51129237069837) (lf 51129237069837)) (node (lf 137451504287898) (lf 8486285994806401679404) (lf 137451504287898) (lf 137451504287898)) (node (lf 134706081079461) (lf 76971183210508) (lf 134706081079461) (lf 134706081079461)) (lf 3162395)) (node (node (lf 95119098552453) (lf 963886881576763476) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 693629112828510216) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 84667764539418) (lf 69826438324271) (lf 69826438324271)) (lf 3391829))) (node (node (node (lf 1105927) (lf 136349106659448) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1026907586123563038) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104419007622332438) (lf 108856349327411) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255266875) (lf 108857020432452) (lf 8255266875) (lf 8255266875))) (node (node (lf 954848893111255172) (lf 1116979578335592478) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622757) (lf 7084261378811794538524) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701855) (lf 1062924286098440200) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 2080563215) (lf 1144009972192886830) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 8486529189186280128556) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121016421) (lf 8781650055176219508748) (lf 8121016421) (lf 8121016421)) (lf 3195179)) (node (node (lf 11342766243) (lf 1135024766928781398) (lf 11342766243) (lf 11342766243)) (node (lf 5436399625) (lf 1062947927477813256) (lf 5436399625) (lf 5436399625)) (node (lf 9372026984762365821102) (lf 1153006175592775706) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293535))) (node (node (node (lf 684626317392527492) (lf 1008913529116033048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130854635823270) (lf 1008900884195442732) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711950549) (lf 990900781685899334) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366077) (lf 1153043558988234820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429708439) (lf 963862688562855976) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 9371810766343270563868) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 76970377461772) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224686273)) (node (node (lf 6509813785) (lf 864793392365174842) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 1080969475765305396) (lf 12953575599) (lf 12953575599)) (node (lf 876643) (lf 1153018270220419086) (lf 876643) (lf 876643)) (lf 3424567)) (node (node (lf 97318121824421) (lf 1035953271707844708) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 12013043726) (lf 1679499) (lf 1679499)) (node (lf 2007219) (lf 891802891542118436) (lf 2007219) (lf 2007219)) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 107212853870620) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4094042157) (lf 139654083993726) (lf 4094042157) (lf 4094042157)) (node (lf 6375989319) (lf 1062947928685772826) (lf 6375989319) (lf 6375989319)) (node (lf 16712114405) (lf 8117459201921619902512) (lf 16712114405) (lf 16712114405))) (node (node (lf 1215997190170861574) (lf 878307490923020316) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751766697) (lf 954868683783176256) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846135515) (lf 8781280757807751200776) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 102815008792731) (lf 864785695783780396) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 7084324435803647606824) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 792710505600253964) (lf 15772475619) (lf 15772475619)) (lf 3195149)) (node (node (lf 55528894341157) (lf 1026926277485690944) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9298276029010826690656) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057627309) (lf 1071978764487606286) (lf 132507057627309) (lf 132507057627309)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 116557897359444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 1026906486611935260) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045637) (lf 1153018270220443696) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 129749620391996) (lf 2023655) (lf 2023655))) (node (node (lf 1269907) (lf 783713205909569566) (lf 1269907) (lf 1269907)) (node (lf 483379) (lf 131956697333860) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 8191093033839028895752) (lf 123709890928797) (lf 123709890928797)) (lf 9445881518900173848766)) (node (node (lf 6241624093) (lf 864786795295408174) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155788370084) (lf 1071933684510654476) (lf 134155788370084) (lf 134155788370084)) (lf 3293467)) (node (node (lf 99517413499013) (lf 1035944475614822484) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 74770817638408) (lf 1630279) (lf 1630279)) (node (lf 13503584176538449985582) (lf 891797393312874522) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408215))) (node (node (node (lf 4764852231) (lf 139647641542782) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 783718703803252776) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038151) (lf 12013142084) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 1071965570347876420) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087519273092) (lf 1144001176099864606) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 466967) (lf 1080956280014962716) (lf 466967) (lf 466967)) (node (lf 105785658228184424664121374) (lf 990866690986868744) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002337)) (node (node (lf 122606218076311) (lf 1008913530995081268) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 1144046258291195948) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121016361) (lf 84666958954510) (lf 8121016361) (lf 8121016361)) (lf 3326251)) (node (node (lf 11745419427) (lf 1035951068926492768) (lf 11745419427) (lf 11745419427)) (node (lf 565257) (lf 76969840893964) (lf 565257) (lf 565257)) (node (lf 132507192107185) (lf 7305703376888051138596) (lf 132507192107185) (lf 132507192107185)) (lf 3178861))) (node (node (node (lf 756688309946753156) (lf 1035935126880305176) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 35737416622121) (lf 1135001673762045996) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354475983060) (lf 1062958375723958342) (lf 136354475983060) (lf 136354475983060)) (node (lf 141304224768237) (lf 999907975236288582) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1261038683667218440) (lf 1026913083346157608) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 1071933684510212108) (lf 6510338141) (lf 6510338141)) (lf 141303419248833)) (node (node (lf 6510092313) (lf 1008913531397734458) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 1080987068354265146) (lf 12819325087) (lf 12819325087)) (node (lf 16040943843) (lf 122052099407886) (lf 16040943843) (lf 16040943843)) (lf 3391803)) (node (node (lf 101716168319113) (lf 1117018065000661092) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 12013142030) (lf 1695883) (lf 1695883)) (node (lf 2056371) (lf 999889283538616356) (lf 2056371) (lf 2056371)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 107213659177000) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 1144050654123114616) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 891811143516471332) (lf 6375989263) (lf 6375989263)) (node (lf 16980549845) (lf 990888681219424304) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961593105864873598982) (lf 1026927927893983260) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132504104607917) (lf 131954281414720) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 74772159512584) (lf 14967070875) (lf 14967070875)) (lf 141304358985967)) (node (node (lf 8043492070650799079562) (lf 1026915282369413164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405299277976) (lf 8412499016312405999656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 9445525676248111906828) (lf 59930162520133) (lf 59930162520133)) (lf 3326221)) (node (node (lf 88255274414894044026257412) (lf 131954281373760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 1117024664285020260) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104127393965) (lf 738675006653104154) (lf 139104127393965) (lf 139104127393965)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 123154967126112) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1134992877669023772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 108863664209980) (lf 14832804051) (lf 14832804051)) (node (lf 17249018101) (lf 990900775847247932) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537345171) (lf 878307491057238046) (lf 10537345171) (lf 10537345171)) (node (lf 1532083) (lf 139654084034686) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 8117360100739585015816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841377)) (node (node (lf 121506572230797) (lf 1026916381881040942) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 8486367059599694495788) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927751) (lf 8781541968785162420236) (lf 7449927751) (lf 7449927751)) (lf 3277089)) (node (node (lf 8412526040113757855906) (lf 1144030866671910996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963883583311200390) (lf 891787497708085256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192058031) (lf 1062934181703090202) (lf 132507192058031) (lf 132507192058031)) (lf 3178845))) (node (node (node (lf 13355901063) (lf 756688309610414104) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 1026913083681701928) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609976533143) (lf 122057803939908) (lf 122609976533143) (lf 122609976533143)) (node (lf 16846250171) (lf 129749620490308) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838725143) (lf 783718703467708456) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 9297933718055750565916) (lf 1515687) (lf 1515687)) (node (lf 123710025097375) (lf 1152996279988125704) (lf 123710025097375) (lf 123710025097375)) (lf 141304358969537)) (node (node (lf 999903581552459926) (lf 1035935128759353396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 1080969475362652206) (lf 4362592303) (lf 4362592303)) (node (lf 827433) (lf 90164517175310) (lf 827433) (lf 827433)) (lf 3260721)) (node (node (lf 15503515783) (lf 131956429316192) (lf 15503515783) (lf 15503515783)) (node (lf 745539) (lf 98415686582284) (lf 745539) (lf 745539)) (node (lf 132507124990128) (lf 90165322678308) (lf 132507124990128) (lf 132507124990128)) (lf 3162479))) (node (node (node (lf 147336437276676) (lf 1116999920173121560) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369129474381430828) (lf 1026916382216585262) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 136354475983000) (lf 122057803939920) (lf 136354475983000) (lf 136354475983000)) (node (lf 141304224719069) (lf 9445723866517553774662) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253513) (lf 131952670761000) (lf 1253513) (lf 1253513)) (node (lf 8120639541) (lf 8412490003615593103390) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 693631313797922828) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506746634698944)) (node (node (lf 1297089473536049176) (lf 131954483085370) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325151) (lf 9298167925027583557696) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 120952453627918) (lf 68726792429613) (lf 68726792429613)) (lf 3326269)) (node (node (lf 792726454291169416) (lf 1144039662764933220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794187) (lf 122057803939854) (lf 1794187) (lf 1794187)) (node (lf 9224480056518695862450) (lf 96761587138608) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 1342104577880981538) (lf 1135033563021803622) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906480269) (lf 84666422288410) (lf 15906480269) (lf 15906480269)) (node (lf 8121131061) (lf 96762392510512) (lf 8121131061) (lf 8121131061))) (node (node (lf 112710479126669) (lf 756690508633669660) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030849709) (lf 837768496401563700) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087635) (lf 140749501890640) (lf 6376087635) (lf 6376087635)) (node (lf 1153060609606975708) (lf 1153042459476590672) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 32437539397651) (lf 1135014319756378152) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120639513) (lf 1080969474288910366) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490653) (lf 738667309266403340) (lf 141302345490653) (lf 141302345490653)) (lf 3227907)) (node (node (lf 11208532131) (lf 1144016569262653498) (lf 11208532131) (lf 11208532131)) (node (lf 4362575921) (lf 1135039060378615872) (lf 4362575921) (lf 4362575921)) (node (lf 1639378441399468076) (lf 108857020432398) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3522881))) (node (node (node (lf 1597575) (lf 107214061830190) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 711654512695427100) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 98418102403120) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298276040562678857908) (lf 8707854091473201627184) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11812348044) (lf 1134992877333479452) (lf 11812348044) (lf 11812348044)) (node (lf 132504104607889) (lf 1144031962760986710) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725987057749) (lf 693629114774667272) (lf 68725987057749) (lf 68725987057749)) (lf 141304358756543)) (node (node (lf 4093878299) (lf 1116987274916986924) (lf 4093878299) (lf 4093878299)) (node (lf 104466155454618) (lf 1080990365681238056) (lf 104466155454618) (lf 104466155454618)) (node (lf 64328745918533) (lf 1071933684510588940) (lf 64328745918533) (lf 64328745918533)) (lf 3326223)) (node (node (lf 99517413499043) (lf 1135014321366990912) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 1144052859924365436) (lf 565315) (lf 565315)) (node (lf 9298226494919463764140) (lf 8781442897289941483546) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293521))) (node (node (node (lf 1155205) (lf 126456924602470) (lf 1155205) (lf 1155205)) (node (lf 1062946280693858444) (lf 864777999537930270) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482325) (lf 120952453562419) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 140746078945340) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295670937) (lf 1035935127282958366) (lf 14295670937) (lf 14295670937)) (node (lf 93091568025198314593337380) (lf 6346391615862070296604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 74772159954952) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 2080595983) (lf 1116999921649516590) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311925) (lf 9371909854331165917228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108012517094375590) (lf 1152998479011381260) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227941)) (node (node (lf 3154452519) (lf 131955757768790) (lf 3154452519) (lf 3154452519)) (node (lf 581701) (lf 990866690986631176) (lf 581701) (lf 581701)) (node (lf 9372026984762366017742) (lf 999883785980477466) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162463))) (node (node (node (lf 92918464454791) (lf 954870333587488792) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853696299174) (lf 810742500590780460) (lf 130853696299174) (lf 130853696299174)) (node (lf 16711950551) (lf 135805658841156) (lf 16711950551) (lf 16711950551)) (node (lf 70926889492573) (lf 1071977664975962180) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 8412580074508629049372) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 9445732839631948070920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751841)) (node (node (lf 4362330141) (lf 1135006071473012788) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 1144046258425413678) (lf 8523341871) (lf 8523341871)) (node (lf 8255283307) (lf 96762392346638) (lf 8255283307) (lf 8255283307)) (lf 3506485)) (node (node (lf 3288670245) (lf 1144037459983581280) (lf 3288670245) (lf 3288670245)) (node (lf 1679555) (lf 98416625664014) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 999889283538518052) (lf 2056437) (lf 2056437)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 83572548526104) (lf 286739) (lf 286739)) (node (lf 1342130966965370914) (lf 136355549569144) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376005711) (lf 1112497969947000858) (lf 6376005711) (lf 6376005711)) (node (lf 7852564533) (lf 1071953475719954480) (lf 7852564533) (lf 7852564533))) (node (node (lf 7527046280383705464964) (lf 837755301926486044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783057) (lf 864793392700719162) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255135771) (lf 630578719186059272) (lf 8255135771) (lf 8255135771)) (node (lf 2089087) (lf 1071986461069115472) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501156891) (lf 878300894926897196) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 1144046257351671838) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 9445471633052583362572) (lf 6913040483) (lf 6913040483)) (lf 3383707)) (node (node (lf 29140078370853) (lf 963875882702389312) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575993) (lf 1117024664016584800) (lf 8657575993) (lf 8657575993)) (node (lf 132507057823917) (lf 129749620490254) (lf 132507057823917) (lf 132507057823917)) (lf 3260741))) (node (node (node (lf 1335443) (lf 107214867136570) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 810733704497758236) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134419) (lf 98418102501424) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 5369266236) (lf 974935) (lf 974935))) (node (node (lf 1812127763) (lf 756691608145297438) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 1135030261064368224) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492372788973043740) (lf 7305649318299359805448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106334)) (node (node (lf 51131384569883) (lf 1144008872681259052) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 9150368781461153497132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134156258156770) (lf 990868890010025996) (lf 134156258156770) (lf 134156258156770)) (lf 3195163)) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 806229004821676040) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 990876586591354906) (lf 69826438291503) (lf 69826438291503)) (lf 3490133))) (node (node (node (lf 1006706695) (lf 136352529252472) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 131951999713310) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 108863664209988) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114833147) (lf 990900775847247940) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087519273106) (lf 1116999920575774750) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16443187381) (lf 8412426952121298173980) (lf 16443187381) (lf 16443187381)) (node (lf 69825364451359) (lf 1071931485487398920) (lf 69825364451359) (lf 69825364451359)) (lf 14167680482238421270592)) (node (node (lf 4228112399) (lf 878307492533633076) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 9150611975841031946284) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 9445795892225754628108) (lf 843877) (lf 843877)) (lf 3244331)) (node (node (lf 11745435815) (lf 1144031962425442390) (lf 11745435815) (lf 11745435815)) (node (lf 581641) (lf 1153057303420731400) (lf 581641) (lf 581641)) (node (lf 9372026984762097385646) (lf 8191345245313766752282) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3318163))) (node (node (node (lf 756683911430455428) (lf 1026904287253135384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 1026915282704957484) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 1112510067527876678) (lf 15101239449) (lf 15101239449)) (node (lf 68726792364093) (lf 1071986461069115460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 1080987066340999196) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 891789696731037708) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 6510092319) (lf 878307492936286266) (lf 6510092319) (lf 6510092319)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 4563894286) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 92919941079177) (lf 131956697292900) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 108863664209934) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 8191246171619522560036) (lf 2056439) (lf 2056439)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 86871083409438) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 139654084452478) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 98417297031204) (lf 7449731143) (lf 7449731143)) (node (lf 16712114389) (lf 8191246178216592326704) (lf 16712114389) (lf 16712114389))) (node (node (lf 1216014782356905990) (lf 954870333855924252) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318390276241) (lf 963875883037933632) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853147) (lf 738665108095483912) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 120407194837147) (lf 878307491996762156) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 8264916056523206393896) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 8117360102938608271372) (lf 15504007331) (lf 15504007331)) (lf 3244301)) (node (node (lf 88255274414894044227608610) (lf 1026927930309902400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695665) (lf 9372063005305799114848) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127590605) (lf 738675005310926874) (lf 139104127590605) (lf 139104127590605)) (lf 3162443))) (node (node (node (lf 872488965) (lf 116561319952468) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1035913685866692636) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 1153018270221000752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 130849266237500) (lf 2023639) (lf 2023639))) (node (node (lf 1728659) (lf 878300893987373086) (lf 1728659) (lf 1728659)) (node (lf 417827) (lf 1117018061578109028) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 9445471630853560107016) (lf 139103322218653) (lf 139103322218653)) (lf 9408965512754617893054)) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008066820260004) (lf 1152998479011282956) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326235)) (node (node (lf 125906229502117) (lf 131955624009812) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 98415417982984) (lf 6912925767) (lf 6912925767)) (node (lf 110621361574202983892762670) (lf 84667764604954) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 139651064135806) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 837761899331797032) (lf 3154436111) (lf 3154436111)) (node (lf 14967038103) (lf 7986610244) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 1153030364848504900) (lf 17114816747) (lf 17114816747))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 6420241642551826022428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424395685918) (lf 999873890375827464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002305)) (node (node (lf 122608365592731) (lf 1026919680415924276) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899516968988) (lf 7084360467899201519662) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 843817) (lf 84667764260878) (lf 843817) (lf 843817)) (lf 3178801)) (node (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 663561) (lf 98415686418444) (lf 663561) (lf 663561)) (node (lf 141303419363505) (lf 792723699739787300) (lf 141303419363505) (lf 141303419363505)) (lf 3195245))) (node (node (node (lf 1155211) (lf 131951597019160) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 810743600102408238) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159665344664) (lf 120952453726259) (lf 123159665344664) (lf 123159665344664)) (node (lf 141304224768221) (lf 1062958370958999622) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10268893321) (lf 1026927928699289640) (lf 10268893321) (lf 10268893321)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 6493947545257412608012) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171700960)) (node (node (lf 1297071879068287000) (lf 1026922978950807610) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325179) (lf 8412724209487914467392) (lf 17114325179) (lf 17114325179)) (node (lf 16846282987) (lf 130849266171918) (lf 16846282987) (lf 16846282987)) (lf 3440955)) (node (node (lf 101716705222793) (lf 1135032459752079460) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 7986610190) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 1062939679261327396) (lf 1859795) (lf 1859795)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 94567664803884) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 1144050657881211000) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 90165322604580) (lf 7449731087) (lf 7449731087)) (node (lf 16980549813) (lf 999895880608383024) (lf 16980549813) (lf 16980549813))) (node (node (lf 97316510998665) (lf 131951865454620) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 1116998270368809024) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569883) (lf 1071931485486956552) (lf 14698569883) (lf 14698569883)) (lf 141304358985951)) (node (node (lf 8043618171440365453450) (lf 1026927928967725100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 8486285992607378423848) (lf 1531963) (lf 1531963)) (node (lf 59930162520101) (lf 76970377838604) (lf 59930162520101) (lf 59930162520101)) (lf 3162383)) (node (node (lf 88255274414894044227608580) (lf 131954483134528) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441922736) (lf 1135039062794535012) (lf 140750441922736) (lf 140750441922736)) (node (lf 9298240007368016167116) (lf 792718201376342042) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 123158389719136) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 756691608480841758) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 5369200691) (lf 1745107) (lf 1745107)) (node (lf 16712114361) (lf 120952453726268) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990675) (lf 954870333990141982) (lf 12147990675) (lf 12147990675)) (node (lf 1466531) (lf 1135043455203901560) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 74771354583048) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841345)) (node (node (lf 14832345229) (lf 1026927929101942830) (lf 14832345229) (lf 14832345229)) (node (lf 33539064438813) (lf 1080969475228434476) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143526599) (lf 990868890010124300) (lf 131407143526599) (lf 131407143526599)) (lf 3293473)) (node (node (lf 8412490009117514285188) (lf 1008923973604081750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035941177349128326) (lf 891811141637423112) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735759) (lf 1071941381092048922) (lf 140203907735759) (lf 140203907735759)) (lf 3195229))) (node (node (node (lf 13356032135) (lf 774702708119928856) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 1035920282936459304) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 129754385449028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 130849266335812) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 810740301231980584) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 7084333436405832597532) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8191345235418162102280) (lf 140202833862815) (lf 140202833862815)) (lf 141304358904033)) (node (node (lf 122058542669978) (lf 131953476067380) (lf 122058542669978) (lf 122058542669978)) (node (lf 4362592287) (lf 1080987067548958766) (lf 4362592287) (lf 4362592287)) (node (lf 991273) (lf 891802890870751246) (lf 991273) (lf 991273)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 1117015862219309152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 135799081926668) (lf 876611) (lf 876611)) (node (lf 1153054011731837104) (lf 990882084149493796) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3211631))) (node (node (node (lf 147337511018500) (lf 1134990678310223896) (lf 147337511018500) (lf 147337511018500)) (node (lf 1369129474381414440) (lf 1035923581471342638) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 136354475966616) (lf 129754385449040) (lf 136354475966616) (lf 136354475966616)) (node (lf 141304224653533) (lf 9445732873716808532038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1515673) (lf 131954482937896) (lf 1515673) (lf 1515673)) (node (lf 4362543145) (lf 1080958479172468766) (lf 4362543145) (lf 4362543145)) (node (lf 6510321745) (lf 8117261023746805940236) (lf 6510321745) (lf 6510321745)) (lf 9482770504547611443392)) (node (node (lf 1335331) (lf 1116994971498381370) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 9371954901322555981888) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1639378441399517284) (lf 122052099473422) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935)) (node (node (lf 828759099802173576) (lf 131956831510630) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925259) (lf 129754385448974) (lf 1925259) (lf 1925259)) (node (lf 2007157) (lf 96762392444976) (lf 2007157) (lf 2007157)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p30950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344799839f06120e741b88f371e732764153883c9e6f1b0450a8f35854e2152799cf2f1e663cbc435899113ce256c0b588c0925f1b0450a829d125d3cce36688631352256c798c16d11753cbe36086c313213cb62e082669e57080c46e4ebf80f20af475f4f0f8c9e1a124e2c077142a24bc2c9824892cf163c0e0485f90be0a7443b495392a61b1c4b348df8eca1fc2197c32f13c61b244c8432f8d8e1b344d240d7938a035c197844311bd0cbe197807701fa3c3a792c0e11e2f0df40ac4f0780520064501c44301a5057e1b7815882b7056c174815e93430a7c2f140d79e02035c19789c51e4a26841fe83f500f200a400c88a3019611bc23280f913be3c5c232846f1e0e3b9450685bb0aae280a78bca1909c6056c0b488cc943318cc78b49a18052006450c8f01019611bc07f89df0d7a1b2c50e89a11e530dc41ce4f278282032a792c9c500f201dc0a080290032034a791c7151e431fec39d4f1f8c36162c29785f30d05256e1be895a93ff277c184839d06de27fa78ec61f0d0d3c6e30f8f098c9e1a1a780c07900ee05023c3c70d0f0d3bfe15380a6938b0cbc06b802100323c0443d830d1dfe01bc4e289df0aba28344f986231e12286436586bd134228741538f1386e20e824e2c32f01ae3c0443d8eff00320084037802d07ea11a41de8ef90aae15745068a0313e618d42888623138a14ba77fc32f1dfd3c262ab8a0d1406162c288852e9e03006401080f300e23bfe03b8f0e9d7f0dac19349ff82da23324adc07901da3c22493c3090c4a0aec015801905a6110c346858b0b2606fa439c203124d0cbe439832f01ae262c22483f5005a00841de855712b627542ae895693ab18c430a89cf05ba190a4c5c6310c320c3c32148738c6200a400c82c310e6190c30b850f131527162ea85429317035c197863110e6190c30a86130c2e00ac1618019038227144c585e7089200a42ae89f70d7a27ec1b886b31e2203424c5c98b138b15744e8498b93161b2c2ae89f68e572004395498b87da0ff425d898b132226544d28193094e0ec46f247e78e1e1f9c2f249bf9dea1ca24c7c7650e55220e0ba89d090e70c6c18a82dd05b60cbc224863101ae0fd40168021077a263c23688730aae220c4cc89cf0aba2652441c3f5004200b41de82dd137e220c4e289cf13aa1b1450449cf8a22151a4e2c55d13f61b144e849bf93fe151c288855d13dd220e16e888302ea2752441c5bb0a9121ce4318eff10d61b1443b88830c9e1ac42dd855710e5263e00c831b058600a4068476590021d92480c2df05b601e40ac42f98cb61aca0f1c2f9056607a40f18ebb059523e6387876b05ad21a623680d0865f18c4434832f0c85237e014801901a121a630c80190c2e00a4434846b01a121a630a86130bce18c406b89c1139621a44df86cb0d7a263c4e389cf06e2154435885bb138921a630b8619003200a4287c47301a10cbe18a831b065e118c236898f10d205d44df432f80520064187831b01a1035e48086311e2623c406b88e51e02184c321831b02ea217206bcf1311e223f431880790056008418a86430bce17b42ff86150c26185c30c88f5120a23a446f86bd056624241b886b30d620cbc26385c10b76238c47c81df0c9218b428782f301ae115c47684291d7e112a789c021003211cc40d80711e253c6630986429e2f0dc43278f110d6525364a6892f0406261a78ac64f0bf93c4e03b80a29e230ff41fa8079005a00ac010801909ca3b840ac4f0f81462132786c0f105e53c2e03c8077005200640a080cc9e1313840b14f0793be0ff41fa89a11dca1b2c3198f069d430af47504f079432193c35786b106fa1392782c2bd0c66196c2fe4f0385760b4a780c90511ca1b2c4784eff90d621fc36588629dfb03f40384efb9432287435f89a09df301dc0534ef7844a15a42c14ef5900e1eca134c64f0d61099e13382e704d13bce24b811c8d1b1a342f38688974b0af432a832c8a730af419345338c3a1a2a1d1c5330bd214e21cfc3a305b60e7a5d1cb8517461afc5d24ef18c4214ba371c6e306e21aca777c31703fd3bb603b804701190e561cb839505e53bae22a83bc9dd301dc12084070092023a3c6c7ed0f19113e317844e9dcf1014023813f01190efe1d583be9dcb28744ef86c513413b8e11d808e8403074c2a441fd83fa0b741004ee181c2037c27283fd00693b7e01d82291dbb01fc13d8edb8e2a1fec3ac4ed98ff21d2a76bc5210b013b56184839c9da71c64768c7e10f811d4e0eb81d50b951c2638487529d9f1e443a4c7cf0e913b3624c85fc8e9b1fec3a64ecb84aa0262764c0991d573aac3a64ec7893a1002753c03b1d4e01fa762c56b04a60822761c03f03ce14940cc4ec180de01b418b81fa9d7f17943da88010fd11e563fc87949d7b15a42c04ebb85ae1d8c403876a9d7307cc0374eb78e961fe43894eb580aa0262060c37d0c9e0302759c0991d630f6c1044eaf8e261c7e3fc871e8e5b1fe43964ead8e5e3aae3fd87209d531f643e7871a9d4f066438b87478fda1d1a752c5230b011b56253860b0ce5112e214844a818318cc26f86d50d6502f605e80c100693a8e31a81d305e53a861bb8e9f8cb60caa0d9c1a5036600d274ec1db0a953a6e5d0855116513a6622f80e508fd3a5e14b808504993a5617b8331072506b60d081ad0069) (ReplayFast.packedGroup 6 0x59c21c846107ea23341fe84ed12021ed415182a5113f20c442686c310a91ed603b80a7109a215436187b5106121de0e9854682cf10e406b8909133a059c236846f141a21dc3618a15018205ac464416781ae10e4484899d00f2248c28284b702b6059c44f49239e02035c21c8909133a00a400c889f019a11cc50686c3142a03040b3c16711912426484839e922b0db448a491b81ba10a42264915839e0a2413149098542212247ec6311e3123c622a84e491db0a642f148e9887a17f243dc61b0b161a0a3dac36f07411c2e07e847c8dc70dec2e081cf04d910e6371898b0dc6187c385864f08721a1c3b4c44308fd1c2e3b480d70dc60aec185861f05a606c40d583ff07fa0fb42d1868d0d0a110c32784bd0e16030c4c587b513fe21ea371c0d70dc6233631883191e3121ce1bd85ca8f6b276450686cd13391b8e37180d713b22834366870b133a0c4479446e380f22e9406b8769110e1b8c146829910e6233436687b512e523364b6893504062452439c97f10e62512451c2e705b607fa371c76901ae221c37188a300ee0284426883d0d9a20c2451c029003203f4068488786220dc4151839a8ed3035c3b487b385460e7a3b4c7691dc91b8e03c80770dc612e40a0470b93b21b0450a46e38c3a01e45d2870b0dc6035c3d98ee50c8718c418c86428f67035c18887b310bf18c432147b386220ff41fa807913be25fc4b188a3143a0cec50682a307360dbc46684e9099a04146d8470b8c3a01e45d280d7005200643d980cb1e0e119450c839f0e160a24151894d0d8227623dac93b12351ece3b486e38c9e3c1c343443987fa0fb430f86870563030c06384bc850725043d940d781ae217c36686c1056210e414187b5110e1b8c48485550ab628244fd851111cb186c457c58b0a5d221e2af88fc8f6b1ed43b4485f8872035c2af88f08f6b267432789988ed33cbc4f3470b842224bc4a946e386e20c4c1ce44398506035c21c86e2865f0ddc197443980f21da40ad846908de030c07e84390c0a181c4a844398c5201e42af88e911da22bc21480dd08721c2c3da844b089a0f3c1e3814b194910e603c80770f5a10e425281408ed301e403b850502811c36386876885930acc16446e381ae1b8c2af88868dc70a0c37180fd11ca217a482c6330c9e1aba472c0770146238e0b3883090bf035c42f855f115e239426f86c31211217e03c815b0abe22ba371c2b100520064141846f01a60aec189861f05a60e7c07e80770056028c424829d037e162c34285f30a5d0ac606b828301fe157c48288fd0d921aec472890906e20e84153881a8507035c14182b10dc6288436489a9142a3cd41cf46e381ae0ac436186bb1422269479f839e85630ac4371843310be22ae25b8f0090bf00a400c80cc8dc7217c37182b100f201dc014801911d212cc47e89271e4d217631a89ce8dc70a0c06b89230d86157c484428381ae0ac414186e300ee008400c884900e2028a123c29f048d1b8e371870f0abe2174472816b115d1b8e32786630c660dc437188ab065e14142af89491e56238a4a0c8070fdd0a0e14182b1128221fc4d2816b0e1e23424a0c0d70d92248e2af88e48ed7214436488308d130a1c796428380ee0a0c34489231dfe207a344c3710ed61a2442483710ed61a2445588228d1301dc3448eff12811a261478688914f0b74131476b8ed601dc010801900e2028415388fd10bf157c06b476b86e20cbc101882c8e1f01e426f815a865f01e415e8e9e85070dc4387828311fa0a74197470f842221dc42f832f865e0cfe184839a8507035c1b882831daa0cbc4a081c7067e036c06c89c712b62322141c2830d13098c1b1c2dd07350cbe03b829d065e092219fc3051d7e18a44bd82b506c60b5c3b5870f0ec628444af8601067a0b22197c0770056006414e858f0382090a158c0d700ee00ac00c8f33067e0ac448d89530d120cbc4538371053a0924121839b0b1e0c240e046899236254c32789d90b261a224a9c98712562762158c33f1e66035c36386c11b2e2524158892f138a254a4a4c90511b223f4495c5930d190ac66cb837101ae1b1c19f862900f20c1479d892b114e21fc14e88ab1292071c4e58f3d056203d4394870f0ed60b5c1b1853913050ac603c82b1056a0c9c4c14f3d80ee018405288509397036c06c89cb12b6234279dcf331e793cde30e86869b2f035c36686c1067e3ccc1978915133a26a42c9864f0d110cfe06b833f1e5e365c4f3c9a90d9a279a6cbc0d7067e0cbc7998d9711e227642ad8f1f13a1377e3c287f38fea1fca6cbc0d7065e193c366899d1333239431985550ab626644ca85bb0a22151417386b0867f3ccc19f80d6930f254c4f386bb13c5254e36386c1144122ae1488f2c914f27643638a10867f3cdc36386c1067e241479e8908867f084479b86c70d823cec75f833f1306261c1b88dde867f084479b86c70d823cec01580191e0222ac1b88ddf114e0cfc79f839b061206ec4a9818f1b2d3cfe15388509b2f01e403b8d969bbf18cc346864f0b161ac42dd85550ab627aa455c21100f201dc01580191156288419f868d0b1606fc4fd81911b2f377c6cb812d1a093cf601480190c9e1a1c30e861f01a13cee1ff83ed142a2844346864f0b463ce630d86869277080c49d4f379e720e7a799c0d70c7200a400c844308f2)) (q (ReplayFast.packedGroup 6 0xc846534d17804a06fa67bc12719f932f61a9810f0e5a1de261bc9910f451f5e3eb87fb0f451ede3fa87b6986b073c1324329857a0ca2510c31b05e528763d487418efe1d0250cc5770aea17f250ac38702f528463a88733021d282623186fa93ff0c241cc47ad888612ea395c72b0f5927ae10c858293cf03cc06649e384a229924efc6a30b992766309868a939f195419449cb875e17f24e3c25104f927161898398935313cc25649a59db21f524cec24914e11c763bf871c8e7b1f8439e49998eb209f23a5c74b0ff21d5a4c8c7fb0f7d261e24886a30a0e13a24c1c079016a3bca4bfc39104f925ee098808092bf00dc03f49518d661e9a4a4c6370c6613b24a2c6370c66138a4a0c3e707ca3baa49dc2e30bf21512491c1f500e1238e2818e9291ab10342098d788e671f8439948d18bae173245cc45509c522ae13185d090ff079c76f486b8cde08e409b85831d520202431c58309d61f0a42dc2c1057e00d23ecc03703d63b723afc40f082635fa359c7cf0ebd16fe014801b080e0242275c7cf0fb1139e27583f109cd16e62df85b908010be6319837705f10c9e31986b285a70af416983270096069c05a803490ab0c640ff485180f21ed615e87b4909b3bec42689a50d7626a2426c6c30d922882422c6f908da1bf241cc1811d4d1dae3b5884c8f3f1e7c1f148298e3a1dfc3d447b586ea0c9a388c7b511691a6e3f687108c07098c0ed85c684af095c77c88510c060e7c34d86030dae057c4a2469b9df2095c428869b1df2180c3778829102d1ed6458820311711a6e77c88390f6a1a6c0b4895f0a0a20f23dac8391df2180c12b87b502be214436b839e8f6b3be412b88ab10a11a6e77c88128c07095c1fe807907ea21ac431815b10fe138c30189a513c61ed451086c510b60962301c86300f20ff40ad886b07ea21fc27180ed02b20dd41ac82e70c6e237426383ff02ce096422a8ef911a221142d585cd0ba21b944e7884110aa20b442686030c56192c34d83030c7620164a08804908b01e4431815b07fa21ac1fa887f09c61154076815905ce18dc2a4884491a33be441848459df201e4431815b07fa21ac1fa887f09c6115446e8855104621142d78e19078e383a460c72111771fec3eb41678d72059a43fc077014e01e4431815b04ae2144284816704b1218e435825710fe096445d886304b2095c1fe83f5118220e42768077014e11a449d48c182ce234245dc87f04b221ac1fe83f509d220e446088bb0d8a235243fc86b07fa0fd443f84e9128921fe03c8077014e2514471850702811ed63da89a490d725fc12b807910d61b4c36f89a513c605bc3da8f2511a121ae12c82571df2059c428486382ce269242dc46b0df520d603c836f01da0562407c80f132221fc435480f901e216c431480f82ea3cc20afc3fd00f20fd427484e308ae057a387c3710dc20e8212bc70f00ee029c41e8257106a203c0b68923120224be1b78398906b251412b870f00ee029c41e866307fa0fb44a48465097620d4253892f1c3a38241e98cbc92930ff41fa8f1106e2138a4a2c07902b6254212bc70f00ee029c41e866307fa01e41fa88310d9625244a2817504ae1bec0ad880f08d6138a387c0770e1e25ec1cf870f00ee260c4bd495f80f201dc4af8cf70266368a4c1c6f512ff01dc053884886470ad4191497b814e20c24b1c2df05b60562414c07912c51c3e03b897b04b21afc414870f014e2152414c829124525ee4148079124614240ad495f824a04a468b4807900e2012414c829070201e403b8143014e050447148298a0a20a44a8c839124701dc4bd483980f220e46d281471ad120e603c814b02a23542414c07900ee1c3c0ad8507014e096435f88548d33122c0a9810c89b7248c03f425980ee029c12bcd6d186e30d403c8951102e257c4bf882304b2095c12d898310261c3c0ad8855098e136c34c8839100a202c40387f50f021db44c3880f01b60b5c18382fb109a262c414498780f20384061815910520dd41b7882d1d2a20c24c1c0791b5201dc0928d1c8f171fec3c5497f92a2205c46ec07911b9254603c895092f7029c40b495f80f23be44af883112c70dbc1d082df02b1257e77c807902b636a41fe83f51292138c076815906ea20b41908e0292b71cb43894953888612f2491c71d0efe1e4a46ec37904c60bb40ac468991ba01e449180d70d1225466d481471ad925363e387f90f41237677c89490e1e205a40fc41900aa020440dceaf012d1a2649180770d1209d4053881a8d133cb403b88dd014e09dc13a881f0d12208a491cef90dc60e04016802107ea2524387893b08d211cc1de892307ea008401683bd104620e4422884d076e1dac70d82511b11252603c802d0056006401083f5128a056c270837d02b23b8441e8175101d251640b816f107924ee40b816b101d24be00c8021124f03f40364773900e1dca42dc16f10b521fe0b5817511811ed64f1817510fd10e60e7826305b607ea0b3c1670872035c03c80770f6a141425b815b113e1ecc471c81311c6205a44fc2a5014d1ed606b8167119a1ed4497884c8f6b10e444f84690f6a3c2a44fc0d702ce233449789270f66227a49ac079174924be1528ef8924f0fd4010802d077a248c78f8908924718cc2dd82009213154c2ac89ea8f6b10e4259850d087212cc30e8f0901ae) (ReplayFast.packedGroup 6 0x102e20183ab1f5a3fb404b8e41081600843f54fd187563f427fbc1791feb1cf43914ff38e3e3fb27eac1471faa3f6a788cd231fca38ec7218e2f1e22013c6608ff3024604947f58dac9dfb010c77e4ff39fca38ec1d58d231c8638bc788804d0fd63904004803d00fa1c4c39686991b5a1c5c3c6804f198214841d98433008603f4799c13b1e653fc6022806d00e207cc0534f4981ee0bca788c03d1e923c427f7c05f05e53d26389871f1fda39041d587eb00b63d227f6c41d02a2025a7f5c0b51fd3010c7f3c44301fa03327f2c3c71c5d114622884309fc7015420c8147024a3f8604b8eaf00f93f7e12d809a888f100c340844709853f762b78ec780f23b1a7edc143028e260c6d6440b8816107c200856f1c893f66261811f1faf0dd43ee4f9f9f5a025c0a181471f3d3f5609d8dac9f633ec43904eb384a206047594fd3880e090402480909fa315bc7934fcf845201fa7e6c4230842391472082551f9710740a9809a9f9301e405a80cb034600d27e3c0cb0c4a03327e2c30b1e053f0e29e8b529f8315cc7dfc5710bf93ef601e8fa584a23e9475a4fbb816a3ee606580cd0c4a3c0a7dbc21d1ebf15ac0c08f5e9f6b00940354fb38f2e1f227d8c56b0f2d3ebe22984309f5b124424b8e411b5a3e7620e8f9c9f57114c7d4c0b708613e9e01781be81ab035400d80ce9f4b1c8438a8fa3842e01fa7d0c49f0bf93b9634086791dfe3b942fe4f9f9e9e36b27c6c56f047a3e327cec153012d3e6e34c8dac9f3319fc2cf491b8e361c4c384871f12353e5e00580989f2b20347c9c7211f231c5404046b78e26020a1bbc3770cb61ada758ceb11e753cf620f8f3c9f1f0f941f985a29d6f3adc1044f8d8baa168a7b0c41f1ec13e2e39983e29f13120c2554f8788ba03c23c9c7931f0b1c7403e4f8388b203c2790c17f1e41025600580949f03012411d808a9eff1a8c2714f7d81ce03ac01a4f7b8e661c8c04b4f798e42025a04ec09d1d5608227bbc02300d93dd60c082089d8f10947634f7380b600d22c1c6670b053dc610c8f6c9edf11541dd4f6d84a23dac39080989ed71d342b482510f2e004c1044f698ad21e5a7b3c2511d923a7a7b2c76d0fa93d8e10487550f3d3d860278eca9ebf096c1044f5d89061e7a7adc18700693d66242810e9eaf160c7aac3e109593cae79582f28e0b1c144054f53808a07cc0354f51863e08327a7c0b502393d366608f4b806e01f27a4c3d519813d1e2b4876c9e8b3b8c6ff4f43809e025a7a0c42307793cfe1ea8e2e9e7b013c12d80989e77013c04c4f358ad2082a799c0b501993bae00080989dc7094404d4e9f8ad23a66128820a9d2b196c1bb83289c37095475a49cf82a61a644c3c009012d25062b182550b69246e04c800b041120361288eb49003013c3ffc25101311fee15e8e9e8ff317bc70d47f58c6e3a623f6c62f12351fae2108eea8c7701dc77143b3874e0eca225c62f089518a6314863a889b18bc22646978c561a5a349c62b0d251a56315869487730ea41dc42c585660b12163c2b3058d0b2e15982ca8fd30d6c74a47dd857a273a3e9c05b12811dfe21289868e0b1fd4382477d8efe1df23aac77f0ea91cde3bf87368e4f1dfc39347978ff61e5a00ac7fb00291d163fd87448f731f4c3dc47af8fa61eba3e7c8010fd11f1e40087fe8eeb20043ba479d8f9e20323bdc7cf0ef51c1e3f687068edb1fe43b647038ff21c0a3cdc7f90fb91e663fc87c68bcb1fac2f243e38f360f8a3cbc79907c51dbe3ce83e28edb1e5c1f142d78ede0b5a382c76d05ad005638280148e0f1c1c00a47038e060052798c07902b53ad620c8eb490ef18d443b42698c6609a2443c6e1110d3bce03c8ef2840318d4100411b80f2046a08fc079023d048603c812087870eac1e143bb87560eea357c6330d5d0cb615e832c8d6f18cc35b46b18c661ac208ec079023910c61d68430812301dc048408b80ee022a35ac6330d69151e31a85469d3b18d474e454b8c6a152a2a1c6350a85151631a85448a9318d42a443c187560f021dec3ab077914661d7851883170afc0c5408f80ee023a046c0770119117e31b845e927717c449d4ee78dca233206bc6b901ad1f8603b8ee68f971f843e54f2f8a82077a795c2cd01953c9e21184009dff125477f4f218a3606fa478c42111e11f8e3e787e29e3f1a442da4f19809606fa785c0571e153c46112807e9e17016417940758f461c5403e407380e6005c03a4f098cde12b20e2c5090dfd06f60e2801d03793c1e1cc83090626032a780c30b01953bfe24985fc9df71ce40bd4daf828228aa67bc13119ed1e2638487348ee30b5c3c4877093b31bf44ec86fe8e5f1fec3974d25805e03423dfcf210f7d33e66d78cf9025234926d7c125026636ba38ac7fb0e293be61c88a9c9dcb0eb42004ee19c62199c71c47c1932626ac36089a28f1f1f043f0878e9b9f373c6a4812f1a01373e09581371b9d3b7e32c83269dbb19bc2c14e9f939e13026d8c36f1b620582195c2bd06ea0caa67fc131024e04d467f48a786da229c1cc4e938cd62a8270dc5f30aee151c2e84e1995462a643608a9e9c0714042564db185be0e626d4c2c301a1368e1c3827c8ec31dfc3b049538a0a254a6cbc085149d1fa63f485e4997b0f6465e4d898222003c1064d6d808e04e405a80d29aa3049c09a8dc49a3b))) (q (q (ReplayFast.packedGroup 6 0x3b0c3a1902f0e3e39047b3c41d02a2026a7a3c00b206d3af679f8cc1019e02bc0918041011a027c6ff8d7304a202441088e2f002a400c3ea902f0e3e3b64720903700163fb271dc71f0ff515b60118070802b35cc2b68e3b083201540678f3f1982010405781231d7a37740c080fd002a10142038e3f1c8604a410f85691b5a027405a825101963ee46ff830b013e01ca00acf3f198238ec71780fd1ae6106402a8ebd1bba00fc0c0856d0752033c02080af02460234048809f0422025c6ff872104a21d3400a8207015a041c18f8fb91b5a047c08d82df05b63bee24e81609d7b3cfc66080af0246033c7e98e431d7a36b405a8f451bfe086477d4f45813e3e0277dcf671eda0c7c240811e9d7b02bc09180cf1fa6390c79f8cc1008204a471f84050fc2024404f82111f3e37fc3908f6702123daa722c56f0b99310e20e848b1fda1c9c3cf4c3f8c4640fa563c1810331279e05982f28fa70ca432e84008f9f03cc068478b8432400a394c5110bf919362b482191eca160221ac7710fed02c610c8ebc815f033c0238d73015e101471f8fd50c9a1c843978991016210d47208f89086603f406680ad016a3e6a21ac0b10c9a1c843c58fd5019e02bc2038e431c5e0fa41f384351b5a02d47a7811f06ea055407e80cf008e01dc6208c45019a032c21985651bba0b347858f5b05e5159601f8529076510d6058864d0e4226443c5872f1faa35cc2b680cf015e38bc1d384071c86101471f8047090a0434056800301fa1f4c0668e3b0866106425783b30af61e5a058c64d0e461f2c39089910e5e3f546b9856d019e02bc71783a7080e390c2028e3f187e310c09c8dad090a043408780b10e52390420e84f51f1213543cb84ad086a0d9432585630aca199c3e788090d291ca60678e2f074e101c72187d31c7610647b4464d819e02bc71783a7080e390c2028e3f07d235cc02387291b5a04e405a8f4f023e0dd43268e4102c2107424180e1019a10cc7a38f888ff701544f347299faa35cc2b680cf015e101471f81030ff61934720815b09ea3fb47e587290012027c04486991bfe2b1c39682731df5279e20c80968ff735cc06780af1faa021c32687299c82033c0238fed009a249a326c729015e3f546b9856d012e10643264729815e3f546b980550c9b1f4c71d456d828e19346d640af9ae6033c0238e2f1faa02bc6d68139016a15b471f864d0ff61ca4390872313221cf47228e4109ea3e240bc843313cd39160578dad0ff61ca43908991019e011c09c808d013e37fc04880b5093a3d3c08f8157063e3d141f085610ad6391476380fd10b203340658433095605d44ff88949e8b1d341088e988ff702d40678139083e106420e8e451c7639041d5849d1d8e3d3c08f857702ae0ca2394c64d019e011c09c808d013e3d12326c0cf0272050c0a88f4f093a39022b6cfd5019e011c6b98e2f015e36b409c808d013e37fc0488211016a125c779811f063e0dd4326856d0e421c8c3a6873d0e52058416f80e11f723f4c74f8e428e533f6c80287fa8c9b02bc6d680b5019e04e47798497023e0dd47ed8047011a027c6ff809104220f6c20f8419083a1fec7228e3b1c82401481688bb0e7515b606781391fb63b8a057c061074e30fc62181472086390420e848b208a38fc27a8fcd0e421c8c39789910f2e1cf434c810f1f1205e40bd80af0162193421a830101ea1ca42b687e69f9b051c8218e41208a38fc27a848b083a0e9c06780471fda013400480551e6a38ec399872f07c61f2482084d31bfe11247e683bca08b410c72080cf008e04fc82287210e5e1a640568fe6a08b033c3f0809f1bfe410c72082511f95410e81783c71c754106067901d0ad2390a802c4ef0a0e40124a9c491027e254a81fc1b71e0540f6269844907793d1e7a387bca077095404d503984a2081a81bc5690432082281ac251206715a41045031823e3f5c08e502f80b61fae1d587eaa05b033c03b8fd11dae390a765c41f1d9540ae202813d011915d62ba850520454016802817aa053096c75a502785da0992812c5150785408e26084bd0c3a19442fe50218922115428283c30b86138a80fc375023d407604f901b847e023a80ccf891fda1c9c3e250178286026a80ac5b320271f8c3925011828e3d0a7bcc3a900aa051c00a8f78a01f075c28b818aa01b141425d500b8ac61602804c1011e91401e20d876ca00b0e4472350038ad23b5a800c3b1132d3ffe0058ec49ffb10cc7c4c4f51f113fee09d8ff9816a047a7f2c401023e197419441a9835200d27a6c0ad02193cd60a5848b0219033e0678d729a4715ac104440b863e3cd2067cd23019e38fc0998fe51c763fe403e8f4d0076016c07e840a9ff3348c0678e3f02663f9471d83ab187e310c38987190e3e1e6439e8ed11faa016c3f58e41083a054427a84831fda134c26a809b02f205ec255805300a20d9c18084290ee21eec2264fd59e7e33027ddc485028e3dec0864fad81f63c2a788c0250381111e50c8ec688173fc46ee40ff81fe03e417941f79d56026a067cf11080607dc0918d23024a36b424b80b51de6111c08f8375088612f4282816105be03e406680cf00963c0a0fbcd231c5e00f403e87130e5a1c7c7888fe51c760eac7ea840b009a002402787eb1982390402180fd0d3201b40388ff11b5a029c0fb813b1f75) (ReplayFast.packedGroup 6 0x7ea2bac0430ada3f9a0a6ce5d029a34cc6c090ff21b63b8c73484f902a215d2771d0e121de39740a68d331b02436c88090ff215e33343bf81430796394c86e8575884e1e8c3d087150e3e41520a6cd811cba436c88090e118be31842029109092e04f40a6814302a23bcc7348031017615d4763414d9cba436c6c090ff029a383477187250d660944882827ca21338d472e90db1b0236f40a390ff029a38341c3910784a2033e04d80cf04f944161c38e34a203399472e814d1c1a43a43d0871f22023b8c6c0510382660202880ce5d21d242bc6668d8102a239a43d0871f029a3834817880d1ca543fe0a68e0d042a38d287ec2271b4543ee09e8090a1f306047624fcf80763f3a87bc4590a820bca776c1391dd943d611390c0a1e70944878c7ff019e09ea877c14d0bc528662fe8a19075e4012874c4ff084d439e1fc85d0a1a30e2486850458ad641124a9c40512a543860a685dc92470114491414d9cba05348704f6f88423dba86bd0e7013139c622a90ac829b39746c084131ce234cc86b87a30e2a43a472e8d810826053486bce5d084e397427c8e69205e435a0a6ce710f461e8438a871f029939c672e8e71013e0104037805b21ad30de61b84aca1d3399409990e8829b39746998d8108260534000807d026238d20a6cfed012e39a40a18147092236f409d8f4e80a301440a68096a1d343a404050ed8966034a875cd3321d3088471a4d17802e345a873c7250fc616d23f2c5b30eaa1f92872c05b077d438e3e88727012d39c672e8e7121c30f5c66650d987ca023a738c1f31cba0a8c14c82a521b2436c6c08e7121bb13e48178e689ce337a421387a30e2a1cbc86e8d330082022c0478123080a399471a90e114d629b41c58e710dd629d419b90df027236f2870ce35043637a286fc485028e043a86ec03b043a01fa86dc4131b01436672e90d78796394a868c66b06a50f7e10b8d3287bb0f7400883df21a20c8486ac73521a71c2410650d1864204bc08850cf880a04f484e50cd826a2852865c1ef030e06ea864c0b301ee0342769ced30101431e296852b0bf9431627890c3881e109a7cfc3e91f3d053e0a78f428edf104421343e38ad2088c19083e30ede1ccc3848111001e4142860c38704fd42fe2428129021942f609a84f509063c2285dc131010542e63eb8580a07b120c3cc871f09ea3fb40a8804d207942de118807ea0cf0f6c11b85809f0b12b47c287c49b5b419c040444b880636b206ec0dd089542d617e86289fdf01747f750b385da07fa858c9cf0e2542be1eb8e5ca15b124421084e2a15704ac4e750a9805e00740684d25809634940e150a7810a0922852c2a7073d3c9e1d58f26a147049482750a18d66271a84fca3b146a156c514509d80820232788c0171e210b2e46f82caa1370a6c1cf5099805e070284bc33315114256098807c968708cc0414b398c0a18a259bc4b30c3a1a0a59ac4df06fa1ad2599c23d2059280e15d82c114052cc65988b43166a0cc459c4b3196622cdc19e8b3296630cdc1a38b3081c738b41178e0481bf038c06f8034a12700f403f509188260262847c3d107ae2ee283fd07d20fe331a4e7c72d0e3e10744e7508d8ba640b2398c7470e61422e0f3827aa11303a401a50878a7e0f0a842c6350c661742841c4c908954206209809aa0ff0f541e78e4ca0fb0f441e583d7198941ee1fd83e90ba6167a401c70d100541e61fd83f120ef18d431985c6a0eb012c06546999f963ab434c507397fe3ad463a49e78096035406682bb13cd41c68388b290aba2e72838c55f0ab22c92837cf0b00e141b6027881a91a31a8c468506b930e0432834c12d090a0432833ced309554196241840f0f2d131623183bc897f12fc1f484c4812b0864128827d0eb21d5c3a6871f012a40da831c12504620202829c7150e3e414c03e50618caa0caa82fc03d1d794076020901ca0bb1a4426a478f8f1e12ba82dc4071dd941664148426a0af1c6c392905580fe414e0008096a0a315a4106504f807a01f2826c023092e04f408f8ef31fae130280ec4072039263e165898f01e916a64c581ba8b4316841f585a8a09716f40ed85448ca7073c0fd41d5806a216c0ea82f28ca319443298400a0930d9c34a5047802e00940e1504584a6082a660c03b0a463302821c64b064541063058301068e0b2281fc05b077a11a40364ddf8c0a1b0c6ef862886570454195502d8ade169280fc64f064d26a624189a8a00b12442128400a00700ec11b807e9fb7000403e4fd5847602426d6c50b1b593f362b086630b4918ee024863a9f7f407c7a74f9f87f6168a6efcddf07253e6e2838ea89eff011c09f80909edb12747a8c1391e9d3cfe01b8ebd826601f2754c4251efd3a9e3a687150ad208943cb807f090200147a8811e9c8716a42d186511f7d390638387169c7f3abc79e4e2f8e4e1ea26ffc147012d139e35184e69073087441c4ddd83d208747534dad8cfe12ea6b9c7dd024133062c08ea900fd31162428796988309ec04d80cf8e3e1d5a057c6b304fd005679f8cc1002a016c1d580cf008202bc0918077188231146b983e507d210141de83bf1c7e04a46d68f4f016a03b401a811f0a2e075c1ba818b05e6248e07d89229ae702bc09180cf1d7a390c7e98ddd03023cfc6608041011a027c6ff8d7304a202441088e2f002a)) (q (ReplayFast.packedGroup 6 0xf44099803d074e01ec484904f009a013c38d8bc10e92247460f893581fa3fc248ec2b7056614940cd81e11df9242615c82b7007a3904827487390e6171a480c0452231237646e8c8091eb13f421348dd87a2318a461c2b7056600ec0ce486f8e12085c437489b8276260a441c2b5056604c41c3835090df0ad415b903890d31244806480f901e391a428c0451d7115d607e8574908343a44149102901f0f4471c480b9ffe3b2a404c42108011ff63d0871f0f461d341288f470ffd1fce20987a321d11e160278fec8f0706042928ddc8f031f9c3fe86728eeb0eb44e5475b880a04fc05a84971fb23d4237ac2410b4d1a563a3875a8d2701fc7f98712882b0ea424184150ed918ae26f83268c07107481e45cf82a2107427a84831fcd172605a8120886b107404b439384a231021b4c5cf07e617221a5c40701210c1605a811a86030eac02f8f5a85ab01e403b825999fe33e20e3c4cb01b9057e1838b38814302844fb825902be265437689ee82bf02844fb815f00f22e944bb833112ae0cd444d80c310de220c03c80a113ee057c5d28977066a448c44d415fa24e057c4ca826f05aa1e0440387850fe601e405089f7174a25dc1ad82590d72448428589d1038e27ec36889f3060618a430284431361071e12c86b90c96131c2668f311185057e05089f704b21bbc36b89d113f624d44bb8365038e20d40af880911861dd42669043028e35d216ac079014227dc5d2897704b21ae41ad839305fe0c0c47a89f31dce27ba0e3c0a113ee096435c86ef0dae20d44e889fb11860d9487f40a184b202840e389950dc227ba0e3c1c713a20b540ba886e85ab071c4e880a100f205bc79288c2838f0284197897706b60cdc12c86b90db60da416a89f30f0a18043f986288143071c4ca80a1127a0c0419b91168603028449e81c7132a198c12c83050dfa1bec320834b05fe0c0447a886f039e0a34434434b860a2744050893d038e26541a5826f02de2372182c0a1127a27ec0e3899506c2191c12c86b90a120da479888c305aa1e044038695222216ac2688267138209bc23084671362377c4f942d584b20da435c80770c0502864fd81c7132a0d8412c86b900ee0c1416a80a106d210d4301c39304de392a21ac2590d721e143f989ef0de227cc300862886d30c0c18089f308e621ba16ac34906d22472050c259038e198c37d89d1132a27ec32386b901420b54180886f08e211ac4d889c10daa420c77a87fc8143274418281c7132a0d2c137884100ee05d4050806910dd0da61a390db12ad0d2e12c81c70cc61bec4e889fb132a0d8435c834b136210d41c9816f06d110d64fd81c7132a0d8432382590d721e043c188070f8e444436a84cd06d30cdc461885112ed0d2e1fe83f508c611c41a54305838e0ff41fa83050c02182c4f989b108c611c4236834b89c6203a182c8f5060a226c331836904b10c160e3899504ea0bfc18289f313f60d8432382590d720d2c1c987830f8e19cc4f784a90de227421b4c3fd07da01e403b81410a161eb2182c9fb038e26541b0866304b21ae403c80770c7218a437d87f70a161e1c1c9834b0282226a0e3c9fb0c56096435c8305127a0d9c37a82f5062a0c4c1848311120227cc437895711ea230c30086290566071c06c8434860b27ec32382590d7201e448a836d11ea180c379829113e6099c1318601060a16ac17686290fde201c34a869306d2131c885460386da180c14788408c070ffc1fa860304cd1bd64fd89ef06ce191c12c86b900f21bd437989d113e6180440588f5060a18a43f788070d2e131c26684c9118627041b780ed02c5202e12c86f313e61ae4151825704a6412440587f30c520c1c437886903a62422434c1ff00d22102344c47310d1096612c816701ae3afc4bb912913f644744ca89ef0dc61a2449e82992235447689489fb04b2059c06b83ff07da221c2cf911ca25309640b389f701ae1afc4f787b313293afe0b389f7065e3afc4fd86bf1329445e88b897684b30964893c0771c97029c4204d4f8e9234a638d807e9a1f11c4065425984b22474420829f13dd1dce3b9876284b308441ff83ed00f234a42d38259127a080c5d2897684b334a41f683ff0422168c03b8d4f1a1e096414988409a1f085c1098d0e9a9f08441ff83ed1a52169c2d1802b0032070c0df898b126a27cc4bb8203127a0a3413385bd121134a603b8d291a9e08847254d2980ee08941118d2891bb2374461512586e6098a891c4b7224301e403b814111360cd467c511f8c3e3c0a88ec915127a01dc75f897722360a54124511b8406247285ac607216944660f981bea22f01e485751158c920c8a889c37b0d69444635f86470d2d443e1b985cc90470944411510d882641b68368f4aa217058c46148b582a622d2884ced90e5a082c10383e1220b003c08841f7883e07dc7af50d7883e435a880c679218d20d603c815b07fa0fd441a86ef0dae138a325c64b0d2d2cce2ea8b32a1ff192c2668696a1bb437408650ef86de0e72758c7130e3e1c6c3848eb0901f3cc440750e3861e186478150e187fe0fb411e85a4a1bb0f6404b50db87fe0fb403b830b0356090c1258f030532188c30f859ea15f0dcc29c4f95842e3e5241ec83f107a00d2789c3150dba3c4a493c043124d3b6e13f8edb0101415630a86429fcf438c2694ee383a6) (ReplayFast.packedGroup 6 0x3aa62848ea89c330c84828800f02152ab63478e190d861b145564ffb87a23fea8bac41d0ed945ce1ea8cdca2e3262c0e0516f804a0074036516d8ac615fa8b5c02f003a034a8b4c2cd1fdd459e3a68208a2cb18c431986fea2c708944af50f788461c0437e86410d4a3fbc1de90f7077d45861908f58a2bf0d1c53345b78d1e16da8aec41f22b7096c48dc91b00fd456625081209f2f01fc38d87130e121c7c7cb9032a2af09843528368a2ab0c8409591090d6d16de29d85b691d3110447451538266380a8a8c12502961e02701c6671c051f3e8a3814b0f9d3f2609d8fc8a29f049403a514d8642442276bc5631dad139e28484e69fff00f485b8fff0e35452e1e38e7895e3156c5785149892e04828a3c1251e69451630d85368ed303f43b4514386120bca8a0c41b187544fe22282d101a144f616680d4a2770e8c55a5139845e19bc2c3513784a615ac0c08f62a26b19bc09784aca2670db41cd513186da0992897c14311354476093904d0e761cbc88e512d8e7a1d72895c3710d691df63be8356a23710fc88d512989063da250cc6770cfa286232ec65d0659449e0a5848b09a9448e2a083c2a243049c88ec3211845446e05b8450a23308bc86049eb8ad227aa88bc2151d8944461298f5aa217084438150ff8642049c5714f57826a3d5a87dc6a90cc1420e202813f09853fe61c38253042a09f27d9c1391ff11f3e0bc80ad0f9d0f8e24583e281f703ec8414f8789163ecc7c3502785d2409a81bced9206d437e3a69032a1b70aec15f81c0a1a70b0415d80d0838b1a8c0e250cb8ab62ae2864c2bb057e17b42fc852f0381430e02180f70166033275fc53d1d7d42e60fa81ef05e5425618f820ea10f03841795083859a41d26d1c22f1b4541360a5902091bf237c85a5045890a3daa7adc2151eb53afe2b58ebea087138437d4fbb808a07d47dd5039805e06ea810c127142940361e883c718d5401e27580b09d5b0f447564fff89d61e2a7fdc3c718d13fce294884288d313b423484e88efb1df43ed4f7f9efe161a7f5c4430eb53f9e07080b91de53f6620290fa9eeb08ac2b48f748f030e4427d817a882b10543de90bc8a4f149c3c04f759eea3c7a7e4c49709853eee16681ba9eeb26947ba4fa7842a049c19090450f12308a7d0c4eb0b093e1e0a5848b09a53dfe7bc827e90c742f433788629ef322ec3ac4f6b824e0f8a7adc387024e0c8413e91090ead3d1e1c3832116b13c9605a81390199377e2858dde8b9312742e44f1f8a5208ac2c04ebf84a616ca75cc3c707aa334a756c3c71a713a7e09c83049c9742e46024e47826a13d485e87bf1429230e20288c29c830f546484e399bbe19f477f4ddf898212fc2208efe9bbb04c40bd4d75892e3fea6a7c50103730e2c0bd41a9837206a2694c01b1f4d348e0f882cd037933fe2e4814099f3121409684ac99cf0fa41fd85a493ef00f4095832113ee020a660c4f109fa339a640c4df09c211e2631c6350785311e0c08d2286ab0f941aa4c3b89161db2619c4830ad6401a614c4850906371a611c48b0296043a60fc2c1057a047a073c0e701c241d2471c4f911c5306e281880e980f07d403544a189423e82602c4f92185300620890e8978f1e8c8624bc189f2103c82c4bbda0b201f25dac01f006606ea1f9c3e507e6169a5d6c6231e052b0e2f385f30a692b0631b80ed05e527ee20d8f1e8e9f186c29a47478e9e1d1c0ce409381260f445f9494d87b625324c7c2fb131d27ce0948fba93df012c7e449cb88323de24e0c2191ed507de12d81f6930710148264957846e330248ec42120410f7609490de8027004c1ee48dd80ba3e1a441c2191d3d21be02190c88c970114865436586ca192a383c423210d114624c84508e0710147bf435587e616921a8c56b04190ae67e58ead02250ade5608aa30d922b0a049c86f056e0ae44f7835108061c1c049803d180a01e424b82211fa2272a1a8c86f18510ae615b8707123a00f4619822d00fe1c6c3bd8882856f0d444f7870713e6100c049803d074e0ae415b822100fe1c6c38987090e0627044fd804f0ac223745d6898317790d46383803d06a2084411e835513de34a438380930e921c244ab88dd13f715ac4e04957880615bc4ab8c011836260e03c88c3892e3c9a1aac91d1846260c4ab435186a2100c38388c3007a0ad415b82b3044201fc38d87090ef6081c12d88dd1666198c098835491870d444f784030e0e024c01e82b5056e230c60d8c0100f2125c1108fd100fe23744fbc71b0ad6434a4f7c707007a0e9c15c82b700aa27ba1a8c707123a00f415a82b70566230c61181f3044201fc38d87090ef62704103856b049e23742ea82a9070204c41a848c38a4a230a4f9c91d007a0e9c15c82b7178e013c4f7c7030e2642524e8c25b02a207da4e5c07f11ba1c6c2b587091381230e01e8233118601fa4e0c2b5056e08841064707923a311c0498c07092e01e4201803d074e0ae415a82b7078e30ec7e888dd0ad6096c107874f0e0e013c5da890982763faa049c125074e0ae415a82b71212413c38d87130e121cb4085811101260f8410749b18e923b0a437c03d10de1c6c7d149958e1241424c1c03d1a9d230e38d8749118525de24184d2929b120c27885ad218a253426a4883845a220a4abc03d056e0acc2928233033924f6311852e923b)))) (q (q (q (ReplayFast.packedGroup 6 0x2bac5d4c7eb02c12bae38890e91791291615e82c11765280e0918f4b01022f3411c8bb692f730548018c0322f208444bd8c088e230af41609148803312ac00c87111829006600c8c0b0e2301e46154019857e0aec3888a030a5230ac00c8079180607cc0e04a03814230aa388c5f90bda14ba255cffb189d05e62fc85ed02f21c4403b84ab1406027c0208f7317b22914026805510b631d460e85371fe6313a522c07700823dcc38f8413057a0b0404b8fed028629146068aeb18e12916209871f012e050c7f683a9175229125ecc23b22f12ea615e82c10242120424e876d0ad23232501c1790e222f6409c817917a512ae501871102f21e845d484ab17b3307c5e9c3d7175d12ae2558c1297531c440bc8a450272307a522c07700823dcc60683c51815280e501871182f20af45e98be31aea01e42098be1182e104c3fd8f4317b630ac5d4417988261c440bc8be118b6104c5fd417985c20b94081815902f1290e0208f7282f301dc0a384130bea17b415f82bd05760b040bc809f008220645228a43006a013404b871f0f4212ac3458bd9189112ae20990e882f3051c209804707ae2f2427f8129090a316c39c87bd02f212ac079843321a5305e38f8bfb8f4243a25ecc33d14a11c4650187109597027c3f0471185c20b940818159028e0af45eb8c270642028c52245f184ae0b84172908f17b2040c0ac85f117a22fec613814702060af45f081290e2205045654bfb8be22f440a382e105ca040c0ac82bd01462914388c32117ad17c617082e5020605642f88711184e2eac8ee8bfd09220f345f7850511e12fa61e28bec8e23049417082e502060564209814717d21c4410880810e261c7c39689cf0ff6025c004810b0642312c8178c3c8e2345e40a38413024a0af45fd87130e3e1cb404d8097049e013400487110216080c45991d297f701f4040803b0442305a5f4c125028e443417082e50206056415e80a3148a0c845db45f1824a17c42098147221a2fec03e8be90e262f2462dc71f0e5a261a5fdc001000600f44f98c5a97d3104c0928fe300fa1c4c38f872d139e261c645902f18d917c6092810317f613fc2428be9086605042f84be9895636b43e28211043a1c745f48f3f22f22eaa2f8c2e305c20b642f882bb0582034c8cb804b1756479c5f64bd9a11e2f6412b4be382860af41608bd117a60544090849d17c5307e17082e5057a0b0408d8efb183d47a6110915c9c7708f48bc4bd997b20af46ba8c0b07a6309c5d74bd9a3d20f4471d8bb917b2316c62e8133221938ee1e88bd91816316c62e8079185647ac6278e3b0e2547ae099910300fa084401d9179183147a65f683d30bf217d42f685fb17562f9c0218079078a3dcc5f851e78f062fa2847d08f04ad304e09c8c12a11f40748474c5d857a0b040a1814702a2302c5758c5c97673fb404b8bb31795479615e82c118262bac645517983e645e28f1c4031fa1478635185090df947760928bc11e953dae1118f6a9ee70afc16083ab1ee5475e09e91d698570eac15f82c100863dca613c44323bd2ece0a18aeb893a0482571caeb067a2b8a501c047027e280a12bc25717660f4c613425784ae477461391d300b60f1461551df808603f486951dd875630ac1e28c26a3b7016c49351d995222a2c1988a98945f0af415d8a31145e0cc451951d7892e307a8eac085014d474e021885aa3a3033418680d2a39f0f4466551cd824a36aa2a2c5150a89472e31185fc88a73a1c27a8e8c8177114c05d50a981fe42a27c5c0b5028110c62458f8b184502ee05d8430969b2d3438b51c98bb24722258c9910961472633f85a0a38f0c7c090501b880e406a1a8c21b06420d428e2c4850252380a8cec6692339470e55e8b35149d083e007820e9d4f00148194705824602d47534385870a1c128e0c53d0fc93dae24280131ed546fe0958b4380762d0a8a7d14f1809311e28184268fcb15ac3f28c46a37b402403651bb843e089468351b9921e064c48f435183020d428dbc221043a3762805c7d7201546d61e883c71bd938661118e18a3671e24085514b87a2452a8d8ced1217946be1e883c71ced1d3e1d783e707f216943a785a2a2f301148bc51ad843634825a7c3e109a92d363c683b296332d3458c8555169d46ae0708fb8a35318dc23c51a7843a3092225c443089537c61128df091c713fc47151a58a023a0260dcc1b0029468e82c807ea3430f441e3821d1bd9467e085810f001e0f84106519d87160d4a8cdc1ed1a5110f677d811e886310f421850bf892223c20f6c1f103da0bca51bca290aa228da4c3c147130e42fa0cdc2c3033507560ea81d905e5461e110918699c70b746715199844200528b0c14722c1338e16d826c9983330466f84f719c50f661ec83db1b11465e02190c301a60b0417949f7830227da8cac31f0b9126a633589a8a323100c6ba889b06ea46428c9c15505e5464619487dd0ae6167a5f8cbef17e217f28aec56b22b9463e33584b0a31b051c85f518b8fba16826f8c21d1be1462607e80caa30f0874655505d883e122c0a9905ca2ef1c7c8bb518583e6460e02d8efc9f5b01bc7d68072a3030dc42e6517f86ea05828bec131002945ee87180d09faf097c7eb515d807a45728bcc2bb057e06ea8bbc89b02861fea7ebc26105e53f2644d8d751fae3f228a1c2bb2285) (ReplayFast.packedGroup 6 0x2da610f8f5e888311044344b4b82723f4a5a3c30b223d2d160d590e295f70d341a08b6895f32be45a28afb09a22d2a57ccb4715f213245804b47899613345a34b6b86660d241a18b6a97472efc5d18ba71711312e0548ee898933fb47178c04987b07ac0f38caa97df08845f74bbf8d1e2efa5bec6c316f930ae025913e984f0f4475c48c380f2230a4a0c41f1281309610990f88a3314ac28c4ae3862a2b8a24fc0b51f7d02ee24f80ba983b006463f4c1980f23f9260bc3fb2045304e6098014982b3c8c8274c1387a238d2606d03d0b9e1c4c7ed4c098e3e2d62601c03d1fc52ffe05a8139093a050c08e4bfd883a1c7c3b6800d1fd92fee0398bd11f7206ac06548d1884a23425f7c225042e38025f6ce3317d70f4400a4be98272022a4c3c7a3130e1e8228cc1890a7e14625f3c2410b452f96439826297c7171c4398ede97c30e444074bdb84aa21fa5ebc41f20752f4e112915a8173017405c83bd01da3bca5e8c01b1eed2f3629e8563082e16ca5e5cd9f1c16054c6b14bc98b820dec358401d804a00740374bbf97462e9c5df426b86f209aa5d3c6c3174d2efe35d8b86974f1b245d34b7d8d761b045be4bb785120c448994b4d807a2d340414793807a1e4c1d94bb38a4214946864653883243c2146c28d0ca52ec624b813b09792ebe12a827c975708c41288f969013127403c83ab10112d6e561859e930f1cbc38f89868e53126424d83fb084a1a8c2e9908d0b46171c33d87288b0708c4881871b0e3213ac768858307c2454a4bfc21904a2160c7bc897e8a2f075c28b854696b3051c3fd4b5781021c6c38c84eb1da22c0e7aa858495d7084c89b4ae38de6217a564c6bb154115c65568ab08a3315c428c4a59a1be1c82522c4030cfe4232517c12d00f92876095822d0105280e0248fd4886b013c21a47558e6e1d546c449e3803231524e5c25110fd1c4617182d903fe1c424bdc0051d89232622180d4904708f429a4801884a277a3fec2bf0576012c0e04711857e0aec024824103750cee10b915c820f15bc2019004813b0b8c16c82bf1489025e76282530e9609ea00cc09d00321c4419d810700321ff45ff8231012e1e8c38a808120c6048c60f8be6812f1ff46028bfd012e2fa45f74097a05e025a3fec01904a21c46083809d00321c4410c821717c91c4604e801904de041c05382e305c2098c1248a648bf7104c3fe84268be304947ca43c5943a05ea19dc25117a107e608b8140820f00640838387013a09bc0fc82e105b20e6405388b30b262a72083c09d003209bc0fc824317ae041c19d8c3d17d63e540918125183e302219dc04504de0b8c1708f73014e098c4118bea820f02745eb8019020e2edc4af87130e3e2fac209880083f3006404e810703f209bc17182e1014e098c4f18bea83f3006404e810704de0b8416c8399070e029c5354107813a006410b821517ad0276083801904de0b840fc809d05b20e6419d81791ff50cee13782e305c2098c60c8c3917da090410a83871405041e00c826f03f205e417082d90732041c20683c518be30e45f6822f070e094462e80ce820f09bc17182e104c60af463a8bef187a104c12887fd1e8e43a460691d718d9027600c826f05c60b8413181f9013a17c401f8213030205e416c83990bf609443888107010a2cac1c383c51879041e13782e105b20e6417282bd0576307c0ac8107070e2d645ab833b15bd041e15e8c3d1812051c4e58b03020e2b22388ca79070e0f2c61e45fb803202740fc85f102f217e42fa85ed0bf60f145f845f1842605e413782e305c2313c5f6826304a23ad439286b304de0b8416c82bb073230e41c3827916ae064c2f8409d83f205e400c871118be313c2b4840d17da084c0c0825118ba015404e471180321c441e28c748e233dd41e2825117dd07e600c897b11921c440fc83d3187107e600c8387003225ec464871104de0b8416c839905c607e415e82bb15122a3c52c833b06420794517813918051c4613782e105b20e6417181f90bf217b415d8bb1176e089c1c38a6b0e2222cc54d85990a6d25ee00c826f0152006413782e105b20e642fa85ed057a3ba44bd8c39070e2a3c459868b23ae0c84605497b803209bc17182e104c6006413782e105b20e641e98bb717560e1c4bd4a45857607fc0dd4a43959202145204a0384a22caa4bdc25114f1232600c826f015122ce15e82bb11632a24547833d15411c4652c8193151117c615e82bb14f22cac5ac8b5b16ae02142cc833b15c5095e19e90508033095c2f8801907a22fb20bcc0771485025e5d583d317d900660bc8019028e0494886809711621c448278bb8916308448bc88b1044a3092458c237234d216e3d190530f41025e0bc8019024a02043888413028e1c4c38f8097009a0b84172810302b2010c15f82c11162216c14f88c9119600d242dc819102e216a458c8b31162216a388c019028e05e4092871308261c7c04b804d0ff6273c8868bbf0fd62f2a00cc17900320154501897b079a1c445d7497b9406006402a8179082625ec389871f148a025a4bdc97b0102048c60f4a4580320f1462e47118826307c09180810e261c5438f87a3012e3fb40a1871121d24792501c01902f208441e68225179a45e48d3401980322f4c00c817908260b841728c1f14061c4c38a871f0f460f5c5df8a45009a)) (q (ReplayFast.packedGroup 6 0x2c7a16bc62f05ae1ee422750bb8dc2426a497c963125d076e2e381db0b993b6e01d823300fd3aae28b8547075e00d24c3c413130e109a5d5c38702623b6a104c23104a22eac2b480050002082475587fea16f00fc5634c4184a205446204b1d839e2c72856c03b043a423e20991a2a1132e3c5c886c916f1416629f90e49733416485b476d8e3e158c3b6800d1d950eee31b863507752e5e5cb8b990d922dfa843c5d5205941fe16f82db02c116262c485970801418e2b4821f0b013f3623980709f6f19d433d87749f5714f44cd4fa38ab6268a779c407008e04e47768c2101513abe10e81f69c7713ec82e4c838a4a2b1a072c0e51de531a628c8fab0bf930be4c887971f9a12b2610c23f06952f7624e811c803b07cc00e8073018606ea5ecc5630826089412d891b000a0004831903292af158c4ab4b658276125c44d849f02c12d8e26a824f0d1e17325b0c22b1d712cbe4e787bc965b017c2a083be90a3016c42849df8ad2088c76e497b842e25ec7d14283884a174c4ef40dd8c0a03741418628963f0c5442f4b1d86f2421a589c60d068e0b1a55bc49b09c52ace08a87b481df03bc84440f581b603d24dfc0db085211344df80f494df195c48285a491eb104447a4a63800a020a411c8230b3d1e7e2b584170f3d297e301871292cf158c20f879e918317e400c8a62917308748ae47e584b600ec10e891a8bf3278c2fc902f1ff517e600c8c7d05ca0b840b0801913c62fd40a885f912ce38ec0f98045219117e613285f90bda308429a8525161914c638f9010886b3abc21a42bf8a1222e2136c2e305b207fc8644265803209941368c2f042a0052136c26504da0064610821b002909b6132821122f2414a132d0530032297c1328bf5083e09b45ee817917b231a4610825b238109b600c8bf520a6297c132825b057e30847db87090e3609b48018c1c84db006452f8bf504b6107c1329053057e30843f2853b05c214c4171826d0bda0b642ec885f11810afe2b58e3b03e6307415f851b002a16043ea87db1db21c7410480052175298e1ea8bc294bf14c44bbc019190524ee27a8976918323042a78553165e163c5b148c1965a2d942c7855916c1099600c8c2f0a62320c13281e117ea095420f90f104f6000402780550eb22f0c634871502f201fc5ee42bf808a436a132c96704ca14c400c81eb17860afc2ee426592ce006429885dd0a62320c298893b05c60b84129826516262c7c2c7854f163914c629890528fb302c446087fe8ca71b2440745318032194c5318c1d0bf20b8c3ec81790a8e17b416c8c2f013e175c5ec885f0a6230842918ab314de2adc14c855514bd194e3ec8179116641fc00c8c6915260afc02a8652a0ff05e460e801918d22a4c75a87250d66368c00a4ea790ae24ce361884e8fb31f64459c01917e91f6645987d9207a094400c893318d2015420c880d21e21c8415f87150e9a307475390b6926722cc3ec903d00320b8c170826f04c624ca831ceab212124ce12882bd10fe30840228f7300f224cc608832100291f6681e88b300322a4c3ec8bc2916722cc829c01917860f5462a48b394c6259c459903d80322f72459cc1d0ad217b42eb8c1d0bea00646438957184245e414e829f0d0a00541c588b2a077401c38d502384a202c47bc827a94c717544b3c019185d0afe00c82bf057607840f38c21008a259c0dd4a5f94c6297c2a68a5ca017154c4fa4a9384a22fd2546ca8d06622a4a3ebc7d7084d1ac62e586b09fe70ebc29a44db807a136c1d94a29945a28a45154fe58cc21dd27edc2a707410a461b6829107413f566fc821d1a893b860228ee092ff15a44bf4fbf984e41fa7cbce21042637da7bbc14710b53b860f78ee09eeb011468b806e9eab0f9c1fc85a69ea34684756489d913a028401a4d1987de439a514c27114510916122809094e7304c10a8d18946f29cc2ac8a6e900b13e472c4365900a0d9251aca3714692e6e7808b9a9b9f101c2cf4aa589f217ea529c4f10bf529261f283e909d1132e55284cb14a613245244aa79b9e2fb2265c4cb099a2a9a7a5c22122a907661b681d922853d1e02f842322453b860c381be97a7107c2b18bd2956333dc00a40dd89a20372552cab1154a13445254ba18c6218cc37b4b2996523b846094b298cd619a47324b279652154c2af8b2696532e842ab8b289e2f10f40ac4f018a9e3c0274dce9b141d2e761118d1e97372e6c2a98b9c9e0315645d0443d887a046a74dc55b11fd2c965928e9b173938463378e109df716942974b57847219bc5ab43df87be08bc1188d1e9de70efc22f41d183522eb20e6c1d1039909ae0e7826a97f701cc5e88f0117f53ae65f58dfc9c6b01ec0534c0d883a3032719c7270f091a4e01e86929c4b05445eb4e11802a0f2c1e88e2c968f06ac5a341cd839a00d232bc6570d5d380633f84be9b13141424884550fd623c4856805d1e2d067e353837909d1065e0cf8005032d1e26190912103021e248284d0d9bb20c846cc4c8d8bee17cc2514b03932222ec5814c8b8ad206042c289a504192c966458b250a9a2c9a645c55b0aaa2e6a636cc6d1c4931fe3aa87c48fa712747a88fb302ae1f4a63ac5cd0b8e076c2a34c71883a04cc60640b9913635d409d80b922fd2efe0928bbe98db0f447084c5b807a453a5dfc9cf0e26428a5d3d00b0edd) (ReplayFast.packedGroup 6 0x1a244eb455585220a041d783ab140221dc2a382dd05ce486c74d874f0742267a148c29111b6402c68c8291176a236c80585550a760a044f88a0f133e0c4435889e323d91ac68d383f907ce0fbc2d28a13035e1aec56181fb142e0b9c0e786b0976b0fe41f79077176947b62cc89250c361dd45db86551286080c4be45558aaa283a805d21b062a267a46dc2912016236c2ab88fea1bf154447f500b85221d3c68cc54d141d1d3e3a78a0e91b70c6490d474f8702469c1d686390d8648044f88a170b3218cc327874f13c6431a151c6330c9e1dd2148c2a311b60a447aa88cd187124de4d1854d132d0a4614888db126e06ac2c982a30756153c4fc8959068e38b41e5801496270bdc58942918a76236c14085e105220a8c2a78996926f0a8c49b8c3885230fe41f7888706220a442e84c398a9e402a49bc28111b60a8c18c81fb05ce0a3432186170bce3b9c29d91a707ce007c01885e11a320c9c434854f22f611cc90289d2921b153c4d940f585f603d246dc2a3187118fe1a18dd88547163c1518e430aae154c48144399c0a085c69542a38b16163c29d83f907de4154151843911b618fc48685d08c7f14ec90c88870c7d236e82a853b05020eac46d8e04921b469c1d58fbf0aa607d450d8a1f0d7e437c4d148db8b1e0eac90c82151c5910e615190550b1e0a048d383ab0872378470288db0b82084c48682511af1236e29d83f907de174414683110722154c4d1463f8aa60f2c8f6801488730a04151858f0a7610e42e083cb1c0e378c109890d04a235ea21cc3f907de10e42e842a38502178214ac72b126d0a0614082950c7e163c15182a520aa482c90942a385460a5431f858f0502390c46d5211a3da24a2903d211120d47b650d8349134520768f6881c91b7163c1d583af0a86236c90382212429481e1d58e2d0a7a38da151c2950c7e162c2c783ab075e0a042a19207234e4154151920ea40f23ec7218fab8abe2812721c3af0066007c2d48c678c2a14d231fc29507560ebc14085430c7e27b4721829918cd390e00f83ab075e0a042a182950c7e390c80d89ed1eaa3eac46691558ab228127d5c92113da00cc00f88fb037e06448db8d069c8727b41528c678aba23ea31fc29507f20f9c31f85a7053230e62a7855711ed18fe14a8c390b2618fc01983ab12023efa61cc3ab203a3efa31fc54f123e46dc9038d1e852b0a0431f83f907ce0a542cf8c3913e215342a88a0f18cb233447f4c3985020ebc1d58543140118fe1d583af0a86469c16c82e11872313c632839d07163eaa14ac3f907ce469c14082950b4a1d3c5da83ad218e485c31f4bb587560ebc2a18c5318ce14f4500463fa34e0a0414a874f0c7e2836019801f22a9208e82a81ba8c7f469c1408295124a0fe41f385a50caa0eac1d78543141e280450b897d0d86267c10189430512155214ac3ab075e150c50685990c2a480414a85ed941e28042aac55511fd0a0614083ef07f2175483b83e7075e0eac4c585ed24360b7418c863f0a8e1dd45da85c70c9e208a5dac3e7075e0eb45da85351c85486e1fc83e711fa217c30a859e8bdb0b642f6885e85030fbc2ea921b0a760fe42e38e950b9641dc1f38a0f12fa15342aa89f111fe0a0448a9087124a267c90b83331871486e4f183ef07f2175483b91a7075e0eac50088770a8e3a6c16e82e703b627c490b839d2401485e1fc83e7075e00b41f78ee50c9e3ce2907d20f140d484e1f3801f011e0eac1d78543242e484c90cc9290aa62482909c21d2425485e1d58de30796378246dc9291242155446d521587563efc80e92139a560f2c696521191ce1b24481520f940a1b244cd520d943615544834f53a0123d4a905c3ab03e63efa904ca17141e1b0c4cf52078436341a902c5010a063962901c321194948065098a0f0d92267a8ffc9550d8a25aa8feca170d7e284a8fdc063110147e60a88fe0a3ef395c1e88e7aa3eb10641044e198e421cbc3a68e18a3e70c848cf51f18442440a8f7c22b123d47b62aa884e88d30fdc1f78468a3d7015434951e790ee239a2a5c1d30a95469e8d383ab23ce0f4472b51e78796469e73083ab234d47961c38014a3bb40044c651d787a20f5c66851d3a3a6245c19c894ea3a70ccc198890e915718d417582ef0c6622aa8e0c4ff130d469e1e38e7aa21344243a151a387563efa8d0c61b0a5d206e01e822d103601fa86ec00f00161cb438f90dc97d3010c04f8be891bb03dc46e41b5834e06d401a51978f421c7c8c7c25b210145fe03c849723c545e627e918ea2bb3fd450a515b897603242605155a0aa16a2880c4430806446c8808868a1bb051c86e515383b621742e351338c6a44ca8a4c49b218d450e863845191d211425a9cb1b0aae2d4a89fce0f04a2360a89bc63108e944ce3188b268a930b9c2a388728a2b151c2a485150d5a10942e64a0d8a6a08f429740a181421564506512380b607742a348d184c223427b8c41d09063dc258ec5930dca1a3218bc3171639447e32786130da21a12886c4b91e6d43e632a868aa1e31854297472b92961b244a3443b9f7600bc07d40f5885203d4395843aa1cf18043638628a1bf0db486f46e98dd22c7a163c803058d437e14483a08a6712e42994bfb80862fea869c311052a0e6a864c311052a0e62571c61515c5237e46f82c88f733fbc1e1444f8c2e))) (q (q (ReplayFast.packedGroup 6 0x17d647986cd1205147e450819110f609c48d3851f096e184c2fa911f0c8623cc362890a8beb147c309887b032212dc28788a104e2469c33285f50d09199630986310eea447c32a91ff0326376419889750d8a262228fc50f0a36147c4c791ec8a3f143c2ae850f0c1222848d386cb0322129443d851f12c2277423384b5139226dc21484370f621c34820847310f1147e28786091142469c3658191094a21ec138814d0cca225447088f3056612d423388eb11de18bc21484370f561ec43f3870d0a3e2c4a44ac271029a0fdc1f3801f004e0eac3218617097611cc2f18299054a486c036907c8a1f22840c8887b04e2469c00f8031139a3e8c44a89f90d96274c25a850e9f470e8c4fc86c913e927361d784b7139a4514773c9d30d9a27d24e6c89513a61b1488f89fc914309c489f83a3124a0ebc1d58997139a22844d38fa311ce21dc773893713353e8e4928997124a3e8c89f89251142269c43d8191096e264c8fd894f0326376413886130d0a19544b791d3003e092c6868085205547ee4928271234e187c87186851346193c74bc6c11355228613889cd029a24942be89171142268c90f913f10f624941388e97106522864928271139a05342be8917234e19a489f91fb1142239a8fdcdd921c6064c4a7513f924a44fc4cb82712416269c4e6814d0afa245c90e89a323f606ac90fc55b11cd47ee4cb83af0066007c1d581c110ee47ea90ed20b03220fdc1f387ad032221ec00f8031096a262c287520ba27e064443d8925096e264c4cf8925132e00cc00f920b134623348b8520b924a469c36089ab1a3247ee2a6899aa27f09c41d791a1124a09c48d383af227e43c4900513f924a09c48d389a7075e14bc30a89a30d7626ac506cd190aa6266a0c8c92504e20644506868d134d28368d3827116512736492899e832309c48d38b29032122161db8a00832309c4346888510f624948d39201032214dc448c8910c7d1b8e4fc854d241d14de8d38a1b0d86288c13889252402053449683cd0dc61cac139920b044637f21e6c271075e00cc00f81bf127a06ea0c8d1a714361b0c5118271124a48040a683e7003e273449685df0e5609cc84d808f13ca0a9404f8907079a063e1d7818f032225a44fc86230a6d279610f8dd28bbf09c41f3801f0b82426c04782930bbd27368d38925240209c44298247810a091a456d20107220e2c75c8891853e214a442c885112222a487188a9115a09c444a89f9131f0ebc1d588770a9e281a456c96904e222544fc860f120e064c6f288ad234e11cc28089e4915b22044568463139a036c8fd898e915b007c018917a912b0ebc44a48a984e20ebc8788033003e262c0e08a1311430a6489f48918066007c4488a0d1316070a448c271075e438c44888958c2a14da448c88513f224b44b48343032a3762442c2710d1921ee4928271234e2254442887b114a224436586c5115222b4309864f0d05224643d88a51122262c44648919132007c01882c3019621ec23988a490f722144928895234e00cc00f802700621b2436188a9115a2284327887b0ab22272442c925112a469c1fb8031243a487c45286cd0d86226445688a10c6603043278265023a22143ba8ea10c3e224444683311b56051c6b7521f924a225490e8271234e487c44c86c5223e22b290fc925112a487400f8031096611cc066521da34e0fdc1f384c11152130c364846d114946ee5078a170d76284a84dd1bb213546061b69180a4370f9c00f808f1a5a08944105217827204ec1ce90ef06d633fa90ac29d073d484e26f82f8a1d7007c01880cb08de034a84dcd33043a37a2492d09b073e0f9c492801f053a023c1388b9d104134661d783ab1a31207640e8846a137212c492d09b214a09c41cf83ab124a2e7404f8fbe973b43ac1128b9ca3db241c2ae89f8a3cf24944f8857d14253a6e74d89f0a3731a244a1513f84e2178a1e6c3ab1bc2378c1e68caca177007c01880d09d3b0ebc1d585bd1d39412e00a83211b6d402e0828daa9f5746e40c7819112b1251e4a38a230d8a27924a3c6cb0d7e27a2140c28114361b344f248db943e1afc50d426986fa09a2344d13f04b6094c6b1463f87160e446fe455591fe0c444cf42918d8e264a140c6c90d962782138c2810522155431f86890b26162c138855911b509c61d78033003e0eac50289f51252150c43b85bd120606fc4a3819104e2374a68cc5bb0a852ed61d783ab23ce266a46dc58b234e0ebc1d589ed0a86151c2dd82dd05ce27f41cd86c3132d1d3e2ae855f13e91a262aa83ab075e0a04148863f0d123eac2a185bb0a8e469c3a78a1b143e1afc1b189a28e9f157c344436385ce0d8a344c63f0aaa0a4414091a70d1228149078a0711f61aec188870f14151a261d783ab0d12150a358c3af075627b443b88f68d130ebc1d588770b76240c48386bb121518fe2aa8281075e0eac31f854310ee151c82585bb13aa0b7417388fd0d120e84473855d132d1a264c5801f006607048d386890d6227e44a582751ba6064c4b446b1a34e1afc2ae89fc8d13241c35f890a8c7f262c2aa82910066007c4ae86890b26162c4668613037e248447d86e9031e18fc4cd468993160a448d3801f0062281c3588a0b0d7a1a22358c291140e15541fc83e70d62266c57185a72176211a358c98b234e007c01886cb0d13) (ReplayFast.packedGroup 6 0x3660c78295234e1b2c06c8947020a0acc1aec35d13a612ce25a854c86bb23cc68c855113ad0ace8d386cb0182072e82a864313a6185c1d889ae81b3063c14a80c1075e0eac26184b3042215347aa846d0ab6262c43b847301b215f48d740d9936624fc46289ed12b221c41ae862d03960acc17b904101b23aea2adc18f052a030400f8027075611cc0388c268a9b415472144c3852a232c239816b10f112ce0c78295018200cc00f8027006212cc44584b5113a0ec423688968967063c14a80c108da12cc82a84c30a6f20dc287c3b11085130e44f82a5010a3d542f144b58b1e091a259c01f004e3f348d14437923e0ec448c440d927e0ec449c43cd918a0ec445f4295a34e1b24452829513023a540c94295a34e1b248d383cd052a469c1c09201109e0a4c2f0429587020a5490043cd83260e0490085c1052b0a544278273040624a2139c29f23a9063e091801f006209cc0c7898b1a1d063e0c78272874b0df431542738246007c01880cd075603f47df418fa34e1b240c7828084e30ec44e9419193e20ec44db418f88de05c443e4165928e26ac4d386bd13250306060898b0182063c0918109803e00c468780d2820b284c36589dc8183063c4928271234e059408480c12402286c0a68105085227d42be89291342213a082c3cd050103060b2818f04e604244c083a50062048c1fb811f234e064406088cf020a302c151861f079904260848165234e1b241d2818f02462494138920105023464907854d13f210a48754165874a00c40c7812307ee09cc08f892504e2469c1d789a3081a48044d3814d1a32199c363920f1326059445e837d09be0c9c2f3852f126d103649289a30213063c091801f0062042429b43a5924a469c1d289a313561aec4d3840d0a1e24941d2840d1346469c4d586bb134e0a440c78123003e00c4876440da34e24941d289a313561aec08489a6874b469c49282910062063c09183f704e6047c0c983a50d86262420684b511ae14140ad440d8212143a1d2d1a7032624941d28290879b048c87543a5831e048c138801f00621a341e690ec84e7063c091892504e2469c00f803104e60a4420683a5032510368d3892504e60a440c7812304e2007c01889a313561aec4d383a58caa10dc59b80d2852319943e04273924a469c1d783ad1e0a09cc1d2828113460a444d343a5831e048c138801f006210dc30e80d284e7063c09182731d4105964b7812307ee0f9c0828db9098605942378864861b15a402a8c4284e70fdc018811f242604720c9c8db0d921b0c511410984e210dc0c78925234e1a3415d861f054600c409183f7023e198c00f8273135625bc4cf86c1029a264c25980cd061a048c1f3801f07563c0c0c980910476412c0848db51b3e10343eb89ea82130e941d58109024e38b46fe840d0ad23d944f54193832604c40938cfa8327064c6d542738576187c151803102460fdc08f83e7003e1b0c332898909660cd4066830d04e514de06984430a1d147e319864f04ca1dd2287c18f0246007c01880d30c3a249413891a70d0643ac32786651d2e264a25ac33520150f368d3818f124a268c0c884b304e210dc091801f00620f3406644378c3e195434243cd861a187c09183f707ce00c408f8981066a09ce7818dab0c7e280c0c9c1251a3d0646091801f006219944f086330c9e17d413287750c3a187c069418f8326063c450892504e2469c1d781910a5e179c30d920104e6236c68c8bc9241e1cac2ab9207035e24a41018e95130109ce13891a7032624940c883af0a5e186c90088a1031e1b2429b89a110a506461398193031e22840c8887b124a469c1d78033003e0eac0e08877079a1b2437186cd075e0eac43b84b70e1a3b9a1e6c273031e00cc00f81c30382064c450819110f6469c1e684b713c21ec42fa43cd831e007c13980330382064c0e1892504e2469c476920084e7064c450819110f6249413891a70a1e48041399207079a1b2446d8d19241e10a42a889f488530ebc49e43cda34e064c492827110f60644450850f04e648040c78891079909ce13891a70326249443d81911142143c900814d031e06c40d585370d9227d42be89288327063c1388033003e064c8b88247875e43c20c9c98b234e09cc45081e118ca41540c7818d0322129443d819311521b2c1234273831e22848d3898b0f62064a123c96113ba27c43078b13096a119c3b389b713921ebc2148436832700cc00f88230385063e0c990e3032622840c8887b124a09c48d383e7003e091c36486c30a1e48044568a23029a24b42ef872b04e6426c4f2808f027a3a541528985120e063c686450f8a1e469a123c1931142064443d8271234e091c287c4b70c3e3c3c3324247a34e09c44929201029a286c334887b1bb2213c123821f1251064e450892504e2469c287851f0ab648040a68627143625942be8669125237640c987b1240d189e28f850f0a36156c43d8191234e228414084b50c4e249490083af075a1b24361896914463c144c283311bb2064c0ca89070f6224b22adc51f1142064443d91a7096e156c4ee85f58d9a283a2add1a71142147c43d8191096e143c2ad86cd12ca1eac0c981950bea24a43d8c2990c7d1eae1c58dd88ab727843d5855b11e51eae1d783ab10ee1c362a689d68ccb19944f486c313c1199636686c5143d)) (q (ReplayFast.packedGroup 6 0x213c35c8593006600c4013883d0c3e030c064868b102220dc322824d02bd0656072819506c2184c14891a70dca212a1b0c0330062007c013883d099a20cc13780e5109e1b348d3836110560aec30f82a30dfe183c3054361899a20cc42786cd01ca42d43fb878702de1fa440c882f20c205cc40a42fd86423682165c033003e009c018883d109e215c41784c910560d9485a424d86c21fbc40384c90d2d06560ca824d05231b1441f424da34e0934072884b0dca213a126c195052209348d342918c72133407282910f3e0a8c3668766849b1d8c266863f018a030c41f88330d720394181816f106e20ac59c88190c0a1fc48308765105e0cc4164419581ca184c0ca884f107e469c26686cd106506560ca80e50c3e20aa0cac0e50c26213c072867b0d72186c2ff84cd216a0b2c17e87f1031a1d9412682c9032a247c1a18996832b065441047ab899a20ca3cfc4cd01ca0a44151826513b91d9e132899e8ec71334019801f004e00c4419881502e620f2362c4cd10660394362884b0a3f147c42b46e9806600c400f8027107a03941fb83af075a0fbc15185fd10ae25142648bec8c570b6437444cd81ca1334315472b8c260a8a315c0c1004e249c31546ed8dda4852394c61d054517b61d783ad0bda3a6c31a870f0c363c52387c3af075600b42a1470d8c26213a259c0c1096614da266c6ed1095132626484cc8deb285c2d78a008dd30b841cc40e581ca468c00f802700dd1b8e3798247132d132626384c909a220ea303c607059517d62fa89068d9727e44ac8347132d13362668818805b0fe400f802d004e0fbc01883ab03b63aac2e346c9875e0eb415d91ca8d83245c1a3890e8d0718c431986f88ccb094c12d8d668a970ebc1d5854a81cb212c072885285bf0b7c85942cb85fa0b2c85a44d1875a0eac076845e860f0c1c31443178c1a18044b240e58d060ebc1d5887704ca1a3c1fc801f004e0fbc1d58847234601b433280e5062e174441385af229611a672a83cb1cbd0396423868f075a009c1f783ab103211a4072883b076e134435dce5107a239d2332c6310cc91a1661c91550d611a0e06c83af075621dc42b86d90d0518fe019801f004e00c431f4683908e19962a9884e8c7f20cc41e8175102118b60c783ad075603b422f85092085018e06c8063144518ae1d58c268c4f0fe41f383af0bbe18540d78efa8c1f0f9c00f83ab0bb20a648d18821011e07cc7a8909a8c1718e41d783ab0bae150c40e45f591c20d1c47345df875e319a0b2c37102c9170609290dc8ab702cc46e429385263cb22aac2fb059115361d4879e8987101c37a44b586922bea227c42320b10e9628290be86f7011c792426b851609aa1afc8c113c50d7630986e886b7108c59640d98cc6036217fc1250f9d0b5e8b290f6856b0fa471c42b387d21ca214ec3eb182d0a562088c4684e308844fb41cb826a353a0c9c3af075621da06cc1930396283c0e5818f00c6285c1b880d9073a157c2aa41cb8326063c03183af0756072c4438877143e154c50541cb8326072c68c82711206154c47d42719a32157c2ab8a048397064c0318a1f0abe242a0c9c193031e0c540318f29142d072613889ae8327063c18a81c9039612cc1328631031e018c06083f907ee0acc4b586170325072e794818e8393063c25980630182072421983b10566221c68c84c28393063c0318b1f058612cc18a80c10066007c1d5861705661c3c443829d038223ac7d591b4831f018c06c89ab031e267c2598d19132e153c4cd418f81b2268c8d380631356480468c818e81b7163c0d783a280c703648d3868f00c646ec06d86bb1346469c35d839f054e213a0b2c3f907ee0bac1b58fe481b7059406d8a0700c648320b2c0d9134e469c031868f0f6646ea06dc06301b2269c8d3868f23760ebc1d5854710a60b9c16e8fda80c71a3c0b2806305760722031d1a701b6072c23689b701820eac4b0846708e6272443c819105f641544ea88ff1402018c1db89be8397284c35e89dc81b712cc06d84b304ca059434791a70d7a072c4e981c908e611b485d41cba34e1af40b281cb052a113c4d7429588da0ebc1d5855d11d621dc2a789b483970ec406041c98c620fe41fb861903271dd4330836b1da9059634780d90182469c0b2846d133e2634259900081b303048d3838101b21a3c35f8165032647f423684b3020b26ec1d889f881b303640828a1b234e0e040e4855f240d072650d91a7075e0eac43b818f8aa6483a082c0d9020a12cc509410581b2036e4fc80c1076226ec30b864323d903668d386cb031e0a5406c80db128e04145e485e70c860d7206dc0d9031e0a54060846d03960d6c74e82b308ce0dec2e08bc9166a1ad42f3865b098e11cc32183cd06be072447589b510ce26b406d897083930ec447b89ed10e2270c4bc80db85fe072406d83b7056a0b5a1adc1cb032203020e5d1a7075e0eb41d590550c2a275423984b323fa26dc47f88791402119c782860b05fe18b40e489c912fa036c15a835b066e23e43b182c91316258206cc18f052a469c06080d9039611b41d284b523fa12cc15944b581820fe41f783ab166a12d44ea84b30b9512d60c885bb096a0ec4261c8f70aae27b225ac90d13690e96060905505660e942f38642856727f41d889bc8397469c36580c10396469c082835d128d) (q (ReplayFast.packedGroup 6 0x3141fc83e70212184c30a85a681cb0244062819301ca063c309810881cb031423880d90c620ebc1d680e50bfa091c30981048327179c084c0c50636217c048c3ab018a3fec31883af075a009c613863d0bfa19140848fb701223bf406285df031a15e41d58c270d7202341f38193035e06c40348627211a1b64571914b02e205cc5118a07134e22042d7816b129609ac4694173811a05cc0e4896b12ba21842d7816b126209ac45b41c98c1a2c4c401867082e7253c432860d05f60b1c338417182e6269c0b8894e82e705cc4b48343125905ce1a486c081230eac0628ffb0c6204247db8091011a0fe41f385a704e6167a084c0c50c620eac7fd83af075a18f42fe8c2701220234019801f004e46bc297810902e61b6434e86a123ce150c04280a7052e0a142664173875e03141d5863d0a5e309c3208091011a0fe4019801f07de09d437886f30562029c2ee80850502064c03485d1051a070c06491dd039205d40b942b18756309c0468027054a3bf213ac109075e03141d5863d0a5e46bc6138091011a007c013802d0e1e479c8a580850dea029c14d8297050a1bf4038846f081904261d58c27011a0ebc062863d0a5e46bc01386e50da200b4387914b0dea04240538efd0516148449f4109811a027c13389428123024408480c481230eac7df8091018a18641878027126a3c0a066c027168a3bf2048c0c501223f4c8714091803e0f9c04882110586009c01883ab01fa01c406681e1035610cc8d791b50a42065c7678564818b0ebc0ca80c502be0a4c47282748547354400a4293811a0a7c15285d901b909d613a8281804e0eac77e8c2684eb06541d5900d04ea1b240d88ac284eb057c0ca83ab018a036c1d7887704ca0eac0468c2700d21ae400f803101a218847f9818d03ea06dc90c8beb049b484430389690692253a0dbc165073103762148033003e03720afc0c7141d0316062808d234e057c90481b705420e7a0dbc0c5234e057c90480e50bda018a072c2d905c203920afc195018a018c30d815e832b0ebc1d5874f18721a1435888770ab2240a0b9c19510cd03160628a0f018a031e1d783ab0abe154c06388fe82e30b0c1a686c081bb06ec1d140c790ee2802062c265018a1b8406c82f71a320d8450385531435031613280c50dbe063c394836105960372062c3a1056203141a38337018e25941a28980818f0ac41d080c5068e0cdc1a482a304ca0a048d386d3075e0eac0638293126209d42fa88770799031e16586330d92196c56181b712250316158826507420a040638317018a143c181817111be25520b8c3a1018e03140b88173111905c613283a105020ac406380c50a1e0c0c15e87f10eca0c5c16440c5874205c412689e102ea031443e424d8562031c18b826507420a04181862902e20ac40638265074218cc1d783ad0fe21d9416586210bfa2b0c0c68b1312aa03140ba886082e309941d08281056205c468c824d234e1b4c1b243cd8aa625721b2c3e707ee12ec1d583c71c790936253836513c105c64dc8d190aa626d2063c2b104ca0e8414082a3018e05c406481c9049a26e418186010c521fc43e384370952196c1e6424d849a181418186290fe21f1c21b86d5095219141e6c32b02de0f3221bc26f011a192433885790432429c21b44a992e20ec44bc41718742143c16580c7856209941d082810c66346436486450966143c181860102e20d9415e87f10f8e1b5433984a9018e225a0b8c51f10da05c444c451f8c020c0c15e87f10f8e19cc254817510b1143e4f08173114912ce1d082b10966030c4f0817510f912ce31986c90c8a099414083030c0218a43f887c70ce215e421442b184ca0e8414091a70da60ac450d42a385460e8650689a285270a4c04642a3874205d4151887d1a32281404683ab184e01a42ab89028547099414091a709660a8a266c0710993077c80444b3875e0eac1658ef10bb211ee1e383d11c250b2e2af82ca85470994140816f234e1b4c68c84750c5a154c463428185020a8c394861b1dce0ec44d786cd13710e864f08d1906cb154c4eb43618c360a8a1a2c633075e0eb432d8f050d92189406e42f78e9e0b2e68c8684857b469c36990e70563154c68c8a068523099436c872b031d071e0d785a481cb230413783a081bb09344dc408d909603740468291038e20dc425826501ca187415187ab01ba3a9c8d3429188da12ca126c3b113e9071e21980dd018202340e38473049a14da0e3c08d038e119c12680dd0a1e0302126c7ab01ba469c499884b01ca186c28f41c78866212c06e84b308f506561d8887082bf0ebc45740dd811a0394375884a811b13344198033003e009c018883d011a039436286cd0e19023604680e5038e12e441b83af075a469c33e867702be20ac17b8195066220bc15e90611e0a17f440c88570c6e18c441d80dd109d0656072808d0cee19f40ca41c7811a03941fb83e7102a12f430e8291234e19dc0af882b068a065637482651095057e072808d0cee19f41d783ad057617f40af84430c6246a20afc3f707ce0ac2046c0e5003e0f9c0ca808f011a0fdc01983ad004e0fbc01883ab107a212c2c98b1d1256213c35c86d302be20ac16590b50caa41843f78533103213a477a8837038e1fd441d415f832a212c07283e7003e0234047892b0da6215c2668833163a) (ReplayFast.packedGroup 6 0x9646d7427b8a2e174213ac251022509366ef82b50cee23a425e41138642122c0a98fcb0e421cbc3a6824d022509ce07e837a84d71e8c3d0874d0e3e202a12bc7a30f421d3438f8ecb0016445a126c00f040d091e47a866b09fa30da0eecf7b1eb1075e32f832c83a7120c27884ac83931d3461241c78ad6121419087550a9906de3519152832b12447cd4193826e3c220c8c569030222ec3a2874d0b0a095c0ce418f8bd6128a0b9c7a302e322ec4ef415f83a62172082c48b02a613643e487d10e5e1c9c08980091f39039609f870300ee125c070c01f016a011c7d9811d093e058483f80e101d63f1c16980ca81c71afc3618abe81bb04fc7f440db80aa10644f980031fc503667178e24819b007c09d8497016a40c424f889b080a011c60c84c109ba41fc8d581608183100c7e4407580ea0a52046c30b03622eb2031c01f03ae077401a4033a1962ad2018d07110ba2c9a016c1251f262d62013c23516c1007e01683af0756009c43b81e10066018c06083cb003e1b8436c86d300621a1200fc063005a023401382a5075600cc1e583af10ee078406083f907de007c37286f30de20c6406c80cd029a17742e8828d01b606ac03183f707ce0eac71680e322b624b43378e4e819b036403180c1005a007c37283f9075600cc1e586f31f7e009c1f385a7019a018c1d583af10ee078406dce2d0d96153c503895d068e2ed206cc063018200b400f86e5075600cc1e586f3004e00c606d80dd02e238b200fc3ab00c600cc1e58c53005a0ebc013887703c209940608685003e3edc072401f804e07841d783ab10ee1a140468fbf00d2007c01880dd01a211147f981f501b1037631181b11fe5036601683af0756009c43b81e10d0a036c90c806300660f2c629808d1f7e01a4152826501821ae400f803101960344091843308863bc42228e4f0af2174c3ba8ff309fe063c322818d180206dc12687a302e612c2019c033004f009c1d58efd1f7d00ce082802d01b215e42ee80330422018c7038c5904ca03041fc83f7075e0fbc1d581e110ee036c34286e50de60a442e8824f0c7a09ec3ba87590cc21d3420540d98066018c1d58e4d005a030404683af029a174c2c78e5f0a8614f44f68fbf032a157437986f111f6266c4eb806901b100ce03181051c0e0eac726802d01820ebc019814d0ba6397c2a1853d1242037447d855f04ee2814379899a81bb0eac0318e4d075e03040168033029a174c2a18e5f0a7a3efc62c82651f6e281c49083e707f2169c35c808d00d2037450286f30522177c4cd8a0b031a06c41a4864702e503761d580631c9a03040168033029a174c72f853d075e150c0468fbf00d221d462c82651f6e281c49083e707f2169c0828e070d72180418387f10eca1f1c06e8de30a6a089c311855512b9037603180c11f6e281c35c83ad218e06c4322895d069a19c2019c063020a381c1d583af0af200cc06e824710ee086490c403380c60414703815f005a15e42ee8c590756393413280c1011a0fe41fb83af0066007c1f781bf0386078443b830b0d0a1b9437982910c3217443ba8fbf039e1984034837305e606442a789210afa281a0c8c063018200b42bc86b110e21b8c1db816b1386231422b84d082bf15e403183a31bc6148c8f741058756018c726802d018202341d78033003e0a7c2eb85d905260a9472f8543029a06fc29e8de30a4627b2048c13104720202016c15f020a024403180c1011a0fe41fb801f004e00c41d586310c7a190423984670db61b9c3ba8fbf0e1e00b43308071031e06440e7826b06e63c320b2c13323f1031601d8fe08123024403180c1018e0414062815f0c7a1dd40c986a102ca1bf20c9c3af075602440638105018a018c060815f0c7a1dd40e48543031e3efc00f8027032609cc0388627038e46e4031808d07560a5c0f9809f23ce426c7e18e5284e70234019802700d213220c9c091018e041403180c102be18f43ba81c907563efc046801f004e064c8048071051630d20c9c3ab1f7e009c0e78efc820b018c1d58c4f07963152063c637226d03160638775018a186c0ca40c7875a018c06083af1f6e0fbc048808d07ee007c01383ab0bce193c7df852f005a1c3c063847700e2063c0c8826b051604120c8c6f51285063e03183ab08d1031e1d58fbf011a01a40c7409181220eac0318191189e064c1d7801f004e11b423781951f7e01c43108ef1038e1dd2048c3ab00c606440638c4f032603047268a0f0c2e118c3ba80911ca213e44ee4191811a0ebc1d5819108e23efc03482730392150c59342738326018c0c889e308e209cc3ba419187563efc1e58190838f018c06083f907ce0ebc33a85a50b3e06bc29a4191803e009c03883e70326018c06083f9075e3154222877503223bc429a8675038d06460318c55032611143ba801f004e01c40e4854b032227c42318f008393018c0e480c084e718840ca41c98d3a00b20c9c0630756314c1e58c58832322144e4418f93e2437c500417586e20c5436e839c8213073c2e5410589d2409c22f40e5875e468206cc17510e9031631886130ee902461fb83ef0d3e138a031c0c5011a024406c80e500c6063c78982a714250396062861301ca024400f80270c8601c48d140e58122031423880e5020a04242cc8593032104260468063031e0a6c789410581ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c1e88841180a17ac72746a1a03a03ac34fcead1a551a5e34b8dd5042a376a34bc21b04263ae2345c25102a2033a342c3d11c9d19460f38c408c8f1c6c38987090e5a134231dc63b1a1208846ed463b843a46b2310c229007a3f3c38d87491905155e29c855689fb15bc6bc8de11c9e381427e803b045221fc72b824f211e174c40084f11ca117d61e88d2a8bd7041c728459d90ba0da20ecc1f3008a07647a944dd84a20c8410a812f21a245343bc42b38ade1094159829083f700f47a541cd839a07ea200c59d07730af478e410f8b423e7c6b940eb821e03ac11f87030bd503ae1e580eb0c8d0ed61da8eac81d7188408780eb077209bc1af85eb080617d47c640eb879600541dc85eb01d60f2c3288cf70e421c54397904f1b6e448472d43b9877217aa1e7c0b501fa010c6d443b987720f2c20083cf121232420dcc4fb037110061dc83cb233245f431083cb09d245dc38943b98bd60f2c00a84dd19fa3674119803b021e17542b78cf701061c4c6ab87950e3e106402a86510ff63ad421284910286093c2e5853b0772112420045f18832015431d44dd879600542f88d0b19e2086c26e45f1879600540959199079613a43898c090c4113a684980830076378a087c4e9021e17ac2efc2410e05043e08785df00f2041c2f545df8be20f2c67e810f002a2ac419085eb0ade100c15a8cf1014e051c409882d1566205a087c5eb0be20f2c6a084e90bbe33f4245814b002a2ac4190810f0e661c8c5ac8cf089d313a42f5463f985e1cea274c5f1079613a431f840319e20b1c072463f89d20f2c31f8d668cfb02a43f0463f89d2100c2f883cb0ade18fc03b82b51ac2363400a82151aae35ec0c091210e623b0a31fc3cb0c8d13a620185f1079615bc2748d1500ee0ad407283cb09d215bc20185f11a2a01dc15a8e1f00aa36847ce87210e5e448400a460b842a182a313c307073e2bdc0428a4689d30ed427489091f7d13a620185f1079615bc27482b500ee342c109862689d30f2c31f8dc70ca21c8400a872f0e9a13a231fc3cb02a21fec391873d0c7e08445228015044e36746fd81270f0118fe1e580150796189c305c2751b3917c631f860b0bd60f1c1e58d7b0be224246db4677829605446ab467392b64482167c445059e0342338cfed1cb5196e1f4859e860710dc18144f389e6351a2f5c3cb0bd60f1c72c4649864207722f5c6490bd618842ea805507960f1c06d8db7002a47c4389871f1d6a1fec7f6824f0286396c2a6c54d0b9119560a981dc8c930ed43248fbe8ca301541e58fed16b2371a324c5eb07964074323c3c71a5917ae2f5863f87960f1c703463b828e07722f5c621079600541c385ea8c730e7c7494625958614d22f5c2150c490c9e32c8633218e14b424c842b085a0c9c28682db10be11d229acc8d094617ac29a462d816e02d4251462980f202d401a462783ce015420c90f28c4b015420c85338a661ffa311cbe50b95063e15e818f0d0d18861e583c71af5186661e8eb88c2f012c0688f8b0991184e4ff8399062a070428b8b2483d307a465d81e7196107a60f581e91bad183e10a8e1c8c1b1aa488d90c68c170ed47df460785ce2174439412d8e5e1c540968485188a28bc0408205000604422b9c57311d11816217845e8c0304cc09881251c6217fe4848daa8beb177c248842505e244022f6c133026239222efc56f08060a9c07545b984423e422d7c1311c610fce22885fc81d715bc2018079092e04ec44d80b50522127c0b080eb01ce007c0d4903107e5162635487f887df100c2e983ee8afb121489a457780364262258c573096115d628684788adb018c755455f8ba629822abc321122115562858e008aa7367c65c89091c11153674a84251c89152e16581608a8741945e3453789fe04cc5de42838ade0a0a27ec229007613f48474533a1421c92297c09f0c75147e24184f1186e4312287c569043e3a92274c21509a1139665685231999138e29187a31176418a26ec127028e2d6419083f70e4113663a2819689a3051c1908127233d13360f390f4899344f44f341b7884a06da259c047184202a482d4437884a10da258c49b0521071e09781c6895310343d344a78c6602d474a915888df0df472241d9804a015c0ec81ba88d3012403b8139016a3ecc07d849f063e3c2c828844782fe00d2220c49d1d5110de24d8577052110a67fc8d6e881b1acc7fc440b82fe4252178c2f105d605644a44191843e0642200c50509c90fe644d8d0287ef1cbc3a6919e87df15bc7cc43e7813e42721e6c13f0ae90ede27c911c860f0c1c636838b1d710ebe3408440875b08d4337813516050e861d083e91dd90eae33784ff21d21e8c4c888bb1ead05ce0b990e8874304e405a903114790d96131836886c3109483c8944862f03cc18b4345803615b218cc425057a0c0a18bc43306f50c1e1c38be08607109483b82fb9d9a0a4217bc085167d06d67fc8dd8803f007c0da42d3803e1622165c01f1ef9075600f81d481df007c07742c9803e1f4a0e6c01f0399037e00f80de83a3007c0e842c7803e3f72083c01f020d06a600f81a8857b007c32842b5803e4012158c01f088d0a9e00f8ec6854b007c4f74293803e16e20d9c01f03650a4600f8400817b007c05e41ad803e06b201ac01f00690a3638a874d12f50a1610d8f5e8503) (ReplayFast.packedGroup 6 0x676082819d043a1b02102cf4b197d06761eb808d07a2326a0ccc0ab0a1a296a082c3d7011a0f4464740af88261c7c3cc8b63210102360ce84cd015e45fc0828077203a041c00a808d1ac237d43058dd6811b06642668105015e00540ce917f040a049c0ce84cd015e45fc0828077020e0664102803f002a4074292808d1b1a359c11381e7158e1cc4890408d833214940ce84cd015e45fc0828077020e08140ad8147027e03f48c18acf011a2322102c03f002a40746ab8da1044e0e1c29281e704a22b1c34a827883330674057917f020a01dc08384cd002a40747038e5b1bc635ec6db822704e904160ce80af099a04148bf8ab0820b06748178199033a02bc8bf84cd020a36746858d61177e37d2082c19d015e45fc2668105002a355c6c68cf10ce62d0a082c19d0d42067426680af033200548bf842300b617547a08449020a413c8cc871b0e9200fc641819b83c2460a082ccfd1a821074190821b020a044c3478650833306640ce80af22fe13346db81251a5906660cc84cd1af506660ce80af22fe133400a8db71a5a46dc32384e8815f13340ce80af033240741028d8b1be63874292819b1b8a051c81782a30ade01dc2038f2702b6189400a8acf0db22932102c19d205e066c0ce856f033201dc2038f270902010480e80af099a108c02d8625002a0a8c10285251e820d6c2168ec109460af42d3907b010a0c1c1cf8ae6840b36746b08dd70dbe37d20cdc19d0846016c2fa4199815e13340ce86db0332362c69f8dc5177e40bc74041998db602bc266819d0332066c6ce8d61177e40bc6fa419ba05e1494099803d08463af438d87130e2e1c643a4872d0f1a1cf41d98433040a355c6c68f3509ea010c8c1800f05fe07840cd42059d7a1c4c396871b0e92180c6e381470b8241a402180fd230602b40f0819b01a1066636d80af074e13340ce842300b615bc6858cfd19e200fc292918323b640bc0f0889f014e0a2c6a08f410c06173420e84f508921d0c3478f870b9e041400582050331062e0c586968db70674211805b0ade476c05385d50d2e1d4c227818a815f13340ce856f0dba01dc203901d1e4e381c6f18d7b1cb212040f380af1b6e005436d86df8252051c20e84f50d9a4132057d01d1c0e101c16380151cb604d4113838702a213d40bd80af0e7d1b762668de3033a108c2668d2d1cb235ec01d8ebd14be1b6e8178e5a8db3089c36ac08515f91ac607e86b08d9b1cec39c872f0e3e41aa365c127139d1b162248f40899b0f4426645f58d2e403c87244cd833a17d403b901d099a1b148bf81071aaa35bc6bf8d5d1ac6089c27c814b03ce430489690208d8b40746ae8d7d1ac6079c3628d551ade13fc87a875d0e7a41348178d7e8d8b40746b18407058e35bc6bf90f512a24312266c19d0bea1b2c2b7840700ee3c9c083917f0826120480e805b1e82112436a84cd028e1b145f68de7070e089c88346c5828e1b143e887270d9913366dd84cd0d8a1e643ab46d59c162f2c75c8d9f0d8a049c3e4872f027e3d347f446cd84a24202365c19d0bea15bc20380771e4e120480e805b0d9a40bc36544cd9b3213346d546cb9e8211243658dbb2382398a369c7a90e821e840a884f9139e05ec6d583871b3d1b360ce85f5082615bc20380771e4e120480e805b058e3d0422486cb17da398c6f38e0b03ce43d44a890e88d97104c36287cd0f961acc3d286cb21d238c42668de48d97431470446c58826054427c84d28beb0f440ce902f0d961b140ce85f522fe35746aa8d7f0076453a365c6c519d91b2628582d68d8b0f440ce902f033a17d4362917f0d961b246cc8125236e0202365c4130e261c6438a871f0e5a1cf43d18c470d96051c09289cf1bfe39b4004810d0902112a365d17f003236ac6dd8dc102a213e42e9867f0a1637741c082d68d9300ec76d91cd00f91b160ce902f033a17d48bf8cfb1a62347c0a38127139e476c8c18739014e0a5c0dc8a451a6d1a8605391da8beb0f440ce902f0bea33b46ae8d7d1afe04cc01d84ff081e2ef22fac3d10be91a5e02186288beb067481785f48ca3093c72245f58bea34bc7188e631bca08cc27c803b211d17d60ce842300b617d47a084491a0e04cc6068de68beb067421185f5026600ec03e87130c062fb411986c08beb06742118d310c061e8460245eb88ca3d0227ed07f21dd136e1838a32879f31bc8e08c0e833b03ac0ce83cf1bda361c70981e70426094426d91e504f1136e0c082130eb21d147618e4c879f0674075856f0d2e0f3c6ea8d5f1bb609441c38413019e3d6c26d81511b36101c1538dee879f03ac0ce8697079e35946b881e7030243d43ac87451d8635e226dc0a7048629944538a6a879f104c075819d0d2e0f3c12185f5007601fc38a87a307a2311c27e8a451cad0f3e03b840709b6041c1e744db8d0a0f3c16383d109a313fc4c38db4879f0f442098e050ca239420cec0eb203a17ac6c38ded1a7200ec10e80150262020c38d87130e121cb42688dc31bda34e401d821d002a04c4041871b0e920604726852509b6067421983ce8bd703ac2f583d11af117ae2f580eb0c7746d46f045eb8bd603ac80e863b0d4200ec03f871b0e261c2439683d11b6a134471646c1807601fc38a87f28d6300ec5a6819d086636a22f5c0eb203a18ec03c841301d61a8401d807f0e2a)) (q (ReplayFast.packedGroup 6 0x234211827d0a72050412c856f0baa41dc137835f047a144430a85f50c3216fc02d81f30876156c27484b51fae00ac7974619811a08f4137835f084615bc2ea907704fa18544b18f1705da06722fac15b0be918560258023005e02cc0f681bb059a0bcc7eb8f2e8beb46142dfc26f06be028c40984e908ca0b34157831320e91446046804b084609f42b785d520ee09bc1af823d1f1a348c1f685110a6b0c040ce84e88a2302cc8cd44e980960c0425a427d811a08f413e833503e6028a25ac2f31fde116407f80f08967115427643b3811a0ecc2598079084615bc2ea907704de0d7c02580b5060211bc156808d04de0d7c211856f0baa41dc03c83b3096602d4025830108de119411e81bb004a1faa21ec43d166212d45b7833916e5137603c80b500960c0408284cd81fe032a237c0b5047a348c23744b38baa09840ab854c88df464c087446583e23fbc0d944619f060bca1d9c08d230a0eca19ac5d504c20cd221ec38116d62cc21d9c3d7011a01e402580b506020ecc211856f0baa41dc137835f047a1464051827d087a11bc211808d047a028c13e804b0ade175483b826f06be146407f80d1185610fc2fe91cf08ca0ef6211856f0baa41dc137835f0a1a118433a869d077a211402e839488df0b3406180c91fde0bcc31481a90346168408782af01da3b541ae86ef08f1119627c834d951629b41a68339155e1f74548443d816a012c137835f047a041406980cb08ca0ef4012805d03da06ea1d9c08d07ae46142af43359c8a0dc415442ada2d206a213ec5d504c239141b882ac833b108c2b785d520ee046c130846e82372b047f78f40820b02d403c82d1059a128424f90311fde06a42d0408d823603ac082808d076504160468105033a04fc259419d823600540468335193a33546588cc70a4a06740f48cbb044e09f46538d1d025e094488490b6872748147304335820a01dc2038fd104fa02340ce81d7023607a40fe80a914ae0f54825427d811a3bcc082419d820a09bc1af819c84eb08fc1a5411b8236023407583d70a21090e11f8702840f085413a411b8486041400c811b040e15bc4618077020e02341eb8cb5194232a41db8caa8487090c08280770ade046c461808d0032081c1eb81070726089c1e88c9b199609d46524243820a046c04683d707a2006465c820780ee101c7e88423020e15bc2ea823f210e41dc5228ee50a7e2f8a08dc0eb087a046c12141d38cbe0ca208dc10502360064274843d011a0f5c6598cab192e32a420382c71942133426e8cb6823702341eb843d192e32cc65a8cab020a046c6548535218a1e8438f87a70d661e8c3a6840f042209443ff827d0016081c19a83370a3d046e65984f100ee101c7e88481084600642b785d5047e046c84381230cc6074c3de8151015d14461e88cc489d3101c2b78077084a0a4421b85d5047e41dc288443d887a02347df44cd8ba613a221ec4cd011a10f41eb8105080e0b1c0fe80771fa2075c2df855f0152079c1e8920314ad0e4e64c8bed1d72328c30c841302a6084c1c9418f8ba6063a266c08d087a0f5c2fa84cc8c173a5488783288abf0f4465f44cd811a10f40fe83d70152157c660839f0a1a13322fac1e70b7f0f4465c4535808e101c054808e8a230acc27344e9884615bc83b8077080e3f4424c843705061a8c2e381db0a7e098c2fe836d0cf61be430a8dce89cf168c79c8ce68697011c09c834a899b0c1c590443d820a00640cec11b00ee108c2b785d520ee101c11f8fd119ce0af42d1861b0d0e0acc09c8534823701dc211856f0baa41dc203823f1fa2339c15e85a30c361a1c1598c210b7e005c29a861b084641dc25085110e0e21cc3ee843d01da046a082c19d020a378c0ce8105011a0f54658419d820a0234075819d0767334c1ea8e4c866312847e842ff94ce29a41988a6a833b04142668d2d00760bfc8bf84cd020a023400a8233076607a40fe819d1b6e35ec7038e5b025642c450e43b384de0d7c17f85d5020a0054119917f099a02346638db71af604ac0c084e90e263ac44e7824f0766396a17fc10505fe133469642ff811a0bfc08284cd1c0e331c114895f0e361c4c384871f1af6013c75942ff899a041469684cd020a0234663821d020a13342738d7b1cb2257c38d87190ef61cf43f582ff004639842fa8db71cb2051c0e580148beb127409984a30029139e08284cd007601fc389871f1af6013c33844cd820a0234720808d0f060414266917f194e005464e812b237e1c4c27389cf19ad139e08380210fd51336082808d1c8204140468783099a07a43108cba899b0234082878319aa023408284cd043a0bfc66e90930e361c643bd873d1da2005433581370a020e2c0e58cf906a6050c8ca8ca6899b02340828c9d19ae08742118a5f2125128e33581cb0716050c8e3835285ff1fac02e84550ade2344220815909cd090e04683d7195d0416082808d05fd08160a881310371041604681051f7d0676083824311b1041608283d7011a06741e884cc833b06748bf83d7011a08141e891870076128a102c5d50076006404683d1040a332a266ccb91396326a251c07f0e26326c65290ab197d08168bf83b3049e081465243b3820e00a4211856f20ee100c72285cb0d5214fc1d783f2833b02340ce82ff87ae0f44656419d811a06741eb83d11991) (ReplayFast.packedGroup 6 0x994046810f0a32108c2b780ab00460b44166898b003e008402f81ff1a2e22ac2ca8fd10942075c0a08108803f039c2e9802313160234168810f0156099428c801f05d6228c08c80b3028202fc06484a122b20c9463440b3858a02ca08cc10f003e228c17580e70ba6008c4c5808d05a202ac13285190ade0df41ba8109028207e406480791e4e16443308c68821302cc05a84a1023d007e0468023059a043c05580e704ca012c28c801f05be068c0d581ff0c520a0417781cf0282056412c8a2d066e080c518401f81ce174c011898b011a0b34087826500961464211856f003e22ac0848141017e030c03c830108c104260558337060a02ce12c909e803f174c4c5808d059a043c132804b084615bc455801f028202fc06480c300f20c0456082f308f20554286401f815602342e9839f04ca1464211856f1156042408c853902b209640598a331462204c00f83330501046616682d101560e7c0258079016a1284180801f2062047c13182f31d2a0554286834318da28a408c88e3026213ca08cc50d0156066454c827714d90426166826502120564176811a821300544078503059a0b441cf804b00f202d42508301023e0bcc74a81550a1a15c2011c10f01ce09940468519084615bc08488a30232008c010904700be22ac2ca819d1fa1046608781091146023402580ab01ce174c1cf82650a32108c2b7811911560a9c0a08079016a06b41808eef10aa1fac2868339069a30ac25391590fba0d0c4718359a2e639821a1caad056d0ce62af8014854f02ac1cf82a7066f0ca429c85e7058b02d429a42a7860a096426d4119821e042416f88a317510426046804b021e02ac07385d3073e06342b781bd038216542c9802f0056061c7e8833706b204240a0811902060a9c082850d18363ae44078a9915222a2c557838d058a1dcc88a410985b6042404643379fa2043c132808d0a32108c2b788ab033b03fc615907509420502073c0e7022f476c08780a681ef03dc19c909681ef2a1c1a18a8e81cf039c211856f021e023428c819d01ee045c16880bf063b050416a907722b20c943054117811a012c08780f7114607040178f11033a039c28c8423063a034408b846b1e810c760a0856f05aa41dc18e85cd06e6456467f861d0cb50c762b786a51d2a1aac67f910d0cb5045e08780f7014a228c01940f7811a043c0ce80e7084615bc83b8519022e03dc16680bf1fde0504168807922b2007c8c540338066298208bc10f01ce03dc0a0808d033a108c2b79077059a3fbc06480bf05a2012c03c81170602007c2d0826318d2193c722419d85c60672165c1db034f098c2e6410591622a3419b8347150d03de046804b01ce108c2b79077021e050403c80b50602067407b810501fe0342082c141016a012c03c83010a32108c1318e450a9a3a542538cff0c3a41ec76f40f7811a043c0738141016a012c03c8301033a108c2b7907701fe108c2b780e7028201e4046810f016a012c180819d20ee185c08280f6833b0b640ff87fc820b215478884c481ef108c04680e70282043c05a804b00f20c041318e4501ee0b7c0b084df09c211f207bc10f04c6108c2b7907701ee0e7c1418db081ef0c7408d40e7821e1a8408780f70ade108c16a808d01ce0b4483b85190156041405a827c820b02ac15d853504f903de04680e7084615bc83b810523060b3415d8fef0096068c85c81ab01ee168c1f680b305963e0a082c56f0846043c07382bb011a0b3407880ab020903c616f80f103fd041604680e7059a0aec211856f20ee146408280b3016a0bcc12c85411469041616682bb1fde012c0ce81a7020a09f612c8a38833b18a401a82591025039e1bc808d084615bc83b819d009609f40f781f501ce0bcc160918881cf016c073427d8096436c0e0802f030e032c07d8f48833b108c2b79077011a09f402590db03390de616d82e7011a043c350810885ab0df41bc85cc8213012c0ff8f11038200bc8b585eb019503c6751810881cf02cc22c80f701ce03c213ec08d0096043c0558a3904b20b5405a80cb06023bba0cec1c1005e061c266410f884615bc2ea907704de0d7c046823d0a3209f425a814100f202d40258301033a032406182d1059a12847f781d10b42043c2378ac11f5217f433a898b0ae9067604684b5028201e405a827d084615bc2ea907704de0d7c0ce84652306023425a804b047a09bc1af84230ade175483b8141016a09f403c819d08ca06ec18090a9011a08f42ea826f06be108c2b79077096a050405a827d00f2067423283b30246028c155804b03760094180852d0fd6146425082d3098a10fc046843304fa005411e85d508460efc1de85c5069a17d437b83928beb146c3c98e40833b023425a814100f2012c05a830104fa1754137835f047a348c0ce810e89e734fc2798d4084fb108c13e45bf81460aba29ac4a1023912d6211827d011a0ecc00a84230ade175483b826f06be08f428c86150a6a16fc08282cd19ee14e47f781a921c2223c444833311263b5436b883503b612d22dfc08d009608f4137835f084615bc2ea90770c2a032c1ad80fe8a6b023411e826f06be108c2b785d520ee18540258f8d1a460fb429a443f887e431a2afc3d70abd156e01581ba8a232e4c5c786c316f113a62ea82611c8a1a9478d443b95aa2bc457943b38766))) (q (q (ReplayFast.packedGroup 6 0x15bc0e1891504f5069e0d38eb9042e3482080c04520aa217c2d481011f6906b61c48276833321740cc41a7842a088468941998ade0f942c68622831f384c0bcc3d11c09058e00f80a682bb10bc0524117a01a314a087c56f07ca16348a9401f80360234075856f0baa08f459983550b42100c83b852d0c0e454c17c80ef0a1a008c00f810f0232045c2e54119811a08f412f828f03b1045e295854705ba0e72087d08923ed007e00f810997d638b2077c01b1f7d0296077845e803f262c58f843c8037006c81780a4803702340528045003645fc08b801f05ca0b8417180190bf23dcc63e8c1117ea2a4c0b182631169007e0848117014a016c00d8423011a15bc1cf85d3148a460412080a7003d042608b801b021201dc087867f031d043e00d810f0ba61b22087c10907fa01dc08b801b014e05e2084c56f011a108c28c801b014a045c201805b01663b94793849500b602cc24990c709861a82052c01b021e100c1d7815d0036043c083808d014a04642118021016600a48bf85190ade0fcc08487b50749029603b80a504ca212208cc4230036043c0838021016600a404685190d0204620aec4230036043c0838021016600a4201808d0a3209bc7c68b3306be14b408cc67907e5043e00d808d0232043c315808d003604640878519084615bc0ae85d307de41dc0cc415d811a006c08c839f021f100c211856f0baa08f47c6907723022914296839d03e2043a08cc01b22fe023408b811905ca0b6417082e30e2200641af8bc318fa30440ae81ff015607ac0a58a3e8233045c00d808d0a3204642e983ef0cfe1a0c0ccc0a90a5a3bfc42491e28233045c00d8403011a1464211856f0232069c0cc8ee4834f023400d8117034e046428c856f098602ac0bc8eff05a2023400d8117034e45fc2b784c3015605e40eb8105067105e60bc91e2834f023408c85190a5a3bfc8f1819980ee063e0538179860e20c208bc01b08060234211856f0baa3e3483b811682330bac08c410f8a320b641848eff021e478a08cc4230ade0bbc83b90850baa098a08bc08d0a5a100c28c84230ade09bc599835f0cf23b9477f90c711d200a47d740238046140c27d91a4822b04546bf81471b7504560a8814b1aa9043e025855a81e312648a4409da3020b2a011c8e308a5006e0468519084615bc00d8077080e3ba41208fd1013a016c0bc80b300460acc24c843709ce431c2fe84c305a2187415380691a49008e00d80230139034e034847e804702347748179080e01dc7e8824108460d2c0eb815b01a603c4816908d03324294211805b016643941ad89230b7a0dfc7a4802281e3108c02d80b31fa20af4863842d1e81034e120840700ee15bc261818f0b450276046801b1dd202a4046809d0a5a006c20380770a32108c2b7826f0baa2ccc1af9077057a17f479c80b701a60b340d484e91fdd034e0468077009214b4203842316660af4137835f0a3215bc2ea90770bfa02dc1808fd10856090406880d303660cd407f40d3884615bc2ea907700920904774802500ba06ec0f6828b0d4a391204ec01b080e01dc04680490482108c2b784c31f1a168c15e85d3054e3cdc78e81c3030e3bbc69240238846016c059804500e23d040d280ef2171007e0228399138a301a00dc117021e02742e9839f021e15bc011801f013a006c2c68265011a14b428c83048037007c04e858b0ba606b400d86310c66038c5e783d71911006e0d6801f013a162c2c6858f0ba60994046852d021e146416f80d3005202dc7e890c70cb203c400d90550231034e0468519003e14b404e858d04ca0b7c0d6858b0b1e174c08780d301e3262c12c82b7147a28cc3298a3a81a7012c069907506b63bbc0dd80250bd5027608781150ade108c8c089c5064a007c046804b013a03c40d382ff037600ac16941a7811a09f4192856f0846043c08a804b013a03c405f918120ee007c81683ed055a023413e83250ade108c08781150096027407880bf205a0fb41809181138a41dc00f80d1087e46041cf869d034d02fe05f801a82433a541654115864a09f4046810f0096027408a8319021e108c192808d013a15bc83b827d0a32007c2968120863302fc04682cd084615bc83b801f0a5a146481683ed03520c747f74115822a0c94087808d0096027413e808d0a32007c29684230ade41dc090c597060904561928339087a40b41f68ce7021e0234025827d0ade050405a811502410b4e046804b084615bc83b852d0a32165c1698319057a18b421f80d0864b09f4211856f20ee023400f852d0a32166c829830585be050200dc01b20710bfe166856f084646041cc40f191460c44078427d811a007c17f810f0096027413e84230ade41dc29685190942127c26e42ff803e023428c852d084615bc83b859b20a60b7c13ec1ad04f90b7e03c83308233038c08c42c5953a2ae43618abc8233203c08c8a6b22be29d215bca33147a0d2451542a78b2616441dc81bc81ef03dc17f427796e22db419e8b8682370d6c08d42038dfa1c043528a2083f300f47c2412188460c040908e950c1617341928262839f3a548878538835b043c055419da3ae0d62071c2b701c62b2454f4199884616ec872411998da08544074109893643ea073cb9716fa2e5435f8b7a816718dc631401f821e1a8400f4023884622aa00fc0e70ba6) (ReplayFast.packedGroup 6 0x7c046805700d6030c077804501ae164c2c880f5058e227c0d3828081eb10942b781bd037e187c455802b031212c417d40d781de030c035842501d6006c255801f011a15bc06b81ef00e2188a06bc08d01d6006c255801f00ae01ac21280c301de011407191f701ae034e2b7840102c5030e02b801b011a175411e80ef03e624040de851713162c92035c08d01863ba402b84071f1a3f4c075801b0956007c03588cd01ea12e425b80d3015103d6075801b0956007c331808d01863f4c091805701ea101c7c680f70a1a01ac466802302120e245bb855916f503d673d8e7f0a3e39f2061c057011a030c2018f8d01d6006c255801f01ea164c0ff410f814e2a7207ac0eb0036015c04680c308063e34035856f0b46069c8fb8109031e0e2444f8a6a818703ac00d84ab003e01ac02b80c301ea164c8fb8109119a063c1c48b810ab22e1207ac0c301d6006c255801f00d6233402b81a723ee04240c783891682156459d40df9f1e15bc0e185170c45030e00d806b00ae175407584ab003e23345cd807190ee17a42f9868680d7023407a8ee901be02a4046805701d6006c255801f00d6164c0de80f51fa6030c68b804900e103de7098e170a3e385207ac08d00ae03ac00d84ab003e01ac2c981bd1316037c7df8045037e145c0d391f702122c6407a8389031d03d659e8551162901ae2b7808d00ae03c406f80eb003612ac00f8fbf014e00cc022898b11fa3c4418d806a81e3101c5f340e3808a15bc7c785a31a52345c1f68ee10ada188a06fc05701d6006c255801f011a15bc2ea823d1f1a0aa47c78d291a2e0fb42038261203e171c2df80450ad9015e04680eb003612ac00f856f0b16165c295852d00ae0c0c21291530d5241dc863802908a21a1a02bc0eb003612ac00f808d00ae03bc06f81b1034a23342c5804b0b3247dc084816701c63ba47e9806700d206cc0ae847d096e1432071c0a701ee0be416240df811a006c07584ab003e162c02b80df01de162c07884ab022e038c02585991f5a1c0c05340f18a1a008c8fb8511203e038e173803081bf23f44ea82dd05b6407c1b2405781d6006c255801f0b1602342cc80ef03e60aa4130825f0b32162c0f9901d009612ac89990091fe200940dd898b0061007e00d808d0ade007c212805701be174c351918122a6038c16540df811a037c046805701e2038c1cf40f1811a007c00d810f0c661832071c5d5047a168206fcb33073e015e00f80570ba6478202bc0df0baa02342b780570986029c00f842501ea169c45580f1035603ac00d91f7058e03bc0f781f5008a048432180e30d5a3c2c8de41218bce0cb4082810881eb037c2ca808d01de03c40f781f501d6006c2b780570986175400f80a723ee03d407186330d5a40247858ff081eb023407780f103de037c2ea856f00ae011400f8425003603ac318898b03d6070c892851722de03d42e840f1811a015c075801b0ade130c06f85d5003e048416391f701e2063a090c56f01be1754046805701de130c2ca80a71ee903d6356900881e3035c08380a70212050412c83891465037e04680570b4208f42b7859f07da007c2129077098603bc07886ad008a03d40fa81a121723c2c06f8ff081eb011407a40f1811a168411e801b01d607b48fb4057811a007c00d80eb00ae16342c780f123ee04840c390550362213419781ea81e30b1c046852d0a56109400d80eb0ade01dc0838291086e12640788bf1079e31aa0c3c0570b1a175404680ef008a048401080a700dd0486046801f084a006c075856f0522045c07840f5814e3eb202bc08d003e109400d856f20ee18348a9401f803602342b7801f0ba603d411e80ef008a015c2cf83e502424604864861282c73c442bb81c10ada061c311412181d6006c07a801f0ba615bc02b859f02120f94077808d047a090405385d30ade048435286fd0df21734239837300e606ac0824121811a08f412080a70ba615bc83b8045024204140d58fac80b30b9c1b8836d0b39015e04680f5047a03bc0d7824100ae007c295808d008a174c00d80eb022e029c0378fad22460dc41b6836880af007c2e9868301ea02340d780ef008a08f412080a700de01cc7d6805900ae080c35284730df103d600f85d3003602342b785a1211a0d54303816301de03d41cc83090c9606620b1c08d003e174c2b7835520ee168400d908d021e1a74863860707da03bc02280f5072e046478585cb016e15b207ac08d0036007c2e985a1211a043c74a856f06aa41dc077869d218e181c1f680eb021210f405b82cd01e9040618780b701eb3c2c0d440e7a0121904837401f811a039c2ef801f01d6006c8fb839f003e0404077806102c603ac00d8263031e04241c48a9b154203d454c86c70d7a2a7c551898b05f2041207ac3891542182407a8559153d03d64c5846d08e6119c5448a95144a2a5c1d880f484c7163c0ffd1f7031e029c77c4101803e0e7c2b780eb0036007c0738403011a169c8fb852d0a5640b407780a70202038c3198eff0ed60a4a073c01f003603ac8fb839f03fe03bc04680230ade130c2968241080e40b4286807704c6039c193829284c7011482a885f0b520c6c012807083ff007c00d80eb02c647dc084818f071218e40f8c6851ce507b62b7859f17460f942e382cb03b6151c16d85e910bd07ae21e810883af)) (q (ReplayFast.packedGroup 6 0x2af43d380a30fc616d42d8853b04b64394677412d881e13dc67a8427189205443d4804d009e1d0464a8d27071606e40be8123024e03cc1fc8d0300863cc483f9191016a04860e890751f710466084912b022f2cd45834109961e13f45c440f78d7235ac0a88eb9073e0c1c072813f02b6369c078c1271599027604986b90026143404e40eb873e0c1c5bc40e9972602dc35a837722561abc482838b07060df45ba8645211203c4584409d89ee1ae4075809d01d103c60a5816b06460f2c562877708d611c43db8b8d0fda2e2a074c40f09ee03a47148d6b02a2109c3d4874103963ae2074c4f713b603a2075c4f70d72027407540e987a603c480e8d4b19ea349c0a8813501d2072a078c40f09ee330c64a8ce1193e0e2c09a8407047e120c0a8863f02f503ae2078d831a6a399c7078151203a333c7a187230e7a072c71b409381d6100c03d840f09ee1ae400980f10d2203dc049803d18b601d421381310f461c54849821114de2af405181071212354a083c40f09ee109c3d087990e3e0f2c34886b9189205440288053161e420426a84d720fe43bc12e84870c5e11345c487bb071e1dc207bc0eb01ee03c2080c151238503de20784f7084e1e843d4871f0f321d0407b8d6f026206e40a1889b022903de3c2905d040a17fc65f40f592123552078c4f7002603d401e840f09ee004c2138bbd0f4204c4092871f1aee36cc3c2890901e103d62078d83084e054442d81311c6d03c664f8cc301df08140988c1481d713dc35c80130a1a03ac04ec691172644ac482809d211103ae20784f7002603ac01e85ed177903ae2078d831cce43140a8813310b503a63df89a881cf121412340e3920a0b6c0d68c3f0b3d034e137825301a6444c5c4836304de094c8988b6681bf0f2c70240d794de2d52069cb6722562d72064c2671501030e1428eb8816f2e4c8958b78814b10d44af40a18cae1abc4828b5a813b1ad435782db0bce217a046c65d039d01c61f88be280d704a42f84069890a1b7a033c4250b11016621082be80af175c8ab403388060eba018c219204500be1168baa803b011400e402b8d722ca2014c2e70a29009610f8c8a803f01e4164401b843e1e22009c08d01d6006c01485d30956007c015801306ba1bbc012856f1f7e011436b802f013a24541fa84251f1e0da40d088770bee0294385402f811a03ac00d802b0ade00a42e980f10956007c009835d0061004e01485d300260714075801b0956007c014856f011a174c01280f10056069c009802f01de00cc277867f03e21aec24180a7008a28dc07e8bfb03562f4409180d1086636b434f403381de00a42e99165005e02340fa80eb003612ac00986ff0d4a3c2c85c802503de011480480a108fa2e6c074856c80270234075801b0956007c01480250da21b9c2b785d301e200ac33f803300ae109414182cb049e067c24e81090026000402c8d391e96370a02cc3d11b6a3d2c695405781d6006c255801f005219fc015856f011a174c01280f101de00bc0f78033021207c435d86d10dce011402c80df014e03f402b8bfb08c6132c83084f523b101662b781ab0346168c7c783ed0596152416a85f7014a2be202bc47710de181406840338ade03c40d34031814e00ca009c109002634e472681fb1b85004e1e88e4f1af236d469584132122004c0968720805f03bc01780fd00e500be014856f011a174c01280f10056029a012c02b01d6006c255801f005219d433f85d30cc602342b781b7005e01dc7748fd30246009402b8c4b00ce00c40d94025811a00bc03b801b0052174c07584ab003e012c015867518960094034405798d631cc28f8c6e806302dc8634025803615bc01485d301d612ac00f86d122a60fc404686750c62431c7e98077036e012c2cc802b0cfe042401882e710ba0094064834b1dfa3ea4026844916a6015c73a8d870b9e183a02bc3d11c9e13446bc40258376009477e40318c62039c080864a805f006c01485d301d612ac00f85990056069c0538a708057023411e80eb003612ac00f80290ba615bc01586d7005e3e3c2e38e450a2e0a2478c402f805200ac075801b0956007c36b835d011a19d42e9856f0096454c02b83f500d500ae04680eb003612ac025823d0052174c07781f30552098412f811701ce00c2014c02b080600bc046805900e2041c014842501d6006c255801f0cf202342b7852b0b1641dc8a140719f1a0e7a035c4ab00d344cc0188b27218e02dc031402b805e03ac00d84ab003e023402c842500d603bc0228071005607bc0348593176e221c3fc8f1d03ad00ae0388045084a00ac2c9859101e900ae022856f2302038c19f80d300560702038c4250ade162c8a986a91e7101ae02c8425005e03ac00d84ab011a15bc2ea823d230241dc077804503e6046476a85cb0a2e06ea02cc02f00b20e7a034c31100d22edc869837100e20da2034c56f1f1e46041cd4059805e02342b785d5047a03bc0f980591f1e06f48c08ed480b302340f98045047a175401780eb003612ac00f8059203e3b540dd851706d2045c08c405782be0a241b4402f80d6030c203842500ee03ac00d84ab003e12c40838f37011a012402b82411e3a070c01781bd1dd2035c03480d081af02340618057080e3e3462540c380d603ac00d84ab003e030c083816723ed030e075801b0956) (q (ReplayFast.packedGroup 6 0x594018815f0462103c4028c0517321e8c00180070e2a1cbc8a380810e0a36e2069c0a701a5058e0b1876c82cb00c40b28fff0a420e9c69f848319e2107432641659a5a396411891030e323b4485e801482c725042678bd682bf08c4207884082bb120c2b48f71001a45d2050c0a11921052e09b8ed3032505060a88e468243039c6c541199fb219dc0ad8afe8143028464e41178f7e3e22087c41d09063dc4005800d0ad208641288f62821308bc00a4107883a0592080cd471b26028620e8208806300c405083d11c1503be2918de681c7104c10440a18062038c01880a107a22fb46bf80eb8826039a074c5230a42379a073c3870ad209442998da30016459c3ac40e387a239a2069c521227502861178bec813b029c4ce40938e4e259a03ac387045e277c3ed8761138d00c67448e1f1cb614846c683d519ae00c40f083c7230639d2011c6b9012601d405080e31c3e0e44011839f019a004c7458dc717da094c19080d28047008c04e40e38142039c7f5850301d2024c5f680e309521dba071c6b900ea03a4183809317da369409380e31ad103a603a86b90142039c183839f01262fb40098e2b153a3fac6e8812715d2085417b40e780ea1ae428685030d7203aa069cb71215e2d7205bc253042e0a344cc40a180ea1ae41cf8307021d01d605082430142100c04980751a822fb41c580b701a613bc2218bb081a7034c72d40b7812601d46a08e5b17da04c482787130e5a1c6c3848dc7016e035e11091f2816f051c6c640758142024c009807500f2140c5f6838b016e035c0738123026202d48c8889b02862fb41c5850307960a5469d87a90e8205f407983d31926010c02d907f0241039e0498013014201d45f680b70a060e2c06b82950f521d04897817a81af2fb46a680d3807a04c4077807c816f0e2c2818d311cd60a543d4874101ad01d604980130a062fb41c580b701a601d409881271a0101d65f6838b00ea340467980e38a06051c1e2829480eb00f403a40d39a9a374485187190e7a37740a38d94816f0e2c2818d311cd60a543d48741022a3772050c0930d72004c011850d014208fc05b8e810696407466b80131d1630a46e3812917da19ac2568d8d0f7a107c29840b7847e0d2c80e804717da308480d838b0246034c07180b716f2091c147848516be096c6ac40e387a63392069ce6b1cc6039c6dd40b787a6337a050c6b90046024c05b80a11cb63a046a0803d0266417c38d87190ef61cf45f6866b1f0a120405a82210945028605b86b90a1a008c049801301422fb41c58b7901a6352409a8aef07162de435c8295048e1e8c2408991242e45e418a8313086611fa069caab053608845a440b78d7214340118093154e050457740a187a239aa049c6b9012603a405080b7073e034c066c13d1fa60332069c6b9060e005420184fb00261c0c10880d30d22106c0718da105fa049c0a5912707ee1f22069ce23223a372a05bc107014203a420180930d72004c0848691016e00541cf830701a6038c0808d1481c71ae45c486b506ee195c0714101802a04c435c8307073e100c00981170d6a0ddc32b89050201045e35c839f02762bb2069c4030d72004c5378b88816f024c07480a1020e042434884fb0d72004c1cf830701a633f40a580b7022e2e22069c09301d20284083810902322ac435c83070422106c34884fb002600f404187130f32449c0698da08233042434884030d72004c537839f060e2e22084c0131a8a004c71181091b960e4427d81190422424c38c873d01ae005208cc3910d7200541cf822d167d04268a88f23214502860748243014103be38c873d01af44bc6ee40a18026024c0748107002a0464348838b080613ec35c80b701de035c11e80a1225e042206bc0150806004c53780d7021205441108cf081df004c00a81190d221ae4558867702b60574108823d01de33c467e848b064238ec2b587550fa103be0778d5704e235820aec40314de2c0456984b70b4a2c4432e8341160904b6224853b078104661c584fb1a8a04c482787190e7a37740a1814b1136372a083c0930d72004c72f8691002a0e2c0838d7b02a20462083c0930d7213ec0098e5f0d2200541c580b681d313ec35c850d01d6024c00a838b0d72143427d8013020e101c11f8a6f01d23a143488b7f1b16054427e8b0a81d31ae40098015071613ec0748135203a004c66d80f71b21041e0838093002a0e2c35c850d09f6004c07484fb00263a146a28483026a19ac0fc4107812600541c586b90a1a13ec00980e91cbd03de0a887851fea06e2074c691016d024e35c801301260e44074869101a503a6049839101d209bc27b86b9002603ac286839f01ee2c1c072815a81ef052c0a880e51ab503a6049826f07221ae4053839f1539027628680ea8127024c04e810701d2100c35c801301ee1a4475c839f060e2e2435a83770cae2414537810185b6167c61f815e81d31ae40098d1b0d2203a467480a70201041e04e8243013a100c04986b9002604b40ae8211047a041c35a83770cae44ac48282db0b3e2eb40af8ceb13a234120afc38b04ed041e3488abd020e0a6c675838b171103a627b86b901d1057620186b90d2213dc0098a6f081e109c3d3879d020e33ac1c586cf0cc616941aa815c820f1a4435c8151020e04241c58bd482bb158420783cb084e) (ReplayFast.packedGroup 6 0x35a20fac5d90cfe472428585a519ce2e8425d85130ae5072e190822307b105ce1348868821b15a40b940c181820f5c65c40c187ae043466480c1080a0d7c64d841303ea004c66681cb1996301462487a30f42003445d85690a1e30ec6568ca5027a280a0e5c3cb198a072c0e08ca4839710140098ccd0796331403b82b5082632fc0e5804d123907d61eb8c9b199e07e40fa8cca83f30f5c0868cc901820f2c662835f037f07040df41f582a213e48cb876e83db086c0fb40c187ae03040d2c3cb198903061eb835f021a33240608013199a323c64d80a3034a08940f68ccb03df13e46248001211d07b62098bbb074a11540d4844302863d1c0ca837d19a203fc2648c470246216a0d2c013199a32b427283a3007608dc55a908f0bae140c66840c1999e323c0d28c9b082207b422180c083db32940a3812510b630146c48cca834b323c0d28cce83d7138c60241d7824a3dda0e8ca590131073e02781cb824e051c70c8dfe83870f2c6bc41c1827a125c05d840508421154282880913062514812829c837f101403b842108aa124417883a503520a444b1837d0f7205641768544837b050c0a883a51cd506ee34781a98a0a39c2052c637014905ce09484850351014e09a817300a506be38f8151035e06b20dccce303a906de2b587e4835f253484041938472064a0b9c6670a3d052e11c814a826f11542848474821b04dc0d783d7193610442b58173090a051c094918f0e421cbc6228011021905ce0b98ccd1de632920b9ccbf082205ca0d9cd811fa635720d7c3d7035e333a0d8c3e91f6506be0098ccd1936104c0b98cbe835b120c5fe41a98afa0c841118c7e834f400c38a87a30e3613ac291906721d104de09b83d7191d04de1eb8cbf026e326c20981a9199e069c60041a9997e004c6668b9d0755069e2dc87a2834b326c5ec8ccc810b2cac56f808514f1021e56d808714d5068e33785290aca068c3c883e11f41068e3c78564833304d427a819883430dac1b785c8833f079c2918f7e833305448ae8e24832721ac1f0814a831340ec040417b8cd219ac7134177879639420b5d02f1a61057e10c8bef14e504662f180130bc100ae35c802b0d1a2e42064c6890191042629083a3173d03c61d48419208903761e58d3c8167095420f856b042e0a3448d872102d500c60018031015738841e88e0c812304ec0af40318062000c6368091016602ac07880dd1c1103c6018800318da024405983d101e1040622480ae81e302ac70e80dd8cfa0366285813f01fa460c3818769168a2322055c0ab1c3a381c6b38e1300aa0e9c2b48c4301ca3682059c031000602cc06c8eb880db358c624800d00d9036633781350a3d02ce6b38c2d1862014c00a40af80b63d02029c41d09ea120c85e80530f7a158c5fe405382a2120c85e81350f7a1f1438f879917fa1d047f68051013613542b3817b00a641241b3838481570f2c0bc409d9052400a048c003006202747038eb901223442052c635078102465e08090813b000c01883d1014e34546b3822502a247ac0528e1323b632ea036c5690a85000e018800300da027472e8c1301560edc6de40ab9fd639746998c1307be04c45e08080813b000c04e867d00da027405583df13390276057803100da027408a84f9180a02cc2fd80d881671ea43a084f90da628546b7409d815e0f2c001809d00321014018806d027a13e40b280b301b9039e2fd8d6e81bb17ec6c240b38a1602cc133868916bd027603683df013903666b781271aa9034e0ad8115149d02be0368d7b0062042400a841d01cd0286078889a80ff13e406c406d87a2000c01880a11b1e01b403f8dc90cfa094400a81270d3202b406e407f81ca01b66c781511a86029c0578df7002a08b40528cd9008a00f40a8841d045a0e1c40d813100fe013438c873d02ee03cc03640af9a86054420e82290d26415c00589b08143034c05780d30152000c3f082190062034c0a880a081e3125c03c804b0276127c2a540a19c82029405040d3800600c40698d9302a204040848015073e0c1c07280f0820300c400180d3020103c60ad8dcd0c4e03c2069c0d31212056c33b8d57030e00540938109008204645684187814e293a0b0c41d0916049c366902082bf3d3c24f90c302c1034e0698187021201140af8119827a056c33b8d970231057e202841d01ca19dc2858443097a12040af4187814e061c09d815b0cee293a0c3c0a71212056c33b8ab1144d034e1d1852101a604240c481868167016c285844f084602cc1264189827a056c33b86d51499061e0208405048905f6290878b04a2059e3ec87d5001640da057c3d51939000e018800302ce39746c083cb1ca63994278840f0906054406c8e6f0846109c3d080af17f9059e001816707a23a0a0b3c3d102cd036606c876e82d700047654167800600c46c7841d09ea0544128809b0e461cf48668c1282433ff41bd40038062000c0908167100a17ec6be41678242000c01890c50f46294c45d89df1add05962fd8d78815f1584057412187a2000e01880031b16107400a822f0241000e001803102ca0052049c3a701250596117866f217a04d41c38e470f86050c33b877b06a60c7c74f4093812638920afc9c104a20576390809a800f0f2c695400380060f440b2400382ca00c40018d2f218a1e840ae8cec8007))))) (q (q (q (ReplayFast.packedGroup 6 0x398a00cc3cb000600642018053047a07d40698007018207cc209842703ae460c4848db4818704cc2d7407d8f461e8438a871f1dd601f2003c3d10182000c80e8007230a014a04eca4315e9014e02980cf018602741e880e98006004c7078e6709fe000c0098e671cd609140a887a90e82433471b40cf87a203a4029809d0796104c00180131caa37ac0de80ce81d3014c04e80030026039e1e88e0e819f38dc1c382270d12033a061c0530796000c00980c1205e01be0378e5480a70f44029809d0182039c061825501d640bc03f8e6309fe03a2075c3cb0826393c87487a70d6643f412c405387a2014c04e8413036e0f2c0608de11ba640bc075405387a20274077805304aa02944a9807f17da085c87e40a58182001c81780a480a73444001801900260f2c70281bf1c16054427c80c100b6104c6028c490f42014c006871f0d22420463685ad0cfe142c8a080571b3d03be04e83cb000600640098d071bc2374c0df80eb80fe379a074c413084e084c13540c38826382487487a30e9a030a073c09d082637946e990e90f4e1acc0da40e384ae2fb2052cd1100fe34c204ec3d10182000c80e83cb0026027469a8e551bd640bc0e08e6a813b104c04e81b70149034e06084f90a06395c8178e6c814b02741e58413018237848178de702a2301442d81311bb102760608003203a341c0608003203a027469b8503000e016c209902f1a620544348829500a71e9c3d087e30f322d3c029409d8182000c80e80070826027469790e90f4206bc0b5409d8182000c80e8007205e0274698821113a102760018019011f100c0fa406f8006004c8a5402b828e3f82013c2ab01a60aba001c3d1004e00640608c61029a01bc699809d04de0f2c729808f1bd240bc73480030452301435c87a90e8245446de82210a1a00aa04ec027018238341e58e53011e46146f4408f804e03041e58e53205e39a427c802700de34cc8568d8080df009c0a680c100de09bc1e58e53205e39a43af80031b020e4460982150d1501be06080270796394c0478e0c804f0f44013809d00de0f2c060826f00f61a846bc409d80de027405280c1230a358a04ec0a5018240bc0378d5d004e02746bf40a5838601be01380e3004e01ec05280c1014e476c03740a5818202940f9806f23060302052c3d1014a01bc01384131ba6400c38a87a3188e31b480187150f46255c0d38c051c1e38241028e0a814b0f4407380e900de03042fc8027014a07bc6f340a58182016c052841320061c543d18c470e3613ac01d89570a46423c2c38c0509de198c7368e6b015e0d6c2eb8459072a0b5a074c0c1205e01ba073c02700f6426a037c3cb02f201bc1e88027079639440f78225004d01be03783d1018207cc01383cb08262f642b482251caa05a412088411dee393c33185050aba039c72b85031646296c14f8b1681cf175c3518b1b14c20a6c37e406f804e0f2c6f883cb02d20f442878de080af101402b406d9d7205ec6364057892e0972029c5b1025a135a013c3d100ae009c036806f00a613e4073406f9afe2fb411780ea80db0f2c72884f902c9014e60287a70d6603040cd9118804f015c0f5802700de014c03640d384c2097c0ec40538182027c42881770796014a037c0270182018425284050a5e382c75c8d63180a1e843658552804f009c037806d9c1601b4704406f81820f2c1d1806f00a6023e04f91da80a735e46268c511c9e014c716406f8182027c1e580411ca203a473184ff00b62ad4554806f0532436481f402781820f2c0478e0b03f2374c0138e05180a13e42918e4b0f422e9c1f08d630f32383c0a8810109a5023e20280c10746010404f83e7219e023c091815b022a084452680ef09f2292c28584b714a215ec06982090bb6108c81f41eb818234440f581f30796460c69541eb80ae341c0f58d3080af0f44060805704c640bc06f83cb1c9e13fc0b2c3cb02c9037e060902f01bd015e1e8824d00ae030400ecf450476027c00e40578182098c1e58057205e13fc46a8de10a46109c3d183ad1c59015e1e580c1205e393a014c2610052015a132d02f1d5908261e58e2d1af208246da426392a6093212ec13d09810936060902f049909661e58e2c849b3ab4003409d813a3012120c58102d3104c3ed84eb0e3a1e9c82b808102d2109a104c4130405069688181a51235025e0f38096838313e485641a5800a3ada060c3d107ae06941e883d70482030464d84130382082464741c187a20f5c64d80c1048207045528cca83830f441eb824d177207046c4424d87a20f5c66484ff07ae09041e880c10bf6326a123c5dd0061058e38f816282cf09440b380b0848b399c8628e6a84830f441eb8ccd07ae091c1208244848f0f5c1e880c10026326c64780b3199d025e0c08213012d09161e88013199e03041298cad184a084c76c875707a2422c060424187a203041378c4a845b04f471b83b71b7d08a6137814d1cd213dc00142218886125c03c813b016a012c24f830123a23ccc7f382f2842f1d2c142420f932a1e42102c6a30351080e190814707ee1c846ff800b001246cc1064173892210941788507032a1dfc2eb86a308ba116c0ac8a1902e507fe0448adc83f7083c085417386de1bf2070c491080606a41d2844b088605ca045c04700ee04e4776808b07d203820fcc413081e) (ReplayFast.packedGroup 6 0x40609c80fd008e02d406582c30202070c12c8521002a0e1c11781350cde1df489c410184e610cc09c80fd008e02d40658077002a04048c1805b054a0c2c0e6410181e204d40a0901900aa063a078c3c703e1035606a828102d209140a8841d074e44a439087c91fda1fec49d804d0d8a05aa06ac09f23b6027c04582a3235e005406a81b30d7603c412c40d5802a0e9c20e83e301a9009e11d802681ab05ec0d7856908290246018829104c6095c241841d053e0e9c7b48151083a1c843e487fb1276040434f40318886024401881870fc204fc19380a9088604fc07e80d50e061f841e68b47097e142c4d041878522095c14f828f00e20c3434f4071a306227c8ed4031888602440c387e1027e0c9c05480310d7204fc07e844301aa1c0c1e681ab06162d1c8418ee300e10c9e202809f14060a04076c0ed0029061e221809102b604741488327030d0c361d3830c864f0ed434f918303e62ecc1d18b0c812303940488290863347d411041db8ad2086418c8e98838b1a8c2eb84250b9a076c7eb83950c820712013c1f3004d0c9603a818e86470e8c0f481fd14b90c766388212863705a404f8262863326944f5425d8cd219bc12e43158a42148c09643138426070420e8f6a8623199c2bf4305846642ac35b4303874e310a16ac2a7036e07d45df81ee8343011c05a81a102723c1a0afc26f02bd09262b4822a82bf09240af8a6a805b07040168220832b0a7c1148fbd04f505ce190801482b30aac0f780e3002a006c0db40ed848a03ac00d819a805310940ca877f01da056416a802907fe0fac0b941ff864201aa086c015026a19bc08682230382127417f8139016a0e8481881fe85ff109400f42fd8e421d3444142e1857a026a16ccf950441058e3cd816283a702a43f0816883a3386c16c8bd6823b051c17040a1827202d408e81d31d3d0016050840b1ae9000620f825b17a60894002800103a10bee7f181c085f3054440f42f78452255c09642f1a3d20052177cff71e850bb63a88733224108d612d8ae0845731143908dfe834709ec086817a82c7107c0b1419f8456067a095c2350345035e09580d682bf09bc0af407187f601c2175c4171d7d0b9620e865485a7107c16942798472020a113c387044e09e2101c20303810b8e0a38127013a24bc04242e182a206ca16fc22f1b463de476b42d9828e05ea16bc33d2209073e0da80eb039e09f2169c25b1d922da2168ca411b6229e2165c2551c360b268098bcc8407049c1014091892e02420e4c1c90e410b1e12d8ec90509000e00182fc858b000c30741e9800607a215fc0031a390af600186648547000c15142b78006412a15ac00315610ace0018fd4855f000c7cb42ad80064662155c0031d1d0aa60018bc4802b000c00a42a78006351214fc0031a850a760018c7a8533000c63b42958006321a149c00317ed0a460018c90851f000c67e428d8006351a144c00319090a0e0018bf88503000c66c427d800637da13dc0031ced09de0018e8884e3000c703426b8006388a134c0031c39098e0018d3e84c3000c741425f800631e212ec0031d0d09660018e8084af000c6a0424d80063a32122c00319ad09060018cc6845b000c62b422980063972110c0031c99085e0018e588427000c72d420980063982100c0031af507e60018c5883eb000c72f41ef80063a2a0f5c00319b507660018e8483af000c74841c38006387a0e0c0031b6d06fe0018d56837b000c6e441b78006372a0dac0031b3906ce0018dc6835f000c6e241a7800637320cdc003194d05ee0018dc282f3000c6d04177800639e20b5c00319a505a60018cd482cb000c66e413d800632ea096c0031bc503d60018df481df000c6eb40eb800632c2074c0031be5039e0018d0a81c7000c6fc40df800634b206ec0031a29034e0018bde819f000c6c840c980063632061c0031ac103060018d8a8167000c5f940a58006361a03fc003193901f60018cf080a7000c6c740198006364a003cd6700070f4400c80070006004c6c14019803201ec029826f014e0f441e580070182476c6bc405387a201f40038053018101f61e8807d003210440038d7d1aba00ec29b407d87a2030403e800700a7358c0f9918300a501f61e88019000e03046ae803b00a640bc6bf914f01e9014e00381c280330f4403e8053019e1e9c359801880fb014c00380030af233b46b79111012e355409e81b280a7001c00180c11ac6407467640198852001e00c807b00a60304003806f80b624d2003c3cb000e000c009806e80330f44001805300fa3f4c00c83cb04de001c00980c11caa40bc735822d01d101f6060801904de001c00180130d42037200cc0070182000c0098019203a039a00cc00700a6000c00980c11a3607cc8c180dc800f0f440038413003201fc05280c300fa033a052c00700fe01ec05380190796000c00980c104ce032408c867f0a162a1453d84f9014a299421c902f0166382a052c0530006004c060858f14fa153c2ae855914fe2954541820103561bcc8178a7714f20d1c5f6407f800e030405280d300fe30043d081af01be03ac81780e281d70f2c12b8e2c81bf037c705407f800e0f2c0608e4f1c1240bc03f8e6281a7000c2ef80528033000c0098688800f0f4400380190186033c003841304b601f2067c3cb018230046028e4f205e)) (q (ReplayFast.packedGroup 6 0x17400d808d005236241ea8245177e066a02ec013003601ec01480950812108c1dd835b01f2127422a88091ede1fac22085c3002e0174276815702120a54460858304bd042688d80b505620bcc07f82ce81f3006c014808d012a036e21180b920be1c4c30183d5048902e61ea8168812b04ec24b849f183e226c221842307760d6c05c811b01fe06a4640830f119102360468095015f004c1144095811a00a405784492306476c02d80fd205e108c00d8095022a056c2bc807b014e3fc40968315052e0e8c11b8afc812b40bc484831d042d0236014801b011a02bc224902f0846004c13b8c71177e098448481bc811b006c014808d1c6a476a046c57900520d6c227805b2306476c817801b03e60a5c1d185210316056c08e822515f900a60148fbe805b04c400a4029812a006c11080290026053401691f504e100b604a801b005a085c0148013029a175c1049205011900b604a8013005902561e3809507aa05aa068c1312339025600d83c70052004c13d809503e2417c099871b0e3213ac76880d1031e148489c801481a3004c13d85d723ee148470183e1062102561e3801b0052004c13d80950d762424282817b21461c6c38987090b8203440c782312069034622180fd008601ec2eb8769131603445e8889f068902565df817b121207c427a808d83260052036c68d060e0e7c550815f00d9022679980f916c900a60098028810704c483640299f7e006c01482bb0582010c07e85f923be032c21981230106317c627823118ba207a041c5f90f26413c389871f0a420422014c0830052025400d40838052006c03d80a701120f1c0c78231133900a67df8029021a446c00d807b008603f411481f9044200b4204821701b6070405a82b1023238442228c2b01a20e8c12583150c3e2d42016c01b1212046401640299f7e006c0868029007a03f48d7900d002a04c411c80830e3613ac1e381f10a4238445ab87930b0a13bc28084330ac211dc8fb8457038900a6212850508863efc02180fd12121da4014898b01a200541a28bd1052e0a84466808d0879046603d8b9c821b043400d8015026204641148221042608e417c4119826200f48d7823901060f1c38c86bb236207c2086c01b1f7e01ec4848015023a0ad40868229044208e440f410d823a00f48d782790e261c7c3fd86bb177e05ea084c25120e50256114831904e1022603d81950155021e07e80430a0a110c8bd876880d701ec08e82b51fc100c6122819b02a60ae200dc0130035009e1c3866f033d006e00d80270452037c138801f12a6085c00a822f070e04d401881c1028e070400a866f056e32f47b5403185fe068404a8089010d007e13882290426054400a8e47070e085c2218feb027e1c0c0e0815b02c2049c56684ef15a21bb425f401b804e037c00d8953042e10941148569003e07040a38129002a0adc08682230cde080c03584ef240a32f411082090702115435185d7156e276200fc953042e10944f181f904523db400f815507d6071410492050219006e1148213021204b401882410f0a1c844c881190382006c00a4119842603940318216806308a404f87e1011600c410b4109842608ec3818569042e04060d687bd00c742f400a403186260052013c0130062009c0318100812b04e40d08a3280c70f540318095050204240e9409580c6254c8178015054602540de826104f6051c20c80550c9102568178953002a046404a83c70649025600a8387035e051c04a411982f2063c134800300d5018e03183a3023202a4140811f8a420c8a08cc49d016a04e408f804712a603f47e380cb0342005487c90e31f8a061c08c816504c204d421d41658a4205920c3c5090d461bea0b2c015060e09745c14063893a02d409c811f063e307c031813d03a60054140866f03b5018e212801f07d63db40aa8157093a02d409c811f008e254c03b80fd04e603ec7e381a121f2018c08c85090d4628242204063a0ee42e41798f0b03aa018c3a981de804f0f54013414183963daa033c0ff1e55009e080803112a6019c0138281037a0984817827b03fe0052013c02712a605a4084c19b0252121429080150cde066c15f856904461d543ed8584804f40bc4a980270bae00541e381f1034614048fb4027813e40bc00a895304de23040848361004e14841e3863b02f607c4337812b8642009208bcf6b0369009e04f802682130054284868d04ba2aea033c0310202019c084828080cf127409c849f016a047c033811682133db40aa849d0272127c05a804712a609bc46083c70212019c154816902d611547a380ff05e60dec0658433059a005407581350255019e817806682133db40aa849d0272127c05a811f008e254c13788c1022e0aa40b4816b08aa3d1c22080ff05e6059406586670d1a0b340844117884a40bc08b4067893a04e424f80b5023e011c07e8be91e8a3ee4194828705ba019a08bc3e707d60ca474a85f318e904061ea803104ca0a4206ac3e9206100e63c28721083a00e403087030476073c294819081230e9c7ae403187aa004c018809101aa0404140824503a6043c09e41018202045c13b81bd015609840348014822f045c0e1825900ea005208bc101002a0a8c08b8141217a2cbc0bc4117802a09a410381ae820309cc219810104ee02ac130815109ea005409a81172199) (ReplayFast.packedGroup 6 0x12740268001054e09bc128821912fe099c05481d700b200543378387026a2a1436b808480bb005c01e81b700020a9c02e806303de019c1358251093a3db47d98143063e0bf404d4067802e00f40db806303de012600b8001054e08ec24e804900ee0a244bb8f6d016a04e45f4849f02aa07ac0fa83c902ee0c04033406380c604d400a406380ba01a40318017007a06dc00082a702723e02034c05d002e00f40db8001054e018c04f81eb02a213d402782ef062e4062031c017021e09aa02ec01700020a9c01e81b716960aaa01ec173002e00f420e81ef009a0f7439a84eb13be005201ec017090a00f40f7804d00ba07ac02790110e4227cc0088f6880bb005c01e81ef009a40bc0bb80550752092201ec01702520004153805d03d600f420382ab165e018a01ec017007a0004153852f002a01a4135405d8252013c0b982e4807b017401e803f0206005c0ac403d802e00fc0f78001054e0054034803d04d500fe02e801701c601342b4803f036e036c00a403f809a005c071821f030200fc294806b093a03147d98d6d063e0b0c3a39050818b013400b80e3043e060424e806b08663ecc0fa831f041e1592046c06b083e096c0468721202e3db2046c25b009a158c035874d093a3ecc18f820b04460052026c04d011a09ec0628281079208a2062c04d011a09ec00b82ab00d640a439087250e9a1f8c063827d003a0bac055408d809a40bc14080170556107c12d804f01321c943f1856b1ede14ec2d9405f811a05ea026c06b00be03fc026902f018a03ac7e9856b04b6107c06b8221074e03e409c817a81d711ec13840c5809a40bc07f80c501de063c81487210e9a031a062c04d205e03fc12d841f00d60314390809b17fe0742062c74d184a035c31d404d818a03fc12d841f002e099c03580a9027a3ba441280eb184a2bac3a684810099031607f825b002e099c03080c500d503fe00b826700d607d4135825101fe40bc06240ff802e452a02fc01700be07d400b806b007b407401e40db8302086c19090d507b9017e035901d047e107c12d856b01b609041d380f90696066a026c56b04b6107c39087df013240a404d804d02d6050c2108455078616dc02f40f9828e31140ae40db84b6107c035823f009e0264390872f06960f540e082b707b9031e1428014818b02a477481e903fa2952044c25b0ad64054814408784b60b24814408387921a7a03dc01700020a9c06e8f611c3600da037d02f00dd01ae00080df000201ac037c3d5052101ae817803b80023ab201bc291205e1a7a015c001047a0a140734005809e095486b4001800201ac20f85ab006e001401d806f02d203842018505088605ac5d88055033600ac120406f807600dc002800100d616ac03780e100e70f5410b406f806e3efa01dc03b00d5017e21084b2800301bc0008037000a0a041148c1d0792017c13d402b824a00aa02fc5050886031c24884550fd623c40d4847700be0df407f40018002020c035400180d601cc0008037050101ce0358e3f1e7d01be000806b806e005c02e803d87aa07aa01bc017006e01bc01e918303c207cc02e80db01c500f600b803703ea005c8a58037806e00ec00a91e9042d00ee20f825b0ad60ab40d2403780760bc403781f32306242411081c116b2051c01b403b80d601bc03d8073205e460c0388297007a04b417b803b010d00f6039902f121200f40da8bbf01e900f6484806f00e6460c817803d00d60a5c03d807112ae021c13b8bbf0379021e037890904de17e403d8023011e005415a81a7060a0932039c90900e600ec45c82fb044101ce096863b180606d2035c073083e022401e890901fa249c5e8804d010e01aa044c07323b6242420f8221038204b402a8125028e0312039c0fd00de07cc039402b807a00aa037c06f011201ec05391db002e0f1c31d817717b6063a037c07b00de022400b801501f247a413540f9807a005c19d8fa502ed035e70d87250fc60baa044c2710c0201ec05391db05b1020e0008260806f1c84397874d01ae0052002c037000a012e1ea8212806f001401b841f02a2020c00a4005806e15ac12d824502a23d9c757872101d61c543a68241177e417c0cd800502d100de02e8017006e076407c8017009e07bc221807b05aa1a4c044804b056500de07c8017006e013c08381ee81f3005c0f540db8a4a20e2019c0331f8102be12d8f66812b09447b3408d833640bc0d9406d802e0aac7b08255050201967b38eb504ee40bc13d405d802e07d2028c2ab037a09f4242832114220d42014c41d025e1952010c22f04fd006e20e8e330121005e014808d002e0084120801b00f607e411689e3015e028c02e821700a2005202ec01308aa3d1c2218505040a06a41d286a90d5a03fc23c898b119200540ba911f06560412010c01b002e017401040519e7e1c6476887170d361c4c38f871b0ef604cc01b804f047219bc43583db07c241b40a78051029612bc0b7816d06ae019430881e280bb084c05787850e421c548b14021811a090400bc08d002e004c1ea8280802f0174046801b00f6028c009802908460eec04a840901b6446c7b787eb0a7e005c01084370212047c13685fd088a03e40364109a23600f413780b911823af42fe8719088a3b4407c819d238a0f540cd40f98c7a04da06dc095011a006c06d8028812b))) (q (q (ReplayFast.packedGroup 6 0x4600080110036037a00fc01700020a9a00dc3d500190046008800d000601ca008c00d009e002c00b84430eb60044138826b005605e2008c4430eb604fc20284c70016005c2bc8a0302b2110c3ad80150e06084420e800b0ac6080c221875b001a002c2bc8038801b00340018001002205a410b82690636476c07840118022003420e84c70016005c09f87e101ca006c04f826b02f209c42b1848b074e1e5c62187c900aa38ec0c780d918d9006e202813d140603b2008c41d0016005c0018001054e098c148856312120a3c06f848b074e45d43ea8015056a10c476b834100210036006800b002e000c00082a704c60a4406f890900520a3a006c26f0006074c13784c7001615e400f815100362424006401b806604fc00d40338016005c00181d9005206ba00dc4c704de056c0058579002e005400d81b7024e1774568400d8016000c14c829d002e076420e800d1c4a024c00d8721090e122445d816713d61474293401b80160e1c00d4031802e15e4123402b8ac60c0a014c48b0125006e117800b175e058c3ab400d9c4a0954014400b8016000400b800d054e0a7c00d80dd0056072403d402b8002095c00b82a7003603740e48e24804700040278055006d006e000801b0d3e015400b82a7083e0b1c00a401b8006000413180d3207a005400d802304ae054400b81ed054d008e05d84030066202200dc0150002005c0018263051e0ad40708001002e0a9c81e800304c6095c00d828d011e0bb4015401b8002095c07b829100e2008a006c00b001a006c00180310e421d3400b80c703b100c6001801b006240740b480171e7a0762018c0030036005c0ec8269006205a401f801b000609a400b81c903b100c600b80030036076412a81e51ec21c9435982270029006e0668243002a04fc00b801b036e025c0bc401b824e006c3f080ad1fd202a2006c0170016000c13082ab001a1c843a6910b1ebd00360068281002e3cf4155400d80060984006827702a22b2c00b82ab0016063415781f6801b000c4a98260801700340058001053e000c1308703002e003400582ab00020a7c00a823b015601b420687248017005400b803d04ce002c0008031054e096c023800104ae03741c3815105a1011e005806a807b002c000903d0006098c11e808f051a00c400b82a70ad6096c06f841f078e1a7c4288291009e3cec86b8029007900c600b800100160a9c12d903d0006098c053823d011e0a3405180090d3e40bc0188256807b06ec12b400b802a005c00185df03b23ba4000803d063605a413482c5070e002c76287090e4a00fe057880d04b240bc0f8400b802e000c0ec841f001614ca01ec0170006076412d841f009e0264390874d0e5e01847e981231de606bc0a3832104b615ac0fd401b828e005c133832102161ccc391803d04d60e1c128801a807b107c17040319ece00a639187cb0e4a1f8c20f869109f605445a789fa80370854171400d801a000c00080e712a603a2006c27d000603a407a801701c60004073801b01de095471287230f9603940da8e3b0019006e00180e90002090c073400d827e110c38185550422044c4074009883e14f404440038002000c0358257090600f420f80091f620004001806b04ae054401e841f1fbd00260008003074e037a001c015026a006c0238003007a107c00485630cde0034027802904b6088c1698099022e1c8411d8f8111761d3456b858520660a2c7904029803600240068047016a013c01e856300b219bc001802904460b4c07a823b1406035456e4029800609bc1af8077007a005c5ee849d02ae055478b9031065217bc018400d807a158c02c866f008e000c137835f00ee005c00680b500520aa41228bdd093a055c0aa9031006306e411a4029813e0e82006c03d0ac6016400680288013006c0048003002e013413b815100620a0404f8f4501160142018c009009a09dc27a8151007a107c3c282ef0e4203cc4c88121009a09dc3c287210e5e45840de401b801204e400d803d0ad6096c09c841f1ed60164014804f013205c43904029810e017a00dc03d0ad6107c0de804d22c209dc39b805c802314848b6400d80c6003420f801100c5002602380030af208fc80e8c21002a0d2c0918009009e15e401e841f04b615ac04c87210e5e4584026801a801300f420f819b057e051c026848504b600c400481dc803706cc00d81c0800700fc014804d011602a401e800304aa107c024827700ca15ac393805d812208a2024c029009a022c0548139000600f47e9801500ba005409c80b5008e07b40a180a105b603f47dc4029807e0134014801704ce00f40018255036604740ad8129002a085404e403f802a01d40014029800600f40cc8014800700f415e803f009a070c00a804902f2000c097802900121a62024c03f009a070c055803d02720d2c7e9821113a203ba01fc04900ce00fc0e14067807a15ac0804049807a15ac15e841f009205e2031c4850ac6107c115896700121cdc8c6405d807a066402680f480b342f40d687bc809303e40068011802227ca01fc08d007b005400b803f03de054427a803d04d6433439c871f012900f600b8049055600f40db800104ea0a9a024c569002e00fc08081ee807f00fc00b803d036e017420e81ef00b201241354059802e00f40db805d083a07bc20c8177205e) (ReplayFast.packedGroup 5 0x1c4848953037e3e9c06440098002004c0018267000e033c1298015042a01041c3813501fa00240df8fa7038e002c0644009827202d47e98adf01960c247dc40038002004403e800d0006014c00982010036030c1e380090149003600082010036030c292801100fa007400a823316861c6c38983c70e921cb4052805b0fd6032400b800c803b0004008807d024a003200dc001040207cc00083c723060292001c01b0002000c38d801d0022020403e401b80020044112807c8007005400084eb002201f41128003018215a476e400f8a420802001c0010e12007c0df877b0ad20074008807d050622cc00782e905ce008c00d80c9002a0c84001820b01a2467c127801902860e5428386a706fe29245d287ac8047000424880c90037000400f81bf003a004403e801b0029003e2b4800e803744841908002801f0004384801f037e008c0008025002a1c2400f81bf0ef613ac00d80c3003a07cc008807d05060a4c05988b3005214e4190800318460834068919f0192003c0c18185003205140a4850702221234247802b005a3c2c17a82cd0ee23c442f2851b0cda1612016c0010036030c00880bd1fe100ae4b9816f12da0a6c4164029800200540df8045050622cc05f8fbb1e16155c01a402580021c2400f81bf0ef60074008807d002a14e4190800315b2308c068919f019200642838ae502de43fc14d8a30804705fc0b9820c803f000400d80c3008a004403e8283116601e424b813b1aea02d424f831f01f63c2c2b48225088e083200ec001002200b403e401b80360004008807d0e36400a00dc00109d608042949062802f0004008807d1e6a02b400780430d610046000801d018640740298015013e004400087e1018219bc0958025037e0c7c0d88eec802300042948200801b24240df400ba05e0292004c001205e0e9c06080c9019e0874619871321250016000807e80071cd439987090e32298c82840018036000400480050016005c001825903b240bc16581f0800300a400f800b00220034004801700020a9c01182910ac6095486b868f0352020a014c01f001600340048017000240bc15382cb0d3d007e0058011001a002400280170002353420f817c8023000406f800d92a6001400b81ef00120954002800b04260b7c5f640098012003400281c2801300240088acb003700340028245001a0014025400d801a004600080110076037a008c001000a095c03780de801b254c004c01700060764001800d001207c2006c003042e000c0028259205e02e2002c01b002209bc0068061002e000c002867d03b1006e00f8005801a00440058563000a1a4413784c70061)) (q (ReplayFast.packedGroup 3 0x1d8401081e10799003e000800f002200343f080c0801b000400480530006001c05887d51db215a400680c3002a08bc14188b3026a050443181bf0192127423440118002000c00380150012014c117807d02620622007c0010006001c0048053200e1cd2006c0010006001c0f3800900a6148c00a8387045e3dfc010800d0eb20d3c26c400d8002000c003800900a600540f3802f00fa148c1c3822f1efe009c01086630cd203043ac80190a1622ec39787450402015c78f8ec3032e06fc1f082d680170004004800f00a500260008003000e004c0678015070e002405b807c8013000400480c10002005400980cf0006) (q (ReplayFast.packedGroup 1 0xf5400082008007000400180070012014c00a800b001e029c00880c122721f54396800c80230004001800b001e029c0038015070e002402980b10fb6) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30950 : (runProg 6 (evenMask 217) (s30950,get4 s30950 0) p30950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u116 116),(R Z4696 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1904 101),Z6237,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2947 57),(R Z7640 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4116,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1228,(R (R Z4822 u8 8) u56 56),Z1228,Z1228⟩,⟨Z2276,(R Z6621 u104 104),Z2276,Z2276⟩,⟨Z3201,(R Z7803 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z611 108),Z4302,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),Z5221,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2451 16),Z6927,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3316⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4504,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,(R Z5739 u56 56),Z1606,Z1606⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7134 u71 71) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3992 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1103 21),Z4730,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1995 101),(R Z6370 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2980 121),(R Z7664 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4176 u56 56),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2322 101),Z6765,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3241⟩,⟨⟨Z670,Z4352,Z670,Z670⟩,⟨(R u21 Z1455 21),Z5366,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2553 52),(R Z6983 u94 94),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3384⟩,⟨⟨Z910,Z4542,Z910,Z910⟩,⟨(R Z1657 u80 80),(R Z5863 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2801,(R Z7335 u104 104),Z2801,Z2801⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4026 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z4770 u8 8),Z1140,Z1140⟩,⟨(R u108 Z2155 108),(R (R Z6502 u94 94) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3097 108),(R (R Z7707 u94 94) u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u74 Z496 74),Z4226,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,(R (R Z6831 u94 94) u104 104),Z2379,Z2379⟩,Z3270⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4406 u56 56),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨Z2639,(R Z7011 u104 104),Z2639,Z2639⟩,Z3475⟩,⟨⟨Z933,Z4626,Z933,Z933⟩,⟨(R Z1815 u100 100),(R Z5997 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2841,(R Z7361 u98 98),Z2841,Z2841⟩,Z3746⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z1183,(R (R Z4795 u8 8) u56 56),Z1183,Z1183⟩,⟨(R u108 Z2250 108),(R Z6560 u98 98),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3155,(R (R Z7747 u98 98) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z5113,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,Z6872,Z2427,Z2427⟩,Z3299⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4456 u56 56),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u27 Z1560 27),Z5572,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2700,(R (R Z7087 u71 71) u104 104),Z2700,Z2700⟩,Z3551⟩,⟨⟨Z989,Z4664,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7522 u98 98),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4706,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6250 u94 94),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u57 Z2951 57),(R Z7646 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z289,Z4130,Z289,Z289⟩,⟨Z1232,(R Z4827 u8 8),Z1232,Z1232⟩,⟨(R u37 Z2290 37),(R Z6628 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3208 u94 94),(R Z7809 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z628,Z4310,Z628,Z628⟩,⟨(R u91 Z1421 91),(R Z5294 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2467 108),Z6950,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3326⟩,⟨⟨(R u65 Z866 65),Z4512,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,(R Z5749 u56 56),Z1621,Z1621⟩,⟨Z2784,(R Z7144 u71 71),Z2784,Z2784⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3998 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z4752 u8 8),Z1107,Z1107⟩,⟨(R u57 Z2067 57),Z6457,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7676,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4184,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1249,(R Z4883 u8 8),Z1249,Z1249⟩,⟨Z2345,Z6794,Z2345,Z2345⟩,Z3251⟩,⟨⟨(R u16 Z675 16),Z4360,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5412 u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2560,(R Z6991 u94 94),Z2560,Z2560⟩,Z3432⟩,⟨⟨Z918,Z4550,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5954,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2805,Z7342,Z2805,Z2805⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4034 u8 8) u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4776 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2170,(R Z6510 u94 94),Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z7721 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4238 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),Z5059,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2388,(R Z6842 u98 98),Z2388,Z2388⟩,Z3277⟩,⟨⟨(R u16 Z727 16),Z4414,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1515,(R Z5490 u56 56),Z1515,Z1515⟩,⟨(R Z2645 u116 116),Z7022,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3495⟩,⟨⟨(R u27 Z945 27),(R Z4636 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1822 36),Z6006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2854,(R Z7374 u104 104),Z2854,Z2854⟩,Z3752⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4801 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2256 108),(R Z6570 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3173,(R Z7760 u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z554 91),Z4278,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R Z5144 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R Z6889 u71 71),Z2432,Z2432⟩,Z3303⟩,⟨⟨(R u16 Z781 16),Z4464,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1572 27),Z5587,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7113 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3570⟩,⟨⟨(R u52 Z1005 52),Z4672,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1891 101),(R Z6114 u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),(R Z7528 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R Z4714 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1961 37),(R Z6262 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2956 57),(R Z7651 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z298,Z4144,Z298,Z298⟩,⟨Z1236,(R Z4842 u8 8),Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R Z6723 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3219,(R Z7817 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z643 u5 5),Z4322,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z5312,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),(R Z6972 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z896,Z4526,Z896,Z896⟩,⟨(R u16 Z1626 16),(R Z5848 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2793,(R (R Z7150 u71 71) u104 104),Z2793,Z2793⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R Z4756 u8 8),Z1111,Z1111⟩,⟨Z2112,(R Z6463 u104 104),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7691 u94 94) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4194,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1254,(R Z4888 u8 8),Z1254,Z1254⟩,⟨(R Z2355 u38 38),(R Z6798 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3259⟩,⟨⟨(R u16 Z685 16),Z4372,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1501,Z5431,Z1501,Z1501⟩,⟨(R Z2589 u116 116),(R Z6996 u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3445⟩,⟨⟨Z924,Z4598,Z924,Z924⟩,⟨(R u36 Z1726 36),Z5974,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2827 u56 56),(R Z7348 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),(R Z4782 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2197 108),(R Z6535 u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),(R Z7736 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4246,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1353 74),(R Z5069 u56 56),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2401,(R Z6847 u98 98),Z2401,Z2401⟩,Z3291⟩,⟨⟨(R u16 Z733 16),Z4434,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1521,Z5497,Z1521,Z1521⟩,⟨(R u52 Z2651 52),(R Z7056 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3522⟩,⟨⟨(R u91 Z970 91),Z4650,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6030 u71 71),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2858,Z7390,Z2858,Z2858⟩,Z3757⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4100,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1202,(R (R Z4809 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u108 Z2265 108),Z6582,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3180,(R Z7767 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z560,Z4286,Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z5179 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,(R (R Z6893 u71 71) u104 104),Z2437,Z2437⟩,Z3307⟩,⟨⟨(R u16 Z789 16),Z4480,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1586 91),(R Z5659 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),(R (R Z7119 u71 71) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3579⟩,⟨⟨Z1026,(R Z4680 u56 56),Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R Z6136 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),Z7536,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1099 21),Z4722,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R Z6362 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2976 121),Z7658,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4164,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1240,(R Z4852 u8 8),Z1240,Z1240⟩,⟨(R u101 Z2313 101),(R (R Z6737 u71 71) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3236⟩,⟨⟨Z654,Z4336,Z654,Z654⟩,⟨(R u91 Z1429 91),Z5321,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,Z6979,Z2537,Z2537⟩,Z3376⟩,⟨⟨Z906,Z4534,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u94 94),Z5852,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2797,(R Z7310 u98 98),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4018 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z4764 u8 8) u56 56),Z1115,Z1115⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6494 u94 94) u98 98),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z3052,(R (R Z7696 u94 94) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z443 65),Z4206,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4898 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,(R Z6819 u98 98),Z2374,Z2374⟩,Z3264⟩,⟨⟨(R u74 Z702 74),Z4388,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7001 u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3469⟩,⟨⟨Z929,Z4612,Z929,Z929⟩,⟨Z1791,(R Z5990 u98 98),Z1791,Z1791⟩,⟨Z2834,(R Z7356 u98 98),Z2834,Z2834⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1162 21),(R Z4788 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2205 108),(R (R Z6540 u98 98) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),(R (R Z7742 u98 98) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4254,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2408,(R Z6860 u104 104),Z2408,Z2408⟩,Z3295⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4448,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z7063 u71 71),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3546⟩,⟨⟨(R u91 Z979 91),(R Z4658 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),(R Z6062 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2900,(R (R Z7512 u94 94) u98 98),Z2900,Z2900⟩,Z3816⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4108 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1222 u8 8),(R Z4815 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2272 108),(R Z6606 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3192,(R Z7774 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4294,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1396 27),Z5214,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u16 Z2444 16),(R Z6921 u94 94),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3312⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4492,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1596 91),(R Z5734 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,(R (R Z7128 u71 71) u98 98),Z2753,Z2753⟩,Z3598⟩,⟨⟨Z1036,Z4688,Z1036,Z1036⟩,⟨(R u101 Z1899 101),(R (R Z6140 u71 71) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R Z7544 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1044 21),Z4698,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1939 101),Z6238,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2948 57),(R Z7642 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4118,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1229,(R Z4823 u8 8),Z1229,Z1229⟩,⟨(R u37 Z2278 37),(R Z6622 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3205,(R Z7805 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z618,Z4304,Z618,Z618⟩,⟨(R u27 Z1401 27),Z5223,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2455 16),Z6930,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3317⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4506,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u16 Z1616 16),Z5741,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7135 u71 71) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3994 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1104 21),Z4732,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),Z6377,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2981 121),(R Z7665 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4178,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1245,(R Z4858 u8 8),Z1245,Z1245⟩,⟨Z2325,(R Z6768 u94 94),Z2325,Z2325⟩,Z3245⟩,⟨⟨Z671,(R Z4354 u56 56),Z671,Z671⟩,⟨Z1470,(R Z5399 u56 56),Z1470,Z1470⟩,⟨(R u52 Z2554 52),(R (R Z6984 u94 94) u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3386⟩,⟨⟨Z911,Z4544,Z911,Z911⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5869 u56 56),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2802,Z7337,Z2802,Z2802⟩,Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z4771 u8 8),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6503 u94 94) u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R Z3100 u116 116),(R (R Z7709 u94 94) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4230,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1307,(R Z4903 u8 8),Z1307,Z1307⟩,⟨Z2380,(R Z6837 u94 94),Z2380,Z2380⟩,Z3271⟩,⟨⟨Z724,(R Z4408 u56 56),Z724,Z724⟩,⟨Z1511,Z5462,Z1511,Z1511⟩,⟨(R Z2641 u116 116),(R Z7013 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3488⟩,⟨⟨Z934,Z4628,Z934,Z934⟩,⟨Z1817,(R Z5998 u104 104),Z1817,Z1817⟩,⟨Z2843,(R Z7362 u104 104),Z2843,Z2843⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4078,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4796 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2252 108),(R Z6561 u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3158,(R Z7754 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z546 91),Z4266,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z6873,Z2429,Z2429⟩,Z3300⟩,⟨⟨(R Z776 u71 71),Z4458,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1564 27),Z5574,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),(R (R Z7108 u71 71) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩,⟨⟨(R u52 Z999 52),Z4666,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6082,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7523 u98 98) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4708,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1958,(R Z6254 u98 98),Z1958,Z1958⟩,⟨(R u57 Z2952 57),(R Z7647 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z294,Z4132,Z294,Z294⟩,⟨Z1233,(R Z4831 u8 8),Z1233,Z1233⟩,⟨(R u37 Z2291 37),Z6654,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3209 u94 94),(R Z7810 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z639 u5 5),Z4312,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),Z5297,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2473 108),(R Z6951 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3331⟩,⟨⟨(R Z878 u85 85),Z4518,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),(R Z5798 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2790,(R (R Z7146 u71 71) u104 104),Z2790,Z2790⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4000 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z4753 u8 8),Z1108,Z1108⟩,⟨(R u121 Z2096 121),Z6458,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7680,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4186,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1250,(R (R Z4885 u8 8) u56 56),Z1250,Z1250⟩,⟨(R Z2351 u38 38),(R Z6795 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3252⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨(R Z1496 u94 94),Z5420,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2574,(R Z6992 u98 98),Z2574,Z2574⟩,Z3433⟩,⟨⟨Z920,Z4552,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5958 u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2806,(R (R Z7343 u94 94) u98 98),Z2806,Z2806⟩,Z3707⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4777 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2193 u44 44),(R Z6514 u94 94),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),(R Z7731 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4240 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1331 u10 10),Z5061,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2389,(R Z6843 u98 98),Z2389,Z2389⟩,Z3280⟩,⟨⟨(R u16 Z728 16),Z4416,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1516,Z5493,Z1516,Z1516⟩,⟨Z2646,Z7025,Z2646,Z2646⟩,Z3517⟩,⟨⟨(R u27 Z954 27),Z4642,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6010,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2855,(R Z7375 u104 104),Z2855,Z2855⟩,Z3754⟩⟩,⟨⟨⟨Z188,Z4094,Z188,Z188⟩,⟨(R Z1199 u71 71),(R Z4802 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2259 108),(R Z6572 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3174,(R Z7761 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z5146,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,(R (R Z6890 u71 71) u94 94),Z2433,Z2433⟩,Z3304⟩,⟨⟨(R u16 Z783 16),Z4468,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7116 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3572⟩,⟨⟨(R u52 Z1008 52),Z4674,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1892 101),(R (R Z6126 u71 71) u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),(R Z7529 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3978 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1096 21),(R Z4716 u56 56),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1962 37),Z6270,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2973 121),(R Z7652 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z317,Z4146,Z317,Z317⟩,⟨Z1237,(R Z4847 u8 8),Z1237,Z1237⟩,⟨(R u101 Z2307 101),Z6726,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3232,Z7836,Z3232,Z3232⟩⟩,⟨⟨(R Z644 u5 5),Z4324,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z5313,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),Z6973,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3372⟩,⟨⟨Z898,Z4528,Z898,Z898⟩,⟨Z1628,(R Z5849 u56 56),Z1628,Z1628⟩,⟨Z2794,(R (R Z7151 u71 71) u104 104),Z2794,Z2794⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4008 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R Z4757 u8 8),Z1112,Z1112⟩,⟨Z2117,Z6469,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7692 u94 94) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4196,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4889 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,Z6800,Z2367,Z2367⟩,Z3260⟩,⟨⟨(R u16 Z686 16),Z4374,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1502,Z5432,Z1502,Z1502⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6998 u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3446⟩,⟨⟨Z925,Z4600,Z925,Z925⟩,⟨(R Z1737 u38 38),Z5982,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2829 u56 56),(R Z7351 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4044 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1152 21),(R Z4783 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2198 108),(R Z6536 u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),(R Z7738 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4248,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1355 u94 94),Z5072,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2404,(R Z6848 u104 104),Z2404,Z2404⟩,Z3292⟩,⟨⟨Z739,Z4442,Z739,Z739⟩,⟨Z1524,(R Z5499 u56 56),Z1524,Z1524⟩,⟨(R u52 (R u36 Z2655 36) 52),(R (R Z7057 u71 71) u94 94),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3524⟩,⟨⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1831 36),Z6038,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2887,(R Z7502 u98 98),Z2887,Z2887⟩,Z3763⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4102,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1203,(R Z4810 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2268 108),Z6584,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3181,(R Z7770 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z5187 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R Z6896 u71 71),Z2438,Z2438⟩,Z3308⟩,⟨⟨(R u16 Z793 16),Z4486,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),(R (R (R Z7120 u71 71) u94 94) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3589⟩,⟨⟨Z1027,Z4682,Z1027,Z1027⟩,⟨(R u101 Z1896 101),(R (R Z6137 u71 71) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),(R Z7540 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1100 21),Z4724,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1972 37),Z6365,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2977 121),Z7659,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4166,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1241,(R Z4853 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2316 101),(R (R Z6738 u71 71) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3237⟩,⟨⟨Z665,Z4342,Z665,Z665⟩,⟨(R u91 Z1430 91),(R Z5323 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z6980,Z2541,Z2541⟩,Z3378⟩,⟨⟨Z907,Z4536,Z907,Z907⟩,⟨(R Z1654 u94 94),(R Z5853 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2798,Z7311,Z2798,Z2798⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4020 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z4765 u8 8),Z1133,Z1133⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6497 u94 94),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R Z3075 u44 44),(R (R Z7697 u94 94) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4899 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,(R Z6821 u104 104),Z2376,Z2376⟩,Z3265⟩,⟨⟨(R u74 Z704 74),Z4394,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨Z2594,Z7004,Z2594,Z2594⟩,Z3470⟩,⟨⟨Z930,Z4616,Z930,Z930⟩,⟨(R Z1812 u100 100),(R Z5992 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2837,(R Z7357 u98 98),Z2837,Z2837⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),(R Z4792 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2207,(R Z6546 u98 98),Z2207,Z2207⟩,⟨(R u121 Z3144 121),(R (R Z7743 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4256,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z5091,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,(R Z6861 u104 104),Z2415,Z2415⟩,Z3296⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4450,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u27 Z1554 27),Z5536,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2662 52),(R Z7066 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3547⟩,⟨⟨(R u91 Z980 91),(R Z4659 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6066,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7513 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3817⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4819 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6607 u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3195,(R Z7775 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z605 74),Z4296,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1397 27),Z5215,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u16 Z2445 16),(R Z6922 u98 98),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3313⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4498 u56 56),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5735,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2758,(R (R (R Z7129 u71 71) u98 98) u104 104),Z2758,Z2758⟩,Z3603⟩,⟨⟨(R Z1037 u116 116),Z4690,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),(R Z6146 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2944 121),(R Z7545 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1051 21),Z4700,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1940 101),Z6245,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2949 57),(R Z7643 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,⟨Z1230,(R Z4824 u8 8),Z1230,Z1230⟩,⟨(R u37 Z2285 37),(R Z6624 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3206 u94 94),(R Z7806 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z621,Z4306,Z621,Z621⟩,⟨(R u27 Z1403 27),Z5257,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2462 108),(R Z6948 u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3319⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4508,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1618 16),(R Z5747 u56 56),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2778 u38 38),(R (R Z7136 u71 71) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3995 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1105 21),(R Z4740 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),Z6390,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2982 121),(R Z7666 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4180,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1246,(R Z4876 u8 8),Z1246,Z1246⟩,⟨Z2329,(R Z6769 u98 98),Z2329,Z2329⟩,Z3246⟩,⟨⟨(R u16 Z673 16),(R Z4356 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1489,(R Z5404 u56 56),Z1489,Z1489⟩,⟨(R u52 Z2557 52),(R Z6986 u94 94),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3388⟩,⟨⟨Z913,Z4546,Z913,Z913⟩,⟨Z1659,(R Z5870 u56 56),Z1659,Z1659⟩,⟨Z2803,Z7338,Z2803,Z2803⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4772 u8 8),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6504 u94 94) u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨Z3105,(R (R Z7710 u94 94) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z498 74),Z4232,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1328 u10 10),(R Z5038 u56 56),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2381,(R Z6839 u98 98),Z2381,Z2381⟩,Z3274⟩,⟨⟨(R u16 Z725 16),Z4410,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1512,Z5481,Z1512,Z1512⟩,⟨(R Z2642 u116 116),(R Z7014 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3489⟩,⟨⟨Z935,Z4630,Z935,Z935⟩,⟨(R u36 Z1819 36),(R Z6000 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2850,(R Z7371 u104 104),Z2850,Z2850⟩,Z3749⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4080,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1196 u85 85),(R Z4799 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2253 108),(R Z6562 u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3160,(R Z7756 u98 98),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z548 91),Z4270,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z6876,Z2430,Z2430⟩,Z3301⟩,⟨⟨(R u16 Z778 16),Z4460,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),Z5578,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2706 37),(R Z7109 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3564⟩,⟨⟨Z1001,Z4668,Z1001,Z1001⟩,⟨(R u101 Z1889 101),Z6090,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2929 57),(R Z7525 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4710 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z6258,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2953 57),(R Z7649 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z295,Z4140,Z295,Z295⟩,⟨Z1234,(R Z4836 u8 8),Z1234,Z1234⟩,⟨(R u37 Z2294 37),Z6678,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3210 u94 94),(R Z7811 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z640 u5 5),Z4316,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),(R Z5299 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6956,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3339⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1624,(R Z5819 u56 56),Z1624,Z1624⟩,⟨Z2791,(R (R Z7147 u71 71) u104 104),Z2791,Z2791⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4002 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R Z4754 u8 8),Z1109,Z1109⟩,⟨(R u121 Z2102 121),(R Z6461 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7688 u94 94) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨Z1251,(R Z4886 u8 8),Z1251,Z1251⟩,⟨(R Z2353 u38 38),(R Z6796 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨(R (R Z1498 u85 85) u94 94),Z5426,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2585,(R (R Z6993 u98 98) u104 104),Z2585,Z2585⟩,Z3441⟩,⟨⟨Z921,Z4592,Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5965,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2821,(R (R Z7345 u94 94) u104 104),Z2821,Z2821⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4038 u8 8),Z88,Z88⟩,⟨(R Z1147 u94 94),(R Z4778 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2194 u44 44),(R Z6533 u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3123 57),(R (R Z7733 u98 98) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4242,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1347 74),Z5062,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2392,(R Z6845 u98 98),Z2392,Z2392⟩,Z3283⟩,⟨⟨(R u16 Z729 16),Z4418,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨(R u52 Z2649 52),Z7029,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3519⟩,⟨⟨(R u91 Z964 91),Z4644,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 Z1825 36),Z6018,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2856,(R Z7376 u104 104),Z2856,Z2856⟩,Z3755⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4096,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4806 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2261 108),Z6578,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3176,(R Z7762 u98 98),Z3176,Z3176⟩⟩,⟨⟨(R u91 Z557 91),Z4282,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5147,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,(R (R Z6891 u71 71) u98 98),Z2434,Z2434⟩,Z3305⟩,⟨⟨(R u16 Z784 16),Z4470,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1584 91),(R Z5604 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7117 u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3575⟩,⟨⟨Z1016,Z4676,Z1016,Z1016⟩,⟨(R u101 Z1893 101),(R (R Z6130 u71 71) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2934 121),(R Z7531 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3980 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1097 21),(R Z4718 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1969 37),Z6282,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2974 121),Z7654,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4148,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1238,(R Z4850 u8 8),Z1238,Z1238⟩,⟨(R u101 Z2310 101),Z6729,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨Z647,Z4326,Z647,Z647⟩,⟨(R u91 Z1427 91),Z5316,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),(R Z6974 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3373⟩,⟨⟨Z901,Z4530,Z901,Z901⟩,⟨Z1641,Z5850,Z1641,Z1641⟩,⟨Z2795,(R Z7165 u71 71),Z2795,Z2795⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R Z4762 u8 8),Z1113,Z1113⟩,⟨Z2134,Z6489,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7694 u94 94) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4198,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4890 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,Z6801,Z2368,Z2368⟩,Z3262⟩,⟨⟨(R u16 Z687 16),Z4378,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6999 u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3447⟩,⟨⟨Z926,Z4604,Z926,Z926⟩,⟨Z1765,(R Z5985 u94 94),Z1765,Z1765⟩,⟨(R Z2830 u56 56),(R Z7353 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4046 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R Z4785 u8 8),Z1158,Z1158⟩,⟨(R u108 Z2201 108),(R (R Z6538 u98 98) u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),(R Z7739 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4250,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1365 27),(R Z5084 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2406,(R Z6857 u104 104),Z2406,Z2406⟩,Z3293⟩,⟨⟨Z763,Z4444,Z763,Z763⟩,⟨Z1525,(R Z5505 u56 56),Z1525,Z1525⟩,⟨(R u52 Z2656 52),(R (R Z7058 u71 71) u98 98),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3525⟩,⟨⟨(R u91 Z973 91),Z4654,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z6057 u94 94),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2889,Z7503,Z2889,Z2889⟩,Z3810⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4104,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1206,(R Z4811 u8 8),Z1206,Z1206⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6590,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3186,(R Z7771 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4290,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨(R u16 Z2439 16),(R Z6899 u71 71),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3310⟩,⟨⟨(R u16 Z796 16),Z4488,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),(R Z5689 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2738 101),(R (R Z7123 u71 71) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3591⟩,⟨⟨Z1029,Z4684,Z1029,Z1029⟩,⟨(R u101 Z1897 101),(R (R Z6138 u71 71) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2941 121),(R Z7541 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3988 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1101 21),Z4726,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1973 37),Z6366,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2978 121),(R Z7661 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4168,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1242,(R (R Z4855 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u101 Z2317 101),(R (R Z6740 u71 71) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3239⟩,⟨⟨Z666,Z4346,Z666,Z666⟩,⟨Z1446,Z5334,Z1446,Z1446⟩,⟨Z2547,Z6981,Z2547,Z2547⟩,Z3380⟩,⟨⟨Z908,(R Z4538 u56 56),Z908,Z908⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5857 u56 56),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2799,(R Z7312 u104 104),Z2799,Z2799⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z4766 u8 8),Z1134,Z1134⟩,⟨(R u108 Z2144 108),(R Z6498 u94 94),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3090 108),(R Z7699 u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u74 Z486 74),Z4212,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,Z6823,Z2377,Z2377⟩,Z3267⟩,⟨⟨Z706,Z4398,Z706,Z706⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨(R u52 Z2600 52),Z7007,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3472⟩,⟨⟨Z931,Z4620,Z931,Z931⟩,⟨(R Z1813 u100 100),Z5993,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2839,(R Z7359 u98 98),Z2839,Z2839⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R Z4793 u8 8),Z1168,Z1168⟩,⟨Z2214,(R Z6550 u98 98),Z2214,Z2214⟩,⟨(R u121 Z3149 121),(R (R Z7745 u98 98) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4258,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z5100,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2417,(R Z6862 u104 104),Z2417,Z2417⟩,Z3297⟩,⟨⟨(R Z773 u80 80),Z4452,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),(R Z5538 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R (R Z7085 u71 71) u98 98),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,Z3548⟩,⟨⟨(R u91 Z982 91),(R Z4660 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1882 37),(R Z6070 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7514 u94 94) u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4112,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4820 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6610 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3196,Z7786,Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4298 u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1398 27),Z5216,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,(R Z6924 u104 104),Z2449,Z2449⟩,Z3314⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4500 u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R Z7131 u71 71) u98 98),Z2771,Z2771⟩,Z3604⟩,⟨⟨(R Z1038 u116 116),Z4692,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1902 101),(R Z6150 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2945 121),(R (R Z7633 u94 94) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4704,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z6249 u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2950 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,⟨Z1231,(R Z4826 u8 8),Z1231,Z1231⟩,⟨(R u37 Z2287 37),(R Z6626 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3207 u94 94),(R Z7807 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z624,Z4308,Z624,Z624⟩,⟨(R u27 Z1404 27),(R Z5264 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2464,(R Z6949 u98 98),Z2464,Z2464⟩,Z3321⟩,⟨⟨(R u65 Z859 65),Z4510,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1620 16),(R Z5748 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7137 u71 71) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3996 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z4751 u8 8),Z1106,Z1106⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6454 u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2998,Z7675,Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4182,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1247,(R Z4882 u8 8),Z1247,Z1247⟩,⟨Z2341,(R Z6771 u104 104),Z2341,Z2341⟩,Z3247⟩,⟨⟨(R u16 Z674 16),Z4358,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5408 u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2558,(R Z6990 u94 94),Z2558,Z2558⟩,Z3390⟩,⟨⟨Z914,Z4548,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5871 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2804,Z7341,Z2804,Z2804⟩,Z3694⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4032 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1144 u85 85),(R Z4773 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u74 Z2162 74),(R Z6509 u94 94),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z3106 57),(R (R Z7711 u94 94) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4236,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1329,Z5058,Z1329,Z1329⟩,⟨Z2382,(R (R Z6840 u98 98) u104 104),Z2382,Z2382⟩,Z3276⟩,⟨⟨(R u16 Z726 16),Z4412,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1513,Z5487,Z1513,Z1513⟩,⟨(R Z2644 u116 116),(R Z7015 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3491⟩,⟨⟨(R u27 Z941 27),(R Z4634 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6005,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2853,(R Z7372 u104 104),Z2853,Z2853⟩,Z3750⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4800 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2255 108),(R Z6564 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3172,(R Z7757 u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z5142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z6877,Z2431,Z2431⟩,Z3302⟩,⟨⟨(R u16 Z780 16),Z4462,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1571 27),(R Z5583 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2708 37),(R (R Z7110 u71 71) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3569⟩,⟨⟨(R u52 Z1002 52),Z4670,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1890 101),(R Z6106 u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R Z7526 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4712 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6260,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2955 57),(R Z7650 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z296,Z4142,Z296,Z296⟩,⟨Z1235,(R Z4838 u8 8),Z1235,Z1235⟩,⟨(R u37 Z2296 37),(R Z6721 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3211,(R Z7815 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z642 u5 5),Z4320,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),(R Z5309 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),Z6958,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3341⟩,⟨⟨Z894,Z4522,Z894,Z894⟩,⟨(R u16 Z1625 16),(R Z5847 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2792,(R (R Z7149 u71 71) u104 104),Z2792,Z2792⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4004 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z4755 u8 8),Z1110,Z1110⟩,⟨(R u121 Z2106 121),(R Z6462 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7689 u94 94) u98 98) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4190,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1253,(R Z4887 u8 8),Z1253,Z1253⟩,⟨(R Z2354 u38 38),Z6797,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3258⟩,⟨⟨Z681,Z4366,Z681,Z681⟩,⟨(R Z1499 u85 85),Z5428,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6995 u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3443⟩,⟨⟨Z922,Z4596,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5966,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,(R Z7347 u94 94),Z2824,Z2824⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4040 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4780 u8 8) u56 56),Z1148,Z1148⟩,⟨(R Z2195 u44 44),(R Z6534 u98 98),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3132 121),(R Z7735 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4244,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1349 74),Z5067,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2398,(R Z6846 u98 98),Z2398,Z2398⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 Z732 16),Z4428,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,Z5496,Z1519,Z1519⟩,⟨(R u52 (R u36 Z2650 36) 52),Z7035,(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,Z3521⟩,⟨⟨(R u91 Z967 91),Z4646,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6028,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2857,Z7383,Z2857,Z2857⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4098,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1201,(R Z4807 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2262 108),Z6580,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3178,(R Z7766 u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R Z5174 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,(R Z6892 u71 71),Z2435,Z2435⟩,Z3306⟩,⟨⟨(R u16 Z787 16),Z4472,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1585 91),Z5606,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),(R (R (R Z7118 u71 71) u94 94) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3578⟩,⟨⟨Z1018,(R Z4678 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1894 101),(R Z6134 u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),Z7534,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1098 21),(R Z4720 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1970 37),(R Z6358 u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2975 121),Z7655,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4156,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1239,(R Z4851 u8 8),Z1239,Z1239⟩,⟨(R u101 Z2311 101),(R Z6734 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z648,Z4328,Z648,Z648⟩,⟨(R u91 Z1428 91),Z5320,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z6976,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩,⟨⟨Z905,Z4532,Z905,Z905⟩,⟨Z1650,Z5851,Z1650,Z1650⟩,⟨Z2796,(R Z7309 u94 94),Z2796,Z2796⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4016 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z4763 u8 8),Z1114,Z1114⟩,⟨(R Z2138 u44 44),Z6491,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7695 u94 94) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4204,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4891 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,Z6805,Z2371,Z2371⟩,Z3263⟩,⟨⟨Z691,Z4380,Z691,Z691⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨(R Z2592 u98 98),(R Z7000 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3449⟩,⟨⟨Z927,(R Z4608 u56 56),Z927,Z927⟩,⟨(R u36 Z1773 36),(R Z5986 u94 94),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2832,(R (R Z7354 u98 98) u104 104),Z2832,Z2832⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4048 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1160 21),(R Z4787 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2203 108),(R (R Z6539 u98 98) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),(R Z7740 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨(R u27 Z1377 27),Z5088,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2407,(R Z6858 u104 104),Z2407,Z2407⟩,Z3294⟩,⟨⟨Z766,Z4446,Z766,Z766⟩,⟨Z1526,Z5510,Z1526,Z1526⟩,⟨(R u52 (R u36 Z2657 36) 52),(R (R Z7060 u71 71) u104 104),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3545⟩,⟨⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6058 u94 94),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2894,(R Z7504 u104 104),Z2894,Z2894⟩,Z3811⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4106 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1212,(R Z4813 u8 8),Z1212,Z1212⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6605 u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3187,(R Z7773 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u74 Z593 74),Z4292,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1395 27),Z5211,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,Z6920,Z2443,Z2443⟩,Z3311⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4490,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5732,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2740 101),(R (R Z7126 u71 71) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3593⟩,⟨⟨Z1032,Z4686,Z1032,Z1032⟩,⟨(R u101 Z1898 101),(R (R Z6139 u71 71) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R Z7543 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3990 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1102 21),Z4728,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),(R Z6369 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2979 121),(R Z7662 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z391,(R Z4174 u56 56),Z391,Z391⟩,⟨Z1243,(R Z4856 u8 8),Z1243,Z1243⟩,⟨(R u101 Z2320 101),(R Z6746 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3240⟩,⟨⟨Z669,Z4348,Z669,Z669⟩,⟨Z1447,Z5335,Z1447,Z1447⟩,⟨Z2548,(R (R Z6982 u94 94) u98 98),Z2548,Z2548⟩,Z3382⟩,⟨⟨Z909,(R Z4540 u56 56),Z909,Z909⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5858 u56 56),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2800,(R Z7333 u98 98),Z2800,Z2800⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4024 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R Z4768 u8 8),Z1137,Z1137⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6501 u94 94) u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u108 Z3094 108),(R (R Z7706 u94 94) u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u74 Z491 74),Z4220,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,(R (R Z6829 u94 94) u98 98),Z2378,Z2378⟩,Z3268⟩,⟨⟨(R u74 Z715 74),Z4400,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1508,(R Z5460 u56 56),Z1508,Z1508⟩,⟨Z2632,(R Z7010 u104 104),Z2632,Z2632⟩,Z3473⟩,⟨⟨Z932,Z4622,Z932,Z932⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2840,(R Z7360 u98 98),Z2840,Z2840⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R Z4794 u8 8),Z1181,Z1181⟩,⟨Z2222,(R Z6558 u98 98),Z2222,Z2222⟩,⟨(R u121 Z3150 121),(R (R Z7746 u98 98) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4262,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),Z5104,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6869,Z2418,Z2418⟩,Z3298⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4454 u56 56),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u27 Z1559 27),(R Z5568 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z7086 u71 71),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3550⟩,⟨⟨Z985,Z4662,Z985,Z985⟩,⟨(R u37 Z1883 37),(R Z6072 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2909 u104 104),(R Z7516 u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3820⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4114,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4821 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6618 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3198,Z7790,Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4300 u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1399 27),(R Z5218 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u16 Z2450 16),Z6926,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3315⟩,⟨⟨Z830,Z4502,Z830,Z830⟩,⟨Z1603,Z5737,Z1603,Z1603⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7132 u71 71) u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3613⟩,⟨⟨(R Z1040 u116 116),(R Z4694 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1903 101),(R Z6158 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2946,(R (R Z7635 u94 94) u104 104),Z2946,Z2946⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30950 ok30950)
