import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29029 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964250185800) (lf 155655) (lf 155655)) (node (lf 3288702989) (lf 1080958478769815576) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 999897535378866224) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 8707863122861712195676) (lf 16443547829) (lf 16443547829))) (node (node (lf 918828891648401540) (lf 878297596391964716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 516153) (lf 1035953269090598940) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 8191147077034557440008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099734106334)) (node (node (lf 981886983818403986) (lf 1144030866671910996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980123821) (lf 1117018063457157164) (lf 16980123821) (lf 16980123821)) (node (lf 17248821469) (lf 8707863078881247084556) (lf 17248821469) (lf 17248821469)) (lf 3178773)) (node (node (lf 106113677910161) (lf 837768496401563700) (lf 106113677910161) (lf 106113677910161)) (node (lf 21743960136) (lf 1117019166726881382) (lf 21743960136) (lf 21743960136)) (node (lf 8855504637150434525356) (lf 1071941381092147226) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 900827138058944536) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 9298167903037351002136) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134471) (lf 122053777408080) (lf 14430134471) (lf 14430134471)) (lf 2056315)) (node (node (lf 792721505079361672) (lf 1144021519413788718) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2023591) (lf 7896017198347805163550) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 9445723832432693313544) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002361)) (node (node (lf 121506840682651) (lf 131956831969382) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523358271) (lf 1080973873811882036) (lf 8523358271) (lf 8523358271)) (node (lf 16376496357) (lf 990879885126008846) (lf 16376496357) (lf 16376496357)) (lf 3490077)) (node (node (lf 8265006124671624741008) (lf 1116998270368809024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528713) (lf 1112518859460280328) (lf 4899528713) (lf 4899528713)) (node (lf 132507191861423) (lf 1062937480238071840) (lf 132507191861423) (lf 132507191861423)) (lf 3211615))) (node (node (node (lf 1188989886728839174) (lf 1008913529384468508) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1369121227842879528) (lf 6641611578635998052380) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868569) (lf 7305541231908302716936) (lf 16711868569) (lf 16711868569)) (lf 70926889492573)) (node (node (lf 5838725143) (lf 125357413318714) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 7379481348182792060968) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 5903651734897633214476) (lf 140202833862875) (lf 140202833862875)) (lf 9482770506747171700960)) (node (node (lf 86441664369572614550765582) (lf 954848892573876252) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 9298167925027583557696) (lf 17114325151) (lf 17114325151)) (node (lf 197920146899016) (lf 1071965570347876366) (lf 197920146899016) (lf 197920146899016)) (lf 3211569)) (node (node (lf 11342766243) (lf 1117015862554853472) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 1153057303689166860) (lf 1794253) (lf 1794253)) (node (lf 140753663525040) (lf 8781541988576371720240) (lf 140753663525040) (lf 140753663525040)) (lf 3309935))) (node (node (node (lf 7379454313395251101828) (lf 131954482855966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607889) (lf 9150422815860589019164) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867118911640) (lf 7305604282303086018568) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17249050845)) (node (node (lf 12416458905) (lf 954873085252239432) (lf 12416458905) (lf 12416458905)) (node (lf 16845856923) (lf 9298167911833444024360) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 8781442889593360089100) (lf 70925010329693) (lf 70925010329693)) (lf 3211529)) (node (node (lf 35736342749209) (lf 1144001176435408926) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 9371981927318366765128) (lf 141300197744801) (lf 141300197744801)) (node (lf 68726792478765) (lf 1153052355081388046) (lf 68726792478765) (lf 68726792478765)) (lf 3522881)) (node (node (lf 97318121824393) (lf 6641530511643681980440) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 806241100657721370) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 8191345269503022563398) (lf 1859763) (lf 1859763)) (lf 3441021)))) (node (node (node (node (lf 1161947396767301638) (lf 15302418576) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 1450157) (lf 9297969744653746339864) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 1071955129416925232) (lf 14698602707) (lf 14698602707)) (lf 1040503)) (node (node (lf 9961593097067773902854) (lf 963877534184423468) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515699) (lf 1144039660147687452) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 8191246156226359771144) (lf 53332555767837) (lf 53332555767837)) (lf 9408965512754617893054)) (node (node (lf 18143888236557) (lf 125359359549536) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980025501) (lf 9150422825756193669166) (lf 16980025501) (lf 16980025501)) (node (lf 1153045214564941984) (lf 9445804899425009385484) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229)) (node (node (lf 106113677893785) (lf 1008905282241953844) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687899719) (lf 1135043461646352504) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 9445723842328297963546) (lf 1957999) (lf 1957999)) (lf 3260753))) (node (node (node (lf 4764803079) (lf 125357413040152) (lf 4764803079) (lf 4764803079)) (node (lf 12819243183) (lf 6641539521041959993372) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 130853897093200) (lf 122609976631495) (lf 122609976631495)) (lf 8523833451)) (node (node (lf 14161240211) (lf 963877534721294388) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 9150395795362336374814) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 8781713103371979554824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358969537)) (node (node (lf 10805813389) (lf 136355549569144) (lf 10805813389) (lf 10805813389)) (node (lf 4228243487) (lf 9298167918430513791028) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 1153009474127265806) (lf 131407143526599) (lf 131407143526599)) (lf 3490079)) (node (node (lf 1859747) (lf 125357748518984) (lf 1859747) (lf 1859747)) (node (lf 5436416009) (lf 1112473779751305228) (lf 5436416009) (lf 5436416009)) (node (lf 8855513644349823500462) (lf 8707854082677108604960) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 1135014318951071772) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524526761) (lf 8486285986010308657180) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711852233) (lf 8707493781512778776584) (lf 16711852233) (lf 16711852233)) (lf 14020102025498824900700)) (node (node (lf 10671546503) (lf 1135014320964337722) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 7379562412976084877352) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8707556834106585333772) (lf 140202699612375) (lf 140202699612375)) (lf 9482770504547611443392)) (node (node (lf 122606352326807) (lf 1116978479159509020) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862469153) (lf 1135039060378615872) (lf 70922862469153) (lf 70922862469153)) (node (lf 1925227) (lf 129749620490254) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 11745419399) (lf 136354743844984) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 135801497583630) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 1071953475720052784) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3252619))) (node (node (node (lf 106507) (lf 878296496611885096) (lf 106507) (lf 106507)) (node (lf 8855301943827363070096) (lf 9371846795140289593372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 8707556831907562078216) (lf 6376087579) (lf 6376087579)) (lf 16980484317)) (node (node (lf 32437673631771) (lf 1035937878545055816) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953542829) (lf 1144046258022760488) (lf 12953542829) (lf 12953542829)) (node (lf 70925010329633) (lf 8707754992490189996044) (lf 70925010329633) (lf 70925010329633)) (lf 3178765)) (node (node (lf 53328528777241) (lf 125355601035304) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953460897) (lf 1026943874570649684) (lf 12953460897) (lf 12953460897)) (node (lf 1639378441399517228) (lf 7305703371390492999706) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3227973)) (node (node (lf 101166412513416) (lf 1080949682676662296) (lf 101166412513416) (lf 101166412513416)) (node (lf 5302181903) (lf 1112511164086730778) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 8781650087062056714310) (lf 8121131093) (lf 8121131093)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 138551552508028) (lf 1597573) (lf 1597573)) (node (lf 1941677) (lf 8486340027006813945880) (lf 1941677) (lf 1941677)) (node (lf 761941) (lf 1112511167039520838) (lf 761941) (lf 761941)) (lf 2089207)) (node (node (lf 88520417976457) (lf 1116999921515298860) (lf 88520417976457) (lf 88520417976457)) (node (lf 2023609) (lf 1144046257217454108) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 990866690986868744) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841345)) (node (node (lf 51129237069837) (lf 1117015865977405536) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671697354908) (lf 1144046258425413678) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15772475619) (lf 84667764260878) (lf 15772475619) (lf 15772475619)) (lf 3490073)) (node (node (lf 123708011454621) (lf 864793392700719162) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093634) (lf 806221308240166920) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13503516619794991923246) (lf 8191147090228696973344) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 1144021517937393688) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1026907586928295964) (lf 16040452263) (lf 16040452263)) (node (lf 14430150857) (lf 1062970470351863900) (lf 14430150857) (lf 14430150857)) (lf 16980599003)) (node (node (lf 5704687641) (lf 131954483036212) (lf 5704687641) (lf 5704687641)) (node (lf 4362543129) (lf 1026943870946770974) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 792710503452491788) (lf 53332690001951) (lf 53332690001951)) (lf 141304224751857)) (node (node (lf 990879889489084556) (lf 1144050657881211000) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575599) (lf 1026937275755954234) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 999895880608120846) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195173)) (node (node (lf 160532187643938) (lf 131955623592020) (lf 160532187643938) (lf 160532187643938)) (node (lf 13490503816) (lf 98415686582284) (lf 13490503816) (lf 13490503816)) (node (lf 141303419363565) (lf 9445732852826087604256) (lf 141303419363565) (lf 141303419363565)) (lf 3309929))) (node (node (node (lf 110511187370117) (lf 878300893987373086) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751783057) (lf 8264952078723155656732) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101141145) (lf 792708304429236232) (lf 15101141145) (lf 15101141145)) (lf 139105067180253)) (node (node (lf 2214797321) (lf 963877535526600768) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814629402) (lf 8265042157312772997160) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9371954918371161194702) (lf 720652911562194956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 774706006990356510) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705503264) (lf 1080987069293789256) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846266603) (lf 1062970465587003406) (lf 16846266603) (lf 16846266603)) (lf 3440955)) (node (node (lf 1384489) (lf 138554572406908) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 16576544782) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007251) (lf 8707863098672456384560) (lf 2007251) (lf 2007251)) (lf 3449251))) (node (node (node (lf 147336437276682) (lf 954870334661230632) (lf 147336437276682) (lf 147336437276682)) (node (lf 417827) (lf 8486466129995403804700) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 8117288043145546956808) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747998)) (node (node (lf 85232590957989897477251082) (lf 1144024269602144328) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550840477) (lf 1080962878158569516) (lf 12550840477) (lf 12550840477)) (node (lf 70925010214945) (lf 999876089399083020) (lf 70925010214945) (lf 70925010214945)) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 837764098355052588) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695665) (lf 131956697989216) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104396091621) (lf 8707655920994969059354) (lf 139104396091621) (lf 139104396091621)) (lf 3162439)) (node (node (lf 15772115117) (lf 7822131139562495524888) (lf 15772115117) (lf 15772115117)) (node (lf 14966972615) (lf 1112511164489383968) (lf 14966972615) (lf 14966972615)) (node (lf 16980582645) (lf 1071977664975962192) (lf 16980582645) (lf 16980582645)) (lf 107212585435160)))) (node (node (node (node (lf 1335443) (lf 878294296514854936) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 9371846792941266337816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 120958292295760) (lf 1761367) (lf 1761367)) (lf 13872528070710259515448)) (node (node (lf 87970662154376) (lf 954870335063883822) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564839) (lf 1026913084620734494) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 1152996279988125704) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590881)) (node (node (lf 6241361933) (lf 16107995331) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 9150422829054728552500) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 1153006175592333326) (lf 134156258156770) (lf 134156258156770)) (lf 3244315)) (node (node (lf 7084274890716363292816) (lf 1116994971833925690) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8486466157489704943750) (lf 891811141637423112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735783) (lf 8191246169420499304480) (lf 140203907735783) (lf 140203907735783)) (lf 3244381))) (node (node (node (lf 13356032135) (lf 878307490923020316) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 6862945485923151052828) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 1153051258992459884) (lf 16711950551) (lf 16711950551)) (lf 17114816699)) (node (node (lf 1243039680132513810) (lf 878307492936286266) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8120639513) (lf 1135032461027147806) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 999876089398542348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956250849)) (node (node (lf 18144022421519) (lf 131951597060120) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 9150485886046581620800) (lf 12819325087) (lf 12819325087)) (node (lf 8121016393) (lf 108857020432398) (lf 8121016393) (lf 8121016393)) (lf 3408175)) (node (node (lf 6912548903) (lf 131955757809750) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1112511163147206668) (lf 876635) (lf 876635)) (node (lf 140753663541484) (lf 891809488611885104) (lf 140753663541484) (lf 140753663541484)) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 963877533244899358) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766673) (lf 7896044218846057807900) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008923978503880856) (lf 1062924286097997832) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224719069)) (node (node (lf 10805780631) (lf 131954483134528) (lf 10805780631) (lf 10805780631)) (node (lf 12819325083) (lf 9298059825442386935848) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 7305703363693911605260) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3514795)) (node (node (lf 1318945) (lf 1008893187614048286) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 1035953272043389000) (lf 12953575585) (lf 12953575585)) (node (lf 1958123) (lf 1071978764487606286) (lf 1958123) (lf 1958123)) (lf 3350935)) (node (node (lf 401449) (lf 1144052853481914492) (lf 401449) (lf 401449)) (node (lf 129757137707148) (lf 135805524606990) (lf 129757137707148) (lf 129757137707148)) (node (lf 2056419) (lf 999907975236288582) (lf 2056419) (lf 2056419)) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 131954482937896) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 1080987066340999196) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 9445453616455050592264) (lf 16846151899) (lf 16846151899)) (lf 141304358887647)) (node (node (lf 120409073885339) (lf 1035944475614822484) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953493677) (lf 1026937274816430124) (lf 12953493677) (lf 12953493677)) (node (lf 123710025212065) (lf 8191345237617185357836) (lf 123710025212065) (lf 123710025212065)) (lf 3244303)) (node (node (lf 106113677910173) (lf 131952939237420) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 1144046261780856928) (lf 1630403) (lf 1630403)) (node (lf 139104127590605) (lf 9445624763136495632410) (lf 139104127590605) (lf 139104127590605)) (lf 3162443)) (node (node (lf 128655344124076) (lf 9150296712871999160344) (lf 128655344124076) (lf 128655344124076)) (node (lf 1513262256791076936) (lf 990888681219186736) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549861) (lf 1153043558988234832) (lf 16980549861) (lf 16980549861)) (lf 107214061830190))))) (node (node (node (node (node (lf 286727) (lf 116561319952468) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 6862999526919656341528) (lf 7315267629) (lf 7315267629)) (node (lf 14430150867) (lf 1062946276330856496) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8781650099156684619868) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828892453732493) (lf 878307491996762156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 466967) (lf 131956697432092) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 8707655911099364409352) (lf 1810525) (lf 1810525)) (lf 9445881521099734106302)) (node (node (lf 981886983952621714) (lf 1008923977362178134) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980123805) (lf 1135039059036438572) (lf 16980123805) (lf 16980123805)) (node (lf 15101304993) (lf 8781650055176219508748) (lf 15101304993) (lf 15101304993)) (lf 3195157)) (node (node (lf 123705863954577) (lf 864790094165835828) (lf 123705863954577) (lf 123705863954577)) (node (lf 2654280) (lf 136355549839480) (lf 2654280) (lf 2654280)) (node (lf 9298240007368015970476) (lf 1153006175592775706) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178833))) (node (node (node (lf 9396355205) (lf 954870333587488792) (lf 9396355205) (lf 9396355205)) (node (lf 11142112670088899641358) (lf 131956697399320) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967038151) (lf 135804584968272) (lf 14967038151) (lf 14967038151)) (lf 8523849851)) (node (node (lf 221203) (lf 878307492533633076) (lf 221203) (lf 221203)) (node (lf 2023575) (lf 8264952079822667284510) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 8707863076682223829000) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304359002353)) (node (node (lf 10537361549) (lf 1117019164512288870) (lf 10537361549) (lf 10537361549)) (node (lf 4228341807) (lf 9371846808334429126708) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 999887084514967566) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 8265006124671490523280) (lf 1135012668878323776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5436416071) (lf 1071955126732570632) (lf 5436416071) (lf 5436416071)) (node (lf 140203773485287) (lf 1071944679627030560) (lf 140203773485287) (lf 140203773485287)) (lf 3277151))) (node (node (node (lf 1188989886728962057) (lf 125357413072924) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1369129474381430828) (lf 6862972507520915324956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239497) (lf 630578719991365640) (lf 15101239497) (lf 15101239497)) (lf 14020102025499227619436)) (node (node (lf 10671562903) (lf 1035935129162006586) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 6862999535715749363752) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 7305604284502109274124) (lf 140202833862871) (lf 140202833862871)) (lf 9482770506747171700928)) (node (node (lf 88521357615255) (lf 1008892088102420508) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 9371954901322555981888) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 197920146898984) (lf 1153030364848504846) (lf 197920146898984) (lf 197920146898984)) (lf 3309873)) (node (node (lf 11745435815) (lf 1135030261064368224) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 98416625664014) (lf 1925325) (lf 1925325)) (node (lf 1007733) (lf 990888681219424304) (lf 1007733) (lf 1007733)) (lf 3342703))) (node (node (node (lf 7379454317793297612932) (lf 1116999920575774750) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7084346957107568115856) (lf 9297996768450533867548) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1794139) (lf 693629114774667272) (lf 1794139) (lf 1794139)) (lf 139104664527069)) (node (node (lf 12416393353) (lf 963880284506996808) (lf 12416393353) (lf 12416393353)) (node (lf 12819325083) (lf 1035953269895905320) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 891789697402585100) (lf 53332690051105) (lf 53332690051105)) (lf 3227913)) (node (node (lf 53328528793625) (lf 774711504548495400) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526449) (lf 1144046260170244168) (lf 12953526449) (lf 12953526449)) (node (lf 200119438647402) (lf 720660608143589402) (lf 200119438647402) (lf 200119438647402)) (lf 3547567)) (node (node (lf 101716705222793) (lf 6862891440528599253016) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 98416626106394) (lf 5436465167) (lf 5436465167)) (node (lf 1728691) (lf 8707854103567829532742) (lf 1728691) (lf 1728691)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 126456924602470) (lf 1106053) (lf 1106053)) (node (lf 11879686285) (lf 7379535382582227583000) (lf 11879686285) (lf 11879686285)) (node (lf 14698569875) (lf 1153019922709741616) (lf 14698569875) (lf 14698569875)) (lf 974951)) (node (node (lf 9961593105863866925062) (lf 125357413204012) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564857) (lf 9298194926834138529820) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 8707754990291166740488) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 51129505521691) (lf 1035951072684589152) (lf 51129505521691) (lf 51129505521691)) (node (lf 16979959965) (lf 1080973873409228846) (lf 16979959965) (lf 16979959965)) (node (lf 15504023779) (lf 720660604922314766) (lf 15504023779) (lf 15504023779)) (lf 3375385)) (node (node (lf 123705863938201) (lf 131953476108340) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027664488512367419398) (lf 1144050660901109880) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69826438324271) (lf 8781650062872800903194) (lf 69826438324271) (lf 69826438324271)) (lf 3293521))) (node (node (node (lf 1543626759) (lf 131954482806808) (lf 1543626759) (lf 1543626759)) (node (lf 16040468655) (lf 6862900449926877265948) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 140749501890640) (lf 122609976631447) (lf 122609976631447)) (lf 8523833403)) (node (node (lf 945853788618670227) (lf 1008913530995081268) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825639449) (lf 9297969747952281223198) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 9445795890026731372552) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358904033)) (node (node (lf 121506840682637) (lf 138554572824700) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341871) (lf 131956697628724) (lf 8523341871) (lf 8523341871)) (node (lf 127008828350631) (lf 891809487940616206) (lf 127008828350631) (lf 127008828350631)) (lf 3178785)) (node (node (lf 3557105699) (lf 1144024266179592264) (lf 3557105699) (lf 3557105699)) (node (lf 598025) (lf 806232303625043980) (lf 598025) (lf 598025)) (node (lf 9372026984762365821102) (lf 9445723845626832846880) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 1144021518205829148) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751783081) (lf 9297942725255005323292) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295834777) (lf 8781280757807751200776) (lf 14295834777) (lf 14295834777)) (lf 141304224768237)) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 8265006128515753967656) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 8781343810401557757964) (lf 140202699612319) (lf 140202699612319)) (lf 9482761497348356702400)) (node (node (lf 122608365609119) (lf 1134992877669023772) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806208975238511067168) (lf 1144046259633373248) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449976939) (lf 130849266335758) (lf 7449976939) (lf 7449976939)) (lf 3506487)) (node (node (lf 15503581351) (lf 138553767100540) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 108863664209934) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 1153018270220681264) (lf 2023669) (lf 2023669)) (lf 3375481))) (node (node (node (lf 122891) (lf 878304193193394216) (lf 122891) (lf 122891)) (node (lf 1466419) (lf 1026937273742688284) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 8781343808202534502408) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345131228)) (node (node (lf 32437673615379) (lf 131954818703432) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953542813) (lf 9298275998224501112872) (lf 12953542813) (lf 12953542813)) (node (lf 70925010313297) (lf 8781541968785162420236) (lf 70925010313297) (lf 70925010313297)) (lf 3195149)) (node (node (lf 53330676293661) (lf 131952670801960) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559281) (lf 131956697890900) (lf 17248559281) (lf 17248559281)) (node (lf 200119438647340) (lf 792718202181648410) (lf 200119438647340) (lf 200119438647340)) (lf 3260741)) (node (node (lf 828759099802173576) (lf 9297861658262689251352) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449862223) (lf 806241101060374560) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 9445795924111591833670) (lf 8121131061) (lf 8121131061)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 139651064135806) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 9150422813661565763608) (lf 15906218125) (lf 15906218125)) (node (lf 14832804051) (lf 1062958375723958342) (lf 14832804051) (lf 14832804051)) (lf 2023655)) (node (node (lf 97316510998665) (lf 1144021519279570988) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564851) (lf 9298275991627431346204) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 999873890375827464) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 2214830093) (lf 1135030264486920288) (lf 2214830093) (lf 2214830093)) (node (lf 1135012671697289372) (lf 7822257255745224917044) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15504007331) (lf 990876586591076366) (lf 15504007331) (lf 15504007331)) (lf 3522841)) (node (node (lf 106113677861009) (lf 1008908580776837178) (lf 106113677861009) (lf 106113677861009)) (node (lf 7896134315035445444742) (lf 1112466082901360648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503584176538449985582) (lf 8707655924293503942688) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 783712100156669963) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 8486213928416270598172) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 1153057309057876060) (lf 16711868629) (lf 16711868629)) (lf 16980598971)) (node (node (lf 5704687645) (lf 1116999922052169780) (lf 5704687645) (lf 5704687645)) (node (lf 8120705081) (lf 1080987066475216926) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 891789696731037708) (lf 69825498701855) (lf 69825498701855)) (lf 141304224751809)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8486511182484352008250) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 1062946276330831886) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227941)) (node (node (lf 160532187676712) (lf 1135023663994601556) (lf 160532187676712) (lf 160532187676712)) (node (lf 745551) (lf 135799081926668) (lf 745551) (lf 745551)) (node (lf 132507192107185) (lf 8781713116566119088160) (lf 132507192107185) (lf 132507192107185)) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 878307491057238046) (lf 110512261111941) (lf 110512261111941)) (node (lf 132504104607919) (lf 8486313007608072929308) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950489) (lf 74772159512584) (lf 16711950489) (lf 16711950489)) (lf 16980599021)) (node (node (lf 3825475609) (lf 1008913531800387648) (lf 3825475609) (lf 3825475609)) (node (lf 1414197357364863026) (lf 1026930677478129704) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8265145767599913156766) (lf 8117288045344570212364) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3252619)) (node (node (lf 999903581619609754) (lf 810734804009386014) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788228421268019740704) (lf 9150593976835685220424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941739) (lf 1071977664975962126) (lf 1941739) (lf 1941739)) (lf 3473723)) (node (node (lf 2751782921) (lf 139654084034686) (lf 2751782921) (lf 2751782921)) (node (lf 15906611405) (lf 120958292295694) (lf 15906611405) (lf 15906611405)) (node (lf 2007219) (lf 8781650074967428808752) (lf 2007219) (lf 2007219)) (lf 3506553))) (node (node (node (lf 147337511018506) (lf 963877533915988008) (lf 147337511018506) (lf 147337511018506)) (node (lf 417811) (lf 1080981568782778396) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 8191075019440519381000) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 85232590957988797898440714) (lf 963886881576763476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980074677) (lf 1026926279699988524) (lf 16980074677) (lf 16980074677)) (node (lf 12987084341976450695200) (lf 1062926485121794060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326221)) (node (node (lf 10625756967207516225564) (lf 963864887921655852) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 1135032465456332896) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057823917) (lf 891797393983979546) (lf 132507057823917) (lf 132507057823917)) (lf 3211591)) (node (node (lf 12550791331) (lf 7895918115857467949080) (lf 12550791331) (lf 12550791331)) (node (lf 16040714439) (lf 1153057305031344160) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 1153042459476590672) (lf 16712114405) (lf 16712114405)) (lf 107212853870620)))) (node (node (node (node (lf 1597587) (lf 878296495538143256) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 8265105198911463276568) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248672278) (lf 135804450734160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018101)) (node (node (lf 96766755176584) (lf 1008913530592428078) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564823) (lf 1026915283644022814) (lf 1564823) (lf 1564823)) (node (lf 139103053766813) (lf 8191345235418162102280) (lf 139103053766813) (lf 139103053766813)) (lf 70926889590849)) (node (node (lf 10478164982626875817996) (lf 136354744262776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362592315) (lf 9297996781644673400884) (lf 4362592315) (lf 4362592315)) (node (lf 15839568098) (lf 792721498568917006) (lf 15839568098) (lf 15839568098)) (lf 3277083)) (node (node (lf 8264866511433774596240) (lf 1135009370343440442) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1646665) (lf 98415418146824) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 9445624766435030515744) (lf 132507192058031) (lf 132507192058031)) (lf 3277149))) (node (node (node (lf 1122313) (lf 900827138327379996) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 7379454319987958022172) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 630578715562180616) (lf 15101255833) (lf 15101255833)) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1144039660281905182) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 1062926485121253388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303956250817)) (node (node (lf 52229017165839) (lf 756690508969213980) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 9371846814931498893376) (lf 17114325179) (lf 17114325179)) (node (lf 8121016361) (lf 990900775847247886) (lf 8121016361) (lf 8121016361)) (lf 3440943)) (node (node (lf 6912532515) (lf 1144031962760986710) (lf 6912532515) (lf 6912532515)) (node (lf 1486246157188972554) (lf 1062947927746248716) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 132507124990128) (lf 8117459201921619902512) (lf 132507124990128) (lf 132507124990128)) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 1008913529518686238) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833297) (lf 8264979100320919928860) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 1071931485486956552) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17249050869)) (node (node (lf 10268893321) (lf 1116999922857476160) (lf 10268893321) (lf 10268893321)) (node (lf 16845889723) (lf 9371846801737359360040) (lf 16845889723) (lf 16845889723)) (node (lf 9371950412022486253726) (lf 792710505600253964) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567)) (node (node (lf 18144022470681) (lf 125354929946654) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559295) (lf 131956697792584) (lf 17248559295) (lf 17248559295)) (node (lf 1925347) (lf 1153043558988234766) (lf 1925347) (lf 1925347)) (lf 3375425)) (node (node (lf 3825541129) (lf 5829873772398985314328) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 130853897093134) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1062958370958999622) (lf 2056403) (lf 2056403)) (lf 3375485))) (node (node (node (lf 112711552868493) (lf 1116999921246863400) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 7305703361494888349704) (lf 14967070875) (lf 14967070875)) (lf 141304358887615)) (node (node (lf 837756402579759250) (lf 131955624009812) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953493661) (lf 1080987067414741036) (lf 12953493661) (lf 12953493661)) (node (lf 17248821471) (lf 8707854071681992327180) (lf 17248821471) (lf 17248821471)) (lf 3260687)) (node (node (lf 123705863954589) (lf 1116987275252531244) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 9372063005305799114848) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 990876586591518746) (lf 139104127590573) (lf 139104127590573)) (lf 3195211)) (node (node (lf 128655344107682) (lf 9297870665461944008728) (lf 128655344107682) (lf 128655344107682)) (node (lf 184723389923400) (lf 990890336124108848) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980549845) (lf 1071986461069115472) (lf 16980549845) (lf 16980549845)) (lf 107214464483380))))) (node (node (node (node (node (lf 286731) (lf 117660831580246) (lf 286731) (lf 286731)) (node (lf 59926672416781) (lf 7379508360984463310872) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 1062947930162167856) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 9445732885811436437596) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 918828892453707908) (lf 900827139401121836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516119) (lf 1117018062383415324) (lf 516119) (lf 516119)) (node (lf 68725718605909) (lf 891787498379329544) (lf 68725718605909) (lf 68725718605909)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 1117010368419266646) (lf 1286173) (lf 1286173)) (node (lf 12148121757) (lf 1144046258291195948) (lf 12148121757) (lf 12148121757)) (node (lf 141302345474209) (lf 9445732841830971326476) (lf 141302345474209) (lf 141302345474209)) (lf 3227925)) (node (node (lf 123708011454623) (lf 900818891184865332) (lf 123708011454623) (lf 123708011454623)) (node (lf 2654292) (lf 138554573095036) (lf 2654292) (lf 2654292)) (node (lf 9298226494919463764140) (lf 8191345245313766752282) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211601))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 11142328850567662002214) (lf 1135039057694261272) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967038103) (lf 129754385449040) (lf 14967038103) (lf 14967038103)) (lf 8389615723)) (node (node (lf 10403111059) (lf 900827139937992756) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 1026919681690599454) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 8781650052977196253192) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002305)) (node (node (lf 121506572230797) (lf 1135033563021803622) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 8265105214304626065460) (lf 4228341791) (lf 4228341791)) (node (lf 7449927751) (lf 1062937480237678606) (lf 7449927751) (lf 7449927751)) (lf 3408159)) (node (node (lf 1335331) (lf 1144019868133081152) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 98415686041612) (lf 4899528713) (lf 4899528713)) (node (lf 9372026984762366017742) (lf 1153009474127659040) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 131954482839580) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369129474381430824) (lf 7895990175650529263644) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950549) (lf 8117197971152999383048) (lf 16711950549) (lf 16711950549)) (lf 14020102025499227619420)) (node (node (lf 14429659287) (lf 131954483085370) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 7084360464600666636328) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 693631313797922828) (lf 140202833862863) (lf 140202833862863)) (lf 9482770506747171569856)) (node (node (lf 105014166282395) (lf 125354795728924) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 131956697727040) (lf 1581121) (lf 1581121)) (node (lf 197918938693672) (lf 120952453726222) (lf 197918938693672) (lf 197918938693672)) (lf 3359031)) (node (node (lf 15503532199) (lf 1144037460319125600) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 98417028366350) (lf 1695939) (lf 1695939)) (node (lf 958547) (lf 999895880608383024) (lf 958547) (lf 958547)) (lf 3482023))) (node (node (node (lf 7379454317793767399558) (lf 1135014319085289502) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827497320616) (lf 1080969474154692636) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376104027) (lf 8117261021547782684680) (lf 6376104027) (lf 6376104027)) (lf 16980549869)) (node (node (lf 828750302635278472) (lf 1008916280780783688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845856923) (lf 131956697530408) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329681) (lf 8117459182130410602508) (lf 70925010329681) (lf 70925010329681)) (lf 3293449)) (node (node (lf 53330676293663) (lf 900812294115098664) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526433) (lf 9372062992111659581512) (lf 12953526433) (lf 12953526433)) (node (lf 200118431989804) (lf 8117288053041151606810) (lf 200118431989804) (lf 200118431989804)) (lf 3178821)) (node (node (lf 101166882300070) (lf 7895909108658213191704) (lf 101166882300070) (lf 101166882300070)) (node (lf 6375989319) (lf 135800021450778) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 8781641079862801956934) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 16107724944) (lf 1204357) (lf 1204357)) (node (lf 15906250925) (lf 7822257240352062128152) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 108863664291910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974935)) (node (node (lf 9961593105864873598986) (lf 1035935128222482476) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515687) (lf 1117024659453181980) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 8781541966586139164680) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841401)) (node (node (lf 1946378253) (lf 131956428505099) (lf 1946378253) (lf 1946378253)) (node (lf 864793395117523100) (lf 9371846805035894243374) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15772459235) (lf 792718200033984526) (lf 15772459235) (lf 15772459235)) (lf 3408153)) (node (node (lf 106113677893777) (lf 1116991673299042356) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106405347334) (lf 1144052859924365436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291503) (lf 9445804907121590779930) (lf 69826438291503) (lf 69826438291503)) (lf 3342673))) (node (node (node (lf 2617368583) (lf 1116999920173121560) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 140754065293392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114833147)) (node (node (lf 3557007385) (lf 125357413269556) (lf 3557007385) (lf 3557007385)) (node (lf 8120639541) (lf 1026930676807041054) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 9445804897225986129928) (lf 1826911) (lf 1826911)) (lf 141304358904001)) (node (node (lf 14832378013) (lf 139654084452478) (lf 14832378013) (lf 14832378013)) (node (lf 8523341855) (lf 1135039059573309492) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 96762392346638) (lf 131407143297191) (lf 131407143297191)) (lf 3211553)) (node (node (lf 3557138473) (lf 1008922874427998292) (lf 3557138473) (lf 3557138473)) (node (lf 5436416009) (lf 806241099718197260) (lf 5436416009) (lf 5436416009)) (node (lf 9372026984762097385646) (lf 8707863089876363362336) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 878294296917508126) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524493969) (lf 6862999529118679597084) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852185) (lf 9445363544462503018504) (lf 16711852185) (lf 16711852185)) (lf 141304224768221)) (node (node (lf 7895918115861830975622) (lf 900827140743299136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 9150449844055423057960) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 9445426597056309575692) (lf 140202699579551) (lf 140202699579551)) (lf 3162371)) (node (node (lf 855771900802187414) (lf 1144000076923781148) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11806492703664705568816) (lf 1026937276695478344) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040960235) (lf 140746078945294) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 15503515783) (lf 139653278728318) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 135802974158862) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 8191345257408394657840) (lf 2056437) (lf 2056437)) (lf 3408249))) (node (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 434227) (lf 1080980469271134236) (lf 434227) (lf 434227)) (node (lf 8255135771) (lf 9445426594857286320136) (lf 8255135771) (lf 8255135771)) (lf 2089087)) (node (node (lf 85231410240267290920763402) (lf 1117002671837872200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16980123835) (lf 9372080988917983051816) (lf 16980123835) (lf 16980123835)) (node (lf 53332555735073) (lf 9445624755439914237964) (lf 53332555735073) (lf 53332555735073)) (lf 3244301)) (node (node (lf 53330676293657) (lf 1116985076229275688) (lf 53330676293657) (lf 53330676293657)) (node (lf 17248559265) (lf 1135032464651026516) (lf 17248559265) (lf 17248559265)) (node (lf 139104396091627) (lf 8117360110635189665818) (lf 139104396091627) (lf 139104396091627)) (lf 3293509)) (node (node (lf 101166882300040) (lf 6641539518842936737816) (lf 101166882300040) (lf 101166882300040)) (node (lf 6375989263) (lf 98417028759584) (lf 6375989263) (lf 6375989263)) (node (lf 8389566549) (lf 999920069864292432) (lf 8389566549) (lf 8389566549)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 878287699444989976) (lf 1335431) (lf 1335431)) (node (lf 11879686285) (lf 9297996766251510611992) (lf 11879686285) (lf 11879686285)) (node (lf 16443482325) (lf 1153030368271532102) (lf 16443482325) (lf 16443482325)) (lf 2023639)) (node (node (lf 97317584773261) (lf 878307492130979886) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466535) (lf 9372062967922403770396) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 1062924286098538504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808577)) (node (node (lf 6241394717) (lf 1144037463741677664) (lf 6241394717) (lf 6241394717)) (node (lf 1135009372759752860) (lf 8264979113515059462196) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 8634112179769926238370) (lf 1062934181702746126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395)) (node (node (lf 123708011454617) (lf 125356808994874) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 98415417606152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 891800692518862880) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3178845))) (node (node (node (lf 13355786375) (lf 878300893853155356) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 1080950782456741916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150809) (lf 1153057309192093790) (lf 14430150809) (lf 14430150809)) (lf 17114816747)) (node (node (lf 1243022086335823890) (lf 1135014320561684532) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 3825541145) (lf 131956697448478) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 76971182768140) (lf 69825364418591) (lf 69825364418591)) (lf 141304224686305)) (node (node (lf 18144022454287) (lf 702645114417414168) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114341567) (lf 131956697677882) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720617126) (lf 1071953475719790606) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309861)) (node (node (lf 1368103) (lf 1008923973939626070) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 990890333708189708) (lf 876623) (lf 876623)) (node (lf 141303419363505) (lf 9445795903220870905888) (lf 141303419363505) (lf 141303419363505)) (lf 3195245))) (node (node (node (lf 92919001391241) (lf 900827138461597726) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030849681) (lf 1080962877084827676) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711753881) (lf 990866690986328072) (lf 16711753881) (lf 16711753881)) (lf 16980599005)) (node (node (lf 10330428900450345598984) (lf 125357413367872) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104751532957909018) (lf 1080973873006575656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194654) (lf 8707583855704349605900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3318163)) (node (node (lf 999903581619609750) (lf 864777999537930270) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11806492703664302850080) (lf 9298167929425630068808) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 16040943843) (lf 1153042459476590606) (lf 16040943843) (lf 16040943843)) (lf 3506491)) (node (node (lf 3825606697) (lf 1135043455203901560) (lf 3825606697) (lf 3825606697)) (node (lf 14832738445) (lf 122057803939854) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 8781713125362212110384) (lf 2056439) (lf 2056439)) (lf 3539321))) (node (node (node (lf 1206988891270258698) (lf 125357413171240) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482931) (lf 1026943870812553244) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 8707583853505326350344) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 85232590957989897410068490) (lf 1008922877850550356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550774941) (lf 1026930677746565164) (lf 12550774941) (lf 12550774941)) (node (lf 15101321437) (lf 1071933684510752780) (lf 15101321437) (lf 15101321437)) (lf 3162383)) (node (node (lf 88521357631641) (lf 1008900884195442732) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 1117024664016584800) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091565) (lf 8117459189826991996954) (lf 139104396091565) (lf 139104396091565)) (lf 3227975)) (node (node (lf 102266259734690) (lf 8264852997332330070040) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040845519) (lf 891811144321777712) (lf 16040845519) (lf 16040845519)) (node (lf 16712114389) (lf 1062971565098647632) (lf 16712114389) (lf 16712114389)) (lf 107212988088350)))) (node (node (node (node (lf 1597603) (lf 878300893584719896) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 9298122867041077215256) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 122052099571763) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249018041)) (node (node (lf 96767761850508) (lf 1116999921649516590) (lf 96767761850508) (lf 96767761850508)) (node (lf 2023615) (lf 7379508364282998194206) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 8707854069482969071624) (lf 139103053717661) (lf 139103053717661)) (lf 70926889394241)) (node (node (lf 88521223397517) (lf 138553767518332) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 16376439010) (lf 891800691847462926) (lf 16376439010) (lf 16376439010)) (lf 3326235)) (node (node (lf 8265006124671624773784) (lf 1008911879311720512) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436416071) (lf 135798813491208) (lf 5436416071) (lf 5436416071)) (node (lf 140203907735759) (lf 990879885126402080) (lf 140203907735759) (lf 140203907735759)) (lf 3342685))) (node (node (node (lf 1188972293469052934) (lf 954870333855924252) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416622121) (lf 1026913084486516764) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868617) (lf 5682227753418909384712) (lf 16711868617) (lf 16711868617)) (lf 2072701)) (node (node (lf 2080579607) (lf 963877535123947578) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 7379472340983537303592) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 1071933684510212108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141303956119745)) (node (node (lf 52228882915343) (lf 810733704497758236) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 1026943873228472384) (lf 12819226783) (lf 12819226783)) (node (lf 6912811049) (lf 999907975236206606) (lf 6912811049) (lf 6912811049)) (lf 3457327)) (node (node (lf 6912598055) (lf 125359359131744) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 1071955127001006092) (lf 1695949) (lf 1695949)) (node (lf 1153054011731837104) (lf 8191246178216592326704) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3211631))) (node (node (node (lf 6198790635083801870468) (lf 125357413089310) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 8486340029205837201436) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 1152996279987585032) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224653533)) (node (node (lf 101715631349897) (lf 1135014321366990912) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532059) (lf 1026937274547994664) (lf 1532059) (lf 1532059)) (node (lf 1843297) (lf 8117360102938608271372) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 35736342749213) (lf 1116979578671136798) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 1117018065336205384) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056427) (lf 1071986461069115406) (lf 2056427) (lf 2056427)) (lf 3408193)) (node (node (lf 335881) (lf 6198808653873847435288) (lf 335881) (lf 335881)) (node (lf 5436465223) (lf 135805658841102) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1071965570347958342) (lf 2056371) (lf 2056371)) (lf 3391869))) (node (node (node (lf 774704907479523460) (lf 1135014319756378152) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 792708306576998408) (lf 14698569883) (lf 14698569883)) (lf 140204578824415)) (node (node (lf 981871590655615122) (lf 1117009268907638868) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980123829) (lf 1035953270164340780) (lf 16980123829) (lf 16980123829)) (node (lf 15101321377) (lf 8781641047976964751372) (lf 15101321377) (lf 15101321377)) (lf 3293455)) (node (node (lf 88521357598865) (lf 1135001673762045996) (lf 88521357598865) (lf 88521357598865)) (node (lf 1859779) (lf 9372081019704308629600) (lf 1859779) (lf 1859779)) (node (lf 9298240007368016167116) (lf 999883785980477466) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244363)) (node (node (lf 128655344124066) (lf 6862945483724127797272) (lf 128655344124066) (lf 128655344124066)) (node (lf 184724396580942) (lf 990888683031461936) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980549813) (lf 1153051255569743952) (lf 16980549813) (lf 16980549813)) (lf 107214867136570))))) (node (node (node (node (node (lf 286739) (lf 123158389719136) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 7896017195049270280216) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 1062946277069520944) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 9445804943405474496604) (lf 991351) (lf 991351))) (node (node (lf 9961448981879698046982) (lf 954870334929666092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123072213014) (lf 1135032460892930076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 8117459179931387346952) (lf 68725987057749) (lf 68725987057749)) (lf 9445881518900173848766)) (node (node (lf 2214830107) (lf 1144031966183538774) (lf 2214830107) (lf 2214830107)) (node (lf 16980025517) (lf 9372062976718496792620) (lf 16980025517) (lf 16980025517)) (node (lf 17248821409) (lf 9445795892225754628108) (lf 17248821409) (lf 17248821409)) (lf 3277077)) (node (node (lf 88521223381137) (lf 954862086713409588) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 139654084722814) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 8707854079378573721626) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244369))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 11879702695) (lf 6420178592157042720796) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 135805524607056) (lf 14430036119) (lf 14430036119)) (lf 8389615675)) (node (node (lf 14161207443) (lf 954870335466537012) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 8486313008707584557086) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 9445732839631948070920) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358969585)) (node (node (lf 14832345243) (lf 1144040762276560998) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 1080987067951611956) (lf 8523341883) (lf 8523341883)) (node (lf 61029808365639) (lf 1071944679626637326) (lf 61029808365639) (lf 61029808365639)) (lf 3440927)) (node (node (lf 1368227) (lf 1008916277358231624) (lf 1368227) (lf 1368227)) (node (lf 663625) (lf 806229005090111500) (lf 663625) (lf 663625)) (node (lf 9372026984762366017710) (lf 8191345248612301635616) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342687))) (node (node (node (lf 110510650499207) (lf 1116999920441557020) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369129474381414440) (lf 8264925057125391384604) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101239449) (lf 8190984947447971807240) (lf 15101239449) (lf 15101239449)) (lf 14020102025499227553884)) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 8264979106917989695528) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 8117261023746805940236) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506746634698944)) (node (node (lf 122606352326811) (lf 131951865495580) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862583857) (lf 1117024661869101120) (lf 70922862583857) (lf 70922862583857)) (node (lf 197920146653224) (lf 122052099571726) (lf 197920146653224) (lf 197920146653224)) (lf 3408183)) (node (node (lf 15503515811) (lf 16107995280) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 98418102239246) (lf 1794255) (lf 1794255)) (node (lf 1007699) (lf 1062946276331094064) (lf 1007699) (lf 1007699)) (lf 3359091))) (node (node (node (lf 7379454317793767399556) (lf 1144021518340046878) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855301943827497320592) (lf 1026930676672823324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6241869851) (lf 8191047997842755108872) (lf 6241869851) (lf 6241869851)) (lf 16980549853)) (node (node (lf 1269787) (lf 125357748936776) (lf 1269787) (lf 1269787)) (node (lf 12953542837) (lf 1117018063188721704) (lf 12953542837) (lf 12953542837)) (node (lf 53332689952801) (lf 8191246158425383026700) (lf 53332689952801) (lf 53332689952801)) (lf 3326217)) (node (node (lf 35736342732825) (lf 1008898685172187176) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559289) (lf 9372081006510169096264) (lf 17248559289) (lf 17248559289)) (node (lf 1639378441399517228) (lf 8707583863400931000346) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195205)) (node (node (lf 96768366002312) (lf 8486204919017992585240) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731143) (lf 990890334647713818) (lf 7449731143) (lf 7449731143)) (node (lf 8389599349) (lf 9445723866517553774662) (lf 8389599349) (lf 8389599349)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 136352529252472) (lf 1335429) (lf 1335429)) (node (lf 1417357) (lf 8264979098121896673304) (lf 1417357) (lf 1417357)) (node (lf 1744981) (lf 135802974240838) (lf 1744981) (lf 1744981)) (lf 2040055)) (node (node (lf 81605370723245044522893318) (lf 131954482970668) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515671) (lf 1135039057962696732) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 9445624753240890982408) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841377)) (node (node (lf 6241361947) (lf 131956429316192) (lf 6241361947) (lf 6241361947)) (node (lf 1135012671697354924) (lf 1144039661355647022) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15369789603) (lf 891797393312530446) (lf 15369789603) (lf 15369789603)) (lf 3424537)) (node (node (lf 123705863938193) (lf 1144013271063314484) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511622) (lf 98418102820912) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503584176538450182222) (lf 792721500716531744) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 1135014318682636312) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 8264852999531353325596) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255893) (lf 1112511168515915868) (lf 15101255893) (lf 15101255893)) (lf 16980599019)) (node (node (lf 5704491033) (lf 1035935128759353396) (lf 5704491033) (lf 5704491033)) (node (lf 4362543145) (lf 9371846796239801221150) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 720652908340822028) (lf 69825498701911) (lf 69825498701911)) (lf 141304358772929)) (node (node (lf 14832345229) (lf 1135043458626453624) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 9371846811632964010042) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846534) (lf 990888681219162126) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277089)) (node (node (lf 160531650773026) (lf 125358553825364) (lf 160531650773026) (lf 160531650773026)) (node (lf 13490512009) (lf 891811141905858572) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 8781650066171335786528) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 878296495940796446) (lf 110510650499205) (lf 110510650499205)) (node (lf 132503030849705) (lf 7379508363183486566428) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950537) (lf 720650709317566472) (lf 16711950537) (lf 16711950537)) (lf 17249050875)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9371810772940340330536) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 6493974566855176880140) (lf 140202699514015) (lf 140202699514015)) (lf 3195139)) (node (node (lf 999887088878043286) (lf 756691608480841758) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11806492703664705568800) (lf 1080981571735568456) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726115) (lf 999920069864292366) (lf 15906726115) (lf 15906726115)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 136355549151352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 12013142030) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 8707854091473201627184) (lf 2007267) (lf 2007267)) (lf 3424633))) (node (node (node (lf 1155085) (lf 900827139132686376) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 9298113862040845713436) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 720650712538939400) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 85232590831888008332066826) (lf 1135017070347386952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550840493) (lf 1080959579623637036) (lf 12550840493) (lf 12550840493)) (node (lf 70925010313249) (lf 990868890010124300) (lf 70925010313249) (lf 70925010313249)) (lf 3260685)) (node (node (lf 10625612834976808796184) (lf 1134999474738790440) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288670369) (lf 9150621006130030886998) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639781) (lf 8191147086930162090010) (lf 139104127639781) (lf 139104127639781)) (lf 3342661)) (node (node (lf 12550791341) (lf 7379409281792660979736) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 135800424103968) (lf 7449731087) (lf 7449731087)) (node (lf 8389566517) (lf 1062970465587003472) (lf 8389566517) (lf 8389566517)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 15906250925) (lf 1080973871932833816) (lf 15906250925) (lf 15906250925)) (node (lf 134155184283858) (lf 1153057307581481030) (lf 134155184283858) (lf 134155184283858)) (lf 2039929)) (node (node (lf 97317584773257) (lf 900827139535339566) (lf 97317584773257) (lf 97317584773257)) (node (lf 1466519) (lf 9372080982320913285148) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 1071931485487497224) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023611969)) (node (node (lf 51129505521677) (lf 126459139612774) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671294636188) (lf 8486340042399976734772) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134156258156770) (lf 1071941381091704846) (lf 134156258156770) (lf 134156258156770)) (lf 3195163)) (node (node (lf 123708011454609) (lf 1035930178541109306) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466154191170060422) (lf 806241099449761800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735787) (lf 8117459193125526880288) (lf 140203907735787) (lf 140203907735787)) (lf 3195229))) (node (node (node (lf 13355901063) (lf 878304192388087836) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 6641584557038233780252) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 1071986465699643500) (lf 15101255881) (lf 15101255881)) (lf 17114816731)) (node (node (lf 1243039678521868306) (lf 1144021519816441908) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 8120639529) (lf 1117018062517633054) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 990868890009583628) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224686273)) (node (node (lf 52229017165851) (lf 810731505474502680) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 1080973874617188416) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 1153018270220419086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326245)) (node (node (lf 3154452519) (lf 125358688043094) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 999897532962947084) (lf 647179) (lf 647179)) (node (lf 141303419347121) (lf 9445804910420125663264) (lf 141303419347121) (lf 141303419347121)) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 954870333990141982) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030833321) (lf 7379535384781250838556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867253227720) (lf 999873890375286792) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224719085)) (node (node (lf 88520954929289) (lf 1035935129564659776) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564859) (lf 9150485872852442087464) (lf 1564859) (lf 1564859)) (node (lf 9371954918371161129118) (lf 9445453618654073847820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326211)) (node (node (lf 999903581552459926) (lf 963857191340261406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575601) (lf 9371954905720602493000) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 1062971565098647566) (lf 16846282987) (lf 16846282987)) (lf 3522875)) (node (node (lf 3288670217) (lf 1144050654458658936) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 129754385448974) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 990900775847329862) (lf 2023603) (lf 2023603)) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 1035935127954047016) (lf 95117487743109) (lf 95117487743109)) (node (lf 1532083) (lf 8486511165991677591580) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 8781370829800298774536) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 102815008792731) (lf 125358554243156) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980074653) (lf 9371846803936382615596) (lf 16980074653) (lf 16980074653)) (node (lf 141302345490653) (lf 1152998479011381260) (lf 141302345490653) (lf 141302345490653)) (lf 3211535)) (node (node (lf 88521357631633) (lf 125355869470764) (lf 88521357631633) (lf 88521357631633)) (node (lf 9445602264933327044768) (lf 1135039062526099552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057627309) (lf 8781541976481743814682) (lf 132507057627309) (lf 132507057627309)) (lf 3293511)) (node (node (lf 128654538801314) (lf 8486213926217247342616) (lf 128654538801314) (lf 128654538801314)) (node (lf 1513262256791076936) (lf 98418102501424) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114357) (lf 1071978764487606352) (lf 16712114357) (lf 16712114357)) (lf 107213659177000)))) (node (node (node (node (lf 873787397950718084) (lf 878307490654584856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 34637904994319) (lf 1026943870544117784) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967038163) (lf 122057803939920) (lf 14967038163) (lf 14967038163)) (lf 1153058410315284664)) (node (node (lf 96767761850504) (lf 1135014320159031342) (lf 96767761850504) (lf 96767761850504)) (node (lf 1368215) (lf 7822230222052832739358) (lf 1368215) (lf 1368215)) (node (lf 139103053652125) (lf 8781641045777941495816) (lf 139103053652125) (lf 139103053652125)) (lf 70926620958785)) (node (node (lf 10805813403) (lf 139653279146110) (lf 10805813403) (lf 10805813403)) (node (lf 4362592287) (lf 1026926280236859444) (lf 4362592287) (lf 4362592287)) (node (lf 134156258156770) (lf 87966299193358) (lf 134156258156770) (lf 134156258156770)) (lf 3375389)) (node (node (lf 8265006124671624773776) (lf 131954281414720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 598087) (lf 1062947927477813256) (lf 598087) (lf 598087)) (node (lf 140203907735727) (lf 999887084515360800) (lf 140203907735727) (lf 140203907735727)) (lf 3162463))) (node (node (node (lf 1188989885655097350) (lf 963877533110681628) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 35737416605737) (lf 1080958479038251036) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430052505) (lf 5903588682303826657288) (lf 14430052505) (lf 14430052505)) (lf 70926889607277)) (node (node (lf 5838675991) (lf 1008913531397734458) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 1026915284315111464) (lf 12416622745) (lf 12416622745)) (node (lf 105785658223678075989245982) (lf 1152998479010840588) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141303419248833)) (node (node (lf 86441664369572614550798358) (lf 837755302262030364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 1080987068756918336) (lf 17114325167) (lf 17114325167)) (node (lf 8120770601) (lf 1062958370958917646) (lf 8120770601) (lf 8120770601)) (lf 3178801)) (node (node (lf 6912532487) (lf 131956428898400) (lf 6912532487) (lf 6912532487)) (node (lf 1679555) (lf 1153019920293822476) (lf 1679555) (lf 1679555)) (node (lf 140753663541424) (lf 8707755012281399296048) (lf 140753663541424) (lf 140753663541424)) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 1035935127282958366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030800529) (lf 1080966175619760156) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867253129368) (lf 6493947543058389352456) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249050861)) (node (node (lf 10805780617) (lf 1144021520621748288) (lf 10805780617) (lf 10805780617)) (node (lf 2056379) (lf 1080987067146305576) (lf 2056379) (lf 2056379)) (node (lf 53332690051153) (lf 8191147079233580695564) (lf 53332690051153) (lf 53332690051153)) (lf 3178761)) (node (node (lf 53328528793629) (lf 1134993977180651550) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744817) (lf 1144039663100477512) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941613) (lf 1153051255569743886) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 3288670217) (lf 6420169582758764707864) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 140749501890574) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1153030364848586822) (lf 1859795) (lf 1859795)) (lf 3416479))) (node (node (node (lf 918820095555379332) (lf 1144021519011135528) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152768102578) (lf 9371954881531346681884) (lf 134152768102578) (lf 134152768102578)) (node (lf 16846119067) (lf 8117360100739585015816) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 981886983952629915) (lf 1135023667417153620) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953428125) (lf 131956697563180) (lf 12953428125) (lf 12953428125)) (node (lf 141302345490593) (lf 9445723834631716569100) (lf 141302345490593) (lf 141302345490593)) (lf 3326223)) (node (node (lf 106113677910169) (lf 1144008873016803372) (lf 106113677910169) (lf 106113677910169)) (node (lf 21743960136) (lf 131956832239718) (lf 21743960136) (lf 21743960136)) (node (lf 9298240007368016167084) (lf 1062934181703188506) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260747)) (node (node (lf 1417261) (lf 1026915283241369624) (lf 1417261) (lf 1417261)) (node (lf 184724396580936) (lf 999895880608145456) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443547861) (lf 1153052355081388112) (lf 16443547861) (lf 16443547861)) (lf 107215269789760))))))
set_option maxRecDepth 524288 in
private def p29029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec20646878c221a1a055c27b015514ce30985329c1f184c70745378c2614da297c6130a5d14c63098530872f0de41cb439386f20e4a28ac37d0a2910b630a842c8baf175c7674f478d6239e25b7c60716dd1efe20784a28f471efc3d14ec980d23b227a2c3af00bd3d0e3b386e09e830fcc1e8447188e611c279fc1e303c205140a182a49e7b0fc473f47c1877a0f1c25147a58f4a1f0279dc66f0b250dbe1b780309e73146c57f4f37840e391a797c06b0dc21bdc01f8089019e04cc0cd403180623cba79ac20700e53cce04a83d502563cc610580829c8b01a47224f2b81223caa797c0330549391672280708e770a1c3a487d10e760892796c3f508de13e42694f2b87aa04ac794c02100fd3c9e1cf83829e470e7479183fa8dcf1d643734f2582422b3a791c7850dd601c2790c3a307f538c60ee8e3080cf08740fb406580ca002c0334f1f8ab208ac0fb447188e2179277dcefb07ca0f9c6fb47178fb21c5a778c55b1de11bae3ec86ea9e3b0dec1e84f1b91a6237c34988da8f371e6c3df876a95d7167c7714ae18c6e1a12441caeb15c21a4c576488181c20a92434c869110608f444045578bb2155c29985ae9e3304940a64f1789de124a38ac715016e1f5c3804f158aba1792789c0df03413c462ac81f89e1f04846c14f0d8c3a1b12394c7af0e513c1e78385e48f6b1ed43ec87849dd31b1c77485aa8e071f643814f0b8f661592382c7c90e091eae3e787aa9e131c543eb87648f231f443c84f0786fa156c1e84f058aba3c0e2ad85e482df05bc38a87d70e553a962378ea49e030f4477fc5570aaa17923dcc7b900e53bf61f183df1a793bee6f48ddd07d637626f4c3e107be37a276cc1471db13b160138ec49df3103c1c24ef780360f4277ac2cf03f53bce23d80fe9de306a40fe4eef8cfe135a776c6790b553bae1be85e49dd308741a282429dcf00340804e8f88f6040a379c7590de50ede1db83b31d1d1cbe3df872e8f2f1f643cb4ee58ab216aa771c55903fa00741e84ee18ab20f4276fc46f0cf213dc26b4edd875a0ffa76dc55903f93b6623d80fc9daf0ed475e4ed58c2a184426d4ed387820ef4768c6150c221342767c2950bc214c2766c1dd0a893b2e09681a29d9301cc37487d70e2a04347474ec783ce2b52762c1d700813b0e16e80fe8e371efc38d4ec18c9e196c2f24ebf83b23932745c1091d153af675c807286c30d841b982a49d7709ec13c801e9d73386c2b34e4b83be392a75bc1d1048d3ad6365859f0d891d0e3d287429d671e343ce83f907661242758c3d7010938f61e98e3c9d5f01a408980709d5b13b41ff4eab80ea1ee670d856489b31e943dc44d589b20f1c26a459d87920f3c26945978b3a165c1e84e678c220cec73346858c221a12754c2cb03d51bd637a87d70dbd3a9e147828b02ad3a9627c84a68f031e041dd4ea38ece1e12750c07307f23a7e37987590f191b8e3e486e29d3b1f643da4e9b8bea187a74cc3350d5a0dda16ac26f01d20b5274bc26f05a93a56147828b02991f963f387e48c3f183c165861e9d2711a409e80ee9d230a6c1bb4e8f814603ba3f1c7e300e53a3637b87678fb21d9a745c0a300e203bc744ce1f0dd13a1e0388e8587021f8e37987590edd1d863b087630fc51d363f3874c838b07142994e838c1e187a740c0df00bd398e3078e629cff108c2694e7d81be067273dc4130bc939e630782cb1cc539ce19f85a88f1f39cc3c74e778bfa09fa73ac6110c5a1a02734c6131cd139ce3f387ca9ce31d7c3e7c7d10f9d39be06a86d90fa5054e1a0814c829f053c14d81529cdb096c2e04cc1821e3302735c5f90ae2145c2ec866a8db71b6c3b04e65821a33e23e3ce6501a91c3e3e8870e8dbb183c2fb82c10c3d172636e87c70b9139a628585329ccf18e434247458dba1d1414345358396166c29a4e658e1e1f443af4e638be2187a730c62d0bc92e66300827e8e230e745cc46d98db21c4272fc2770c2218e42f2427f84ea09fa72ec3231cb7189c1694e598fce1e3a72bc62d0d05395605b8e298ed61c1e3df8706959f11d407e4ac585660ab45624acd863a0d4c1438e290eb5148630981c70a2614c228dc51b0b9e1482565cacf15961a4c5664e5385160a640f44b89968e2e243488b8a9ca317fc28b43718d5e0cd4342435f86e20d7c15247b188460e4a2a2c3830eda151436ac6d50f611f162b283830ed31edc39ec7c90ed11076306841c872b0de41ca41ed8f8a1cf20f3c1e7051a07b2727c1cb0a1614c2726c2011c9701cc12086eb0fb21d02724c22b0b51391e0398e458dda1b4e36987690705390e3778e418f7e1e6a71fc1dd008138f62a983d09c771db439ac7a50e6938e623b85e485b30b640a280fa9c6f08840454e3588f60f4270cce1900e701a40394e3383ae38c61d080290081022e035808a9c5f07640d74e2d80c2017c16481e49c570b141bb47718fae1dc2714c7e70e89389e017808a9c4b1ba4711c7d70de9388606b82a49c3f1f5c38a4e1d8e2e1f6437b4e1b8f721e943784e19835e1bb4399c7c90e650a0e1418285069d385e24385ed0c891eb63d787ac9c2b0c6c169c26f05a51006200841a9c27184c0e282a49c230c7c0b283529c1f072c29b4b1f855a0acc58f4e0d885a03142304b6f8c1618345b74b0986360c745844e0b806e0e62704c2a70699) (ReplayFast.packedGroup 6 0x428621185310731427e26c8f66a13b1dac3b787070dce426684c80b6a06b00a41d09034a137129c25185fb0c5e179284cc001007d168e237842309ea0e642d184d0a12f028c830433b8c720cec341504f8df21b8c82750958756424e0139035a06a40ea848c7670705423e04982190101423609d84e320b1422e01483a520761b7c3b88f50a113388482986ff0f39421e2ae83d0a10b1e9437e43b7804e0eda841c02720761b8436f87171c460eda840c1351e9541fe1058084a0fb024c83dc20b01013e86036802f026a00247d0507989ea128283bc20100e21bc439a8e2ea0eb1054254507381c6036c15250718dd63aba837ce1f0f2941b62fc85189c7b11bc71e506b87d61d22834c7090f39419e16780ec9c43138c710442b88561032832c13708d21f7a831c1dd0085418609b846901dd1f662a587d8a0bf1404250505d873e3fa282dc467026a3e8c0774ff986f23fe282cd05302e21cbc37d505780720a92829c3ed20a50ede09a83b70111415605180b6a0a704ec044505181a2413e0ee803ca09b107c206504b822641261cf8e44a08f00bc1f48135021241160448e2500e1410e1cf8f36a083153471a503f81a224d281ec027007d40ee068803ea0730cdc11a503789c2123a817c3d7205d40d637090338ece3f6a818c021012201fa817c213010940b61eb80950432020a28ac1a90a2940ae09e8ec8a0533b347135027844e07da812c3ed027a0232811c11900e23e567ca86eca0431d1480fc70b01a94076281819aa037141425350198402391a80bc5510a9e179280ac20120271f8c79350118b060f4431e84630929403e051810d0f5d40360d4851ca0170e3410e85230b51402623885e50aa20f42803c74b0f413ed61f38fb4a00b11fc1728100a007009c800c3ab1fe13f9e7f386f69fff08342c04ffd9eca1bd401e4ffb889a068a7f2c3ed1fc93fe62a68f409fef154c10681f69feb3fc40018e189fe703840d14ff183ba3d0e7678f4300813fbe10080729fdb11f42f24f1d8cc619442388f1d0bc93fae0868f709fd3046420887e69fcf1bac7a74fe5827a02227f1c3d7004202447f0c21301013f7e20880b69fbb195c2f24fdb88220e027ecc6cb0d923f5e31686889fab0cec31c86889ea30f9c7a84fd38a1614c27e8c3bd079216027e7c54d0b6616027b2c3ef1ec93f3638d83ba9f97077c1d580411e860e027e4c0df00b93f1e23487810e3a03ba710c4650921037606e8e209f8b0e0c0828fc38ede1bcc0384e8187363a027e0c6e900e13efe1f7802f1f6b0e7c7da4fbd8ee21d927ddc0710dda3ee639e8ece9f6f109c0664fb5870614943b287710719035e1ba84ff04ce09a41148de901ae05247b14fb3834a019a7d8cf8d1f553ebe33c84d09f5b0eec38d8fab8146043c0774fa9818e032400f4fa78e6a3a2a7d2ce23011124ee0f3893a9d1b3a347ad4fa38e361bec0444fa18dee02227cfc503094d3e7614c81e49f3717fc20b4f998dee1d9c7674f97812a082c7c4800f00f93e5639e8f5a9f2710442b08f91892a3e3e3cd8f5a9f1b3c247ad4f8b8026017a7c4c20b1e3d38d61fa8e349f0f022c7c2c6fd0e8609027c1c21d01153e0670e808e9eff00d400f4f7d88460e427bdc0a308ce01ac7bc821d01161bdc38b80091eaa069477a4f7983ee07e40d282cf0da21c640794f77874238cc7bacf4307053dce37b87171ee3028c0774f0b8a963c2a7b7c0df00c91e563ca84909e171d247854f6d88ce3dae3a487651eb53da61018f678a9615927b2c0271c6d3d8e1ba809703413d862d784d5071f148c20c838e9ebf119c07847578eae1fba7aec00f03ed3d6e20883849eb319e43634f57823201d27aac4671ea7028c0794f518a4a0e323bbc7a50eed3c4e04b8f129e9f0464038436f86ba0dba7a6c41909a93d2e01380889df708140394eef87e60e4a76fc02701151d863b086449d271ba439a8e231d253b3637b86eb00e53aae0998e9381123a2e0018e2e9d0f08847134e7f827a1ebc706c001011138262a582210b2537a60f081e3054917561f8846f1cfd155e2ea85568fcf01a474347df80da3a2a3eec3ab1d991f660348eaa8faf185470647d187ba3c823e4c3ab0a891ec61fa8eee8f5f01b4749479f87e21ec2168c26f05a1106e306841a8803183420046198c0e186233ac6090ce919c630486708ce7182433940f580da03d2076c06d01d903ce03680f281e301b407840ef80da03ba046c06b0119021e0358086811f01ac047408980d602223c9c31b1c1101c6034807080eb01a403a47639df60f746f4475987ea3b7a3abc7630ead1c4e3b187128e8f1f443a346d78eb21b5a39bc7590e6d1c763ac871c8e131d6438446ff8eb21bfa3a5c7d90e9500263ec80088e631f64398477f8f5e1e4a390c7af0e411df63ef87dc8e9f1f7c3a747238fce1c8a368c7c90da11dd63e487748e931f5c3a446cd8fae1b323bdc7d70f3d0eee3bf83ba8ef31df41dd474b8ef60eea3a4c77907750a1e3a582868e8f1d2414346cf8e8e0a1a004c6cf00111b5e36b80088da31b4400446cd8d9a00227a4c3ab0f89389e1f4806b1c4d071630981c49caf184472b45358c2614d21b8c61106e12b1615b8ac49c9f184c7274ecf87560e0a1ccc37907310e461bc83909c170de470546818c221a02344c6110d111a0e3088682881b)) (q (ReplayFast.packedGroup 6 0x12a23dfc1050f7d47961c0879b091d478e3b684d90ac5478623d842901521032744ce8900e10d8e1b18264a3bf197c2bf51dd88de432e1e990ca8803030420051db8c4619c28ecc2ad0c31475e19c8154a0af00dc82b50ef824a43ba8eac0550592474c14f81eaa3a7015416480e4a3a339fc374519787ba465a886c02707c600fc371910ca39f11bc1f884d0a1c7009c1f190e3007d47362ac8f4186f23d025c1c2611705472e08480709def3bdc08051c9804e0f8c8d486e30f0e471e1d483f8a38b04d407651c387d20e2a49ac935127a02c44a051c18dd61e148dfc3a707f546f61f183f8a37704f47a551b98bd218628dbc4c7236b0d0434351b387aa04bc04251b18c0e0ae405e87469f4b009c7d280409643028c59080f2a35f04b4189404d8cc201328d6c0df013546ae0618156a2e73dd48d4404d8932467c02683cf06da1b2c36285b10c22166420a9172a3530ea401f51a787c6022a8d2c3a707562e6a8d1d10b17290136026844d093146861188233054912660968498a33f09d413b812d06da1984188519d83b22b928cdc78307f539fe70f8e2307da39fa8ccc71b0f11465e37591958f0a0fea8c9c3a7070545fe2d89108a2d301640f34e0b8e86382a8b3c1d90365382e0ec8240969f1854307845a809b04b40264b378a520e62590c71b0dde01d2585c3cf078e184c30885ae95ab180c13f4a1788e2196420a84a486730cf419c8eda8a831054238404d809a126633084a4819312bc20040bb8fca1ea2026d16708ea11bc20a804d02ae0a7419e833922d101368b3841506da068c24c846f08ea0f2c1e3868b01760a5c15180cb0192031c23881a91c16007c2a086cb08923a9c8c9846302b2008c13f804d062e07fc18881ef22fe2c841368b4f166e285c56a860d05622c2c11e81b71599464e03b827f062d15061e580c701920a8c14b84710352007c20783cf0b62150403b851b03ee166c28a45418796031c06482a3052e11c40d4801f0b6a16c41e380cb1c1611bc23a8463079e026c027851b08be145430b85230a6a07dc0ff917f07021db436a8540a3234064686408f805e0fa40474e0b8a52382a8c7c3a7231b0eac1cf8c84a3170f8c1fd51899d460fea897d12f07f52e0e5c18b5aa30f0ebc1ca51858fc60e028c1c3dd07f546061f18d2aa2ff0e7c1d38d7319c637648158d38a2fb0f3c1e3917b8c2618442d25179804e01028bbc3cf078202148bac00f03f545ce238851b0a2945c61d68027221544461d49110a2df0e9c5ad516da04a45ae70e87aea2d33b6c778827908e1459e1b6819ca2cb2f5c7138c1297072e0c29f8ae4a2c7003400580cca2c3047c89a515f8266134a8aece0d01dd456e010809100bd390e08c8f4f1c8612428acd139073a455e8198784a2ab11941ef874aa2a7108c7d744ab86ea037c255515188660e4a8a7c6ed0dd61cf43c2838107f2103c26e84a4871b00bc1c644ab812e068a252c4a5078212aa841c10721054536084820500e9161e0108586a29719bc25d4f31825e3cc28a4c00d00fd3ae675c8074871700bc1c5514788f6051c2694fab88ce3eaa8a2c2132287154c0fd51418f36125289fc50706da068a3cec71d0f3944f61c0879b092143d61f590f4a2773a7c1fe5139873a434a89bc6f100e544d61e183c105ba44ce0809131803207ea897cea307011c060888070876f034408380a3016e1c047118e1f076d07c6005801308ea04941e8810103e20212847c2dd0201161e1eb908e88830ebc0318441072515fe2bf83c30b0d44b62cd81cb0a6144ae0e181e48c6302f40b180d48c5f18bc31883d0a25305f40aa5127865619ca892c39d07f1448e1ea812b094544863158e96a23f17b42468644a23b188c339511b8d460cfc2cf8e56a2331a44190834ea22f166434350ed863e0d3a5aec5e90d2a43b430c4b5995a62d7429d8b58a22b1a6c1598619222739c41a751119d9e3d2439e910f876a44363c383faa2170f8c1fd90d7011544262a68582a20f18b434250bb80d604f423490bb0111441604a8082a20711bc1fa83d0a2030f841fd50ffa1ae389a87ec4df07ed43ee1a08688a1f313ac1fb50cb8a02432a87bc5490c7a160a870c11d21c143d625184ab08c618f42b3c7490f66159a2cec3c90b3a13441a08682a1e70f3c2c050f1824243be23a84a2a1db39c41a650eb89ee3eba874c413082a405a873d0e51d3e434a872c11700e1438e86783f881c3038406c82a4a1c3051c0cd4faf87ea3eba7d2cfa50dbd437e0a3819ea1bb0dd40d150db86ea09a286ccfa50f05435e37f878c9f43028c7d050d5826a0222869c4ed07f11cde39b87baa1a338c43e890cf8dce1e32866c67909a9432e32e84a0a1931dd43c350c79d3e01c270dce1b00e5431674f8072a187119c3a54fc781463f1a39fc241011a388c39f4f0187da04ec0464e3b86f23c02717ce2f1c760e0a860c7651c4642d285fc01300c542f623d8154a1771bfc3c050b987061db43b787350dce06bc0018040a00f401c25c50b784063c2a7f0c3d71fc1421e23c9086a16b00bc1f48088a167109c1c950b18e9a0b4a857c4b908320e4a780c3f31e0142b637b8767070942ae110808ca15300d41bc83af0f3d41f6010907c9c6f0fbc71b50a788223f6c3cd8e20a14b088471386f90eea3d4224bc64109de125a851c5110731) (ReplayFast.packedGroup 6 0x3aca99cc0c30549340697d90a91a01443e1c182030e7a443c3e253378a961f1299ac1d90a894cce26686c49fbf042c06880a31fbd4cc614f81e4a62b0e9c98a4f71820e3dc2997c39f18194cb626d843b09ad159e2a58566a4630f54918532b869213a40b9479588ca138c08a84110f294ca627a83d508de4c9e09784a29ed30f54092847509511cde7b48737035d4c9626c8568897304dc23484b8a2ef01b42348fcd1d6544d63998005035d3b9e10782dd024644d48bb8ee701094c8e3a786ce9c4304542088e20a643049498fc47501fd401e23284e3200d4c762808540a6370b7418953198406159298bc12709494c561cf8ce2a6271504251866708e11506253854109493596086811302323592988c37907622002987c369062d4c361e083cf0b05479e1e9857f23ce1612985c411227936366c584e51b193a167428074a613119c2328c66a60f3f6c7848faaa60b0f841ef8e02994f137c2758ca6a18b43141fd4c7998f213ac6384fff8aa63ffa981c4c7099a116a6d8c4df09d636c2980c61307314bfe10b9242a0130f4c80452cf877a4b3a97ec3e107ed4bee8fc9276a5f3318c7598c92a5ef119c2328d7c81e304dc07852f584ea09dc18a52f384f609dc0804e0589ce13c470252f1874e46127f6c47f1fd94bbe37592e4a563154c95852ed803203ea975c3c125d30f3c2c252e787361e7a972c78523fd44ee89d8070a5c70ef41e48584a5c317342ec851ca5bf185406582a4a5bb0d7c13252db8aa640340fd52d987a619a40968ea481db04340764f3b87d63cea96bc5f90a394b563e892d3873a47e2751c3831d4643f285dc3ed21753e861f48fa096bb0acc5ae505b8216416a3abc5eb0ead49b673a926c8f8f05843e341f187aa07c289cc3dd227145ce1d49172888300d4220502b88d240aa590c10d16414b4610387b8a1430fc485045a387e2168a7c9c3b91f250136282804ca2530cf4894529784224a5a92cc32124b1481604a9204871b0fa41c65249864e492259bc3f3166d126628284989e630f547985121864e4482826c47720993d560878f548a2b156c28a4ad5857e2b52967c3c90b05387670e80f493af275c4d2869b13b1490e1e99242a59b025c1b48268a5970e7c7a852c98eca3c9a963c0c302a94b161f883791c794b0e23a8121094d4b060a28ec2a57f0cc411a52bd8cd24a6295dc3e323e94ae61d392b787063a8c88052b5874e4402959c46509714ac616e913101f54abe36886f8a55b13848a552ab8c02145a954c1ff1e3d1e7e1bc879ea54f08ac77b4e739ce61692952c3a724ed4a8e23784f909454a8627583fca53f0f8c1d3929da46e0fea3dfc3810f7e01c294dc0d10169455e8ab90d2a0f311bc83c529988ea049c25450a7822a429a16cc11f05b14a5e2a9929585ae07e2949c4e308ca390a852c02f21494a461108e4ca51f41cc031528d8a4a1512945d0910f0a462a8ccd27723323aca944c3f107a14a1e8c48fdaa50b47e41fc4f2f804e3cba87ec3df21f94a0e0139052a503119424945c98b921f6c322527f87564262775c37b1dd542661028e46a12f0eac0ef8f42a0a3009c8284eb3820e425a384c4ed0752104406881151d661b9c3849098a4fb034482ac10720a949ee23283e50e9149e62638684a4ef139c1ff52758aa607da939c3ed215d49c60ee9206a1df0f548774043815a010a937c1ff03ed47661f190d2a0d711948355059827641623abc0bf23b21e3c20e45ad864e18ac16987570ce5169e2d683c90b4d49b63438e67066a0c4a935c6270c8949a62588400a4cf0ae48dc52658196055a3e3c0bd05621f1c8765263821a35ea930c12d249d497e34f925d8bd6476292dc33f0d0d496634892578c4619d292ac6190c8a494e3be87cca4230fbc90851158bce4452928c4f90339493e33084a6a49318ac33a40ef857a2e62016d24901dd00ae015802d0e8d493605180b8a4970fa4805524987660222923c5b70cbe160a922c6e30079490e3348582a4831cf43bc4807900e007a91fc5f30c3d48f637f87a6a47704f43d78e1d011d48e686283fca46f1e1491ac6eb1fdd461e01a9186a1ff43fc3e85233841e46ca918c1250109423e23a908ea4431964910522f8cce1792761c475024e3b0a916c4270a5a0a927c2cf6504423e128cdce23233546ee1f691baa457075c9035229841e020a913c5e51dfe0df48815225841e0212911c4ed07f9488632685e4a43f41c41ff521d89ce41c41fe4f7d87e23df2908d2110115486e21191ce9edf025c7b75219805e3d4290bc3c303f548560cc8451033d484e1e6801ea077009c81d5071a0e21e1259cc6971671484637e87a50b25483e01a8394a41b142c297520b83ea00640805209819e13740d05207875a01061f1802707f6433c0204ecb86d23b2a902c129042a01f2043c13502e61cb439587171c46023404383b3000203ba901c20f025201f2900c5230cda16528ffc4df07be0ff28fec36d06d216fa879c3c121e547ee1f08fdb1d4643e28fcd0910f0947de1f083fc9def0b740fc42e188fe0b8477b438b87d20e2a8fac3a723e746248c9500b805e388c3b8900b011547c61eb821b010547be233810b01dd47b61d48380a15f11943bd8e2309c6414c09d8025215d0e2e3b88e23005e0e2c04491eb8832457a8f4c2dd03f5479e1e983cf0ada))) (q (q (ReplayFast.packedGroup 6 0x4dc759846927e1413683c904d245d3c5e233810b1e2d482e01492cb1f7a3b3a8fbc2091ded460e23a8127241512e675984b90e3a1e9a864c4f107f93d468c190c91ea13a7e0398e9f23ed1216242837ea7eb0e9c1cf8ddaa7e742a498a4ba997522e9c15252d786fa0efc1e6858325ae16029f8c7170f4212ea9f6c3b909754fae39e838496030f841ef8d0295fb2bf455f853b16013d8e06f85071ec54f4e1ba850503454f365cc830ea2734f3489c40ed814603b278ac6691e294e1610387d8a45f19549174e0589da38128f7c4ef1bd9359e10481f68087010c79b8d669feb42f40804db38086391a6b3cd67275e400c64a4d6798b207747fa4043a3de010c7228f37021a04147f481131b52359c23a81ff1e6e482c1c1822b0eca36cc71183ef27a51036209840c808747bc9458fe91e6e37bc9df8042a3df3cdc8f78d25022639128f7cf371fd235445ec8bd703fe391408693f11a29010e79b804323de400c9c28e44a3df39141b48f37200607fc08293b527da2e849f5404398b207741c190011c8a1db43b780030e6a1b9c02181b09c1b04d470691eea7bb45849ee8580a4133f6c3b58e410e0e104498380a326e204cc90480b6a24b0f748924fc587a64c347e284a6a7a711d476193d324170b7490553f186d23c0a9f7c2dd02054fb67f48c9ca7d73c0c0868c689e0711d409682dd235e040432a8667003202a478181faa7bb154c9ee53e9822239fa653cca71936139465053e7841a160a9f2c1371a212f365e58bcd0bc9477e10b91dea7c70f3c25453e187c235629efc257049e07da9eec2dd0b06199496d53db826a47ba9ecc229252d4f4633483d30b093b7e7118edea2970fbc234813d2295479e33491e6a0170fa41fa900a845b08b49e853d7822601d2724c5591c914f560868d62a7a704cc10e808ca7a308bc15253cfa3b24f3674f90e4a11f049c84753cb826a3b229c3c275270d4eb61158eda9f5f13ec7d7532f8cf23b961158ee4a31b1f9433a4f5d87c61e143c187870dd6388c37180711e96056c81e4f398a06105a73bd18f1e6d384e1d3932e95e70eac1cf8c8e8f7709dc13c81fc8e6730341d08b9a87ef13941fb42d9828e3cf20d9c3131cee0c32009cf39040e3cdc1cd93ad274a1eec9e38013185632646a6839f012e037c0f18ddf07e600d48548393072a017c6fc8427001a40ac70982d91b05004e3dd81d1040e0da400983850eda1dbc26c87350de615ac0d980750c7a09f40828209062d004e1038f390f76074420780130f6e1ccc0d781a52791004e79b82071e724e949e38013012e037c1cd856b0c7a19049dc839f0aca375c2a4803500be08ac1048f5c8f774e9479b839b275a4f1c7b78c9900274e942af851b1e72081c79b93ad06d2004c1c2876d0ede1364379856b00ea0414579401397362e748c6839b081e4f2c2b587bb0de601d40828f951922140c9dc80130a5214529e5c63d0c824ee46484af384122bca9e4c2091e3d3ce61048f38a67b4cf43784f39840e4eb42af85b91e71427e84f86f0a78f0eac79b53c5802a003c02f43bb87764f0e72084949f9b03840d147c180d211a47e6900e88e300d41cb40138caa199c23885e5082610843e0840d00260e4a9e0c63d27714efe28180df012e3b2a9dec54b0ac52bce31e8af3261e1a6c36e8b00a777028c36653b98a064e2a9dbc4dd23794ed613a827706194ece99f8382a75b081c79b93ad0736025c1ba855f0a36141c06f81a3020a01d437886ed0e6a1cf406f8385012e01940e881b3016208244ff53b18c1e184436453af87c643129d6d3a51e6e4eb42da83ab192e4eae10393aaa75b3cdc1cd8507231a0dd41d58b9b173a081c9d58c97245a18f470dce1b0ad54eae2a587b8a753051c08f82dd1de548b61f986cb0d8e187433d9057072648b41ca53a78346030c0cf4f498a963d229d2c3a71e6d3fb67f68102a747043468853a1834a07f23dfc6eb0ece1efa7cacf951ead4e7e2508e7b882a39ea78bc6411e2d3a1625084a7081e04147424f1588ea049c2534ef183fa3bc478a528189c64a029cec661262d4e6e0869048a733141c363539786da047c0ce4eb98232190475c5395860206729c9cf670f761bcc77d506182123a248305391840a404a866c4fb21994e3e1cf8ddca71b3b246b9516388ea040a830c10920c110962129162817719d405d84f2a71704b42525237a46e440225fc419097d4e26070819ca70f0aec1525385822631d29c1c113218e49da9c0d2b91b814dfe1ee81131e454df627883fea6f709dc13c8edaa38347040395197a32e01ca7d8c4671f611ec627c846f0f614de684f876ca6ef4dc43ce8faaa6eb137c9b9cfdb0f364dc62338411021e12429b7c7651fb54db628d89c6a6d7185430884d4a6d31d2c3de536789d60ffa9b2c3df23e54d8e17482f503454d8674e856aa6bf1a9472b535d862e07bc188535b8c1e117a9accee71ad54d5e31e84a4a6ab1c5c759416f826e05bc75953538a960f9c3a5509d81a23f6c208811521394d4619a8686a69f0f848ab534d87061cf43c38eaca44f193432c9226a69747e41ff53498a5a0e629a3c3df23e94d1621183990a461f729a1c5232685168e1bc85a2883f107c7d7534388460e629a0c10b01e5168e2d19102a67f1db499ec4d90ad53f1e0368fc6a677080c3e24f099e12) (ReplayFast.packedGroup 6 0xa4c14b827704f603ec85e92f28ad34aec5e2446d84f209dc106914288d7087476d41738dda1cf48c940ed87521c42027c3d31ff1011e5f5804f18020f7c0238bad1d5e1ba43758e1f0f0a3acc93b8be10736388c6008beb05260a5c13b827b178e055409d8103216a0f1c23a8bf5215e2fea023cbeb02e62e5c010826b17ea013c600804701da1374149829704ee09ec5e38155027600bc85a86f70f2e1c5c2358eb320b22f8405881032642118c2488bfa88d709dc13d8105020e03ec5f0426b84f209ec1bc8f7e82e7013c60080ed09ba2fac1d483df214e471c5fd87850dd61c5c7578eb3175a2f8405ac1252805013e0278bc717d62e5c07684dd01a24722027d40107460f740278bfb17d62f1c869878d04ee09ec37f871d1c1a42d45f081331d1d013e27a80ec808f09ac027829305120ddc0768beb04ee09d402389811306261418d84510886113c49b8987131a05cc0b08b5d0a12254c981898e808f011c5cb82930512013c1bb80ed09ba17742e9827704ea028423584f5280a02d418893b5043619aa05ac07917f62f84233810517d609dc13a80d101460c3c05a863d0e0a1e64249446b81422e5c5f5829305120a5c13a8c010a1211ac09280e517c20544068846c88d730045f58293052e09d4a018be102a204dc0838a2884d7011c1d68b9682e713d42938172808f09d4023846b130a0e745fa90a902e609ac293c127280511ae02385c9009e0a4c144837717d609e413a827b013a0084235801f163a00d42b4446b8b9209e413a827b0042007c5e38035008a2fd423583a3140911ae2e4827904f6008400f803517ea0f8c012816702c202247118783074609d48ec8a4f025e2fea023c2930512013c1bb80ed09ba2fac13a839b08d6011c02b8379114620745fa816107ba0fe43c18e23216a2f1a235c39b009e0a4c144837701da13745f5827513060ebc221845117ea24dc1ee816722ae487c49a8bfb025e2eb2027c46b009e027a236c13713d9013e0278c0108d603b45f5846d0a4e17243978ebb00422eb475786ef1c8214047108bfa8e5f30045f58293052e09d401a8bc702aa2fd409d839d1539172613a8379114a15a61ce8bf48a4f09d402388a70822149a236c04f08d603b4207846d0a4f14045fd446d97d6149c082810b08da2f82293cc0117d60a4c13c829704ea09ec5e3809d02aa04ec844802110a2009400f446d85260a5c13b827b02aa03ea027c4fb01d9011e023804f1d7511ae076850104d72fec2e985e3082e09d4208898682e730045f58293052e09d45f08151026e254a076cbeb05260a5c13a8a2f1e522eb42b4817309da2fec0898eaf0dda1c14076893d024e2f8405180b502c640fa076cbeb1e522eb414982890ad228bc0b9837709da2fec33084e7180211bc75786e91c3e044c3458b8f0bc20a5413582770e5e24fc4cd81270bde2f840768f53026611ac23687591e7a17246048bf50a6e149c4cb472f97d628bc794856902e613b45fd829305120ddc330868b0e5e1f2c3ed925d1312275435d89d08e5f2fac7948bad05260a242b48a2f02e60ddc2768bfb0cc2139c34587e524921cbc3f0898913b23a644e849898bde49aa397c1130d161f3c92e872f05fe253435489488e5f1cbc4bf86a912f51cbe13c8277040e07ec2a98c0482e70a4c14483770d160d145d68beb04ee09d44c989891322270c31385ef134a041417f899d0abe190c3f087db0f9e1d343f289c11d5e04c437780e70e5e3a5c192817298170a0416949c1934a09d44c4827713261a2c0938be10146418492489c50d5249744e049a59286045c0848bfb28062f824cec27904ee26fc0fd85590b752646330830317f6045c4a1456997d63ca45d68a2f04ee09d44c8856917f613b408b89931312250c18d89a513860c2c6058ec90f261d6c3a6899d05a13b262ee85d304f209dc345866b0ade07ea605cbeb0ad22fec2768a2f1379269613a898904ee264c18d8bad17d62fec08b89430ba60a2460589a50f25302e313875b0e9a3a5c4cec0e7026115a65f58a2f1e522eb44c8827704ea120c2b489931312267431385ef18161d843c94c0b8ba60a244d2c68b0d363a0c4e0499d9386198433485c1137d15a613b827509e2139c0b2816d02d6302c600866108de0c44187812703fe2f8403a8ec901461bc437486ed077211b426c8e1f0e0a03b405b80b50f26103c3ae90cb0efa301470b8568932309dc13a89911306267427884ed09ce302c5fd86611346189c2f786450fc21f6c3e787e524ba49244d089a50d4e267aa00d0a917e940fe0a689529e5328bc5f58289052e500409783d528063ca45f08b9701ca041c81f540197d62fec2768a2f0ba6178c20b8411135928be5f58a2f013a027c5e383e300422fec2769401006a45645fa505b8146416aa02c47b02464bcaa00cbfb0ba6178c75d8417082223d2517cbeb28023004273809d025e500c5f08107145d500e23a92f2945f30045f58293052e2f840a88137145d4bd6097866904364bd2a00cbeb013a11bc2f085d3025e0f5425392f30cc219a45f08c0b0a3e041c2788a74a7ff01e404e53fd821235d238ac3a91e6d14c638a8faa8a23144429853fb8c0217928c1cdf309c637e2206c209230502a621080a908194fae9f586eca7ef16dc9fb4f1587a63c529fcc785238d4fde32e857ea7e3)) (q (ReplayFast.packedGroup 6 0x1dc43c390b5238612c41fc51df9cce169a8e5c22b1e21472631a8680a3570f4c237865d23ba129c20781050fcd390e2088e42a353070c11a516d821e48228b2c3a9231247b28acc4f508de108c3cf8f3d239e455e01b815286df037c7b781e303c20dbc0a5814925be4d6c6f4436f9ede037c04b936b03420dbc1ae805f084a37a28a9ce670682053c0aa8ae1018e04028a8c55303f1453e0ec81dd18fd177e2ef85d9090145362e685d90a3d45162638150a1af009c84b4bbb87c62eec8ec4f2387ba3c8a7e0c13309ba42d486b91249dbb13b476e4f4f87da045c7e04e7f821239fc37491ca9b971d342624629a5de3d3a16cc4fd08f60b622c5c13327dd00fe01f87bf0dc105c6051810d1caa0e02069c13507c6028c08384e71d6639fc8bb93f122da1c6c39586290656162c37d8171224e414c069802b0fd534de6e58d36a03b037c80e4dcba576372a895c3e31e4701a4791509d874e429a7ebc3ab2139066e094819a9813081c6044c1388224a4a5c6c41520f12e2600c810280670194030803320e5101e2038405020119260e18c128c8f191c2e1864886ab0cfc7eb4351864a396a140c35505020d425a4cb4917122e345a543738a0e0dca5a4c66d16912d0634a8b4097bf0f4c5ef4b8f85622e3a894c39f266d41b610892b09b6313b46d841f1802e07c2704c3ef1c112e7e27c906c972b0b1c5ca47d182521f42262c327098911f61eb8b9e815311f405450d98b6e477a3d8c14b0f613b262ac8ec8a1a7030c8944bed808e2fb2612c04318493dee0878f7a9ef301b47bc4f6187ea3d8284dc3cf2135432e1d58db2a17b0e7c6d950af804e3f2a855c0a3021e45b284fc1d71fde38643768003248942263c292229f8342bc7e044db8876136a836c46f2245416609a903f87c6009c86c91c69fe70fb4035874886e70dcc7f9503386ea4e625ddc78517761e0a810c39b1edd406e1d3934a9fcf16dc32e930d17bd3f0e1d48fe89f171bac3c292b49f07080c0d74e738b4a39cc5704f7f84423afa75bc3451d6d3d661cd8fe89ea70fbc8554e4f8b36393a794c02f1d5e1ba43b892ca9ddb15c48364ec984124a9a242c54b1d3a1d9c3a5848527793b160068f8a8eef48643bb83e68b230f041de808f23d6470a1f3c5250a960f9c2c84e8f85d607ea744c59f067e1a0a71fc33d235530e62a590ba986f00540078060866f0cdc0fd4b4997122e345a44c31867a08d25c6c69517192d263468b48971b1a6c5c64c13867a4b7a5a0c68d0d262d020d9c28b06b20cdc0d94c09a7d601d2602cfc307093006127912a97f704cc8604beb822a42325f0c0390a212f7e32e901a8f13137c23284911c821e248ff4bd7884212025eac0350a160e525e6c3f50b5e16a433c85c0978b11ec1bc92889787086c8d94bbf88f6051c08e80fd001a40ba5ddc7171c4638325dbc12f24512eb61fa932e97570b3c7aa4ba789fe3d625cfc21b0cbe45fa289c1c70a2614ca5cac6bb1d052e3e0b090ec93471a344d14b5d88924542315ce231f05131631582d28983131426083d0963b0f4c32e917e949f14049274a2f8086281610392d1076a43124ecc3f51dd92706334938a934b04a48f84043930a010a4cec1212805265e2a683d32205254e0b98fee8a4f0aac8104043808e010c5cf8bd712a62eec79589371862304c1ce8997180a149c8b290330ded265e0218b9f008e254c5dd8991804248124a9c93d17ae0f8c2b491c0808700ec1d489531776010c602899117ae1ba41f185271dbd254e4a98bd68fa309dc13a82150fa1254e0238997180a02541f18027133a1d943b7873d1c461b9c3c380892352471c09980cf09ba06840cd83750256254a4cec3a90705265e1d48bd707c6009c293808b0df21b8c7624991977601cc2b4c1ff0ad1149e10e82210a4d263e7f3808892a730e42758c308fa30da418647bb875a38fa3dcc5530f751e3610e937a8b9308d43dd427b821a3a247f5404792a6011c13c827704f608742e48ba504423b6c5de45c9930a011c3c68bc517ae08143dc87850dd601d48a681050b922f0a3dcc7b90f1a2f149528bd5131e1f445e5498f93220ffc756898f08de2f4a4c8d0a9075a2e524c7c4dd09e2454c5ef47b9808e26143c68bd7040a2f6c84f8047130a1e345eb820527ae2f123c6c27b043a261402382210a4e08143dd85490f71149e13c82771db630da13dc0471d7e254c149829717562e941f1827b011a388c3c1922307fa2ed4293878c84f72e9409a827a8a4f149c0a6498d9c8a01cc082914e930707fc4c1498789da455c20883b322792616108898384f209dc8a1498187ba45624a9c20f008e08dc2b4493f8752443a397c1230b9115a614a829304f209dc0fa81fb0ab208d205ac27904ee4512023c0470bc217742e985e30ad21cbc95d80b5127e2f3496985e10bc6174c2ee893f0fa22f3249fc937174a24f61d38db2816b4aec5eb893d174a2e541498297075a3b3c39e92fb25721e1c5ea8bdb26fa3ab45ef8bd30eb202d40a6493d927e0f8449e493f972a081c1d690c4927b21445ed493587aa41f2388c71107c624d249bc02104d524d63c1922290a309e413b93ac8f1b388c3c184dd09e2139c5df8bb70eb211bc79e8bbd175e0e74880472f88da011a388ce231c3e383213dc13304ee09ec5d28ba70276040c23d8bb68b93) (ReplayFast.packedGroup 6 0x33ec208811514d525b615f819323a6014417c82e704fe17dc4b692d315cd25b60fa8f110a422b9a4abd25324d51f6e02889490fb6064c8e98b8324511f6e17d87db02322512019c27506ae09fc2e58de900651f6e3ed819505f20bec4bb8945040e255a3edc2fb05fa25043ed4967801e485a3edc94905ce0bf44de89cb139226bc4ca86990bce189c93587e10fb61f3c3a68c0b2371255e01880dd022636a24a4c2bf0bee09fa028c45505f60bf42288957128225241b4805105f20bec4ab807d073600c406e8db312b332dc95d8cee92af252402b83691701252615f894903262d624a4c43f08a200c417d82fd12822564977894902fe0d6426a8957185e4e1a4a4c2fd05ce0be4228843f05f625044ac92ef129225b401880dd00a201f44af494992e625f44b8897512ce25244bf87db095e2a524acc2fd05f611444a0896d0062037417c895900a201f44af897692b30afc17d82f901ba00c41cd8451087e25b417e8941053205fc1b6896f01be0b9c4bd83c701fe25624bdc2bf05f60be406e80310736114421f896d05fa250414c817f06da25bc06f82e712f6451c4acc1e712b125ee14c839b057e033c4bd89570d0a173413f497b993637b48868d4e92df020c13f83bd07821734269868512ae26ca4b6c96d05fa00c406e82f905f60afc4b7803b01c925be228897b12dd014615f805101c925ee228897b18fe027c4a0497b88a20e6c02b8051128201f46e78a0519b925be2448dc292db11441cd803105f60bf4067819301be250463f8dc3221a34ba4aec2fb05fa2502244c48914e907264ae81a7039207d24b3c6990d1e2c1a4afc201040633ea4aec1a7242607ea4a4c97d12e225ec2f3926a83830f2c00f403185f2070422382fd05f6271417391310062172c0fcc2bf04fd00c617c81c1032a111c17e82fb138a0b9c15f8501006207e41bb404b804246ca018c2bf03820bf417d8447129211444e282f905ce09d41ab9387006237a44ae804b2769257661b81fa83f30cc40fc4949838206545c041c185f60bf456a84a481bb0be417d82fd25d603748f383d3088e129a06ec2fb05f2252415081c101b90a860108eb083830afc17e82e705f60be40e092eb01fe0ccc4ae40dd85f60a844a282fd05f20704977827505ce0bec4a480dd09b615fa150c27505fa0be40e092ef05ce0bec4a480dd0afe0a8426dc26101390a8617e82f903824bbc26d8275057e4b8c97582e705f6252406e82a106664b7c268815085430bf417c81c125de136c974895f05424e1a4afc61512ae2ee4617811117d1136e17e82f90afe1afc13a82e705f60704977894901ba4bac97184db03820afc4aed3870b9609fa4a1c13d26ed1f061f687c081bb4bac0ca819302fe0d6406e836d01fe4ba44a1494983824bbc17e82f925d60bec1738b81032a064c0bf835906da03fc97493871287183c30a895717d230d44a1894889b70ccc26d850885430cc494b41c185fa0be40e0857f05ce094c8a841c185f20afc0e0819305f603940258eb1013907060e082fd05f215fc17d82e7057e4dec1508ad523ce47c42bf829916e64bac072817f06da03fc4acc95912ba25064d6894092bb31946c48d6d03be25bc4b6869912cd25664a4894312962512150cad505fa0be42bf82bf05320a842d880df06ed252e087810d19fd250e4ac895d01d2250c34c894a92bb266c34c899292b3256434c895e929325244cc80e912b90a8615f82fd05f215fc17d829916e64dec06f8e9923ce0a8413a803123e24b8c2af82e7147a00340288a7f1fea09fc22b92e90ba24a949698945135a35945b44a3d85fa0be42bf82bf05320bec0e08b7326f6037c74c91e7054209d401891f105ce018413f83af087e173c2978a3d0032450a51eca7f1fea4ba44ab8a3d135a369c67c81091b094ba6971896125d2135a0e0c2f90386070417381f496e7065435f837694eb2a1c535848714e902ee31184b3065a02ea16ac32505a92db6259832d24ad1eae3d584f29503210c00f483b9076007a51eca85147a14ec5404b69a2a233ea54ac7e52491299e34c868f152926ee5338a850a7e28f24dac01903f912264da848909162db24dacb69091a2dca4d9cded221e38024d6c105135a26ca4b0c3bd0782135a4abc9b5137625842578956937712c425989ba952f05fc199815094ff05fc9974a7d8d262a5a53dca7b14fa1a3453f53b5844e069c90981fca69300e41f99348a75b1a645475399877e0f2c251537b8d761b724e2c3c327c5100625a8400936b27144da84b512b14dae238839307e6148299bc60f0c221b02997c3332561295e52b853914b94c862b88516a5df184419a9386a5a70cc430981cb270d4ac67fa814c97030afc0724b5980ae0392573cb5915c72b8c29c853d15cd2b8e571853f17013fd67fa80faa54f0f3400e81fc9387123424588f4935b123424589ac928326cc4a18487128126ce4a589b30912270a952c43f072a10b2618c1c318611ce63a78738a52713949a54f45806a037c7a25289a3d63c9a837c4670f5e137c837515b81be00d41d7915aa1130f8c844524587c645962089164a45301bc04e5223824a40ba069c3e327e219bc069427b827a09ea8afc7851e411d260358e230e920224231915e9c4b38948294ecd9d9a414a90fc00f1f1147fe09d8f52a3d70f8c3b2873d1c46)))) (q (q (q (ReplayFast.packedGroup 6 0x29b452a80b113d126b609e91bb08d238724cdd16b237526668dd813d08d23dca4cacd25257636824c9c39d0eca1cf41c5878709ba44924bfc02f1ef525f67c68f5492f713dc8d549759a164aec6b1496f83be3e124b6cf7522f114b601c852d072924de10e8851842649d239dc3a72131164601391790dea38da0edc21d0b21074e020910b07f644340e981db0f06388c0448329017a1cea3e8c3a923351f162a685b325fd02ee24381630d1e02ea3dcc2b90bce49523c7c2b302bb057487644018bd210043c786188e5f1a7c397478d858e3a0a3c0c33515c11d860b5848b0ec24462397c2b302d6444c8dc45dd867a4ce22ebc0bf01a9147e25a832d0802495c3bf87ec88db03dc0a742c18bee0b0413f4279a39239d42c1426b825e47c20fac3e307c232f2072c51d0af9014e02985dd12cd01de2a583ef0f01014e03b80e51762014c9e38b9a81cb01dc1358bed0abe259c2f085d3052609e414b827704ea085428f872f17c603940fa8bcf029a04d44ad8aa5049a06b454c40e592ce08540298bed17360a2414b80e501a227fa135c9670fa21f1203bc967008e004c236826b00ed11b64b380470026014c1358257172109ae02387d112cd095e1d492b680a7259c13c827700a6082c12b40538f72259c2368c250a96162402485e10ba614742eb8b7f0a4a21445d88baf008e1e341d3826b03fe2d6c02992cc90a34b4461247b992ce17744b3885112ce30a402380130f711f164b38013176119ae5d88937181917762368c248ad3112422186ca8a3319bc9f8407790a22ef2024c0770ad2012203bc46d009207fc13c827700ee14640fa8ee70fa22f3c12a8be317da3cc409a8fb1183114663e8804680ef012461285dd008e09dc0ff827506d20c3408f810500ee0c3c35885b50bae467c2e985e10a320a54149828904f20a5c1038bb5175207d4127825515c648222eec2071761095e90b907c80ef0da42ee85d304ee09d4187830d025a19aa024c7c500ee095c5d8820b00ee01243e282571762024c010827904ee485c040425780ee11b461293ab04ad01263e2825700ee01245d8846d27563092024c7c50092175c03b85e10ba60a54144896d1d0614740f4896f04322bf24b7c96d184a01242af85b892db095c03b85b717363d246124883843a07f23e2c2570f1b010c2a587c484af01dc02485e10ba630a402380430abe220c5d180970f1a095c28c8976910701245ed804924e230a23c6c0491852011c03b878d0f731f445de478d808e4084517446b9596220c348869b0d3a2dea0f5c4e3256502d611083ef1f0d01de02485bb00920a5414982350f7101264b680b5184a21441448295009207ac4b685e10ba601dc23581d90a3225a2235cb9722222fda03bc27904ee01dc5cb8bf712ea2f1a03bc289052a07ac0ec85d30bc21464235839b07620de455f80771d76009484b8b9b0f1a468a235d1a515a50126024896d12f611ac4288bc688d709dc13c846b12dd25ee49b802117ea3034902804692df43fc4288bf6809325b449b804912f6157c021896e92f724dc4bd8091008e25be606802f07d21e344b7497b8bc2174c28b820f12ed01264b68bcf008e010c2af804892df07647c3496d92da25bc5d88ba507c61e348df8e0b0f1525d6235917092df1e3475f496d90a2259e5fb92bb178d1f161d387c48bc714e448d40499e5624dc01085e10ba6178c5e58bd30746145c20b841111ee2d3475d804903b22b724aec6f10e4e136420793570ad52526266834101961a142ed842c928b0ca405e87449283009c8b947e386fa14723edce2907091c9e3f183848e4b0dec1df84a7082d171e53c93ad151911fe12e8f9d06ed0dc64e2924286d70cc4128837686af0cc41298376857f0c8c16941e19b2e4ff4672415f866a1a12018c031057e2e6207dc3350d520dda06ec02f259501466b28967198e041c669403195aa00c2019c0c1096204fc39387250f221d3c20d85c705a900c601982fb05f225b415f894101ca25cc01887db01f6334c028894905ce0bf406e89bd0876057c1ab8a85150e2a0c35f8cff0d1a2a249778e9903c226ea1abc0dd137a041c4db8cc701fe3bcc23f837119f212d44e6415f956e28c455c8107198e2ad407f8ef30d7e11fc1b88cff0d1a2aea06ec95b02be2512019c97505f60be44b682bf128203944b980310fb603ec02880dd006625ea07dc2bf128203944b6805105f60bf407d833300660d5c1b5848886af25b417e89ca80670bec17382bf0066003453f40fb857e25044b680e505f60be44b9896f0fb60bf44ae80fb046e272c320835706d72dcc5b5848d15050d5e1ad8cd7022a251207dc2bf00a21f6c4b6896f128203944a4895d01f619041b5835b06ae34da1b5c2fb05f225b415f894101ca25cc3ed805112fe0dac4be8bc1270d25fe5b9841116d525f617c82e70066003c11381f481f70bec17c897305fa25f413f85cb06ae03ea4becccf0822045453740fb85f60be44b982e704ea00cc6f4800d01f626ec4b3c115198125064b682fb05fa06544a0836912da1f6c01880dd05f20bec173897512ce25ee4af8cdc92eb25b417c897692df25b43ed803101ba25bc0ca82f905f60b9c17e897512cf01f44b3808292eb250467d496f92da1f6c01880dd05f20bec15f80e512de25ce010807c92e31afc2e0496f99aa) (ReplayFast.packedGroup 6 0x3a409f457784c21ab417c82e905fe0c040a8807b038e15dc55282610d5a16fa2f5c323216115de0cb8261066a1ab4156857726a21a0c2e686210e4a17aa303c841015e23d22f5c4ad02b2176426d88571046176e0748b4c8bb3205441a80b1107915de1df83c515d5136e05980af1039071e10784da80f70bfc17486ad066a09840c08377051e071c9588a3d0036132c2cb807b0139133e41681cb815a211a0e3c181066a09843568377058e0ab418082ff26a21a0c8db81cb099613342e6872508b50546356833504c2071c0c08377051a05442cf823482a3133c0e38181066a0984356837705860a3c156830105fe0ba417c85770c6e17649a881510202006476d45d984c20cd435681c703020ddc14685d90c6e18d45a184cf05860ba433e81cb10d614ec46145778d0a1a0c26584c7099a166430384ad0aee293458a81690bd515de2cc85770bb605a4563853b1665176e41b8aa48aef166425681ff015a298c52e8a5b106e296434c85970eae369403d8389232e335a267c33504c21ab40e3818106ee0b1c15682ff05d20be458c89451425072e31a863704c21ab49a884cf0aed071e17f82e905f2071c0e585db163225160568a608f57182c4a245db83960bfc17482f90bb617d42f987ab149a02bc58947ab85d202c459845db8d5a1e320e5c2e904c20cd435682ad05f2071c50982ff0bb6278c0e58a028bb717d45ca41cb816628320e3c261066a1ab4156830105fe0ba417c81c70d0a1a0c25685990bb605640cb81cb142214e4505916916d5072e0e5916914ae17ae15c80ad16362c542f3869909161eac30c45db866a1ab413082ad038e1a0c2cc82ff05d20be41bb82c30bd6072e2ed80ad039525160de89448bd7166430342ad832638aa0e3c2e905f2071c15682b91405071e31a86370bb20bfc1748261066a1ab417c81c7032e0ddc14682c31686072c2f5860793fa14ec50845eb815a176e561853b162d072e51c8a5c838f0ba417f830104c20be40e381cb0bb6293453189e314561a6492e87d30db218c401d81e68bb718845b48a03142a17ac34c848b0c8a1f843e7925c838f0c0417f82e904c20cd435682f916b2071c0e5cb1514b602b450741c78c6a18dc31085d90b9a176c30880490c0e2da45088b430396071c77846078c6a18dc2ec8607149a298c4f18a5d145609b434c8b4324ba06d40e58a430f952d66310830105fe0ba417c8b5916e628e629d8a3896e72da45b5c53b13f92da60568b1b0f731a6424587b896b30ba429d8ac6969b02f409f4b438b32445c29b837907e215de1e885770b79290e4a28a42954b165c2bb85c0953316940e585aa952f421c78346c38d8611143634a898a2614cc1be801e88bf030c54b445988b23a6c22f45dd8c2a4d6a2e7c1c30bb911ce1f1923881130224086847318c6173c0898975020a2a241e9866925b2319c5528369042e0c5c8d78fe7152a1b747338c6d153231aa552ca89154a318a544cc63151231a2573c505249d2a2639d801318bd11ce2e78113021a25d45838ae71ad611cc6bf8b43040a1bc437684d90e7a2b4a239cb07021a041408989750b9e2b9c2818be517c60f4c3348a89094e2b8c9dc83c7081e11cc2958b4d1ae514ae1d78529241d11ce33493b9081e140c1e984a7079e0f1c5f28be315c62a245a68d73006a0ebc9078b5d0a563f4c2be85bf23fa11cc3624b4d873e4612239cbdf08e64b6424c836d0cc2141487d8fd5033a2b541884b439ad63bec6bf4b0795762b9e089810d12ea4efc2e74abb92a62aea569c3850ad6103c9e04acb8b321b1255dc10d15752a961d38aca9313084493a45cf823202240868c650b9e35d46bd83a721524d946c245cf823204346bd8105022625d40448c650b9e0e9c4c490191ad926261d38be706de344c9448d848b9f037c1d78d750b9e35b404b83691a26068c7e081988b9f0e6c80c4089811226249d1408995a6262401d8113021a25d40378105004e140c2e78d6b01362b9c6bf8efb040a1ba47118e371b022a949dc863d1dae02240458133043a067c17683011e212b9e281866927162a9620790ae8b9f140c5f28be306d2004c6bf83d30cd2085c96c8ae327164c3c2e7827f15aa2a92571c5412626104c9174ae18aa608449214add8c2a184c1c84ad38232498c4c4c989023204349388d12956f080484f4989875a2624089810d12ea2adc565d2d90cd2140c9c5840f230a44bc1ef82011add2ade4c4810d1c8e2adc55dd2bb1a192ade08682051a2a26ec8f680af22192626089810d12ea04144c483ad1b652a96753819c93130f4c10b866925b23f9c54a83ad256e262254cc50309ca19bc5bd8b7d0d362d0a54ac5b3221126266c58d8d21220f7c9fc45798d32121c4c4456f8ade15e41e843718cd20dc2544c2011ad529fe32f821122fd29d61e683bf04362236537858290d3074411f88691122223c727853b1119195e32586571dd529be32986651dd529b62328641206d16460eb859094d70eb48314a5587aa0212394c0c5254904fe1928e97027e1ca43aa4a3d86660552517c31d2229281608f906c93ff11bc93049cb88223e3c248474b8f2e1d2c87b84929393086475849c588ca3fca1b7c4fd06dd25be102939287470e8c7a841f3840625ba0e0c1f3038126ee1f183a9231126de2a983d707a126ce31382d4935f)) (q (ReplayFast.packedGroup 6 0x15c43c882b103201e4447823f1d1e236240cc3bf0022006c042884502b6059c43088d905d21e44997471187460efc0088379073a350c91285cf87c604bc0918de70e2235e21d1c24906f20e746cd424986f209241d1881b103220dc04885ce906f0de412483a31036206465f481b95e6024467b839d19d9206640c8d3704920de440d80910762079c0ec886e90370e8c95d8cf690330e8c1248095012e31348018cbe874709241bc88371032025c1d19003191d0e8e40d83790492206404b883715e60ec46d9802f0746434465685b311d5206e1248819012e20dc8018c98903320dc1e683cb077e00741e28d37136a206440d810500e21ba47118e271d0e08746ff8ee305ea07da40dc81913ba20dc4da802f07d234dc1e683cb077e00741e2801b103601c482286e90266388c07e8e271d0e360c10e8dff027a3b8c0fb8df909fa0ba40ce481b903230ac616824907960efc1be801b0112046407e8df303062b8a40cc9dd049220dc4da912b13be01bc04d839d020a34dc1e5801b157602cc0578101103a208417382ef00b2207c40d823f1031277e1ce83e9225d277603791ad049126d641b837913274aec6ef48579046215c3e388ce913f0f341df83c505c22c1a41bc3791a864b546a645cf98ba350c0149000849320dc69b83bf002241ec12489b513260e0a124c5cf136a004400b83790492227c7e481d1251635849468d42849326d441b8d371b66227c1e283cd0b660df4008801706f23f240e28248932732fc2e789b5132522361e683bf042e22324c9c37919da0f2c1e291eb13263412124c5a904924b5a2e7c8371a6e277467b801313be014c0968dfd185a0f2c1df85cf1dd6199c83a45cf8796173a4efc9dd19ee37cc08c89df023e1fca4efcdf31b06277467b8119106e34dc1bc8ddf06d20e7c90449dd906e276e69b83bf002241ea4dac37915e6004400b8e8093570de44da483786f220dc4d589b5a31e4c424d5c3bf135633dc0949030935708dc40685c100220de496a8fe119d9227e1bc8af3262120de1bc8953202a377a419cced189a482c684402d800e000c70f8e2300591ee66f492dc8f230a3c748478f998a043c677478188ea013a3abc13314091c8e2a982dd04222e240fd470b803a07ea367c73d0f0e4492328c01b01fa0bd4081463785ba084489945eb828e3bca2e7c3d30ca23e7a016c1350059171620890ae8b87119427091e487ef0f7c1fb4527953239a42d244598b8619d20e6c035039a14ca20dc9b502010b267128eae850b0b242e740c9895e1f9472c9257050a0322198c2c304ba3a62191c68d0c46447a18cc5f30a2d0bce44f869b11390bc62f391150c320a14737424b8d361a5457641bb8bce1a6430c41758662092c1bb415d8d661e320a0c17515ee0504591830702ea2bdc5b28141164605743e6877d16762d5c34f8b670bce0bbc1828b2f14d2122c935417596ca0504591815d0faa1b6c3e5874d16762d5c34f82b302ea2d9c0dd8a6905e22cbc141c31b1cb506ee0b58281047e2b6c0778b5e82eb0c24534816b069e0c6c1798b2e82bb2cec5ab869f16be05740778ada82bb0acc30c8b5f0bce2d9c29d8b6316c2142c776414196ca2d5c59d869f24ba2d9459d8b570376286434f82b30faa1b6c0ba8a6902d605741a78aaf063a0c6c5868b2f1356030c0be91d315b606b40a041758faa1b6c5b281bb14321a7c15981751c220a041a68793155e056418c828282eb2d9415987d50db606ec50c869f046e05d40ac89ab23aa2b6c0d693ff15ed05d6876834f155e0c6418d81750507030c59781bf81ee05320ddc69f056649740b687d30faa1b6436d8281050608dc06a803b03ae079c56d41518a0e1b720a0c1ef15ed01ee06084b10d3e1e3c159875f0f9e1e4403d413f8be62e52075c46f094d01ee20d85c50c3100ce0248611066a071c1b28577078e1ab43c084c90c6e1a0c2cc89fd00f612b417f830107823a9423d819702b2054413082ad05f2282401d809101d604fc0a0803313ea27ec4fb89f30916230c4a5869913f202240598ce513e20e2422489ee806703a446180331436122c50e403381d20c94060867d0c4e00cc5104141940e27b40608756827f02b409f8089015e050407488c3199a13ac6624141954e2a845558a9f0c4e122c3dc8ce515520e242248a9c827f2a8c59480e9017a20da075c3350d5a15dc31b86830b323a243c084ad0992071c0cb815900f605441378261055a0c0417f82f914060c8c5208a4713be289c52588331492291415580bd064a189c09f863101d61c2c3918e590e8a050420e81bb037e4abc7134323866a1ab42bb86370d0616640e3819700f6054413082ad06020bfc17c83231466294c5458a7713ce0aac31385eb14150c8e0a8832305fe1ab42bb878109920cd431b86830b32280c0e3819702b201ec1378261055a0c0417c81bd0a4e276c4f589e501821b3c13083350d5a0ab417f82f913c215dc3c084c9038e065c154845913b9276e4ed8a510f560ad451b8459a2d211623d5c7ab14171c2c31849db817a0aac3d5901e8a4f28b44ed8a29017e149a504c261041e026a501c60b0c1a29c24fed05707311b3e367874f06a10a1e30682870efe10724f1c1df1f49251627084df1b05230e0448cc690d7022408d475793da1d5c50448378c4e04fa3abc6270cfb) (ReplayFast.packedGroup 6 0x7b60fc813913da111436e845313ed062e1bc918e82f70df41bc8a028273092434d8345108e173c5038a130272231c31c8e8902f622445048a43101d05ee1e6801d24dd04e60bd8249068a1a6c1e6801d059e189c47a8a0502720a9c459830503f504e61248225140e09bc1a28a130c16218c18f813924b6130c48280c105a61d4419f874682730894503818b04de218c18f83450b9e0df41bc82f3101e290c448823b057e1d443a9874f03da1d741a58139036a06f429b898082731d1c09c8222844b281c0c58863063e284c1a285cf0b1216642cf898105e606f44078a43112208ec15f8739044923d6137834504921a6c5038a130c1605ec431831f0b9e0ac405e88f50e8e252619f85990b3e26040de82f2867f06d412485cf06fa0de429b8981037a06e4179886d067e093c11a460b8492173c1be83790c1618344c089050b3214dc26182990d0d23d6124869b02f6218c18f87511cb505ee1248a13140e0d142e7869b06f20d040bd8a0f1456131c4a491170b3e231c482898116de0bcc584826f037a23d41248a071426131c1a092c691eb20b415880bf0e8e1d4472e4447868249e20fcc8f50dba092434d8345088e12a447e80af140a07e4300891a89530dec3018416888f04141248a071426296c1e583bf06fa0dec25486031cbe231c28184f5088e20b40b3897501d2053c43148f5820a092434e8a7514d2136c22988ab016623d253ac69b068a281c45980ad0166281422388fc89b7136c45380ad104529c647d80b3116129a62228a32949b293446c49df93be18b2531c0b311fd29861e583bf094e11142544a5194a23c6a52ec447103d296e1e5801b020228ac07e4a1394261a6c34a893294b302bc4164a5786fa4aaa529c90f0d3e24a2528ca51122a1a544884a518d3e1a5c4984a4d925a1a5c4874a4b8162114c4154a4992121a7c48d4a47867e167c8d44a458616007440d4a4380f2096c04e45f58bea105a18cc37d063129061be8516947324a4496868d125528de349892894670f2c2fa8724945b21244238699108128ae2638e6693f70df41bc89fa930f261c4054a2984c217021b5c249079a00740fb81fb06d6167c17682c71441289e1e6801d042207ea510ca21144e24543468912944f1a4c34c8932944324bc498868f1221287617381fa8bb7216c42088bf0bb6209a50dc23503ed28661be83790b36383a445c88b035a22b2503ca07125e1a7c48949eb879a0efc1be89eb0af9285622188fa942724c4348892e94230d0472b4a0f8492281c34d8691236e24c2506c24911ba236c346869911be46dc4694a0b90f20b0c46c4a09831e203a503c69b0d3a2442502c82d0d36207a501c8e9038a21ba4fdc5990a5d27e61be8379122e071443a462d8c2218b477545e38bc6239a4fbc8ad13eb23dc058882893e714ec29e88ec93e30de402c83b093df23b4477868d11e10bce179889490db21b443e4987930e1fda4f6c37d13d717cc28e49e788aa01724f2c929124214ec43c49df8512174c7414981930224924edd07300b926d647689938a7623a2436c86d0d3621ea4c0c9230d36235a44fc8cd11da1a6c4774833925a24a434a88d88b9f24ac494869b11b1162e487892b0d3224a2124c2490b9e162c62689b521a233da2c5c37904922bcc2c58833113e0de41248af311d520ce44f837904922bcc41989b506fa26042d9852f11d214946ff90d1195926066fe90d1195520ce124837910662bcc79b489f86f209241d84833913e276c00e8f1f0b9e09241bc8832913f26d412485cf1a6e227c7bb8c4c913f09241bc8af3213234da2c5d0191a6d019e0338ebe84930de412483a39326350a124c2490b9e162c02383cb077e0df41bd898119ae2fcc1d18dab245e3c8c082889f1cf612a21d1c58b0b9e09244c08cd707463fa24c0c2490b9e27944ef898119fd277e2c589e5073a0f748af85cf1782092402383bf06fa006c38b87670702103c82689df1a0a3acc66649e58b1601a49bf458b8b9e33dc1248da51a9a411c6c1802f07d20f2c00d81130b1641124f0c01d0022005c00d88069303335c4c08cf693b7173c4ed8cf706f24b5467649df877e0df41bd922f253127769b8905502c63eaa4edc1ff07960efc1be837b06f2276c60a8c171a86377c1f189dd1bce48bc4ef8ea109ba3a124efc37913b60e9c6ef49dd86f2276c6a18ddf13ba07fc03986eb211119461e5865093bb09241bc8d9b13b707fc80949878a76203a447c3cb078a4cb241bc83710b605b442945cf841e0de42e78ddf1a9a00bc1f482491b4a0efc00880852366048c6f9905b1b05206e17b81fa8e231d943b7873d1c461b9c3c38f4b207a058c8e345cf8b9e34dc38883bf003a00441bc881b012608548d98085020a2bcc7c48987256e381a41bc16302c2234a385c3cd0e15206e2e789da8e230924694824906f2366c01783a30b9e34dc1e6801d041607dc10e910a8b9f09242e783a3103609242e783791b360f7400e8f210f06388c694802f126e469a2e7c711046e173c2e04819877e004404082ff00fd173e0088379205e4b542e78d428e230924023801106f21c4440c8bc314ea305c4c08c3290330924694824906f2366c1ee83a3079a0f1479087831c46492c7438db68e23092438888191037443c6da48198e2223ac11b8249079a0074406809f00b2))) (q (q (ReplayFast.packedGroup 6 0xd2e27a85d4867f0934618415d8be20572198c3f30a590c9619a935e80ff18f403f431f849e291a179c00f1fc10b9e9d8922c858b2674781425d8786426a112c3d31fcd07e61f090c8839f0e9c9a741cb874e4e3a0b7c10702dd071e1018736820701fc09c88dd018224cc11b8053020624aa0bfc37d06f207120adc07f1021040e19a8611003a005c1bc826104a609742cc81cf0206463c1d888ee8207004400b89da80ff071c124817f02b6162c510810300fe0f3400e81cb06d60cec0fd41cb849205fc0ad801d0022005c00d880f0d32201a0e3c103049205fc0ad858b00fe0f2c1df801b05fe071c51684a710320ba40bac10100a1056e0ba8451020603040fc883102b60b9c17588b7015a212a0adc0c100fe040c0ad81f910621c2c09982ff05d2194442580e91195056e0ba815b020601fc008801706f20c7c16283310396296c11282eb254d0b160ad81030182219c162833312e2030403f801105e640bc04e8812863f056c081807f018207e44338333058a1e440a642f38182040c03f8377058621fc146817f12620f341df837905fe1614734853b124d0b16130881283f305d40ad810300fe004400b83790662072c0fc8225254d072e13081ca82b705d4081807f018224b416288b105ce0bec462884514b6114441580e910c2131c8a940e982b603a44ba42c582ea0b14228882a858b0b140ba42d5816223ea162c0b11429088e1e6801d055105d60bf822302ea24a2154c25903ed05d611188eb02ea14fc43c4175820601fc09c88eb058a0aa41e6801d02ea359a162c103018224b419a807f02720ddc154c53f1415088e0bf810300fe0304124837d06f2088c19881c5126227bc29c8926844705fc11189fb055221ec437853910ed0aa64fd89b513f614fc29e8922844b3a64146859f257d088e0bf80c1049224c44f7853f10fd0656445887482ff065403f8103058e030449680fb0c1e08dc029888d02fd072e02e83b0832b040c163819513da030448f4195820601fc1ab83cd003a359c74c4103827207b409c88db0492030446f81951146173c34c88d30396040c44f41e1827a25d20e5c4510886061440f41bd80220de40f0902f2299065609c80c111be065430088d4832b184413a8eeb25c22352081c9fb044501fe09c807f020607b20c2c0b1119d040e03f8103032211140ca86dd030a207441a80af114d061626d883d01622052081c103030a0da410885c0830b061403f418986f617d20c2c9ed01820f3400e81fb03f2247a081c103079a0efc2c1807f02ff0c6448c410380fe0bfc17c8a3314e2211203fc24901fa040c0c2807f0d3203040bf89e0830b09840cb858a820703f4124807f0d32030409c837d0b9e237c4698103141a111c2d985cd0a2e2352081c13900fe092434c88d30206030409c818911bd03f6124807f0d32030409c80fd11be234c0c2818989fa399a0c2c24900fe1a6409c80fd11a606140c187fe830b04e407e824900fe1a64469810382b2040c0c787fe8207006c1e581030272214c45c862704921a64469883905aa03a43a887550e4221ac24688cf14ba0c9413780c10272237c12485cf129246c207ec24900fe1a640ac80c1003a004400b801b01fa04140bf8a210b16201c19a8181055a216c41381f9117e09bc31383251366176c3a884ad23624d4488b859f121606f444d417f84921a6407e8159030a065c0ca880d0fea204c3f8817f03f21ff20bfc0bd066a20341378627064a0b5433e8751095a46c49a891170b3e202c0de87f881fb03f40c881970fe503f600e8011002e006c420818d100d01fe09c83cd003a236c03f82f9143901fe09c88db11660aa403f81cb105901fe124858b122204e446d80c112620f2c1df80110036064c0bf818910c603f442384a700fe122c0fc88c701d2230a0fcc3cd003a18e41748e8903ed072e407818d0395030609c82490cda07e45108a39044a1a3446d82f301820aa60cb880e81830924346831f01820cbc459837705d60b1426740c184921a3445986230c120f341e5801d0036231c193831f0e160bfc4238101018221ec161835703f9030613682a9069622740db833f06ee0ccc43182d501d21d444ba874702b602cc060882d11fa10d4482434b86ae0cfe16280ad10590bce0fc81390492089434688db0cda28e451083cd003a0aec179835705ce07f218fc261101d0bce124868d0796006c0ac8185032a064443180fd105a211c05e82f305ce231a179c62305aa03a433e8755096a1c84482886b091a10bc47e42bf815e212214cc8ff015e20ba112c13911ba09240fc866d1472288414c8225057d0a6614c892503f224bc29d887c857f04e446e824903f219b451c82c304ba079214cc1f902722374124866d147228841be83790a6608964088299051a09840cb837683f319b40fc82bf04ea089215fc249057e0bcc22288fb149622c2179c92b0d1e243a15fc9ed123a27b402481f90cda09243478909044a114c4f688ad088a27d2112c60f079a0f2c2fb8eeb05ce18ea0fcc13903db27b446a4139849204e43368691142627b448e4139827207b44978249068a07e444f82250a7e21b2112c92f0492227c1be8379038a088e29c898083f304e40f6892f04920d142e7893313f6260429d886d13e220420f6c9ed123a04e60fc813904921a740f689ed1211) (ReplayFast.packedGroup 6 0x30c0f7d1d310de08fc11e8885112e07bc14188ba84df118447288ed119a1a7c12486a311de179c41082b90faa1b6c0b682b306fa0dec1a7831b1176397c2ff88e680f7012446688e506fa23c434b8249018a23b4362807b08c217ec2ee80f78cae145c473407b91ca23c434b824900b60f2c1be801d00220dec00b83c5003609bc47080f7086a20ec26888e302d612bc03d88551d8205f45f8426f85660c8434b801d0022005c00d91b90e5e1f2c41d82f71b9622ea062c69704921ac447780c50fde1b6c3f4877d0c46385c47082a9223205b413742a9856209be2268820818b496422384ad095e215418f88e28063028402d8031018a09bc19a86a5055a23ac024862d0bf617c4230426f8062028447288f111d61adc124869302ba23b2128c05b077e0044181830106da088e042809c818b031402d417b84a20aa2062c251018900c6477807f00621ab447540c58446016a018c8ef00fe0284018886f02f60314474417b82f623bc03f826f11e2239447184af11de188c03f868b11da1b0415b8a190376225c3e5832b231905ee47788f10c4601fc34588e502f623a413788ed0d820adc50c81bb112e1f2c19587e50cea111c256831f10a909be35d806082f723bc03f80c593e61aec475403191de23c4311807f0d16028447281d1058623ac02486bb02f623b42f3826f00621f2c3f2860b088e225c32488548063497415c88a510420314018426f91da01fc34588e3095e09bc3f587cf24ba178c07788a484df188c03f868b00b6182c13791db112e21542c4833e81430284475432780a608dc1bb426f865a12d492b40a18ce621bc05088ed056e09bc34586bf0d6a1aac46688ef11e20c842f386190faa1b6c4738747069909be03f88ef0db2239a050c86f00b601241be801106f6005c30786b908a610e403f882100c6238c47782b5017e18342f8862d0bca23c43108633117609bc19380a1119a1d3c12a8897036e4c8c70a474f80fe23bc307804914de1702050c05b077e0044130819701420c0c18080848ce719cc47686b91e8e01fc477467383a205ec30b867300fe23bc36c85e28ce707440bd805b0d161afc35a86ab119a23bc47882b30bce188c19086190f961f543f286db24b219cc3058589112e0cfc42a84b511c610ec5c788208e8f1b64477807f0d7e233411e88971432264a36cc5f90db117a607b925d0c3217a445347399122224c443884f11121cde15984008db30df4990465194a623622eac3cd148915e6185881a893b234425788de80bb017443f445f86f6105a21fca37121d0c8e2f8862c82b70e8464940f78bf60dec24e841681930df41bd89e51232184c03085f91cc101861be83790ca214ba02dc80d00b60df4776880880bb1b64259884c80b7016c3fb880d00b626ac008801700ba0184228845502b6032436289fb130d032602d8011002e26ac02e8061087e036c22a84511022056c345880d0d5a00c402f87370baa0f2c1e284d1056e18643e587cd0e9a1df407b85791152032445b40f787960f142688903122a147c42d845f01ce448419188bf01ee21022bcc0b30af21ce445e82eb107d1ce672c92690192219c465884b01ee117a39bc05b0022005c4d5805d00c2112c4014721923614ec48b46d9895a12bc18f88728d0736e42928dc88cfb0bfc33e45d58baa203a33ec3cd077e160c28d4651879a004400b83c500360de454c8a890b49175602d85d48bdf0df41bd827527f5061640f818511450b5641582d51161176e30087e280b7203402d8810863f0dec1bc80cb08590ae615c8618850b0ae415888da80bf17bc2f388b280b701fc345801d0022005c00d831f0cda1a0c02f805b02b2141c3628449087a201c4018805095e0a122c6c07f0d16234c4678285890e03243d484f280b7017c02d8683063e19b403f83cb077e00740088017078a006c14286c5100e1944224843d0942200c40284d1090e12bc6d34285863e1a0c3ff832100be016c3f8807f0d16176c1e683bf0d72110c407880324ce02bc3e587f301621f943fd911d060a03bc2c485850b75017e18f837d06f20714024866d079a004400b83c506f2202c40089ab00be19f436c82850b5e1fe42c681ca8db3202c336837b002e0f141bc87f5111e1ca44028389096a0e9c6ec467d8c1e19f2341c07f06fa0de40e286bb0db21a0a385c5e313f11b6603f86bf0d760b0c18f86230d160df41bc81c500920074008801700360ec402d803b1016203c40387f1057206ec3e587d30fca1b64223860b0fea1fe43248805095e175c92481690ffa0bac3f9460b8b1a449a18fc07f0c1601fc1be8379038a0c7c40986a70d561944341805b86f2016a328c01d0022005c00d865080b7016c1d8431f902601fc353831f101e1ffc51787f88d07202c400867d8a72203a328c7ff100e05b43f8463791b60a0c463460b8d5a204a2fbc13906f60de4065842d09f64cca09cc13900fe2372060c07f018224ca2fac5cd0d05176e2ed880d079a00749ef45db8bb6203c2eac9ab0022005c2ea45db902201fc406861706fa0de42da852f130d17564f380608b9f12c4483459d86360d3229bc3cf0b3900b6084802c8a5b154c31b40c98d1e0322295c12d15cd133e0bb846c898f085c92344c389ee27fa246c03526d5111e3478b6c86d70fcc29542c787aa2eda07dc2c701f5)) (q (ReplayFast.packedGroup 6 0x92403d804900a60a245f6834911b101ee0c5824900aa02cc2f8807b0c1e016c1e5837d00220dec00b801b0bca18b431981010caa0c640b58919061a187c12d809f00c6114c061416b877e0044180808502d5062e0c581ed8abe09241e5801100a60a240218bed25e62f8c1a48839021240bc5d8418b80aa02cc07bc60f14dd02ce02a860f00b603dc05980c1027203ec1448261111902ce03d80550c36183c1df837d06f200c4709931d08be27b405940f780f601543078031077e0df41bc80f71c26186c98e851708be02ce42188f7016622b2028c3cd077e0f14170805081ef015403f83191239030e0f689090d2e247a03dc2c100ab0df403d82a901ee017c776805480bf16dc28d405580aa03dc154868b00f6017c018805b079a0efc1be801d0022005c1bc831b01860c740c5857322fe018c297851d0bfe0c9c36284fb08760adc86981f6856f0c1415b8739035a27cc45743278022005c03180db00b60f2c1bd83c506f21afc22b87d709ae0ccc04e814d0647048c81741bf85d206fa061c05b0a0e1b140c9818d01850c7628d807a8637176c03d4055806201ec1bc82a900b6463c02a837b0636117423084fb085a0a3c998431b8bfe1f8a182c30510e10ade46d88cf11a2237c15b8852860b21ec439887f109a0ade5628400855b21c4467823d113103de01880f712510aa602f807b018217e43f1428985120a4c19342a79096211c34a8838850708848144281887e24b2137c6510d92092203dc07b006107160e289150b9e219a0e2c1c510b612bc42c41c5896612d448141bf85d60212076c0ed0e6506f60c58030837706ec1d0839d192906ee64583a91bb505f648e88d5123620a442182b302ce0bc20b5c0511085017e02f803101ee017c49440f786fa0de429f853910f2071449040e98d5e01fc02d8197066a096417f82e9055a1e444248a5b119220bc074914510c9030e23080a187960a0202fc0310092017c356807f014227ec06289250a7224ba050c05f0d5a01fc48e805b00be00cc1e6801d223607da02fc0490062017c3558139018a01ee137891a80bf01ec02481bb037e092435180c302fa017c07b816b0142210445581bd13860f2c48482818bfe1c920ded25d01661f343be81bc814300c402481bb037e030c03d817d01ee05ac15983cb04921a8c050848b090e20f41548724814302843e6877d00be092435180490c220df41bd86450c8e1884312855f0bca0594207851b0c0905ae02481bf04921a8c02f8911108e22cc0b5848b054e0a041a7831d26ba2272140c75d0efa02cc0dec6450c8e18940b240f78c2203dc0de891b00920df41bd85ff25c217920dec07b02fa017c02481bb037e0acc30c80f700f605f402f8049037606fc308837d06f61f343be82810bfe179431086450906105a0b2c3850ed24c6207bc07b02fa017c0188049037606fc12486a306fa0dec0de80f70c0a242448d8b1f1cbe121c0508957118103de06181bb02fa06f40188049037e08dc02d80f70fc21f3c0b280b124ba20b40c3851b23aa15cc434887a82cb22ac45982b3014103de0188049037606fc03d81bd13f603dc0b2864681ef121c07b8910837b00c447e89fb0a7223e20bec17d123600c4137817d80f600c402481bb037e0924351861107960efc4fd85ef0c4219dc31c8283094e05f415985e701ee02843e6877d1c2e191424584a9107905f600d83cb0202244442388c702d6122c18d817d105a0a1415b417d9246211c02d837b002e0f141bc8729120a0e240de8de102fa12c44314283837601ec061828301de0c1443d823f11210ade1a7875b0e9a18da141c6110bde188402481bf0566179c30c87cd0efa190c2af8a5680f700c402481bb037e0924351807b125d06ee0dd8030818700c406181bb91b627ec29c88d682cb157c28d40c3806206ec061816d02ca20b44fd89230062016c1bc918f00aa14f443d4165809206fc124828302c90aa62ff826e850700c41be8379050239442db839f074e36e2140c03104df14fc3854165806201240df80c302ca092435189fb08ae17dc29c885e837f281c31685f91491030e01880c3037724444fd80f78a72242a062c5f90c59030e02480c3140e1a7c31685f91235030e12486a301860acc14282a7125e20b445980c5118e189c140875d0efa385c56a88fc818b184431c85ef1235030e14080310ebe1f3c05089fb1246016c1bc853d073e0e9c43d825f1b71028612486a3037601ee29c89fb124900c605088e500622334475807b018a23b434f82b3049203dc13786a311de030c140875f0f9e06ea061c8ef119a23b4159869f003a004400b801b02b205ac0b2883b10aa0d0406181bb0faa1b6c2ce81bf117503de46688e5018a23b434f824905660074008801700361b1407b816b10760c2417b88a50bd222ec738879281ef23c419088e511da1a7c12482b300920df41a9875f0f9e46e447085fb0506185407b42838eb61f943af87cf11da238c25784590c31031646681ef018a23c20f7c049050501ee47580490062028403d81ef05071a9c191813883df028401888eb00f6233447288ed0d3e0acc12486a311de09bc0dd87cb0faa1d3436d828303de43b442a41ef8142239401888cd11d601ec476869f04921a8c477826f056606ec3e5874d0186016c0be81ee8507016c0ac816510aa) (ReplayFast.packedGroup 6 0xf2c01883bf094e00441bc807b00fe028435d805500c20f2c35683c500a210c42688de125aa37b2008c06100f600740088017003624242458a808143246402880a100620bfc1e683bf06fa160c72840a180a2018401880a11231021601880b280f700c4028807b123a0dec7cd407b80a200c41be84150a3a2472030c051088a110c02a405d88b64c0c18f405180ba014401880610d5e01fc03d892a80c3014402e8061010a1ab428d8918810b0cd4018824900f6162c07d878d020617d203dca2900b5018602e803106da0da403f85c112550176028803100b60f2c030805d00f615dc4f5803100a20f2c02d806100ba01ec2bb81970b160db4124407b80b606340c983bf032e01841e685830b0a1ab409f824901fa0a64516406180b60f341df826104b2160a02ec05100620f341df80fb00aa06e402e821300c2160a02ec05101f600c402e80618d5a27ec03f887d125e14ec492405d80a200c41e683cb077e15f42c180e909420f2c00d867d05d205d442240518062016c06080510d7a1afc02a89f100c22792028c0310166016c1bc805100ae0ec2028c03100a200c41e5807b169e016c06086c104c201241e680851dd618ec02d805d0139021602d803101820efc03d86c104c2004404282fb05f2088a042c03100f60304360805b04c20274018860500ba289c28d407b8062030430d803101821aec4f58a41123101761df8011037d01461b680c080631754018404792121c8402e4031818a01ec02d83cd003a0324018826f02f6031403d80c9006209bc12880508063014406480c3018a00c402d83cb00361acc0428277052e0a4c02992f317da011c5f18237013e015c5e792b101ee211409a8169102d0216028860f06fa0dec76040518192030c062807b00620f2c1df801104920a04526860f0be20c041448eeb08920214251805110890326064807b00b60f141bc804901da17c4358816b1d0616e42e0828d04aa155a076c0c3018a01ec02d83bf002203b41248a510602098411140ed80920df41bd80ed1d8103de420882702ce234a076c0c5018601ec1e583c51da20a74151861506f205540e28c2325aa3042064c65f01da00c406481b90aea15c4062807b0492294417e819481db00c406481b90aea15c435886dd0329032606180c90cbe07b407b40c9818a01ec140865f0491030e1bc803100b6030c04883b08187031401880c32732112402d80c3018a032404b807b07960efc076852b049103b634582810cd21702064c1890061030e062807b0062016c06182490192064c22a8a50819300c41bc83b1018a00c403d80c3019204040ce824900b6016404b815d01da0a042e0845f169e29ba080c24900b60f2c1e2801b0302293452880491d0605ac21e828f051618cc268810102ad0326061805b018a01ec12485f10502294413086650b81030e32d80c3018a00c402d818900ae01241be837b1d82117c5a740c38062032432f80c28193016c1bc80970761030e018805b0136016403d806106fa27942f880c2818b03240c3803100f6062c0bf82fd0bfa09d41be837b058209fc4198291018905fe228844305fa1ad42278249054e05fc0de869514b106f60578830837327c402d418b8192061c018845108860bf440f8839015e233a0c3c309019300c41bc83b10062016c02c818708a201ec2278443086e03b4181818b114622dc06488b2831709b40c587cb037202c4418882d103e032634a82490d6a03220dcc9011046233c43888f302fe18241908285017e09243a286b50372018447c418b837a02c4418882d0316207a0dec8fd02fe49720c5c69524b9061e0188451030e110c2ec418986f20ec20c3c0310886136a0bfc90111fa1a54467416b8c1e17c477540c59d82092203dc05b079a007403d86a3223607dc2ba8e6c80f700c402d89f100f603b4062891881db004400b801b06f20a540248a8913c901ee2f886a113bd00c61bc803100aa17c403d8e130c5901ee0188379231e03b402a8011002e01ec03182cb00aa17c43078eeb0c9e3a0a03dc0df00f503b603d803106f2014c07680df046e012414a8293079a004400b83c500c605fc2d285c881670154160805b02d601ec0598139037a01540088017030e018c165817f031e05dc04b803b0d1627b40f281c3031220a43e3885c8313207c451889511ae234c429826d05561eaa0b5c055058201ec0de80df00aa29840c489ed09b6210a059c07b06da01ec02d818d032e015403f86dd1092015445a8a3314c501ee02a805b00f601fc05980c1027203ec130892a816701542f880b300f6004400b861f00c606f2059c07b00aa05ac059818b0af615d448c418b80b6030409c825901f502ce0b58055079a0efc05985f10be616120adc15b073a0ea4644415b82b637620b5c07b00aa05ac0c581390be202ca0c5c05500fe183c1be837b0512179418c85f1123905ae2e680b380aa0b34741807b80aa27b41bc803100aa384c30780b30cae0df41bd861b0bca01ec1e683cb077e16142be86a705ea18ea059c05506fa186c28b80b30d4e2462059c37d00aa186c28b861d00f6016c1e683c50166062c04e85bb00f205ac0bf8c010b5d05ae0b580548317015402d825b04be05ae160819481670df402a861b018501ee02a860f00620df41bc80b30be201ec3588e130cae030e28b891880f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15545714309a572316a182d2b91a690bfe2a9924285f70b3c8a842f189da0572170c21d27410b567f0809f057f04a481742b98aa6084c7bd42b7876225920b4c02f02d10ace1b4916c8563047476c42af9c46069449b8e26855b04d40ee8fa48553027c0f3914f12c90a9e0489202854711ec7d7429985460a740a68ed4852b11d414a42978aa608449e84295824e14b2144c4f1137d0a161ea82818ab2062a13bc20f0095006e1ea801a84eb00845e14273a1d21282138c663171908c678881fb046608c483993c484df024c10a812312e509b61fa917d1da1097e00690be84b70fd40c983f522f638e40be42598c7a4a02036c06d218506261fa818884a30e9c7f44249841a2c7211ec2df03f5088e1fa819483df04cc10e8f60802300442b741ed80222a5a0e9c0111f51071600889b6837f004482041bd802213020dcc011201106d60088e3c832b00447704193802218ba0c5c011220506260089086830f00448084185802238d20bfc0110b2d05f600883d0803f004400f417b9b6236aa0bac011132d05b68a0837e82d706947c44169a2d63f920b3c5b51759058698e8a170c9a39ec251415da5aa4aec68e4139873a4dca081c3a7225d0406208849081fb3e8c7af40fb88ca137c24940f7842a487c8d940ed842a46ca074c4f50715035623790ea819b433c87e40c9804e0f8c0e940c58c963f72061d3691e75030613882730d9902ee30182bd04fd02ce32e8fc503fe2632050c13d07da0444822408588ce1f7a03fc3a726cd0186348869513a9017e86381f880bb004419d89971ccd016e044807480ab2b2c3654051806a0fcc1d78392808f0b7408f92ed03f900c680681f6803b0db4365401b825e293a00bc13100f20c3a008c011003a2462008c031008e004422480b28023007447b801100a2005c00d805b006204e402380490c1e02cc30d8eeb0c4207bc21e868b057e17b402a88d1120e20fc158876080b705a40b6883880ab006c02480470c1e00c4008813901660de430d8eeb0c420ec401d843d00a21ae40f7868b00aa237c24e858c80ab0ac42eb870d0efa385a00dc031002204e402386b9002e181c028401780620f341e58011008e07bc024860f027202cc30d8eeb0c761ae41e2843d09a21a2c030801700b6245448989030a3e216a00bc031002204e41be8379008e07bc35c8051079602cc1e2843d09a20f34024860f0c363bac31d8061002e006c29785b50a6606d489681c500ba0154345890110e2233c47982ad1132182415780bf17fe2b3202dc031002204e41be8379008e07bc35c805107960efc25080b3078a10f426883cd0092183c30d8eeb0c76018400b801b0a5e16d42c4912d038a017431080550d16016c33888df126621fc4508487047a373202dc7ed0f5a1044279401b90be249449388f90176242a00bc031008e004409c81ef07960efc1e680490c1e186c775863b003a005c17a8584802f016c1bc803101660ec402e801b002e011c21e8051019e004409c86b9079607bc1e284d1079a0124307861b1dd618ec03080cd038a01fc04b85230c3a017c2dd407f8a4600c40088139008e1ae41e581ef078a02cc1bc843d09a218743078049079a36642928daf00bf46842d7405d80620f341e58011008e07bc024860f027202cc30d8eeb0c761ae41e2843d09a201440ac846d106d01560dc808480a300c4023801d016611544144047803a016c1bc80550762015c4148011003a235402a81b9008e004401881390d8a27ec00e805102da2422028c011050a01541bc83b10076017402f801d00a1017e018801102721a2c178405d803a00c448e40518e4221ea023c05500b60de41d88057003a20a402a8443003a23dc02a837900b60ec402b80af0062004409c803b003a1a2c208817d00b601541bc83b10076015c018801102721aac22184370a02011c28384fb09ba0e6c0a78e4502460142023c01d00ba21740088285006204e434580bd00be058406a87130faa011c47e892f1262147c48240478062004409c868b24ce011c47f405f8062004409c868b119e234446e851f11bd0176018801102721a2c411882d103e20c44128737102d0076018801102720df44f6851d00aa17fc300801d0d96114416a401d93da01541cd837d0a3a18042ff851b0062004409c805b06f2017c0dc85b10ae60ec49068057003a1d8c18783171faa1b1421b818500c247cc02e4061899e016a02ec031002204e43458379060a1ce411f8683035a22ba00ec37d0a3a180401880110a3615cc18b801d13da015402d83790062004409c851b0b620df428e85ff0762015c27d86c500ba00ec2b983cb077e417c02f839b079a01fc0fd82cf023e018203fc9ed00aa0e6c02d8031002204e428d837d0a3a17fc1bc83b100ae13ec30086c500ba15cc2d883cb077e417c02f830f059e027401d812300c30de4030807b00fe37c46eb90a51b8501fe018801102721a2c208885680f734444be8d4480c30de48f983e107ba0f8c6a04051a69633ba023c031002204e434585e705721864159881e80230df402880110bfe1472008c07b00fe028435d805500b6004417d818d0372290c0ca401180f601fc05086bb00aa0144218806103721ab41b68011038a011c03083cb00f601fc05086ad078a1aec02a805106f210c4268837d0a660a7c51e401180c2) (ReplayFast.packedGroup 6 0x40bc007918f18a6353421e88511c6608742cf86e50cd21d0c36a8044810f00a40e68275086d00a60e692d5010e336c014815f0393084c09283d3010608c404f4029a5aa021c2a683d3039a336c0c58dc5005e35ac7f286f70df21c5c37180291e563acc6c7408787a6073496a8387010e06fc15481e7087a08c404f81c88553057c01792d519e20e7c1188cd120a61bdc3b3837f081e0f42118c5031e29057e0109222810f0f4c2a6818b25aa0aa421e81e702be053c04f894f03c2021a0afc2a9005e01ac0e692d502be324c6be8cf11c62028c37086df055e00220afc3870552140c96a843d03ce0f4c0e6854d0462463c1d88ad1056e07fc58e866924864f444e084a725c210541e3851d0a160bac56085af0476057c56442eb805e0fa410e8e8901162b6c18f86f8856f0e1c96a82b7087a079c109918f07622af215bd2d51886331471882ad8dea46ea154c3d30a9a062c0e692d5055209d467842a9870e4b540e6802f0552053c2a681e1055a07fc58e92430096334404e8cf703b20d244a7844712a90ab61c392d5039a00bc15481e1029e09d404e821112a10aa62818f2b19e233147f293150dee1d9c1bf824b881e2702122c21b248508ce10982fe846304140958c43133233120f0c13b03c1073680a81cc82d302240b441cd839a4b5400b8f270eca388c96c82951b8a34b46b5802f1fc9073696a904b1b1d07268c782b682ff12c48e140ff823e14b207ec4e119ed007e2a6821105ba08c200bd2d5003e005c64890031a89005e00f92d5002e370c2c38cef1a8a16cc2a68387073e03f41be8d9c81fb00bc96a8eaf05921ba48058dec80534b54014408787d24b546498d7d1b3e0e94156401fa0ba021c00f838701fa463c07f817f038304a4816417f8b66153496a8fdb08861dbc1fa817f0dce38c4637417fa126429c64940ff842e16cc2a692d50822110c1de83f5259e131c678863d0b8633da07ec5b3005e153496a8587073e3f6c20884430eca1dac1e383f51c461dc47208cf11c4e42d48e1838d08ca38847f284b1043a04cc2918cd1198a44f42d38f63020a399c07f4087802e4b540438c7d2006007a055c13501f9021e96a8017003e00bc1f4855f20ba114401082bf0646363c82d8d6a80af3b2468840299c6231f200fc55f20ba00a200bc01f046e005c80a8434802f005c1cf81d907ae08dc2a683870436160488485f90a3a143c0fd82f705420ec47634017803e08dc96a838700ae0e7c00b83b119220aa471886df1c460afc713800f126d015e00f854d00ae08dc96a843d070e463c1d881e712ca027c10d82bf001e3b9c42881fb043a0b3c71386f90dc638cc4be8c6280af007c1cf8016803f0e7c2af90190051005e00b801f0b6200841eb854d04360afc191902f0b0a041417b86531e221424024802125aa08742d08e2702fa1bf404384810daa1014204840b03b208cc0e4907308b6185c2a3401f802e00841eb854d07ea05f423b8189037e16c402492d504360afc8178585020a199417b80870bca3c441c385350a29005e1eb854d002e007c2d0817d00420c8c018d2e10899007e00b805707ae00842b9808101220a842d88e6b0092153422a850925aa454493a8031252e0bac0d385cb0bfe41cc230845b00b210640ec91c308d6007c3b94045848a151c1a2869b0d3e2d045be401f8ece05fa00bc3d7004215cc0408091054216c402b854d07ea06fc0be8477070e007c2d7821d1c4e1bf437c86d50eea470c20c80170c2e07642a3401f8a2639a428581cd003e0a7c05540179f3639ac96a821d1c4e1bdc37e87670e861b540bf824b08ba038c06d804506ae2e6405581c1002d092e02c81d9048a092c2a3417f9eb637ca043cbe518362fbc6168b0b09de0d2410e808680af015c2cf821307ae1534150858505ee3c4202bc3d70b3e16c401085730102024402b8e671e21015e2a685b108a605fc2b9859f08ee132402b84551f36115a02bc0571f36116c22ac5f30061114e0de850888a310d4014430b86164e52226c5df0902174428e4443a4964dba21ac38725aa4c546778cdb086a3f6c3b28e231c4e087471781a5131110d61c392d5262a33bc0ff854d25aa3f6c3b28e231c4e087478882cf12fa3bdc6624029a5aa352421a84370b0e00a221ac43725aa110c21a8c5288874b542218d44888f0b0c23f444380420f5c1cf843f057e347a21fcfdb0ed6390438387651c3e104485389dd1a8e06fc688443d83ba076463e416d88220e7c0b64029a5aa0e1c629918f00523fc221bd2d5196910d60148d451a5a10447e5442da4ee328a212c5511cf5105e37b90b48803022428190f087a30f4c95e43cd8aa6084477b43cb8d9e3c9a1e2d2fb19710efe30b86c487130f4c2a685b3045608347ff9275152a2c742fc851303520e221c7c50721b90df604b837c8717141c25543898456472c12d91de86fb16cc115820d1e3e472c133851306ba0dd472485a707ea18e4342437b9fd2354a06cc0d9029210921bcc12d15c50d4e9d48088869f04cc23d8722869b022489d4169814605a219fd15525c90cd6374832d87ea00bc7118771011642d410e81330b520e3c796432b840213ac23941ef805e388c3b8808b03de42d2193c00d20fd0c8690f907e863f1dd425791c2863b4d340ae42a780420a9a18dc5551cf50136026852a8633)) (q (ReplayFast.packedGroup 6 0x37846f383ad03ba0fdc3c386e322f234ea1bec0d1004e2faa157c0d11b4d010602b82af003e09248a783a900824d1c6a7424980ae11f412442af87e611f41574363994e406a156c14b0cfe1352124c3a9269647cc26f84eb07c6356a0b9c341220d015e0b9801f00ae005c64290031a7106c6012839880af05cc00f805703620fcc6218781198a0eac0ee81b519e232d415691788363007c0d8817300ae1f1463e8201087a1e046318fef1c321ba400181751c46324c7f28c528363015c3c083ab0325015e0b9801f00ae310c8018cb480af007c0b980572046324202bc05702e63b3c3b786f31fde013a02bc17320063b3c6a2876f0de61c0402b4193811239120b9c01f002e05cc0c98c410362254c63d41b186fa064e0c98173003e06c41f981b5268e311a0c9c3a7036205cc00f819326ca05d480c8c808327064c0d84173849205cc0d8801f002e0eb40ee8cb322f21b8c3c3836303ce026c4b581750b62339c1fb8cec86c70df4124d347075a05cc0d883f303ba25b40da8cb882e709240d8801707120f7c1b1817324e234aa1c4c2490362005c1c481751a7a48ac6de438984920df60d883638abe010c1c4424984920eb40d8819302ea400c80c8d30832705d40c941b1874e007c1b181b123261cf43c3918b18a909261d69364836306c4124436384a209220d8c1dd075a3b3c800876d0ede391400187350dce06c40568a6a8493007c1248c4524e232da124c01f0492026c1b181dd03ce49c44b585b1197e13ac80d4363803e09d695d8c3a8493092401683a90b66400c7678cb90e7a1e1c9b38bad197d092600f802d188e30ec1d383e30b66464c39e878721f22eb46264173875a4a72072c21706c503368018d3a80cf009c3dd83ad0199013e8118dc2803f039413a8067003e03940b9804f0f0202243c081071989013e072817500ce007c072878102e6013c65a8d111a8e1f146969061000e41da027c01f01ca1e0403381730f8a0924027846306fa04d43ef437d9ad635f417bd0770402000c76642498f8a0f4c6628cf119b604d423483ed05ee4cac53f8cf683270fcc12482ae80cf039413a806702e6007c072878119a24f5400f80e507e606d4033817319a2007c072878112ea347c12c8d9e81cb007c854837d003e0394010803503250df604380e586fa05cc00f83c51a8a33bc08990a901ca04ec6f640e59bda0fb460c8c1b07e600d472290450736000c777833120ee109c6e185b301c90f1600f90a906fa0454811837d02e633c423284e313950df600f803506fa008404390a9032501e603c8a9a86fb05cc0338cd1204636720b9c17300422f0c1be43a5a68e348a1bec067003e0fcc0b992bb06fa42a49a3827b1a9d0df62c38d1b074e07642a28523230d0bde396872b0e2e388c8ae419387ae086c0c9902e84f70e9c9a641938a9a3d041f9803121e616140c982f7090210241cc859b22a105ce00f806702e61e0495d827b06fa1f141d39191074e0424722437da3261dbc3798fef0f8a346a13dd2bb003e05cc1f98067036a0e9c1e28cae84b34744038423d8a020b9a116c20108e505ce00f90a92576019c116823d02e607346a7417382e6439211ec067257608b40e68cb8845b34840168d22839b0e9c97d40e584560abc772820d0cf61ee2016c3a71d45007e033801701ca34e46ca801f004248cc23e80871bae377c6b984ef0189007e00b8d95181e303469c8ce3039a36e404e81d9040240640398e1907361ba4016801f1ae5073600b8c0d0b660e24115820d1bae3fdc08b90e50a261bbc7248e4107ea4b3c12c8dd881cb019c00b815d257647d480d83db1dfa13b40da8d3a818b04d49bb40679fc6153411e836b00ce0f4c334827b0ba601240724067847a00d41d78eef0842109c20c83f3241e148c56e836b215208b400b854d039a0df406283a5080a08040ec8e19034a084403344059a6e370c6e283d189c20c7a1d2ccb519b633bc67b8cf103b213841f6846508223d6c3b687650ed61b543bd8e410a8612dc346848e839b08dc02985b3012e085c0e692cc86ff3e546a2437d983219ac4c18f9486af10447c841cd839a37a2116c23d0abe010c11683d304f50ade1d3929284f704b41f98503075e0dac56e8ae2845b08b495d827b04a20ada18fc4651c85072608c81c885d704448e88700856f254c697422d847a0fcc11683af241e148c95d8cb1074e4cd2062c3f315ba0cc42d8850706c20314173422d847a0fcc2a685b322f6025c2af8043006a08b2157c5b3041a472c7338ee484f7025c1b4827a845b3d141d7800f1ede3bbc0f18427045a3fda13dc5b304560834133423d847a005c1be827b1b72338c1008727081e0aa628189c084f708f400b837d045e005c28183d325b204b433493b91e2a129c207846325e208046958dbd04f635a211ec017047a338c8118dd6847b005c1be822f002e08c61d390191c8a04646dd422fa57632ca0e6c22f06ba099a0e4c4e108ca4c2a0b7c0df227d057e108823c80531a545484017805208dc02983870712005a055cc91022a31ba022c3e9005e02aa014c017039a4b540148045196a072465a808780420c8a022c02925aa34b42a683d3039a00a4043843703164b541098b1d1a8e01146298d1f1a223534068834902dd01160e68029010e10dc1098b1d25aa0e1c281812b0466) (ReplayFast.packedGroup 6 0x874428800f057d06363458017134a086c094818d012249b42708b11192206cc0eb91a915d100a607d818f0082004457083f71a5a26940488c7d00524d6207dc18f00822b8400b8ee701f5063e570818f032219bc020868b002e065c65a820104222c140d6c68724b64a5a0cbc191031e01043458f7f00ba065c07f8cc4832f04f48a587a70dfe3d4a0c8cae10022010466d8d2d1b8603fc1758d6a831f010400880171b92352c67a8ae1002e3fbc3748df101fe4fa46c0418d87ae269410d818d04f22de4582819704762d2a0c6c3d7134a086c094827916f22c14588819703662d2c8d4823f15d1060e1d491fa82f70ea48f94041856e005c95c804081ff08442a993dc8023070400840fb9be20d8c6a589431b01039623289ca802300441e98669025a085c9868f9e80f73f5492d915080834aec6ac4031841a0bea014d1bb247a452a008c68b002e03fc73a8369002201041248183031e00a4018906d081500c607f83690022005c73a804109ba406a008c369042e03fc36e8e631cf20b341348011006211140c1818f20da102c4d7403181fe004410b83691cf24b3473182cd0dba05ec018830d033a0b74753403180ba041403d4011802e085c1b48e79259a398c072821d04d20b3436e863d25aa06340bd8445089e10e40c1818f20da00447e889af089a0d340c8839101f60ff401285230f161e0c3d28e230b2a469c337900118ad0046018801107b60e9c942418d994e139427590031a9d05ee57d8b27035a2b7a07fc0ff04364b3c98681c481ff005c07f8389037e4d441e240ff802e0e24108857f261a4b8407f8681169206340cb817b08120c521c4c3890422005c2bf85f30a3a3a0c287850d051a0a2c50d4389802e085c1b4857f25c21a045a486dd0be648fc18b8435259a0994082818f023e08741c4807b08610e2622c83888083010422e869f0d2e2e2a22ec04116961a4c5a34431886233c222cc4eb260a47d21b1cdf109c237da1a6c3b3260a390c58040fb87fa1e143cb834d19fa340c665810f01f500a6546802914c9064621c844f072506360c6819106c5107e27d841e808b042c022445787524bea01bc0371f6d057e2ae815e84e30f4c13840a788ee029a069c4e701a510ae00b8bcc80ef01ac03b41d383a6055a053c0a70855115604e89be889b0224226445399c613ac672445182ba3652226cce5021e330a21bcde7204633b20a0c141086e2d0459c443796ae2d543468b52886b1e3491f8268847b0ebc11e401f803e10d421b91ef1b3d111e0f093e51a3d110e1f9803502ea0ebc198928e865f00d40ba83af065d0c565ba831516ed10fe1f9833115ba0cba00fc01f2306369221bc4e909c2367221ac4f11b6213946d34431998a33bc8558cb488131024205c0890f1d102620284eb09ca399446144059296022466643f787ee13842758dc487ef37342728dc286c70d8c4df43c5939e274c34689d0875b0eac63e438996f22ddc3488b3e86c7274c34789d0865f415c85982a4862b1a345bc4249933e273c34a89d2837f27444e7869b133d06f60398cf680c3275c03089a3134105ee53d8a6714fa2a4a0bac615260104fe96f9265099a2a6207ec341067a16aa055ccf7204637ca03dce4520460eac648405d99de03f467840578cf213fc364404196f22dd434a8b3e803f38140bd4017802e153400f8057008202ac03d821b08fa091409787c50cd24f446ef81bd03ce10f48c783b100ba2b6456d86910d1a2b2409f8ad680f702ac02080171bae007c64280570a9a077410d8ee71a7201ec020801f002e02ac642802700ae11f46ef83d70382365408a84ef01a2423401e8dd90dc206fc3cb93711ae502ae02b80ab02ea15341f9801f04910aee0de828b065e2e6418b41bd862a0c4c15d8b9882eb08dc02981bc81570fcc0ba801f0082015c10d8c910a9a10447ad876b1c8202ac16a800f1dce07ec6318187859e25f2055c0570436007c0208c9107ae15342d981c10156061a0bac0570436010400f81750a9a0d8c03dc2d5001e07ec167900300f50d8e773805684b70eac7ed417580ae0704801804100ae0f5c6a28d1f075610fa020c01704b601040ba8efd23e9096e00f80570abe010c02081bd0a9a0fcc124c21b2366091413586690016003c04f88510b360e541cc8431277106f61eb8ff907e605d42a685b304322a548bd8b1d1e3a14a473940cd822a272a020c05707ae007c00b847d008206fc12480cd190e323c63084eb231e4dca066c24900ae01041eb81bf003e005c0de81e7231e0ec4066825b02ba04a40ee92711476043c687425b9d5a1e1c37180d114d506f61248057043601041eb854d07ea06fc00f80170b6607047e7852702ba463c1d881bd04b635d48418d3a84b713b45a842498492007c12d91f507c6315212dc01f00ae0104124825b08fa0b5400592e723e64d2c1f184eb18b9096e2af804304360f5c2a683f502fa118c0df847d0b66070454a863d0cca096c29485a5037a132426583990722002c1cd89c9020a0d8c6508c6518e23154278813515650d8e1b184930da61e621b1c4ed18f1092602b804107ea007c12482d500164d12124c3d70a9a0fd40be84770312086c2af80430b662a548bd86650bca14a42d284c9166e0e44012839b1fe1010600f8057008211f41b1404180ae11f400b80410492))) (q (q (ReplayFast.packedGroup 6 0x2740508d8f1a5a39fc6b5812706c502866c78cdb1826370a00ec04b1a6e010400e8cdb18fa026c6968027014209e46e140a18a0e0fb41b680a11ad6047c1cb819e803b012c69b801d19b50f160999396803b34b40278499003a0f1401a8b5d078f0ef41e3852a878b36e4096850506da39f409990c11e4d0e5e099898e8723184c1cb438987523cba1bbcf271b710d9e4ae807286c7044c4a34347874e021e043912e80970d1402542cda5aa0e9c80c8ce884e70074330856905ce1b0c1608272858f4b5465942939cfa4994149825d01f90abe0908f25033a3adc12f426994f229cc2578a90848b02b457841238582091202cc0ad1655012e0918041009601641578d7f04d236846a48c9525064d5437b426984ee09a2157c269055e027c16342af84d20494010820f14a909a66a48da119e608f61008ecd1f4e44da02cc041009635241f6812300b23cac64a823d1afe04f4134423d8096048c020823d00b109a61d589e2847b0f546fe84750a5501666a48cf300b235fc09e83ed04023fbc749913680b333cc6a483ed04023fbc37886e90e6a388c7558ec2809701641668041024601640258d4d1b4a08f413b8cf6847b080c0b2cecd0006063203cc54b02c9012e280851b055e012c03c823d07aa11d487784a7081e18f499f838482c300d4280836b07e605d40b04079824a053c223807912b508f60a784471569016611e812300823cac02c8cf71a9a3bec37884d9040a15ac393863d081e140c252902b1e1d01661a381230a363cac101850526da1264330919f06da103c99b8727233a059402c854b04d233d21a3c347024505fe671931507061d94711877102fe42d21add0151a710d1e28d8f2b0406271c24c840f0e4e4c548ce805916b5048e0918347069b354495d8dee868f0104016804102460d1c6d0805f89c6017a1a3c123068e0a9c64a90031a910d1e0918cf304023e521a2d34700810c568c783b116b50b3604f843d03ce146c4b4423d887a08ea091c123059a08f4186c73b05f74b5411742cd847a01041668cef19c632d401782fb19a2414c181c6f70f2e388217dccb519c60bae677846507da01ac85b8cf50ab24b240178e231fca389c85a8cc5043a011e0998046859b081411e80730dda1cf4811823f9e4e375a11ec23f039e08f2122c2dd062108fe04d936c847b010411f82030a3609145d88cf7176632d467781d907da11949b6919d047a016404e8cf506da0b32122c23f048a0abe04e936c848b080c03986f10e86391c1cd82af1be6306c60c824503b2091c1a282cd8a0e09a2157c2031f2909a601a8eef06d61084134429183b23e0a13cc505025a0db400e8ffb093109ce7ea831084d33b04173401d8a0a198400e424983be079c4b5424599de4eac6f8423d9ece3c2c89a87b6809707fc02540bb95aa02ec0314041808208f495d8d30847f076411d41cf8a36073a11ec041047a4aec6ab423d83aa010211dc51b03ce2b920eac3a7221d073e1d7916e837f0ebc330823d03230d9c1ad843e831b08140ec8e18810f103c24c40419b8a37e40208d47031a435c6498f2b010d06366fa8dc51846307c67882051c8e25bc0808efb07360eac1cf8df70c7a1bc46498dd909b21d0c28083f3006a08f41988eef0aca0d142138549048e0d84774853f013a1aa44e740419b8a01046fa863d020233c4091c51b0406083c57f4101840a4cf477d40419bf2010428380879b8a37d428d8203138e2bfc107809c808337140208dec80ff121c39340419bea146c1018b8516e22bfc24584871812083c678401f8d1600440c88101008201fc0c68d9f003e14246f6811514f2048c97b89ca80ff0104119807f008204040c880110d16142477384f107ae086c0438349167e154c2c1830305da45d481740879ade373408781be80ff01040808011031a00440c88da70d16007c020821b00fe021c1508975020a06fe23389ca80832b8402041b387de4202080cae1020106b67c5807083070f4c334821725fe4c341394101832200443458017003e1424020858700fe060c6f68101022a048c53c41018b0e324c97b8d7d021604048348fde8307060c2c3812314f2045464d8d4f055e25020c1c2190b0e0f5c0d6890d036604540c141b39b0a326c82c8d4e83070f840c18709261106b670187091949060e3a5878503f101fe0088191002e36bc6cf8da7030631ca020c191008237b48118cf08083005c0c881ad00fe01040e78cf8808306440d68017008201fa0d6c0110d16142400f81911b3e26fc04c815d075e0e9c5a8407f9a06380c87286eb0f0a01fa0c6c66925ea0634307868b05220a743088377169106465708190832f1064291839683234d1c0cb80110d16142400b81ad0cde13a40c841ad89d2005c02f8df0832f00449a38ae10d16142400f80171b4619bc0c8c1ad16f1063e1008e9e831b0914097821b21d20dc207fc26b025e086c150809e81cb47e48de405f822a0392020c11300bd00ae19d8b0480531e747aa4011808200a400b8df7002237146a3802b19e2269457080911bda324c07dce8d1ec900ae02080290d16005c6fb80111b8a351c1108c1d18420804948807303aa1bc43748ae101fe08443a18e231c3e37b46be8aef048638dc97b811124b60d1c000802b160a03cc3a884c480530104008818f01f600a4570866f031a) (ReplayFast.packedGroup 6 0x12e101804b008e338c1f4804500d6023c27e80ad0c7a4ee4207812d09fa03ac1e183bd033502b609680df048a067409990b526c21bda047ccef0c82104404793a9198a1e3c2338f930775023e67784fd01be023c662878f08ce05b2047c147023e09140ce404b808a011c27e80df0076012c096808f275202241238946811f081477d82450dd23af40ce8e23077204cc0a390b52719012e0228047275204043208dd7273635ea023c04b008e33cc6f78df51bb6023c0b48d7e811f376c7618133216a48d437b40478096037c022804702c209cc6628cef19e2338c0518503025a04f480e81a31d4e0ccc9328203048a18f49dc840f082a104c1348bb317623c140478a01015a09fc578408f805e01ac9b183850eca388c36682e1011d09a606f81a319e21a2c91d8a3f04d2171c10e936326a211249e28eda84e73bec04486e9128e387c0968ded201e35ea057c11f040a24e44bc8947015e02b44d8898b0c060bbc17c84071e72068a122c27306020bf45008245147d09ce5128b03151e02b417c8b2c808f012c06f80450076011c2818161050618f409693b9081e091c6628cf119c604f485690b4848f18fc1028efb01121bc44f48a79147e1d0c34e8a650486091c0c082e9043e0ad451a8a5f04e60b4a141c50300d604b40b98cc519e2338c051813d08d200bc85a90bb0dee152474e87170ece002407a81a5059e07ec0ff8ad282e71a2c102808914f22a3c51f8301061629940b986971521066e6719315070242943b2924b19e905fe10e841a82c3012c023850302c233c40bf851b16e10586090850301a708141b3409182421a2c53c8091151e1a743478a6515220604733931e8123048434592c1220e2a4434b8a6503020bb498f404799de375c6f682051df640ac06990290dd235ec6f8821d1c46156402390b48097120c02280590c82012c97b840b06ad012e08f804501be012a02cccf307a237d2025c04b00af190428d820315fe2e145418a23060e0162025ccf31bea4fd40e4404582c20114795809100ae012c8ad80df09fa438495d8d431aaa34641ce93070266066a0b0c279008b015c0258161008a42a496c8282808b015c96a804502c2005c02590a92701011602590a900ae058400b92d5008a012c0fa9315225e103c20891dd19c90aae1108fef1c9a1ba40e88e2300c6009471b404580ae4b540b0801700960aac0228fe912f634ea022c0df09fe01140a3939685570e9c02b404587c6462c3c287830dd6388c0228f53026601c4082836d1cf9011696a8d77008a1c046f2416182c2015c02592d5215202e695d8d2a816f119c0518fab1eaa125405b80b906a20aac139c7510e1e18c20b0c05700960c3413992d5215237ac0b08de2861b015c025827325aa42a41288ce885074b5421b4273809642a4186805683d70d941ac82a482c334fc1f1834680af0a9c025805702c242a40dfcdb9037b005c6e48fbf1a590586025816100ae42a40c2ccb519c6005c67a8179a62a42920b0c16106a6012a0b0c05700964b640258057215205848248dd682c3058482e8d3882c3005c7bf8df120ba3772069cdd70506351202bc04b2152015c0698dc719b637246dc82072251034e02b804b2152034c6798cb519c633d411093150eed034e02b804b2152034c4b78d491bb64fd485240d39bf608148098ddc80af034c02584fd215215640b0867900ae05e46f78cef1b86375c6a283e903de1ba477d41798eb2062c0bc849f174d0586069804b215234dc6fe8df31bbe33dc6a6820507d20cd40de413987d207ba081c3cf083e3bfa069c04b07ea120c1ec8559030a42a4069867906da015c2d28ba70a2615e2069c4831bfa33dc20284111811015e2ac84fd04da0fd4854867913b20db42d28a991cfa015c29981490c3a17848d0404b803a3f8c025406787c64f82025c04b00ce02ce67b80a1a57632fa033c01d1a6e028400b80668143005c6ff8f7f1a99019e95c92bb1ac1012e00e8507002e0db432f86cb0d8e186c7ea821125b615fa022c507016501061cf8fdb1f7a486200ec041009634dc022801d0272371c0338d931a66028464192d51b7e139c1ef8c03180e040c6b880d3097206fc6ea41038a0243bc20781028273019c6c98dcf213a371a033c0671b8e014c96a82731b7d019e6e38dcf0272320c0338d328273371c6e7813922b636fa09cc4df02c204e46b84161812204740b740a19b8e139c0508d32808b01040258d37003a0d8c022934702c106fe20c805082c307ac6e18d2d1b1e058463e92830df21b8c1d6903a82c30f542808053004206fc2348d6b024a43bc9188161081e07fc6e49379070906fe69683ed1b1e014c1a28d6b22ee152c0df8dc8868b0f542808053024a43bc0b0840f1b920e142a58ff30ec907ae9a38d2d1b72363c09d90b50dee1d9c1bb40458082012c00e8363008a4d1c6c78d2d07da11940f58419068a3724028839718f90d1669680770dfe1c741a241eb82760fb40f587a10f4e1c5c37f83459c1a4d62022c34506c6007402580411b1e36e4696813b00d60f942718465216a1bdc37d93530f4612ec2d68ee7008a35aa1b1c041009634dc00e934706c509ce1b681290a0e09cc24c4397875a009c9b78e231fca4d621b1c27918fa400c6964279812204a40b740a1827640fa00ec041268e012c020801d19b6)) (q (ReplayFast.packedGroup 6 0x7da085c1c303d1040608f931a81fb18740f440f99a2e005c68a40eb9a82005c69f40d39a4a005c69340c38416472c19080f9032902ee1e48392815f04a47cb4073841a4542034c423054500664c282110aa60f3416e81fb0032069c0d48235257e0a74145833d0e463fb41e08665279a1612033c0a308ce042c4e58f5b1f62058c72a405d870a3e443b683b92649016610e8523085501561ee918080574ae4670401180aa004401582a7257632c202ac02b00220a9c66d404fa75e0126862804787c234d2008c011008a012402a804f00d2011c2dd404f80aa013c008804500560e9c24c840f07021cf43c3918b00b90156015804f00aa0e9c945830480ab013c02c80550021016696a8230809f00ac00880450092013c02c81bd00d236e202cc011008a04b42828dc7040e0d9a027c02b009d00ce1ef8066805700ac019805900e63cac0fa91f480ff04841729131200901ce4a980598056004401985bb008a3cac0248059196a33d4795806902f2338a02cc05900d3037c28283af0bba0f4c32e812d052e0f1c5ea8540806700ac0198011025a05bc022403380220154019802b1e56005c166802b0a0604b401992d51e56034c1174033802200cc02ac047008900ce0158f2b002e0154034803280ab080c1008cf28067156428180df025a005c795801100fe33cc6a48d7f1bb6015403983e9005e043481586e9208a00cc6fa407f8a06037c795807f002100ce09981ef0066494203fc12d008a12641b68367081e067465a8ce317f60e12034c503025a00447618181008a11d42ac82dd083619840918eb480ab156400b8cf31a9235fc6ed806900e6028c814802f0dda3ecc368402b802200ac13c8044805701fc015805501574aec65b4055805601fc02a92bb01234ae46a9405580fe00ac00b805507c6257c8e0407f80fe00ac17d91f52152015a03fc2510055011e02483f3075e483c2cc859b008d015639d8d5080570a9c008802b0d1601162e080170b7d00ae015804519ee061467790a9002e32d467a83ef0442141c06f8f5b0eca388c65a8431078a0232022c02b008a08041bf4045802e3dfc8118df0805700442dd804509fa42a40158cf719e619e4101931527660e0c0ec863d0eda1b541b683bf0a8d00ae02284fd2152037c008803b0b82146c0154045808a00441b5803507e60ebc1ca912d0b3217040248047806a0ebc7778615084e0cc41b0850708420fcc1ca836b01be3b0402a861b0c3a179419781e505b601941a182c102ee0c42022c0ab008a33cc65a8ce305d633c2022c51b0a0e037c01d802b86da01141018efb0dda1cf411f8727081e386c31e802b143e2cf44de87c7091205dc5584045a7ea4062015c07f1c350046023802b008a42a4008402b808e00ac00b8091015b4b549c04091808e06fc015c047008a004496c802a811f01cc37886e90e6a388c7458e368057011c7f1808f25aa01140238017005632cc69d8d4109d6063a015c08f25aa0114023801707c600ac6728ceb08a64a843c287830f2e388c9b88f530eae330a015d2d50d160244110822d04023fbc9d785530de20e6c06f874305560844121800f0d2e00ac0fd409186563792047c08f1fc6011a047c047002e061402cc35b1efe072c80c405787c60f7c65c4047854e011c02b805925aa36fc02290a9056e374202ed2d51a55016602b8059008e32c41f180450a360e9c8c982b716b61d9439e8cdf075e388c3b8878709fa336487c838d243233742918ce108de0fd42ac817d03b610aa02cd3a5008d015e02b804700b24aec65d4059808e015c02282cd21524a7c15b8d5680af011c0e7805705f6011a02bc73b008f0a9c0238dc719b6081c0238dc7008a336c02c80571b85016608c84110c8201647c991e31eb5016608c86411eae3ae437783b92785011e1538046809711d40478ec2808f011c6a48047196a012c1028057825a140c1b3404b808e32d4102837e808f011402390a9009633cc6fa80591bde015c6bf808904b1015e1008503215237d41f683af01be01cc37886e90e861cd47118eab055d012e02390a900d6037c022804b17622ecc67883ed00ae140c096805d198a11a4048863d2772104c0568cf50442152c06140ad825a140c1d790a9006a0fcc777836b06620a4c21381ea812342a41d7803501be080c6788cc508d22ec42b3824519ea06741f98eef0ab23a9c07e813e80bb04b428184832152012c67883ed075e00d40ac80e70406024431e93b925860ef45ae85c702361c7c3a680df1d86423c02e81811d890246073812d0a06120c67883ed01be056412281a30122046c38f874d00bb04b406f8503033a04cc07382dd211e097c0e8873f0a36087c1688b3480af33c4345805d19de250c662811f00ad012e85480df0076012c2418503025a02b40b9824704e502b61d780df0a0604b401a8475015a18f49dc92c3078602bc16e8ec3211e106c0c0800d01764d72056c475025a140c10280df1df609143748ebd1dae06747118549011f04cc16e817f0119012e10290a9009604043208ded205635ea025c205075e00d408f81010c7a190460c8c1b00e61bc416e873512de37c47778331084e07ac188827d22cd011e0358047009633cc6ed83e9005e4ea46bf8089014601c43748e231c3e1b347438e27034a37ec10e8edb0ab20cb41678f551bdd) (ReplayFast.packedGroup 6 0x622053c3a7005600fc0b180a7002e05fa053c3a702fe04b496c8217044a029a0c4d1f9256a0fe465284e51959058e01f802b0412058c00b93c907e6472c1ec8015032a0b7c0bf839b25ce2f5c777417f9b6609d20b1c02b074e4ae46258fe9193d0326064827482a73cdc2164103a57624f461d40cb87a62f142a783f1031e02a413886110371032600b893c8183310473b8c8a817b148c0d840b9890a1e12058c3e121cd02b60d68c9f18b64f3c63b40ab988e004c65140a7814e0adc95c8cac814f4aec62b4049a5aa0122043c0131b660b640dd4055988a004c64e404985b23102023d2d5188206b4646403f80564aec628402b807e032401f80ab08de00ac02383d50446021a023c0ab09ea00fc0248d370056011422a84f12576346a015c0ab08de014c27c802b07ea3b4402383d5173e062418d817c808f02ac27c846f007e0ea4023840f23da1d9470f80bd225e0b6479e83b307c604cc6588feb1a19011e01f809b015611bc27c802b07ea3b443d8804900a602f4211818f008a4d240ed89b101c21b7449c80b1131500ae05584f908de00fc02483a9008e02b489783fb081e1e145cf86eb005601c408284a51e7a28440c74049807e01240f491f4809f16ec00e40498156015402483d500a611bc27b804f014e0fd43ac80d50cf2062c76880cb080610cc2aa92270d8a09741998f18814f02ac01f80550092021e029814d0159013e05584f708de01241ea80530942196402783f503163b44081404f815611bc02483d509ee128432c803f00aa014c05683f1010e3b440f64049807e0324055804901aa00fc21180bc809300fc05c802b00aa0ea4024804f02fe081c6c9408787e211bc21491e1014e473c0a984d2809303040244055807e02ac02a8087019307a40bd408787aa130a02ac0ab007e0ea402a81e9010d015601f809b01560ea4064840f02c60354897842300a9058e8f6873d0f0e0ea401587e7020a06fc8808d348193126405540c19962081c6994049809232c205cc03f002e02e40b1817a817302ac01f80b90182027c13540c1802e0ea45cf840f008e44ba05cc01725aa02ac01f80b9258a370205cc0b9015600fc96292d5075233640ae8d2b12f63d740fc8d3681734b64055c0ab007e07441d492bb269a346a055c0ab007e2ff45fc83a91a5e4ae406440ab815600fc1d481e9250d02ae01f92d503de07ac05580b8817b01548fa40ab89fa4b5425683a900a6108c9a482ad015601ac1f1802703e234dc02284eb04da471c871903f0f0a1e0c3c380bd0ece388c06086e30702469c8bc840f036e0ca415a80b1050e038422d86dd164907c61f190cd02661f447a540ab89fa108c156934900a634cc5e480ab23ea3b3c27583b50eda34dc26c8679219a158c0a4863d054a0d8478641ef807e005c0f5c3a9008e4a1a0f4c3e307be34c20e8d2bb1a5d058e1f083df1ba502462db865d27ee14042c1930d266e12842868424807f024401f81632006074422b83d507524adc6ac812f0641074610583a503870f54095910482c7058c0298091007e3ccc23783d525724b540e18195029a35020e1c3f507e235020b1c091007e014c23783d50446058a0bcc4f508de3cf42d19157031d058e799814d0386057201fc091075200fc0b18db3002e05e493881d125724bec69341d1802e0ea495b8d5882f30ea46d9801700660f4c1fd912f0f0a103c375840100e1058e01f8056827f0f4c09f403f81220ea40bc8db325aa005c01f816307520f4c23792b50f0a13d43df4163a58a350201fc3a91b660f4c23783e3004e1f447a5813303a2026427a834b007e05741d88163134d07461d483e31b660f4c23784f90f7e46520bcc1d1012249c40bc82c683b71ec41a5842326064d2407041d1a5724aec38a8cbd07520e0c3b684d90daa47d405581dd076a158c2a381670d3232fa085c64121f20ed42b140a18b6a436c1b9810b04cd02460ed81d1012202840f481ef268e07aa0f7c095002e0ea41c18ea30e7a1e1c9b3936d0b6a356a0f4c0a1012207440ed81e9012a005c1d4851b070626a439e83b10f0e0b649b381ef0b6a4db20f7c2b31a3107ae3848d2283d30ea41c1873d0f0e4d9c76e81671a51076e92281d18122028480180af1a4203441d483830ede1b9c53541c387c60ea43888382837f0f8c1d4873d0ece1e1c9db83888123024405083a9038607440df8ea31ab107460df83a903a24d3469341d1812a3f6c39e878726ce3584159837509fe345c0e7c11d21bd070e9228091a0060242050c1c301420ea400b8db281570ea49a540a18142015e02b91f48143070c05583a902ce0e0c39e878726ce02820e1d2b903863f0c8018d5283874ae467e81f522c906fe1f09164837b04b4951414d829a049423a80a907aa0fc421184f5178a07c476890a304b905361ea83f1084611bc14c834b031e05f474a834113fa053414f8510833704941938ace830716dc2808182827f19742db813e831f13d490d417786d205da0c2d2d519d106067ea830e82ff3d748c54179a58a32ea063cec3211e08a4063417784120b120b9c615072105b67ea926d0cbe0c4a0aac65f02d9031e063815482df387c5d5412382460ffa023c3e3008d05b62db903282d34b546204161859e081c5904085826a021209fc55327cd048e3da85628237394c131410d8352)))) (q (q (q (ReplayFast.packedGroup 6 0x90400180b90e81015e1f8846f02f9010e015810502423314051813d1f021eba019c2cf043a01ca016c02b0022363a015c0ad25724aec02b80170abe00ac1d380c91aa600b4069913921ce03ac8548032805b4ae495d8057002e03246a9804300564aec02b8017215200b46ac4043a5724aec02b855f01d60f740158011002e03246a983a717ba464c39e878721f235842db80430161032695d92b900ae005c1d380ad0abe00ac06480d325aa03ac85493831ab1032601580c1a77e0042056d2b92576015c00b855f005632f42c3801101a602b413d8d528087015c2db8042817f16dc86d40aba7da02aa048c3d3012102f685481ca816300ac008850706ea015c04b8017041a099c1148fd90582055432f81808087015c0158011041a025c2af804301ad015e015805725aa02f405892bb1a7e0e9c85493831aad02f6058805700564b5495d8cbb1a7e02b46a88411022a42a43c48d568163015c01580b1046e004495d8d24816302c40158057017a4b5405f8d331b7e0f8c854921d1ba102fe49e80bd874e015c05e80b100564b546df90a925f6374205ec0b1005602f401080ed04de0e9c96a805700564d346f18d872152466470040bd874e015c0158d01030902c6058893d016200ac02b80bd0042024c076821504de26446d4897312ea34940ae810501461044854906f1b5902f6015805719aa32ec9df83e319f60e9c1c1873d0f0e43e46838f63071604cc08f9307199102c602b802b0022364a02bd3a500ad02ae2c781970979015e0558057268e02c41d380ad017a02fc8878d30817f0e9c05f84ed01c902fe0158011221e3642058c0bf0a3603041d3802b23261cf43c3927721fa05740588d2104de0ebc0f0814f155903061d380bf0056024c01080ed042a09bc05e807d1fb6104408287650ed6387c3838e4101820e9c4e583b325090306015803b09da02dc4ba40bda516353a02bc0ab00ad02e63988290816324d401540ab805602ac05890a901720e9c0158011063902ae01580ab215202f405f815d05e20e9c1c1873d0f0e47641c1873d0f0e1db426c810b25fa0f2c6a181671a81019e2088066817f264401540bd805642a405880b9874e4b549458d3a816302ac056c277005502ae01590a905f5029e2138de90885028610482d72395012e093804a80ab0da41048100809314848138fd2808f19bc027403f846e0922015d2bb00aa00fc01581d518b100fe01f8049014203dc02340a180560c22023c02b008e313c13d8c5480934b54015804900aa0302015c02b245600ac49f802b046e0154050809f25aa0ea495c80d301d6357405380ab25f6355a055c237084613d406a8d5f008a0a22053c0d307524d346a840a1805624fc02a83a901424d946ab40a180aa00ac95c80a11aa24b540758d5d07e62f64612846f09f2029c1ea812b063205f2053c055005608dc95c92d501d635740508d5109f21ec42568bd9184a026c1a58423029203549a4804501c20a940ef89bf137224e44b580bf083a0af475482c30efe262c4e7899f0fa6497a050d2d501d60ea405082d91d46355a050cd5d25aa03ac1d480f901424dd46ab40a187e60ea421181d70fba02f47a14055a572015400b92bb18b500e61098553002a00e40fd903924e9015602a92d50752005c12b83831376350202ac01700aa00cc0bd4055a58a01540158237002e02ac12b80a105aa003c05381ff0752157c0eb92071fb6154c77381fb0eca05bc07c40ab80560ea40eb90b8814f48ac6a940a1802e48ac65e40558752015414a819280ab00ac1d4801700aa02841bd83a907c6462c903878304723b7a050c3a9002e4ebc7e18d5280ab0ea491b4049808e00ac02480a7014201541d3907102a5029e61f81cd188d028605083a7002e42443c2927722023292050c3a7002e4adc63b4055a74a31d2024c047007e00ac0298049020613d4237801701960f4c334915909420e6c207805503ea44ba02ac017212225ec3c292b518ee4df46564049808e00fc01583a7084601241ec8055014236cc0538c3f18920a8c5e284ed189a15243208122814f36cc61d8c3f177630f2050c055014230fc6248c4b18760f8403580b923b1028679b8c75016232a2024c017009231c46228113015901267f4804880ab311479b8c9c80934d3461f4047807e00ac0298049008e025410a8f33240a04a488280a100aa0e740ad8c8709be11944e5810f1dce318202ac095042a4814094910501423b9c04a81291e6608541b480a700aa0f2a050c3c3001e0da427e81a3033e3b4c0a5902701c1011e024803f0056011c0508503025a0da400b82170cd24b641128f1513824c3c0b6840f04fa463c1d886dd070605043b58c4d18da1c1c044924c808f02840b4801725aa011c08c8c86814f321c8b68c6081434b5462080131915021e09682170cd24c3c7658ad5138101561b484dd0346067c9d38e3f0236055a024c03f0056014c02483a7240a08540948f3303820da4773800b220a0ef40ba8095256e0154050851b070626a439e92150f0e021c65391bd07f20f7c62b408789fa108c06c814b03464d24440405598d645b464f4049807e00ac05380c902c6012402a8087172605da043c013174205da024c0871876312c624806b0092152c19f80aa810f021c31480aa82c70e9c10b811f06d20b64019816d02aa) (ReplayFast.packedGroup 6 0xe02006d003001901461d58f75207500ae3d982bc801b00ac0068210809702dc9b9400d8056003402580510056012c0068149217a03da028cefb0dda1cf47938148809700ac117802b018600ac00680af0292012c0818411022a017c0e6816702020b4c1c2404b850a073409d841707aa1c5c092825c80570144006802b00b20044025845120ba0622025d04b009501666d993f52086012e81181228057014400680590022012c0fc899527ea00bc75782a305921ba423a802b03e9012e008804b005a4e44228404b9d5e1bc437484d91c46412c08d82050aca0ed41dc85492796012c0ae405980a236cc00693f500260164821845080b336cc9fa8059040e4b441dc8ec92796057202ccdb320864fd2028c00d00a2004402c807d014e0d340fc899507d200bc82d81659dce05fa053c011001a029c0c484111eb61d943b58e1f0e0e39047738975027302dc9b840a7814e048c03382aa814f15641078ee702ca05ac2088115070a029c3b2867909f604e20b5c02f07d205b40518107026a43547d086f7034a1c5c83381fa82cb00bc1f48275216a1bdc3cb871701d2416c093ce2102dd03a60ed8eb302d903160d681eb09c60312054c0a3020e4712050c06b08ce04d47d6407d84ee0166008822d028200bc98a83830eca1564711877120a6389c1c6805903a9014600680a100a201f41a6826f132202a203ec51b01d2024c010826f042a264403e8081020a0f04093816508a2019c0ae41659eb61d943b8839f238610647d780a70582472a093c06b024605b4017839f0706028c3b2816b0d9903a6049802100d609bc10a8991029e0a0c03e8a9b020a03a47ad8fb11f261d940b7927b02b903a60c4812303b605b41cf8f09070502a60bf80671329029e7ad876b1c821044033849702d10286006893500a301ac0a0802f1e4e1d942ac822b279247dc0d293bb044900ae1fa80e8801b029c037800d00a2026c28d802b03ce25a2028c00d0422029c037801301320844103851b041225da006c51b014e003485481f500a200440f7823d132901460288427215207d41b583af184a0fcc01a81750142265404b80df1ede4f146f480a9069a4aa47ca40a986ba025c06f93c50a060ce40d040a187da109c2108419184a0fcc7578113027639fc7a786e9180a05fc1a6877b081e02a40f8922f024e0b342748a87087212f43468a84801b146c01a80a700de0ebc85480510662109c0508011013a38b4006800f0022408c0bc81eb05aa076c0b2818882f300440bc802d03a20814815897505ba475c8b1417980de004404e91d7211e09d44ad40a1846e014c05040a9866216d4280835f24420b9a053c0a7045e02a4061c21101ee080c28d802b03ce083c55f40a98422146c0548103018602be05780f881873d6c3b58e41082204540338e21092e058c0e68069020102a61f983d50ab2082c06183211e6606540c58163029e126c07c80a9026a2a6c2b08ab881530f5407c80a902c605e40e683ed22ed02a61ea8257049202a423a8e3b082a199c7b440a787e60ebc85480a70022098c11c81f5132a008416882d7a4660d32131c51b014e014421383af066242a401a82630042004491982d703b607440338ee702dd0b5e008851b07e6083c773814f03c22a6c16a82d11f6225d216ac20303d50a0e13a828284c700440ea809d045a38b409d800f23ae256a053c38704c6028602883f3006a05d49e480a1001e029a169c79b092d0b469398794859b48bc98b42c784a2004c008418b87aa062a162c01101ed0b0e00881cc8583061c4ba42bd8c82158a15bc23f02f639fc0df42b5881e0eda092c12506410abe0bd904702ad0316062815a855b07ac0ad8e7f208e06b4962811a85573b9c0ae42a78dee38da13ac13504e9031e063840c854707e4823817e82173efc085429d80da1bdc86a42999dce09b205bc10f016d00fe01d803e80ff157403f4293895a007a148c1a7204d0a261f7806b0a960a22145c6c906aa1b2a144d24107090a1e0e693a902c50a0e0f081d084ff4eac4ca427b81a209e601381d71ff909d609d816e84e70eac2c8427184423a1c84283e6800707641108203000509861308316805700ac21e426d80564bda134c02b0f1d098e015866a84bb00ac97c425780562e6a128c02b1bf509260158b9c848f00ac5f242458056309a121c02b183509060158bb0847f00ac67a4239805633ca118c02b1b4508be0158c42845b00ac668422580563312111c02b17dd087e0158bd0842300ac64a41f98056376a0fac02b1be907c60158dfc83df00ac6e341ed805637220f5c02b1b8507a60158df283b700ac6f641d5805633c20e8c02b1b3d07360158c92837f00ac6fb41b98056325a0dbc02b1be106c60158dfe835b00ac6e241978056363a0c9c02b1b4906260158d9c830b00ac688417f805635fa0bdc02b1b0105be0158d7c82db00ac6bd41698056360a0b1c02b18c505760158d7282b700ac6b54157805637720a9c02b1bb105260158c84828300ac67141238056375a08dc02b1b71042e0158c0e820700ac64841018056326207cc02b18dd03de0158c7c81db00ac66d40eb80562eca072c02b1a9503660158d1e81af00ac6a340d580563512069c02b179d032e0158d38819300ac62940b9805632d205ac02b1a9102c60158d4c815b00ac6964003816a)) (q (ReplayFast.packedGroup 6 0x4d47c68f7081173c1408685e48097012c00a8995011642a484a8210811700540fc802f002a00347da8250802b040405e83ef0426154c7738015011600342568139004a00bc0a58467026a3dc438d86fb011a3d4c10e88510352069c850811b0b0e05220a5c15302b904e677383ef20b6054c7da815c8117012c07c8975215225fc228401587de009c00a804b017a3b9c15c8974802b009c01d80bd1dce0fbc0258139013e154c05e82130522009c1f7800d01a2416c827808b043a214400a81a92142422c0ae413985e6214410e8e8d01150406006804b046204040dc8553017a0f5c81a841102ae0edc5e2817a820300348548157005e0fa405e80210aa6084c1918f7b02f502f6018804b045a040437080bd20a208ba05ec1010ee602f2080c03108221d9c1c083ab27e608ba06ec00d006208fc0768f651d0e023a05ec00d006208fc85480dd028102ae0a0920b045d023e11790a90281012e0068031007208fc02582390a9601ac1f78f6d006200e4006808f047d012e01c8031001a08fc025808f844a0b640208140809700c401c808f045e42a498a804a811f023c233800d006200e411f83ef004e0eac10685530146043c7ed8f790c561d92047c00d006200e411f801101da09cc1174039807201b41f7808f002203dc01380bd177e02aa05ec06d0072023c0f7854b002203dc1f7806b1dce02f40ad408f820200e4029800d09fa023c123809502520da410a811d8106067c0d183c302960a44070410189fa1044048c10f014602540948369033e068c09980cf0a6101b601c805309fa00340f6809500da055c080808f056605ea047c095028e047404885eb011e0cec4b0410187360e841b781b880db003401c81ed05b205ec85481b9012a0eac15940398b8a040416c82370022003425681b902a60fbc09c806d0a96084401c879f0736012a09cc00d046e00440dc822107de040421183f109fa1bdc3de8e371ea60094099839924021352080c237002200342e281b9029200bc15384ad050e1c5c3818797082204e2025cfdb0ed6390438387651c3e104402540bd88ce3ee43bc40ab8572056a054c02704424842048c09506ea073a047c11d22920ac2042cfb503d9019623292ac80930874780403389d21462018c0310402023c006810104623abc376873d0226400c0dc80311e4e055c85482f7037d00c60068031020208c480181b903da3abc3778e41006606dc0378049018e0ada024c00d006204041189003037207b475786ef1c8200cc0db90a909ea0abc78a81cb1b6500ce7f48e21017a06fa018c053020200c40cb803320460622019c1010066088c80180f9005e114410490a903a20ebc1f7800d018e02244ba8283270a1f048078469132a152438b8183052e1e840c980490cde12fc23840338202088c80180f91f6a11441d780330452089c839808500ca09549d59023132a2b840c44085844e08a4839820921520ebc0f1824d1bd20cbc9e28ec5006e0f248f4814e8067040480180f91f6a114485483ef04fe0f340448283208900c60198173200600c485483f101ee06d410b855302f2040c00a91e9010900c60198eaf0dd21dec70f8e230de21e940b983ef00a6400c080818b050609740468035075e087404282ad01d2085c04880311cfe05a433784e9015500c60b780310151021675786ef1c82400c0428e2102a5062e75786e91c4605cc81183cd052a087478081da82f342a43cf8f590205054e0b190a902dd00ce75786e90ee200cc06e811a806705cc75786e91c3e388c1f781531e52057409a80a9006602320a9ceaf0dd2388c1f783cd043a3c040468e27069e054a0b9d3ab02f200bc75786ef1c821ba4711900303de08440fc8173215208740fa8e7f1c4205fc206834c82f3400c16493ab03de08440fa8db321524fd20b9cf011c4e07d485481f882bf08a494a4101a0060402085cf7d0f3e2f8402b4101821604040098211021605cc0818503049605cc08581030a06057c1c087651c3e4b6478a81cd201e058a0b9cfe902bf408c08581030216463c96281cd021609240808177011209640b14101858a3dfc080410b802204040858f6f07360ebc9df83830eca0da43b881792432048a085c101021602249df80df046e014c04b8013001a0da40b9817906de4f1405bc26d0822272c7ad87650ed6387c3838e41016e05fc0b7894527b2057c344815482f3042c04b839b075e0e0c8b6876502ba1dc490c4173801a0d340b983af02eb3efc0914173a7b2037c11b8053012e0dbc9e28ff702be093c344801f02aa07a2085c09701be0da408f819902e6068c27e838f277e08dc029810b1e7e3dbc1cd83830eca1dc490c812302a607241d14173846e014c1d780351ede05cc79f412589fa3c4a080c10100a6049416293bf001a0b1c0ba84dd09fa06dc18f81be82eb00340ba8f95036d05d600681b702ea16dc0d880df012e47f478981a30266047c0bd937722da13841cd836f037d05d608c81ff001a154c0ba83bd0aa60a4404b92cd06d245849ec81e302f60cbc0e5916c82eb104400685830c7a0e141ab876508ca119c3b881bf02f60dbc85481470736055c78991c3064a3d32092c00d037104060068237018700440dc40af8412472a01fc045007d029e11681d506fa256203ec40f180900ae4e2802a801b005c006405985a6) (ReplayFast.packedGroup 6 0x1c7436b910501ea06941e18ef4800712b4005800d0abe08dc00880150006013a00ac2370016157c256800d006600e4023800b046e38243e186ff002900e6005800d046e00cc061817b23761bdc74e876704062b4a001c00b001a000400140339dce007a001c1b70206152c001401f803e00e4019402b8c7a00aa01cc0310016003411f8039006200044ac80eb02ed00ce0188225006608bc013800b001a30e411f4033806200040608958803f002c0068031047e152c1f6822d003e45dc112401f806200044ac801f01da12b4063401f800200c44ac822d001a08fc00f91ff01661bdc28087671df24e72011c3cf0a9e15442b6939e803f47fc110804080170004018800b12b208e41e98023003e037437b87670cd23be483c401f801a00c411f802301da088402a83ef000225640ea801f002208bc01382790086033c570913f0089007e0068031047e07540118049003e1bdc38b82251d6608b2011c031009600044ac8033045a4b6401140658062009c017808e804700c40ea800112b200cc116850307a603ac12080b30526154c10682910046020c09092c321e201fc0a28663082601b40454023806200044ac8033045a03ac120808307a601949df93d90352008c0e940838aa60834148850301d60904096836927b24e22019c03100660504017800d1f6a08fa025c031000204fc4ac4033800200c44ac83d301d609043348183016601240198224809300c4000829512b100ce0068031047e0fbc0008959006607548549079056a08ba005c00b0106000402586f90dc602340c480490b0e4144081404b8002020c04681890092161c081800d036e0fbc840928302da076c23d81c507e2422c09140498002020c0468189001a06dc0f5809d020601248ff8e8700950126041800103d602740818021011a062437b87170426154c19180e902d6012204ec00d0002020c0db808d04f60622046c1c1010600440068001036e07ac139810281070f5c0068073025e084c2a9902f01060a84007809f03ee0cdc03dc235051a154c109902f001e07dc1198669052e2e648fe935c80e704bc10c83d71392020c0078ff704aa0bfa005c20f02ca00041a683d5184a00341288245014601cc005800f0042084403d89950a063ccc0f78591073606ec3cf81f5135a0b3c1bc855b03f501ee10880a3020e420c4cd839b03761e7c0fa407380020b5a036c25504a63f32032c50306f1015604e80110135012e0ed8049a152048a020c6fb0f461bf43d283ef0cde13a409d93ed1e7500de23c863502f900ae9de87691d9d000e33780a8800300ac0368031000208e42a580bd03aa000c09e80e707de120c1348fc6805700c400080bd03aa000c09e80e700da0fbc006848304d23eac38d87170df61e8403280b3003e08342db91bb045e00dc1168097005500de073848302b2053c0988a3480570dd405f90d902aa197c0778180803f00c400a80ec800700040188003090602f401b8031000202f40ea8003045a0c0c0188001005608e400f80bd03aa000c116813b044a03ac120806d07de47fc07685b7011a42d410e8141075e154c106829100e63fdc17187b9084e1232015c02b0062000405e8003090600de053822e805701b42a58031000202f40ea8003045a04ec112846507de01ac03b90070dfe10648ff80ed20a6023485a8025043a05041d780bb23ed007e00f806d000200c405e800303aa08b4059813b07de01943d386ff00560f34112402b806208b402481d4803f000401880b30062000411c80bd03aa01b42a5802a80070004018822500da000c10e822101da000401880bd03aa01b403583cd0472152c0204003800200c411280bd03aa01b400680030a9608e4025820d006e01ec059866f003e01542b88b0f04aa2732025c00d0031000e00080bd00da0034001804b003200de2a980310a0e03ac120800d041a0dd42db8291014208a414580e10c3a0a940a180a51ec600dc05540a18aa6083414885b706ea141c039826704ca0b8c04b80fd1fb1012e0368001006208e401c80bd03aa01ac020c04120d61eca020d3bd0c7a015201cc03101da00440f9822e800700c400080bd03aa02cc036866f08ca0fbc03593690b25000601c80030382000201cc0390002000c025841103ea3b9c0bf809109ba250a01cc0390532040403640398072000603680c50002012c2a58ee712ea119c1f7806b1ed50006062806d0082000402540419dce010484a816280833b9c06284ad00da0fbc01d804b0a960284020814a818b3b9c141826d00da0fbc06289751f561c6c38e86fb019a3d2c07c40cd800601b42c3807713290316773828304da000c03680c502de3eac38d871d0df606cc0e6858700ee07d2062cee704da138c066402d8e7a096a00ac2211eca3d4c812816300220782000c4670a960fbc14e807700021c749ed4003800601b400a8221005a3b9c0628975009642ac0e840c59dce005401c8011018a01b407d82c2818b01b411090ab2006058a016cee70006012c0ac806d002a0a0c7a986f70f2e1c5c001804b02b20a0c1368f71024d000e00a800300d90056773900301ee00b4036815b08ce028c9ed871d002a01dc0f74015805a120c00a80c482031044144406d801a00c411f806d1dce05ea036c00d021e028c03681bf1f1a1eba036c00d08ce00c411f806d0462))) (q (q (ReplayFast.packedGroup 6 0x41c01acee7005500c677380310006001c004802b014600d438c870524fa4a6c207827d265204bc00f814f026e28c428d812f01fe09ac10b866904c20dc201aceb3003e001c0049329081e1f6c93e4031800e00c2019c0070012005c00a8411022a0eac8538059003e01a400840319fae0022000c001043d00ae0008184804f000407240218002036200fc00101ad007600080d2803700040654019800202e200ac0010169004600080b0801b000405640078002005405a800d015a004406c801901723fbc0ec8e4d25a20634374821d0772152400381a51c3e07f416782dd030a042407940198032005428d40198002008400a80b5001a02b400880d900320e6c1d780cb04063c9c717933b0eca001c0d283b90a92387c9198ee7041e07ec06a8185059e4d0200cc001002a02d400680ad003242a4065839f0406006a00cc001002a02d400680ad04060064065839f0037083c57a40198002005405a800d015a080c00d868b003a00640728021043e034c01a83f31dde0cc41b58395084216647608191003e079416586c50a0210bc10780d508222be200fc03500c6110421d86c48037000406b8021001a004406c80b1008a13a45b892330a1100660008015001a02b400880d90b1216ec5ad839f019600d43cf80d7009e19bc3458349170e4d445a240158002003400880d9002a006406a80ff07a619a414a90790172061483280d68033000400b800d0022036400c801e802b00340088001002e036400c8185020e019c06a80ff00fa02e2006c001003602d400a8027017200ac06a8117001a4124065402b8002005401380b9003602d401583d3002e039410f80d3030619a40588295030a01f483c80d70cde0fac27493f08057000401380b90226005200dc01b0002009c05c86f11e69006e00080270172034c01883bd00360a3c14d829f065e00ca00dc001007200c401380b9002a081c9eb86ed0e7a1ba470f855f07b20f0c015821f01a600dc0f1825f211e0614759801b01ad00e600080310786087c06980e301b600de104829102be0a92019d043019500c600080270172081c7ca8001004e02e400a81130002035400080270172081c03a86e91c3e13642af803101ae00cc0c284750fb242f407291cd019500ce7598014806300047b3828101c900be0008ec9015e059c0c2826d059e03c406b402b8002009c05c855f073636ca013c0010042005410a91b304de035400fc0670309005600080d9012e007c0588027016a005c00a8369042e19a4096808725b249b4987815100c1006e0008f272152032a00ac0010b0e02e41b48001002a006c09280d6804f0004017401f8002036401380b50002007c795802a803f000400f80b5005f2644015c0130171009e00080d9027e007e000858701723d8c00dc0010266035400a80d71f62051c0c240158002035408c8465002a03644e584e101623d8c1c581331f62047c0c240158002017c06a400d875e42a40008553002e157c06b80d50076046460980d90022037c04b820d278a07ec16e80b680171374048400980020322001c0d50003000c00a80090016003400081b703e6040a001c0150012000c005800d0002076c0db90a904e2048a00ac01f0036002c00a8009001a00c411f8065045e152c11092111c6e19b437b818f0ece05041d08382803f005401880090016003411f801b215209c40a0401b802a000c01881d4802b0024005801b002a4ca4207807880370034801827703710056001801504ee073200ac003001a06fc13980098012005400181ac8013002400d840f002a009c1ea801f0006002c1c2876d09b23d9c0ff81c303a201440e680210126020200dc009004e0f5483e80150012009c1ea801f07de000c00d850303a207347cc8f4b0266066c13a401b802a009c00f8009000643bc00d8463039a05bc015809503a20a0c0d986f70e2e3dc2015c0271e62002200dc02700120f54993401580360054017800d0109006e00d8015070e009c004800b001a157c2dc851b126a0c5200dc00908de006c01340158056005401984510012009c1ea805120fa0522019c02b004e3ccc0044015801211bc27a802707aa00341f88423031e015c01b853700a6053404a8015021500ae004802707aa007c005800d12ce046c0a682c5025600ac7524027803e009c0188141000607540328fb4804f00c4004800303aa002c854822f08460fc427a8065003e152c1f787490eca3b3a00fc00d006208fc00681ed003e00241ea8003001a014c0df84f508de0fc40a680570846063c0858095002a00dc29b401f801200340ab800d073e0e0c3b786e7126a06e481d8f33046100260068001036e000401889590012014c001800103d6076c1218189042a13f404a812906d20472004c003000200240ed90a902e90026773800102da000408181b30dee1be4371802700d6034401e87030146041c00481ab2535005609593d30896448a001c001002a007c0018189001600340db854b07da45dc773816c802b007c13b800b003e000c1f6800d200606e407c854b22ee3b9c0b14003803e000c00a8039004e00cc005800d008207b461c815a8083007c799801480733cac79980f6802b000c00f800103d600544c88102802b009c019800102da028c234813d001600340db854b003e000c0f583ed00d63f1c03b820b020a) (ReplayFast.packedGroup 5 0x3c0048003082a104c80b80310a060da409682170cd24f4418b8f15033a3a9c5cc4017806e0024001800f0016003401885030756009c2078005003205c478a802a802b002c013800500320024001800d0cba0f4c01885052586022403e800f8012000c00682a9006100360058027000a00649d5801480170024001800f003200e400b800b006e001c006804503be08ea007c017002a00dc037800b000e081c0ee800f0de21cd40d781a52792003404d803e801f005c00a8efb00b63b24006400b802e005401b800b278e0062005c0310012000c1ea804c8013006c00880070012002c00c800f0042045c01b90e50dd2387c017800d03ae15640128023006a005c00a81e7031a258c72581a505ea220a012c00b0032003c01090e50dd2387c08b801b0022001c0048017002a0814017800c8047002c00c8037001e008487286e91c3e045c003803500360044004802f001a075c49d400f801e00340058019006e001c0048017002a081400d80111c9608740ef809b0ab2079c0c68963034a2adc0fe80cf05ea44fa007c00f003e11940058019000e002400b80151d9202bc0b0802a8017001c004800b02523e5c0038009002e00dc00681df041e3b3c1d587c90eda148c36a85470c2e003400a800703ce146c1018afc8017008400580670055002e0108007001200dc019800a8037006c010800f003e001c0048017002a3d6c3b58e41082229b200dc01b000e002400b80150406003476480af00560b3c0148f16803704540038009002e005432080070012005c00a841100b9004e00780308013004c00483ab1fd20062009c005004d003e00780130032001c00493a900560444038802d0dd9004e0028027000e00240948f97001a001401383f503be425c7bb87c9004a4d0c00d400f801e008c00c400f801e001c004801321960032007c013001a000c09f800e8027004c00a800724fe0022009d2d90005003e0018023003200ec0078015000e0024009927f001900ee00c80070b124b6400a80130b7a026c9d48089025a251a011c00300460a140134035800e0262007c017004d00160188005002a084c01a8005002a008c15f800f0aa6061c0fd4023800a005400180730006001400a803b07ae00c4281801d000216245708bc3043619a4011800f0b0a0aec03d9274807704ac018400ba06a006a002c005001a3b9c015800b000600e67998030801710442338067021e008400589ca806300c40104005807200ec01080070012075c00183d50256140c101854b00f2071c2078005037a43d400f403b82b200c201cc41100f100de00380088063001c00480310032044c7dd40318062)) (q (ReplayFast.packedGroup 1 0x1c0058027000a000404d801f002a0044337800d0062006400480030a06003c0968f1501122532007d1b526a204b40cf4001802e033c000801d001a) (ReplayFast.packedGroup 0 0x26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29029 : (runProg 6 (evenMask 217) (s29029,get4 s29029 0) p29029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h34 h38 h52 h56 h71 h74 h82 h85 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s29029 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4012 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1107 18),(R Z4962 u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u57 Z2067 57),Z6474,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),Z7834,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4316,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1363 27),(R Z5178 u50 50),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2325,Z6824,Z2325,Z2325⟩,Z3258⟩,⟨⟨(R Z669 u69 69),Z4620,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1541 94),(R Z5496 u50 50),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u108 Z2473 108),Z7028,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3412⟩,⟨⟨Z811,(R Z4826 u8 8),Z811,Z811⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R Z5854 u50 50),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨Z2802,(R Z7375 u104 104),Z2802,Z2802⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,Z5040,Z1158,Z1158⟩,⟨(R u108 Z2198 108),(R Z6611 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3105⟩,⟨⟨(R Z405 u104 104),Z4420,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1391 91),Z5239,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6873,Z2376,Z2376⟩,Z3291⟩,⟨⟨Z701,(R Z4696 u56 56),Z701,Z701⟩,⟨(R u27 Z1560 27),(R Z5613 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z7076 u71 71),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3456⟩,⟨⟨Z828,(R Z4856 u8 8),Z828,Z828⟩,⟨(R u34 Z1822 34),Z6020,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2842,(R Z7465 u104 104),Z2842,Z2842⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4164,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5102,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),Z6722,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3172⟩,⟨⟨(R u27 Z531 27),(R Z4492 u50 50),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5330,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z6917,Z2411,Z2411⟩,Z3311⟩,⟨⟨Z749,(R Z4759 u8 8),Z749,Z749⟩,⟨(R u91 Z1598 91),Z5736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u52 (R Z2668 u50 50) 52) u56 56),(R Z7143 u71 71),(R (R u52 (R Z2668 u50 50) 52) u56 56),(R (R u52 (R Z2668 u50 50) 52) u56 56)⟩,Z3546⟩,⟨⟨(R u91 Z964 91),(R Z4886 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),Z6100,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7658,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3824⟩⟩,⟨⟨⟨Z190,(R Z4240 u56 56),Z190,Z190⟩,⟨Z1247,Z5135,Z1247,Z1247⟩,⟨(R u108 Z2275 108),Z6770,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u94 Z3200 94)⟩,⟨⟨(R u108 Z610 108),Z4556,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1483 94),Z5401,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2438,Z6980,Z2438,Z2438⟩,Z3352⟩,⟨⟨Z783,(R Z4783 u8 8),Z783,Z783⟩,⟨Z1642,Z5782,Z1642,Z1642⟩,⟨Z2762,(R Z7172 u71 71),Z2762,Z2762⟩,Z3619⟩,⟨⟨Z1021,Z4908,Z1021,Z1021⟩,⟨(R u37 Z1961 37),Z6246,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),Z7782,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R (R Z4028 u8 8) u50 50),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4989,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2102 121),Z6486,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z322 u8 8),Z4340,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),(R Z5182 u50 50),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6851,Z2342,Z2342⟩,Z3263⟩,⟨⟨Z673,(R Z4652 u50 50),Z673,Z673⟩,⟨(R u94 Z1545 94),Z5529,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2485 u104 104),Z7036,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3420⟩,⟨⟨Z815,(R Z4831 u8 8),Z815,Z815⟩,⟨Z1773,(R Z5869 u56 56),Z1773,Z1773⟩,⟨Z2806,Z7387,Z2806,Z2806⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u50 50),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1176 85),Z5060,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2207,(R Z6622 u104 104),Z2207,Z2207⟩,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z450 65),Z4440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z5244,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,Z6881,Z2380,Z2380⟩,Z3297⟩,⟨⟨(R u94 Z711 94),(R Z4712 u56 56),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1570 27),Z5636,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z7081 u71 71),Z2632,Z2632⟩,Z3465⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4862 u8 8) u50 50),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u34 Z1831 34),Z6040,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2855,Z7476,Z2855,Z2855⟩,Z3758⟩⟩,⟨⟨⟨Z177,Z4184,Z177,Z177⟩,⟨Z1228,Z5110,Z1228,Z1228⟩,⟨(R u108 Z2263 108),Z6728,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u91 Z555 91),Z4508,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z5363,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z6929,Z2420,Z2420⟩,Z3315⟩,⟨⟨Z757,(R Z4765 u8 8),Z757,Z757⟩,⟨Z1626,(R Z5748 u56 56),Z1626,Z1626⟩,⟨Z2700,(R (R Z7149 u71 71) u104 104),Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u91 Z979 91),(R (R Z4891 u8 8) u50 50),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R Z6124 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),(R Z7665 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4256,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1253,Z5156,Z1253,Z1253⟩,⟨(R u37 Z2291 37),Z6776,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u94 Z3204 94)⟩,⟨⟨Z621,Z4572,Z621,Z621⟩,⟨(R u94 Z1528 94),(R Z5414 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2445,Z7006,Z2445,Z2445⟩,Z3372⟩,⟨⟨Z790,(R (R Z4793 u8 8) u50 50),Z790,Z790⟩,⟨(R u94 Z1646 94),(R Z5796 u50 50),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7334,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3635⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z4917 u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1971 37),Z6276,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z7789,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4997,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u34 (R u10 Z2135 10) 34),Z6584,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z390,Z4360,Z390,Z390⟩,⟨(R u91 Z1382 91),(R Z5189 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),(R Z6857 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3268⟩,⟨⟨Z680,Z4664,Z680,Z680⟩,⟨(R u94 Z1549 94),(R Z5583 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u121 Z2525 121),(R (R Z7060 u71 71) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3437⟩,⟨⟨Z819,(R Z4838 u8 8),Z819,Z819⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨(R Z2829 u56 56),Z7429,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1187 85),(R Z5067 u50 50),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2251 108),Z6662,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z475 10),(R Z4456 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1400 27),(R Z5292 u50 50),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R Z6889 u71 71),Z2389,Z2389⟩,Z3301⟩,⟨⟨(R Z719 u74 74),Z4728,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1584 91),(R Z5674 u50 50),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2642 u116 116),(R Z7113 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3489⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u50 50),(R (R Z4872 u8 8) u56 56),(R (R u18 (R Z907 u2 2) 18) u50 50),(R (R u18 (R Z907 u2 2) 18) u50 50)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6070 u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2887,Z7482,Z2887,Z2887⟩,Z3799⟩⟩,⟨⟨⟨Z182,Z4204,Z182,Z182⟩,⟨Z1235,Z5120,Z1235,Z1235⟩,⟨(R u108 Z2267 108),(R Z6736 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3192⟩,⟨⟨(R u10 Z576 10),Z4524,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5375,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2429,(R Z6938 u104 104),Z2429,Z2429⟩,Z3321⟩,⟨⟨Z773,(R Z4769 u8 8),Z773,Z773⟩,⟨(R Z1630 u30 30),(R Z5770 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 Z2734 101),(R Z7160 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3593⟩,⟨⟨Z989,(R (R Z4899 u8 8) u56 56),Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6140 u71 71) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2933 121),Z7679,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4280,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5167,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),Z6787,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3232⟩,⟨⟨Z642,Z4588,Z642,Z642⟩,⟨(R u94 Z1532 94),(R Z5439 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2455,(R Z7011 u104 104),Z2455,Z2455⟩,Z3378⟩,⟨⟨(R Z799 u8 8),(R Z4801 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1650,(R (R Z5839 u50 50) u56 56),Z1650,Z1650⟩,⟨Z2790,Z7340,Z2790,Z2790⟩,Z3642⟩,⟨⟨(R u85 Z1077 85),Z4928,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1995 101),Z6332,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2973 121),(R Z7806 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5020,Z1137,Z1137⟩,⟨Z2170,(R Z6606 u104 104),Z2170,Z2170⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4388,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1387 91),(R Z5202 u50 50),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,(R Z6862 u104 104),Z2361,Z2361⟩,Z3276⟩,⟨⟨(R u10 Z689 10),(R (R Z4680 u50 50) u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1553,Z5595,Z1553,Z1553⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7067 u71 71),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3445⟩,⟨⟨Z824,(R Z4846 u8 8),Z824,Z824⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨Z2837,Z7456,Z2837,Z2837⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,Z5076,Z1202,Z1202⟩,⟨(R u108 Z2255 108),Z6706,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4472,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u27 Z1404 27),(R Z5301 u50 50),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R Z6896 u71 71),Z2404,Z2404⟩,Z3307⟩,⟨⟨Z729,(R (R Z4747 u8 8) u56 56),Z729,Z729⟩,⟨(R u91 Z1591 91),Z5714,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2655 52),(R (R Z7137 u71 71) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3538⟩,⟨⟨(R u27 Z945 27),(R (R Z4879 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6084,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7652 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3816⟩⟩,⟨⟨⟨Z186,Z4224,Z186,Z186⟩,⟨Z1241,Z5130,Z1241,Z1241⟩,⟨(R u108 Z2271 108),(R Z6745 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3196⟩,⟨⟨(R u108 Z598 108),(R Z4540 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1476 94),Z5380,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2433,Z6973,Z2433,Z2433⟩,Z3337⟩,⟨⟨Z777,(R Z4777 u8 8),Z777,Z777⟩,⟨(R u94 Z1635 94),(R Z5774 u50 50),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7165 u71 71),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3613⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R Z4903 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6160 u71 71),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2939 121),(R Z7771 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3868⟩⟩,⟨⟨⟨Z287,(R Z4300 u56 56),Z287,Z287⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5174 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),Z6792,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245⟩,⟨⟨Z654,Z4604,Z654,Z654⟩,⟨(R u94 Z1537 94),(R Z5475 u50 50),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2465,Z7022,Z2465,Z2465⟩,Z3385⟩,⟨⟨Z806,(R (R Z4809 u8 8) u56 56),Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5849 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2796,Z7369,Z2796,Z2796⟩,Z3661⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4934,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6469,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7811 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z3996 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4016 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z1108 18),Z4979,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u121 Z2093 121),Z6481,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7835,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4328,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1365 27),(R (R Z5179 u50 50) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z6826,Z2329,Z2329⟩,Z3259⟩,⟨⟨(R Z670 u69 69),Z4624,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1542 94),(R Z5504 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u108 Z2474 108),Z7029,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3413⟩,⟨⟨Z812,(R Z4827 u8 8),Z812,Z812⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R Z5857 u50 50) u56 56),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨Z2803,(R Z7376 u104 104),Z2803,Z2803⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4088,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R Z1169 u21 21),(R (R Z5043 u50 50) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2201 108),(R Z6612 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4428,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1392 91),Z5240,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z6875,Z2377,Z2377⟩,Z3292⟩,⟨⟨(R u94 Z705 94),Z4700,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1564 27),Z5616,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R Z7077 u71 71),Z2594,Z2594⟩,Z3460⟩,⟨⟨Z829,(R Z4857 u8 8),Z829,Z829⟩,⟨(R u52 Z1824 52),Z6022,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2843,(R Z7466 u104 104),Z2843,Z2843⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z4168 u50 50),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5103,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R Z6723 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z544 91),Z4496,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5340,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z6923,Z2414,Z2414⟩,Z3312⟩,⟨⟨Z751,(R Z4761 u8 8),Z751,Z751⟩,⟨Z1603,Z5737,Z1603,Z1603⟩,⟨(R (R u52 (R Z2669 u50 50) 52) u56 56),(R Z7144 u71 71),(R (R u52 (R Z2669 u50 50) 52) u56 56),(R (R u52 (R Z2669 u50 50) 52) u56 56)⟩,Z3550⟩,⟨⟨(R u91 Z967 91),(R Z4887 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R Z6106 u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2915 57),(R Z7661 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3825⟩⟩,⟨⟨⟨Z191,Z4244,Z191,Z191⟩,⟨Z1248,Z5136,Z1248,Z1248⟩,⟨Z2276,(R Z6771 u104 104),Z2276,Z2276⟩,Z3201⟩,⟨⟨(R u108 Z611 108),Z4560,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1487 85),(R Z5403 u50 50),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2439,(R Z7001 u104 104),Z2439,Z2439⟩,Z3353⟩,⟨⟨Z784,(R Z4784 u8 8),Z784,Z784⟩,⟨(R u94 Z1643 94),(R Z5785 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),(R Z7299 u104 104),(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩,Z3620⟩,⟨⟨Z1032,Z4909,Z1032,Z1032⟩,⟨(R u37 Z1962 37),(R Z6262 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2944 121),Z7784,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1124 85),Z4992,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2109 121),Z6490,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z323 u8 8),(R Z4348 u50 50),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),Z5185,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6853,Z2345,Z2345⟩,Z3264⟩,⟨⟨Z675,Z4656,Z675,Z675⟩,⟨(R u94 Z1546 94),(R Z5547 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u121 Z2516 121),(R Z7053 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩,⟨⟨Z816,(R (R Z4834 u8 8) u56 56),Z816,Z816⟩,⟨(R Z1787 u33 33),(R Z5870 u56 56),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2821,Z7390,Z2821,Z2821⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4108 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1178 85),Z5061,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2209,(R Z6626 u104 104),Z2209,Z2209⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z455 u74 74),Z4444,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1397 27),Z5245,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,Z6882,Z2381,Z2381⟩,Z3298⟩,⟨⟨Z712,(R Z4716 u56 56),Z712,Z712⟩,⟨(R u27 Z1571 27),(R (R Z5639 u50 50) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2636,(R Z7109 u71 71),Z2636,Z2636⟩,Z3469⟩,⟨⟨(R u18 Z885 18),(R Z4867 u8 8),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6042,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨Z2856,Z7478,Z2856,Z2856⟩,Z3760⟩⟩,⟨⟨⟨Z178,Z4188,Z178,Z178⟩,⟨Z1232,Z5113,Z1232,Z1232⟩,⟨(R u108 Z2264 108),Z6729,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3186⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5366,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,Z6930,Z2424,Z2424⟩,Z3316⟩,⟨⟨Z760,(R Z4766 u8 8),Z760,Z760⟩,⟨(R Z1627 u30 30),(R Z5749 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u37 Z2703 37),(R (R Z7150 u71 71) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3578⟩,⟨⟨(R u91 Z980 91),(R (R Z4892 u8 8) u50 50),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R Z6134 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R Z7666 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4268,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1254,(R Z5159 u50 50),Z1254,Z1254⟩,⟨(R u37 Z2294 37),Z6777,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3205⟩,⟨⟨Z630,(R Z4576 u56 56),Z630,Z630⟩,⟨(R u94 Z1529 94),Z5415,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2449,Z7007,Z2449,Z2449⟩,Z3373⟩,⟨⟨Z793,(R (R Z4795 u8 8) u56 56),Z793,Z793⟩,⟨(R u94 Z1647 94),(R (R Z5803 u50 50) u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R (R Z2779 u38 38) u50 50) u56 56),(R Z7335 u104 104),(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R (R Z2779 u38 38) u50 50) u56 56)⟩,Z3637⟩,⟨⟨(R Z1040 u116 116),Z4919,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1972 37),Z6302,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),Z7795,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1131 85),Z4999,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2144 108),Z6590,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z391,Z4368,Z391,Z391⟩,⟨(R u91 Z1383 91),Z5190,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),(R Z6858 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨(R u10 Z682 10),Z4668,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u94 Z1550 94),Z5589,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u121 Z2529 121),(R Z7062 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3439⟩,⟨⟨Z820,(R Z4842 u8 8),Z820,Z820⟩,⟨Z1813,Z5956,Z1813,Z1813⟩,⟨(R Z2830 u56 56),Z7431,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1189 85),Z5068,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),Z6672,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z478 10),Z4460,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1401 27),(R Z5294 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R Z6892 u71 71),Z2392,Z2392⟩,Z3303⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u91 Z1585 91),Z5688,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u116 116),(R Z7115 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3491⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u50 50),(R Z4874 u8 8),(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨(R u37 Z1879 37),(R Z6072 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2889,Z7486,Z2889,Z2889⟩,Z3810⟩⟩,⟨⟨⟨Z183,Z4212,Z183,Z183⟩,⟨Z1236,Z5122,Z1236,Z1236⟩,⟨(R u108 Z2268 108),(R (R Z6740 u71 71) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u10 Z577 10),Z4528,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5376 u50 50),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩,Z3322⟩,⟨⟨(R Z774 u71 71),(R Z4771 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1631,Z5771,Z1631,Z1631⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7161 u71 71),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3594⟩,⟨⟨(R u18 Z992 18),(R (R Z4900 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1939 101),(R Z6146 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2934 121),Z7680,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4284,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5168 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),Z6788,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨Z643,Z4592,Z643,Z643⟩,⟨(R u94 Z1533 94),(R Z5458 u50 50),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2458 u44 44),(R Z7013 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3380⟩,⟨⟨(R Z801 u8 8),(R Z4805 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1651,(R Z5841 u50 50),Z1651,Z1651⟩,⟨Z2792,(R Z7362 u104 104),Z2792,Z2792⟩,Z3644⟩,⟨⟨(R u85 Z1079 85),Z4929,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1996 101),Z6348,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2974 121),(R Z7807 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1141 94),Z5029,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2193 u44 44),(R Z6608 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4396,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1388 91),(R Z5216 u50 50),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2365,Z6869,Z2365,Z2365⟩,Z3277⟩,⟨⟨(R Z695 u30 30),(R Z4684 u50 50),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1554 27),Z5596,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z7070 u71 71),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3446⟩,⟨⟨Z825,(R Z4847 u8 8),Z825,Z825⟩,⟨Z1818,(R Z5998 u104 104),Z1818,Z1818⟩,⟨Z2839,Z7460,Z2839,Z2839⟩,Z3746⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,⟨Z1203,Z5078,Z1203,Z1203⟩,⟨(R u108 Z2256 108),(R Z6713 u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3155⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨(R u91 Z1421 91),(R Z5302 u50 50),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R Z6898 u71 71),Z2406,Z2406⟩,Z3308⟩,⟨⟨Z733,(R Z4752 u8 8),Z733,Z733⟩,⟨(R u91 Z1592 91),Z5716,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2656 52),(R Z7139 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3539⟩,⟨⟨(R u27 Z951 27),(R Z4882 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6090,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7654,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3817⟩⟩,⟨⟨⟨Z187,Z4228,Z187,Z187⟩,⟨Z1243,Z5131,Z1243,Z1243⟩,⟨(R u108 Z2272 108),(R Z6746 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u108 Z600 108),Z4544,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1477 94),Z5381,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2434,(R Z6974 u104 104),Z2434,Z2434⟩,Z3339⟩,⟨⟨Z778,(R (R Z4778 u8 8) u50 50),Z778,Z778⟩,⟨(R u94 Z1636 94),(R (R Z5775 u50 50) u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7166 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3614⟩,⟨⟨(R u18 Z1003 18),Z4904,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1958,(R Z6162 u71 71),Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R Z7773 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3873⟩⟩,⟨⟨⟨Z289,Z4304,Z289,Z289⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5175,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),Z6820,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3246⟩,⟨⟨(R Z665 u69 69),(R Z4608 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1538 94),(R Z5490 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u108 Z2467 108),Z7024,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3386⟩,⟨⟨Z807,(R Z4810 u8 8),Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5851,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2797,(R Z7371 u104 104),Z2797,Z2797⟩,Z3663⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4935,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6470,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2978 121),(R Z7815 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4000 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u8 8),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1111,Z4981,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z6482,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,Z7836,Z2998,Z2998⟩⟩,⟨⟨(R Z298 u69 69),Z4332,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1372 27),(R Z5180 u50 50),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2335,(R Z6848 u104 104),Z2335,Z2335⟩,Z3260⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨(R u94 Z1543 94),(R Z5505 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2477,Z7030,Z2477,Z2477⟩,Z3415⟩,⟨⟨Z813,(R Z4828 u8 8),Z813,Z813⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R Z5858 u50 50) u56 56),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨Z2804,Z7383,Z2804,Z2804⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,⟨(R Z1170 u21 21),(R Z5052 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2203 108),(R Z6618 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z443 65),Z4432,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R Z5241 u50 50),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6876,Z2378,Z2378⟩,Z3294⟩,⟨⟨Z706,Z4704,Z706,Z706⟩,⟨(R u27 Z1565 27),Z5625,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2600 52),(R Z7079 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3462⟩,⟨⟨Z830,(R Z4858 u8 8),Z830,Z830⟩,⟨(R u52 Z1828 52),(R Z6030 u71 71),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2853,(R Z7467 u104 104),Z2853,Z2853⟩,Z3756⟩⟩,⟨⟨⟨Z172,(R Z4176 u56 56),Z172,Z172⟩,⟨(R (R Z1226 u8 8) u56 56),Z5107,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),Z6725,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z548 91),(R Z4500 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5341,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,(R Z6924 u104 104),Z2416,Z2416⟩,Z3313⟩,⟨⟨Z753,(R (R Z4762 u8 8) u50 50),Z753,Z753⟩,⟨Z1606,(R (R Z5739 u50 50) u56 56),Z1606,Z1606⟩,⟨(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R Z7146 u71 71) u104 104),(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R u52 (R Z2670 u50 50) 52) u56 56)⟩,Z3572⟩,⟨⟨(R u91 Z971 91),(R Z4888 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R Z6110 u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2917 57),(R Z7662 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3830⟩⟩,⟨⟨⟨Z192,Z4248,Z192,Z192⟩,⟨Z1249,(R Z5144 u56 56),Z1249,Z1249⟩,⟨(R u37 Z2278 37),Z6773,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z612 u74 74),Z4564,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1493 85),(R (R Z5404 u50 50) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2443,Z7003,Z2443,Z2443⟩,Z3357⟩,⟨⟨Z787,(R Z4789 u8 8),Z787,Z787⟩,⟨(R u94 Z1644 94),Z5787,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R (R Z2776 u38 38) u50 50) u56 56),Z7301,(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R (R Z2776 u38 38) u50 50) u56 56)⟩,Z3632⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4913,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1969 37),(R Z6264 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2945 121),Z7785,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4036 u8 8) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1125 85),Z4993,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2112,(R Z6570 u104 104),Z2112,Z2112⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z324 u8 8),Z4352,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5187 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,Z3265⟩,⟨⟨(R u10 Z676 10),(R Z4657 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1547 94),Z5550,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2519 121),(R Z7056 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3433⟩,⟨⟨Z817,(R Z4835 u8 8),Z817,Z817⟩,⟨(R Z1788 u33 33),(R Z5871 u56 56),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2824,Z7397,Z2824,Z2824⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4112,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5065,Z1181,Z1181⟩,⟨Z2222,(R Z6628 u104 104),Z2222,Z2222⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z471 10),(R Z4448 u50 50),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1398 27),(R Z5271 u50 50),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z6883,Z2382,Z2382⟩,Z3299⟩,⟨⟨(R u94 Z713 94),(R Z4720 u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1572 27),(R Z5648 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,(R (R Z7110 u71 71) u104 104),Z2639,Z2639⟩,Z3470⟩,⟨⟨(R u18 Z894 18),(R Z4869 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u52 Z1837 52),Z6054,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2857,Z7480,Z2857,Z2857⟩,Z3762⟩⟩,⟨⟨⟨Z179,Z4192,Z179,Z179⟩,⟨Z1233,Z5115,Z1233,Z1233⟩,⟨(R u108 Z2265 108),Z6730,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3187⟩,⟨⟨Z560,Z4516,Z560,Z560⟩,⟨(R u91 Z1430 91),Z5370,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,Z3317⟩,⟨⟨(R Z771 u71 71),(R Z4767 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1628 u30 30),(R Z5755 u50 50),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u101 Z2729 101),(R (R Z7151 u71 71) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨(R u91 Z982 91),(R (R Z4893 u8 8) u50 50),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R Z6136 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7673,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4272,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5161 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2296 37),Z6778,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3211⟩,⟨⟨Z639,Z4580,Z639,Z639⟩,⟨(R u94 Z1530 94),Z5417,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2450,Z7008,Z2450,Z2450⟩,Z3375⟩,⟨⟨Z796,(R Z4796 u8 8),Z796,Z796⟩,⟨(R u94 Z1648 94),(R Z5805 u50 50),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2781,Z7337,Z2781,Z2781⟩,Z3639⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4924,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1973 37),(R Z6318 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2952 57),(R Z7803 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1135 94),Z5000,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2155 108),Z6598,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z393,Z4380,Z393,Z393⟩,⟨(R u91 Z1384 91),Z5191,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),(R Z6860 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3271⟩,⟨⟨(R u10 Z684 10),Z4672,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u94 Z1551 94),Z5591,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2537,(R Z7065 u71 71),Z2537,Z2537⟩,Z3441⟩,⟨⟨Z822,(R (R Z4843 u8 8) u50 50),Z822,Z822⟩,⟨Z1814,(R Z5958 u71 71),Z1814,Z1814⟩,⟨(R Z2831 u56 56),(R Z7453 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u71 71),(R Z5069 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2253 108),Z6688,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4464,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u27 Z1402 27),(R (R Z5299 u50 50) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R (R Z6893 u71 71) u104 104),Z2401,Z2401⟩,Z3304⟩,⟨⟨Z726,(R Z4733 u8 8),Z726,Z726⟩,⟨(R u91 Z1586 91),(R (R Z5694 u50 50) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2645 u116 116),(R Z7116 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3495⟩,⟨⟨Z936,(R Z4876 u8 8),Z936,Z936⟩,⟨(R u37 Z1880 37),Z6078,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2894,Z7487,Z2894,Z2894⟩,Z3811⟩⟩,⟨⟨⟨Z184,Z4216,Z184,Z184⟩,⟨Z1237,(R Z5123 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2269 108),(R Z6742 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u94 Z3194 94)⟩,⟨⟨(R Z590 u44 44),(R Z4532 u50 50),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1470 u30 30),(R Z5378 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z6943,Z2431,Z2431⟩,Z3326⟩,⟨⟨(R Z775 u71 71),(R Z4773 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1632 u30 30),Z5772,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u101 Z2738 101),(R Z7162 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3595⟩,⟨⟨(R u18 Z1000 18),(R Z4901 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1940 101),(R Z6150 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2935 121),Z7685,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4292 u50 50),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5172 u50 50),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z6790,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z644,Z4596,Z644,Z644⟩,⟨(R u94 Z1534 94),(R Z5467 u50 50),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u108 Z2462 108),(R Z7014 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3382⟩,⟨⟨Z804,(R Z4806 u8 8),Z804,Z804⟩,⟨Z1652,(R Z5847 u56 56),Z1652,Z1652⟩,⟨Z2794,Z7364,Z2794,Z2794⟩,Z3645⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4930,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z6458,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2975 121),(R Z7809 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z5034,Z1148,Z1148⟩,⟨(R Z2195 u44 44),(R Z6609 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4412,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1389 91),Z5237,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6871,Z2374,Z2374⟩,Z3280⟩,⟨⟨Z699,(R Z4688 u50 50),Z699,Z699⟩,⟨(R u27 Z1558 27),Z5598,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R Z7073 u71 71),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3449⟩,⟨⟨Z826,(R Z4852 u8 8),Z826,Z826⟩,⟨(R u34 Z1819 34),(R Z6000 u104 104),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2840,(R Z7462 u104 104),Z2840,Z2840⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4156,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1206,(R Z5082 u50 50),Z1206,Z1206⟩,⟨(R u108 Z2257 108),Z6715,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3158⟩,⟨⟨(R u27 Z518 27),Z4484,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z5317,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R Z6899 u71 71),Z2407,Z2407⟩,Z3309⟩,⟨⟨Z739,(R Z4755 u8 8),Z739,Z739⟩,⟨(R u91 Z1596 91),(R Z5732 u50 50),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2657 52),(R Z7140 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3540⟩,⟨⟨(R u27 Z954 27),(R (R Z4883 u8 8) u50 50),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6094,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2909 u104 104),Z7655,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3820⟩⟩,⟨⟨⟨Z188,(R Z4232 u50 50),Z188,Z188⟩,⟨Z1245,Z5133,Z1245,Z1245⟩,⟨(R u108 Z2273 108),(R Z6747 u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3198⟩,⟨⟨Z608,Z4548,Z608,Z608⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5384 u50 50),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2435,Z6976,Z2435,Z2435⟩,Z3341⟩,⟨⟨Z780,(R Z4781 u8 8),Z780,Z780⟩,⟨Z1640,(R Z5776 u50 50),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7170 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3615⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4905,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u37 Z1959 37),(R Z6164 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R Z7774 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3874⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4308,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R Z6821 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3251⟩,⟨⟨(R Z666 u69 69),Z4612,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1539 94),(R Z5494 u50 50),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u108 Z2468 108),Z7025,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3388⟩,⟨⟨Z808,(R Z4811 u8 8),Z808,Z808⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5852,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2800,(R Z7372 u104 104),Z2800,Z2800⟩,Z3665⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4940,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6471,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2979 121),(R Z7816 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4004 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4024 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z1114 18),Z4983,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u121 Z2100 121),Z6483,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7842,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z321 u8 8),Z4336,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1377 27),(R Z5181 u50 50),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6850,Z2341,Z2341⟩,Z3262⟩,⟨⟨(R u10 Z672 10),Z4648,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u94 Z1544 94),Z5507,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u108 Z2480 108),Z7035,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3417⟩,⟨⟨Z814,(R Z4829 u8 8),Z814,Z814⟩,⟨Z1765,(R (R Z5859 u50 50) u56 56),Z1765,Z1765⟩,⟨Z2805,Z7385,Z2805,Z2805⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4096,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1175 85),Z5059,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2205 108),(R Z6620 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),Z5242,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z6877,Z2379,Z2379⟩,Z3295⟩,⟨⟨(R u94 Z707 94),Z4708,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1566 27),(R Z5634 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2606,(R Z7080 u71 71),Z2606,Z2606⟩,Z3463⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4861 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u52 (R u34 Z1830 34) 52),Z6038,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨Z2854,Z7474,Z2854,Z2854⟩,Z3757⟩⟩,⟨⟨⟨Z174,Z4180,Z174,Z174⟩,⟨(R (R Z1227 u8 8) u56 56),Z5108,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),Z6726,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3182 u30 30)⟩,⟨⟨(R u91 Z550 91),Z4504,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5356,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z6926,Z2418,Z2418⟩,Z3314⟩,⟨⟨Z754,(R (R Z4764 u8 8) u56 56),Z754,Z754⟩,⟨Z1615,(R Z5747 u56 56),Z1615,Z1615⟩,⟨(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R Z7147 u71 71) u104 104),(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R u52 (R Z2673 u50 50) 52) u56 56)⟩,Z3574⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4890 u8 8) u50 50) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z6122 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2924 57),(R Z7664 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3833⟩⟩,⟨⟨⟨Z193,Z4252,Z193,Z193⟩,⟨Z1251,(R Z5151 u50 50),Z1251,Z1251⟩,⟨(R u37 Z2285 37),Z6774,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u94 Z3203 94)⟩,⟨⟨Z618,(R Z4568 u50 50),Z618,Z618⟩,⟨(R u94 Z1527 94),(R Z5405 u50 50),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2444,Z7004,Z2444,Z2444⟩,Z3359⟩,⟨⟨Z789,(R Z4792 u8 8),Z789,Z789⟩,⟨(R u94 Z1645 94),Z5788,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7304,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3633⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4916,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1970 37),Z6270,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2947 57),Z7786,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4040 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4995,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2117,(R Z6572 u104 104),Z2117,Z2117⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z326,(R Z4356 u56 56),Z326,Z326⟩,⟨(R u91 Z1381 91),(R Z5188 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6855,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3267⟩,⟨⟨(R u10 Z678 10),(R Z4660 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u94 Z1548 94),(R Z5576 u50 50),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u121 Z2523 121),(R Z7059 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩,⟨⟨Z818,(R Z4837 u8 8),Z818,Z818⟩,⟨(R Z1791 u33 33),Z5907,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2827 u56 56),(R Z7426 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨(R u108 Z2250 108),Z6656,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z472 10),Z4452,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1399 27),Z5276,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R Z6886 u71 71),Z2388,Z2388⟩,Z3300⟩,⟨⟨(R u94 Z717 94),Z4724,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1580 91),Z5671,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2641 u116 116),(R Z7112 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3472⟩,⟨⟨(R (R u18 (R Z906 u2 2) 18) u50 50),(R (R Z4870 u8 8) u50 50),(R (R u18 (R Z906 u2 2) 18) u50 50),(R (R u18 (R Z906 u2 2) 18) u50 50)⟩,⟨(R u108 Z1853 108),Z6066,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2858,Z7481,Z2858,Z2858⟩,Z3763⟩⟩,⟨⟨⟨Z180,Z4196,Z180,Z180⟩,⟨Z1234,Z5117,Z1234,Z1234⟩,⟨(R u108 Z2266 108),(R Z6733 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u94 Z3188 94)⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2428,Z6934,Z2428,Z2428⟩,Z3319⟩,⟨⟨(R Z772 u71 71),(R Z4768 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1629 u30 30),(R Z5764 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u101 Z2732 101),(R Z7158 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩,⟨⟨Z985,(R (R Z4898 u8 8) u56 56),Z985,Z985⟩,⟨(R u101 Z1901 101),(R (R Z6138 u71 71) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7675,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4276,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5163,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6785 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨Z640,Z4584,Z640,Z640⟩,⟨(R u94 Z1531 94),(R Z5427 u56 56),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2451,(R Z7010 u104 104),Z2451,Z2451⟩,Z3376⟩,⟨⟨(R Z798 u8 8),(R Z4797 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1649,Z5829,Z1649,Z1649⟩,⟨Z2784,Z7338,Z2784,Z2784⟩,Z3641⟩,⟨⟨(R u85 Z1070 85),Z4927,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),(R Z6320 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2953 57),(R Z7805 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1136 94),(R Z5017 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6600,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3052⟩,⟨⟨Z396,Z4384,Z396,Z396⟩,⟨(R u91 Z1385 91),Z5192,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),(R Z6861 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3274⟩,⟨⟨Z686,(R Z4676 u50 50),Z686,Z686⟩,⟨(R u94 Z1552 94),Z5593,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7066 u71 71),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3443⟩,⟨⟨Z823,(R Z4844 u8 8),Z823,Z823⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨Z2834,Z7455,Z2834,Z2834⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5075,Z1201,Z1201⟩,⟨(R u108 Z2254 108),Z6702,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4468,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u27 Z1403 27),(R Z5300 u50 50),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R Z6895 u71 71),Z2403,Z2403⟩,Z3305⟩,⟨⟨Z728,(R Z4738 u8 8),Z728,Z728⟩,⟨(R u91 Z1590 91),(R Z5713 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R Z7117 u71 71),Z2646,Z2646⟩,Z3496⟩,⟨⟨(R u27 Z941 27),(R (R Z4877 u8 8) u50 50),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z6082,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2900,Z7488,Z2900,Z2900⟩,Z3813⟩⟩,⟨⟨⟨Z185,Z4220,Z185,Z185⟩,⟨Z1240,Z5128,Z1240,Z1240⟩,⟨(R u108 Z2270 108),(R Z6743 u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3195⟩,⟨⟨Z596,Z4536,Z596,Z596⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5379,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2432,Z6945,Z2432,Z2432⟩,Z3327⟩,⟨⟨(R Z776 u71 71),(R Z4776 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1634 94),Z5773,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 Z2740 101),(R Z7164 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3596⟩,⟨⟨(R u18 Z1001 18),(R Z4902 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1941 101),(R Z6158 u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),(R Z7770 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3866⟩⟩,⟨⟨⟨Z285,Z4296,Z285,Z285⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5173,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),Z6791,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨Z647,(R Z4600 u50 50),Z647,Z647⟩,⟨(R u94 Z1536 94),Z5472,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2464,(R Z7015 u104 104),Z2464,Z2464⟩,Z3384⟩,⟨⟨Z805,(R (R Z4807 u8 8) u50 50),Z805,Z805⟩,⟨Z1657,(R Z5848 u56 56),Z1657,Z1657⟩,⟨Z2795,Z7368,Z2795,Z2795⟩,Z3649⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4932,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6462 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2976 121),(R Z7810 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1156,(R Z5036 u50 50),Z1156,Z1156⟩,⟨(R u108 Z2197 108),(R Z6610 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4416,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1390 91),Z5238,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2375,Z6872,Z2375,Z2375⟩,Z3283⟩,⟨⟨(R u94 Z700 94),(R Z4692 u50 50),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1559 27),(R Z5602 u50 50),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7074 u71 71) u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3451⟩,⟨⟨Z827,(R (R Z4855 u8 8) u56 56),Z827,Z827⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6018,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨Z2841,(R Z7463 u104 104),Z2841,Z2841⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z4160,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1212,(R Z5098 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2258 108),Z6716,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3160⟩,⟨⟨(R u27 Z522 27),Z4488,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),(R Z5321 u50 50),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2408,(R Z6900 u71 71),Z2408,Z2408⟩,Z3310⟩,⟨⟨Z747,(R Z4756 u8 8),Z747,Z747⟩,⟨(R u91 Z1597 91),(R Z5734 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2667 52),(R Z7142 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3545⟩,⟨⟨(R u27 Z956 27),(R (R Z4885 u8 8) u56 56),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1890 101),Z6098,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7657,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3823⟩⟩,⟨⟨⟨Z189,Z4236,Z189,Z189⟩,⟨Z1246,(R Z5134 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2274 108),Z6767,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u108 Z609 108),Z4552,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5399 u56 56),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2437,Z6977,Z2437,Z2437⟩,Z3351⟩,⟨⟨Z781,(R Z4782 u8 8),Z781,Z781⟩,⟨Z1641,(R Z5778 u50 50),Z1641,Z1641⟩,⟨Z2753,(R Z7171 u71 71),Z2753,Z2753⟩,Z3616⟩,⟨⟨(R u52 Z1008 52),Z4907,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1960 37),(R Z6166 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),(R Z7775 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3875⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4312,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5177,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u101 Z2322 101),Z6823,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨(R Z668 u69 69),Z4616,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1540 94),(R (R Z5495 u50 50) u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2471,Z7026,Z2471,Z2471⟩,Z3390⟩,⟨⟨Z809,(R Z4812 u8 8),Z809,Z809⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R Z5853 u50 50) u56 56),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,⟨Z2801,(R Z7374 u104 104),Z2801,Z2801⟩,Z3666⟩,⟨⟨Z1095,(R Z4960 u50 50),Z1095,Z1095⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6473,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2980 121),(R Z7817 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4008 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29029 ok29029)
