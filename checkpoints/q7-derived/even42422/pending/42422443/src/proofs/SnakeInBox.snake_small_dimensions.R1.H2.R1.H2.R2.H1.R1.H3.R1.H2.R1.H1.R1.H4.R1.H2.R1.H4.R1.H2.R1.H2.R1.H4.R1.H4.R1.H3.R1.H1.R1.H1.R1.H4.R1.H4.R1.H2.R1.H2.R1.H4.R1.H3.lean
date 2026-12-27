import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s45563 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 10671579279) (lf 954870335869190202) (lf 10671579279) (lf 10671579279)) (node (lf 67624059232283) (lf 774711501327269928) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 891811144321777712) (lf 14832853147) (lf 14832853147))) (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 864776900026302492) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 1144008871808794668) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 7305649318299359805448) (lf 15503777959) (lf 15503777959))) (node (node (lf 679955) (lf 3539321) (lf 679955) (lf 679955)) (node (lf 4094009381) (lf 1080969473349779520) (lf 4094009381) (lf 4094009381)) (node (lf 12027664488512367419398) (lf 891787497708085256) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1859763) (lf 7305649321597894688782) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 1035935127148740636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8855301943827497320592) (lf 9297933718055750565916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1513262256791076936) (lf 1112510063769780238) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114816703) (lf 8117504237917893689392) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 109964249792584) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026781) (lf 7822257249148155150376) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 936852084572684348) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 918820095555379332) (lf 3539287) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515811) (lf 86871083057182) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 864793389479493690) (lf 17114325179) (lf 17114325179)) (node (lf 131956697792680) (lf 6493893502061884063756) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1243022086335823890) (lf 107214463729675) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 3288719399) (lf 125353990062176) (lf 3288719399) (lf 3288719399)) (node (lf 5436416009) (lf 720652909616037900) (lf 5436416009) (lf 5436416009)) (node (lf 16980549813) (lf 7305631313796454940698) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093911069) (lf 1080971123556745246) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 8855274910680699322396) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 936847139119169562) (lf 5704933395) (lf 5704933395)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 864779649611399312) (lf 1135024766928781398) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 68723570745373) (lf 9298185926231953539112) (lf 68723570745373) (lf 68723570745373)) (node (lf 139652608213150) (lf 5239505895649074839560) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 927837190414786694) (lf 3228003) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11342766245) (lf 837764098355052588) (lf 11342766245) (lf 11342766245)) (node (lf 11806208975238511067168) (lf 131949449314400) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1648386740367179854) (lf 7674566187574735667212) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 10671546503) (lf 126456924602470) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622125) (lf 6862900447727854010392) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695949) (lf 936825693676134412) (lf 1695949) (lf 1695949)) (node (lf 8523849851) (lf 8117459189826991996954) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682637) (lf 878300894926897196) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515687) (lf 1035913683048071196) (lf 1515687) (lf 1515687)) (node (lf 134155184283858) (lf 891800691847618592) (lf 134155184283858) (lf 134155184283858)) (lf 3211535))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 29140078370853) (lf 138551552344184) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 9297996777246626889772) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772475619) (lf 8117206978352254140424) (lf 15772475619) (lf 15772475619))) (node (node (lf 97317584773261) (lf 3309935) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550774947) (lf 900818891184865332) (lf 12550774947) (lf 12550774947)) (node (lf 12953526433) (lf 720650710592782344) (lf 12953526433) (lf 12953526433)) (node (lf 1007735) (lf 8117504218126684389388) (lf 1007735) (lf 1007735))) (node (node (lf 10805780617) (lf 1080971123154092056) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783081) (lf 6862945485923151052828) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 738668412200583182) (lf 5436465223) (lf 5436465223)) (node (lf 8389566525) (lf 8117504229121800667168) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551816850933027127318) (lf 107214061436974) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8120639541) (lf 6862945487022662680606) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 891811143516471332) (lf 14295834777) (lf 14295834777)) (lf 3277083)))) (node (node (node (node (lf 1161947396767301638) (lf 3424553) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 7010483411371519295630) (lf 1080971125435793466) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104750433446281242) (lf 9371720700947792756776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14698569883) (lf 936847140595564592) (lf 14698569883) (lf 14698569883))) (node (node (lf 147336437276682) (lf 3178833) (lf 147336437276682) (lf 147336437276682)) (node (lf 8412526037914533249156) (lf 85771571429404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 9298059828740921819182) (lf 4228341807) (lf 4228341807)) (node (lf 16175128777) (lf 7305703361494888349704) (lf 16175128777) (lf 16175128777))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 109960827240520) (lf 11879686309) (lf 11879686309)) (node (lf 127008023060679) (lf 936823494652878856) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389599349) (lf 7305703364793423233038) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 434227) (lf 8412499009715336232988) (lf 434227) (lf 434227)) (node (lf 114912858284177) (lf 1112477079225761818) (lf 114912858284177) (lf 114912858284177)) (node (lf 16980517057) (lf 8117504250012521594950) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910173) (lf 109964249989192) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 9297996775047603634216) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441811996) (lf 936857579513495603) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 1134993977180651550) (lf 1384489) (lf 1384489)) (node (lf 9371810785588751483038) (lf 8855464078357723643962) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7584129069) (lf 8117206980551277395980) (lf 7584129069) (lf 7584129069))) (node (node (lf 1243039680132513816) (lf 107212988088350) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 4228243471) (lf 125353990226020) (lf 4228243471) (lf 4228243471)) (node (lf 114912455614601) (lf 738667308125552652) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135041811574325428) (lf 6936714446720102334490) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 51131384602653) (lf 878296496611885096) (lf 51131384602653) (lf 51131384602653)) (node (lf 9002857885867424759972) (lf 7379562406379015110684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1112510064575086618) (lf 14698586323) (lf 14698586323)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 10699552943005363372067) (lf 13087211616) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95509714830349899919622172) (lf 6862999537914772619308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555735073) (lf 6493884492663606050824) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 88520417992845) (lf 3424615) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716705222821) (lf 1026915282704957484) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575613) (lf 1144039658134372452) (lf 12953575613) (lf 12953575613)) (node (lf 13503584177087937364014) (lf 7305649320498383061004) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 2214797335) (lf 139651064135806) (lf 2214797335) (lf 2214797335)) (node (lf 62126769446959) (lf 6641602569237720039448) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695939) (lf 990868890009886732) (lf 1695939) (lf 1695939)) (node (lf 8523833403) (lf 7305649331493499338784) (lf 8523833403) (lf 8523833403))) (node (node (lf 990879889489084556) (lf 954870334929666092) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1466535) (lf 1144000075715575836) (lf 1466535) (lf 1466535)) (node (lf 1540295949585793046) (lf 936836688792412192) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3326223))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773132750418941878306) (lf 756688309945958424) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139101174472877) (lf 7896107278036934131756) (lf 139101174472877) (lf 139101174472877)) (node (lf 827491) (lf 6936669400828223897608) (lf 827491) (lf 827491))) (node (node (lf 114909770817673) (lf 3391859) (lf 114909770817673) (lf 114909770817673)) (node (lf 128654538801314) (lf 1135006071808557108) (lf 128654538801314) (lf 128654538801314)) (node (lf 1728707) (lf 738665109102297096) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 6936669404126758780942) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 878288799225069596) (lf 1269787) (lf 1269787)) (node (lf 132503030849681) (lf 8412471988117571960860) (lf 132503030849681) (lf 132503030849681)) (node (lf 5302181903) (lf 846754799298174990) (lf 5302181903) (lf 5302181903)) (node (lf 16980598973) (lf 8117360116132747804708) (lf 16980598973) (lf 16980598973))) (node (node (lf 88521357615255) (lf 878304193998700596) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 8412490003615593103390) (lf 3825541145) (lf 3825541145)) (node (lf 14362935448) (lf 936847139790258212) (lf 14362935448) (lf 14362935448)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 53328528793629) (lf 954870336271843392) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685107355) (lf 9297942731852075089960) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057755) (lf 990890336124108848) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 86321394720901) (lf 3342673) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751782947) (lf 1134992877669023772) (lf 2751782947) (lf 2751782947)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 16175112361) (lf 7674692286165279014920) (lf 16175112361) (lf 16175112361))) (node (node (lf 1946361875) (lf 3359103) (lf 1946361875) (lf 1946361875)) (node (lf 11611185293) (lf 116557897007188) (lf 11611185293) (lf 11611185293)) (node (lf 7896134315035445444742) (lf 990866690986631176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389566565) (lf 7674692289463813898254) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 878300893987373086) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482931) (lf 9371729701549977747484) (lf 1482931) (lf 1482931)) (node (lf 941365585509941392) (lf 792718200235491354) (lf 941365585509941392) (lf 941365585509941392)) (lf 139654890127552))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (node (lf 88521223381137) (lf 1026937276360065108) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977645) (lf 864783495485456424) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135028616763703452) (lf 990900775847247923) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 9961593105864873598986) (lf 3277149) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339370061833) (lf 837761899331797032) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356162593) (lf 1080973869248675912) (lf 35738356162593) (lf 35738356162593)) (node (lf 200118633267244) (lf 6936669403027247153164) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 2080563207) (lf 107214464483380) (lf 2080563207) (lf 2080563207)) (node (lf 11879702671) (lf 138548129792120) (lf 11879702671) (lf 11879702671)) (node (lf 1712329) (lf 806241099718197260) (lf 1712329) (lf 1712329)) (node (lf 974935) (lf 6936768489915630878746) (lf 974935) (lf 974935))) (node (node (lf 51131384569869) (lf 878307491728326696) (lf 51131384569869) (lf 51131384569869)) (node (lf 516153) (lf 9298023790048298139676) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 1112479278651703328) (lf 1744981) (lf 1744981)) (lf 3326217))) (node (node (node (lf 40134925950983) (lf 3408193) (lf 40134925950983) (lf 40134925950983)) (node (lf 1368227) (lf 1080989267981631588) (lf 1368227) (lf 1368227)) (node (lf 106115557187757) (lf 810742498980167724) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556703776) (lf 8117197971152999383048) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 97316511015049) (lf 3195245) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524453) (lf 810743600102408238) (lf 12416524453) (lf 12416524453)) (node (lf 106115557171377) (lf 806221308240166920) (lf 106115557171377) (lf 106115557171377)) (node (lf 925745) (lf 7305703363693911605260) (lf 925745) (lf 925745))) (node (node (lf 3825475609) (lf 878297595049787416) (lf 3825475609) (lf 3825475609)) (node (lf 62126769446953) (lf 7084387477402337886232) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925315) (lf 806229005224329230) (lf 1925315) (lf 1925315)) (node (lf 16980598971) (lf 7305703374689027883040) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224588) (lf 1080971124496269356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2023615) (lf 9298185919634883772444) (lf 2023615) (lf 2023615)) (node (lf 1761431) (lf 990879885126164512) (lf 1761431) (lf 1761431)) (lf 3277077))) (node (node (node (lf 110512261177481) (lf 3375433) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517145063587) (lf 864774701003046936) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 8412670155297269645356) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 6051252706886319079432) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 3539315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1417261) (lf 1026922979286351930) (lf 1417261) (lf 1417261)) (node (lf 21743960136) (lf 792708304630841352) (lf 21743960136) (lf 21743960136)) (node (lf 2007219) (lf 6051252710184853962766) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 878300893853155356) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766673) (lf 6420241642551826022428) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448463) (lf 891811142040076302) (lf 14027448463) (lf 14027448463)) (node (lf 16980353213) (lf 7674737337554715590692) (lf 16980353213) (lf 16980353213))) (node (node (lf 88521357582479) (lf 107214464090164) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 8855301933377975222302) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 990890335318802468) (lf 8255152219) (lf 8255152219)) (lf 3244321)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 53328528777241) (lf 1080971125838446656) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 810740299956912168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 891816092325429308) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (node (lf 6912532515) (lf 783713206245113886) (lf 6912532515) (lf 6912532515)) (node (lf 12953575583) (lf 8855337974269622157364) (lf 12953575583) (lf 12953575583)) (node (lf 131956832239784) (lf 8117504215927661133832) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 3557007385) (lf 3506559) (lf 3557007385) (lf 3557007385)) (node (lf 103915728511117) (lf 1135023663994601556) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 806222408020246540) (lf 1646665) (lf 1646665)) (node (lf 7852564533) (lf 8117504219226196017166) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 8412526031313100505116) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 846775146571595802) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 725166411895472272) (lf 1144030866671910996) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723839311901) (lf 954855486422417448) (lf 68723839311901) (lf 68723839311901)) (node (lf 17114521807) (lf 990906273405468723) (lf 17114521807) (lf 17114521807))) (node (node (lf 96217938927759) (lf 3440993) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724719606218145800) (lf 1080956279210246184) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 35737953509409) (lf 1026937271326900308) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523751527) (lf 6051252709085342334988) (lf 8523751527) (lf 8523751527))) (node (node (lf 10268893319) (lf 116561319952468) (lf 10268893319) (lf 10268893319)) (node (lf 12819226767) (lf 6862891440528599253016) (lf 12819226767) (lf 12819226767)) (node (lf 745551) (lf 891789696731340812) (lf 745551) (lf 745551)) (node (lf 206716307161204) (lf 7305757414586021543962) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 103914386186381) (lf 1080971124227833896) (lf 103914386186381) (lf 103914386186381)) (node (lf 516119) (lf 954848890963263516) (lf 516119) (lf 516119)) (node (lf 761941) (lf 1112485875721568288) (lf 761941) (lf 761941)) (lf 3260685))) (node (node (node (lf 1188989886728839174) (lf 3547567) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 29139809902627) (lf 126456924405862) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 7822257251347178405932) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913024035) (lf 6493893499862860808200) (lf 6913024035) (lf 6913024035))) (node (node (lf 114910844559503) (lf 3342701) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653513) (lf 95667176276014) (lf 11879653513) (lf 11879653513)) (node (lf 12953559217) (lf 1112467182413004808) (lf 12953559217) (lf 12953559217)) (node (lf 1974449) (lf 7674692288364302270476) (lf 1974449) (lf 1974449))) (node (node (lf 88520954929289) (lf 900827138058944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333661736) (lf 8855148809891132719132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027432077) (lf 720654013691068430) (lf 14027432077) (lf 14027432077)) (node (lf 2072701) (lf 7674692299359418548256) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 878304193596047406) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515577) (lf 1144000075715772444) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 1112485875990003748) (lf 14430036119) (lf 14430036119)) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3490121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905692598437) (lf 774704907478728732) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 1026915281094344748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6912794663) (lf 7674566185375712411656) (lf 6912794663) (lf 6912794663))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538393350157) (lf 1135009370343440442) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630151028807) (lf 846751500763291656) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056419) (lf 7674566188674247294990) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607889) (lf 774704904257503260) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 936847138313863182) (lf 1712209) (lf 1712209)) (node (lf 8523833407) (lf 7674692308155511570480) (lf 8523833407) (lf 8523833407))) (node (node (lf 12819112095) (lf 1135014320561684532) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 6420241649148895789096) (lf 12416524441) (lf 12416524441)) (node (lf 12765696388745191374874) (lf 846775148047990832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3391779))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 12819095707) (lf 963877535123947578) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051482) (lf 8412490009113151242280) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794259) (lf 891809491229130800) (lf 1794259) (lf 1794259))) (node (node (lf 122891) (lf 3260747) (lf 122891) (lf 122891)) (node (lf 6641602578041397330052) (lf 900805697045331996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 8412526041208705155118) (lf 4362592303) (lf 4362592303)) (node (lf 1108012517094375590) (lf 7674584199774221926408) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 3020201997) (lf 105562780926016) (lf 3020201997) (lf 3020201997)) (node (lf 12027736546106405347334) (lf 891811141637423112) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1728691) (lf 7674584203072756809742) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 1080949679992307723) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855301943827497287824) (lf 9371720694350722990108) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1513271052884099144) (lf 720660606197432346) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17114833137) (lf 7674737350748855124028) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 10625756967207516209176) (lf 1026930679290298440) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 837761896110571560) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839366271999406669852) (lf 1112503469786923068) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 918828891648401540) (lf 3359067) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503581351) (lf 1026907586123563038) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 8412580091001303466042) (lf 12819226783) (lf 12819226783)) (node (lf 1925347) (lf 6936615359831718608908) (lf 1925347) (lf 1925347))) (node (node (lf 1243039678521868306) (lf 109964249595915) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 4228259887) (lf 131951059927136) (lf 4228259887) (lf 4228259887)) (node (lf 1477224663142154248) (lf 806232303625043980) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16443547861) (lf 7674566195271317061658) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241394717) (lf 107212987891742) (lf 6241394717) (lf 6241394717)) (node (lf 134702591025317) (lf 837755300651417628) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 936833392875012122) (lf 6107619411) (lf 6107619411)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 1335331) (lf 125357412614240) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 1134999473396580392) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139652608147614) (lf 5682227753418909384712) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 927837191354318991) (lf 3342691) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318121824393) (lf 864785696119324716) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208974138999439392) (lf 138546787582048) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1648386740367179822) (lf 8117288045344570212364) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 14429708439) (lf 131954482741360) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688749) (lf 7379409281792660979736) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679555) (lf 936847138179645452) (lf 1679555) (lf 1679555)) (node (lf 8389615707) (lf 8117504225823265783834) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 878304193461829676) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515671) (lf 1080949679992864796) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 891811143248035872) (lf 1761367) (lf 1761367)) (lf 3244303))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528357437477) (lf 139651063988344) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 9371783753541599313964) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 5903651732698609958920) (lf 15504007331) (lf 15504007331))) (node (node (lf 114909770817677) (lf 3342703) (lf 114909770817677) (lf 114909770817677)) (node (lf 15772115117) (lf 98965710962740) (lf 15772115117) (lf 15772115117)) (node (lf 12953460897) (lf 806232303356608520) (lf 12953460897) (lf 12953460897)) (node (lf 1007715) (lf 5903651735997144842254) (lf 1007715) (lf 1007715))) (node (node (lf 12416458905) (lf 107212585238552) (lf 12416458905) (lf 12416458905)) (node (lf 97318524493969) (lf 7084306414808068325404) (lf 97318524493969) (lf 97318524493969)) (node (lf 663631) (lf 1112479277443743758) (lf 663631) (lf 663631)) (node (lf 8389369917) (lf 6936768495413189017636) (lf 8389369917) (lf 8389369917))) (node (node (lf 10551816850933027127310) (lf 1026927929101942830) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362543145) (lf 7822176178857304195102) (lf 4362543145) (lf 4362543145)) (node (lf 14363033800) (lf 891802894159364132) (lf 14363033800) (lf 14363033800)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 107214866939962) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957909018) (lf 6641611585233067819048) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846119067) (lf 936845487502917680) (lf 16846119067) (lf 16846119067))) (node (node (lf 147337511018506) (lf 3211601) (lf 147337511018506) (lf 147337511018506)) (node (lf 8412526040113556504708) (lf 1026906486611935260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 9298113871936450363438) (lf 4228341791) (lf 4228341791)) (node (lf 16175128745) (lf 7674638242969750470664) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 1026930675867746376) (lf 12685025453) (lf 12685025453)) (node (lf 118210990497927) (lf 936847137911209992) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830107) (lf 1144021518205829148) (lf 2214830107) (lf 2214830107)) (node (lf 483379) (lf 8855220867485170778140) (lf 483379) (lf 483379)) (node (lf 114912724066449) (lf 738675004706947098) (lf 114912724066449) (lf 114912724066449)) (lf 17047716080))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 88521357598865) (lf 1135017070347386952) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064438813) (lf 9371783751342576058408) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 936857586157355078) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 25840603750407) (lf 3178845) (lf 25840603750407) (lf 25840603750407)) (node (lf 26940786663433) (lf 774711504548495400) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 1026922977675739194) (lf 1581121) (lf 1581121)) (node (lf 8389533741) (lf 5903651734897633214476) (lf 8389533741) (lf 8389533741))) (node (node (lf 2080579607) (lf 107213659177000) (lf 2080579607) (lf 2080579607)) (node (lf 11142112670088899641358) (lf 1135032460087623780) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646791) (lf 806234502648332300) (lf 1646791) (lf 1646791)) (node (lf 991351) (lf 7305649328194964455450) (lf 991351) (lf 991351))) (node (node (lf 4093878285) (lf 878297596123529256) (lf 4093878285) (lf 4093878285)) (node (lf 1098981675520925874) (lf 7822284264148849655836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14295916691) (lf 738678303241830432) (lf 14295916691) (lf 14295916691)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3326269) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11208532131) (lf 138551552344160) (lf 11208532131) (lf 11208532131)) (node (lf 95509714816837451367415836) (lf 7084360466799689891884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 193520556802128) (lf 6936606350433440595976) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 97316511015053) (lf 3457383) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318121808009) (lf 1080958478233501740) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691323553) (lf 98418102820912) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648386739695894574) (lf 7674584201973245181964) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 1677910025) (lf 878287699444989976) (lf 1677910025) (lf 1677910025)) (node (lf 35737416605737) (lf 6862963498122637312024) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794255) (lf 990890333708189708) (lf 1794255) (lf 1794255)) (node (lf 8255135803) (lf 7674584212968361459744) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224602) (lf 107213927219244) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1466519) (lf 8486529180390187106332) (lf 1466519) (lf 1466519)) (node (lf 1761491) (lf 936847139521822752) (lf 1761491) (lf 1761491)) (lf 3178773))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (node (lf 10773348923201055662114) (lf 774702708455473176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139101174472861) (lf 900814489917128748) (lf 139101174472861) (lf 139101174472861)) (node (lf 958565) (lf 7305604282303086018568) (lf 958565) (lf 958565))) (node (node (lf 114910844559497) (lf 3424627) (lf 114910844559497) (lf 114910844559497)) (node (lf 128655344124076) (lf 864793392700719162) (lf 128655344124076) (lf 128655344124076)) (node (lf 1859779) (lf 806234502379896840) (lf 1859779) (lf 1859779)) (node (lf 2056437) (lf 7305604285601620901902) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 878294296783290396) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 756690507358601244) (lf 106114751766697) (lf 106114751766697)) (node (lf 647183) (lf 846775145766289422) (lf 647183) (lf 647183)) (node (lf 139105067049149) (lf 7305757420083579682852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357615247) (lf 878307492533633076) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639529) (lf 8855211861385427648542) (lf 8120639529) (lf 8120639529)) (node (lf 14228717720) (lf 936838890433151012) (lf 14228717720) (lf 14228717720)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 107215269396544) (lf 35736342749209) (lf 35736342749209)) (node (lf 16845873339) (lf 6862999535715749363752) (lf 16845873339) (lf 16845873339)) (node (lf 53332555816989) (lf 990888683031461936) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 95117487743109) (lf 3162451) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154452519) (lf 1144000076923781148) (lf 3154452519) (lf 3154452519)) (node (lf 8523341855) (lf 837768493180338228) (lf 8523341855) (lf 8523341855)) (node (lf 15369576617) (lf 8117414143935113560072) (lf 15369576617) (lf 15369576617))) (node (node (lf 5704458259) (lf 3383707) (lf 5704458259) (lf 5704458259)) (node (lf 12684992653) (lf 1026937272937513044) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 990890333439754248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389566549) (lf 8117414147233648443406) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 878304192522305566) (lf 1946378253) (lf 1946378253)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 806241100657721370) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17047617728))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 106113677893785) (lf 1080980471888609364) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 9298023796645367906344) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616763637916) (lf 990900781685899334) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 81605370723245044522893318) (lf 3342685) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920724719606218145828) (lf 864783497096069160) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738222010417) (lf 9298239987019668127816) (lf 35738222010417) (lf 35738222010417)) (node (lf 200119438671916) (lf 7305604284502109274124) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 5838725143) (lf 107214867136570) (lf 5838725143) (lf 5838725143)) (node (lf 97318524477583) (lf 1144052853481914492) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 792710508217499660) (lf 14027399305) (lf 14027399305)) (node (lf 2089207) (lf 7305703371390492999706) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397517) (lf 900827139132686376) (lf 88521223397517) (lf 88521223397517)) (node (lf 466983) (lf 8855337961075482624028) (lf 466983) (lf 466983)) (node (lf 6241820755) (lf 792721498770374688) (lf 6241820755) (lf 6241820755)) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 1859747) (lf 125357412778084) (lf 1859747) (lf 1859747)) (node (lf 106115557187741) (lf 9297969755648862617644) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585320401323032608) (lf 5682236760618164142088) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 114908697059465) (lf 3244397) (lf 114908697059465) (lf 114908697059465)) (node (lf 11342749833) (lf 837765197866680366) (lf 11342749833) (lf 11342749833)) (node (lf 106115557171361) (lf 630578722608611336) (lf 106115557171361) (lf 106115557171361)) (node (lf 7583965233) (lf 7674638245168773726220) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825410057) (lf 878300893584719896) (lf 3825410057) (lf 3825410057)) (node (lf 91882494649641645491191848) (lf 900803494800850968) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1925339) (lf 1112473779885522958) (lf 1925339) (lf 1925339)) (node (lf 17114816699) (lf 7674638256163890004000) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 107213927415852) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 9371972895929856196636) (lf 1368215) (lf 1368215)) (node (lf 14430036119) (lf 990890335050367008) (lf 14430036119) (lf 14430036119)) (lf 3293461))) (node (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413499043) (lf 1134990678645768216) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 9298113870836938735660) (lf 139100905906333) (lf 139100905906333)) (node (lf 134155788370084) (lf 6493974564656153624584) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7674638247921714299016) (lf 3252619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538393350181) (lf 1035930178541109306) (lf 33538393350181) (lf 33538393350181)) (node (lf 21744091208) (lf 806241099449761800) (lf 21744091208) (lf 21744091208)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 878304192388087836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132503030833297) (lf 6641602571436743295004) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 891790799531458574) (lf 1695943) (lf 1695943)) (node (lf 139104664395965) (lf 8117459195324550135844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805829783) (lf 1026927929504596020) (lf 10805829783) (lf 10805829783)) (node (lf 12416622745) (lf 954849990474891294) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 990882085961695268) (lf 6241869851) (lf 6241869851)) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 107215269593152) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 9297969753449839362088) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1112497972228702268) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (node (lf 6912598055) (lf 810734804009386014) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 954862083492184116) (lf 17114341567) (lf 17114341567)) (node (lf 1080990369708572840) (lf 5682236762817187397644) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 5704491033) (lf 3539327) (lf 5704491033) (lf 5704491033)) (node (lf 103915460010125) (lf 117657408634966) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 1112467182681440268) (lf 5436416071) (lf 5436416071)) (node (lf 7852433461) (lf 6051252716781923729434) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 107212987695134) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094107701) (lf 7822257242551085383708) (lf 4094107701) (lf 4094107701)) (node (lf 1728595) (lf 891797393312735258) (lf 1728595) (lf 1728595)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 864779649745649816) (lf 117660831187030) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 33538661785629) (lf 9298113868637915480104) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114521759) (lf 990906279244038224) (lf 17114521759) (lf 17114521759))) (node (node (lf 113811198713999) (lf 3490145) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920724719606218129416) (lf 92368641392680) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11806208975238779568176) (lf 9298185950421209350228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584145455) (lf 6493974566855176880140) (lf 7584145455) (lf 7584145455))) (node (node (lf 14429659287) (lf 117660831580246) (lf 14429659287) (lf 14429659287)) (node (lf 855780697969049742) (lf 7379400274593406222360) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647179) (lf 891811141905858572) (lf 647179) (lf 647179)) (node (lf 1693419988264583224) (lf 7674692296060883664922) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121506572230797) (lf 107213658980392) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 9298113862040845713436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 958549) (lf 846764694902824992) (lf 958549) (lf 958549)) (lf 3293453))) (node (node (node (lf 9740205152083657170950) (lf 3178821) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 55528088969251) (lf 1135033563021803622) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021045) (lf 837764095133827116) (lf 139100906021045) (lf 139100906021045)) (node (lf 1594330349893869602) (lf 6936615357632695353352) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 88520417976457) (lf 3162479) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416524425) (lf 1135002773273673774) (lf 12416524425) (lf 12416524425)) (node (lf 12953559201) (lf 693629112828510216) (lf 12953559201) (lf 12953559201)) (node (lf 16174948529) (lf 8117414146134136815628) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780631) (lf 954870333587488792) (lf 10805780631) (lf 10805780631)) (node (lf 97318524526761) (lf 9371657643955939688476) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832738445) (lf 1112477078420455438) (lf 14832738445) (lf 14832738445)) (node (lf 8389615709) (lf 8117414157129253093408) (lf 8389615709) (lf 8389615709))) (node (node (lf 34636831121423) (lf 878307492130979886) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543157) (lf 9372080982320913285148) (lf 4362543157) (lf 4362543157)) (node (lf 14430150857) (lf 846775147242684452) (lf 14430150857) (lf 14430150857)) (lf 3522841))) (node (node (node (lf 7379454317793297612932) (lf 3539273) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125906229469349) (lf 783712106733486108) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 9298185928430976794668) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400238163494748198) (lf 8117288043145546956808) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 900825488254632000) (lf 4094042157) (lf 4094042157)) (node (lf 56630687899719) (lf 846775145363636232) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 8117288046444081840142) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 107212853477404) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084346957107568115856) (lf 8412490002516081475612) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53331750412361) (lf 936826795805245454) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884832141374) (lf 8117414165925346115632) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 864792845361676440) (lf 6641602578033813061672) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810651) (lf 846773494955343920) (lf 1810651) (lf 1810651)) (lf 3457315))))) (node (node (node (node (node (lf 286727) (lf 3326245) (lf 286727) (lf 286727)) (node (lf 10671546511) (lf 107214866743354) (lf 10671546511) (lf 10671546511)) (node (lf 11585104751533025091634) (lf 774711502937882664) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 2056411) (lf 1112497971423395888) (lf 2056411) (lf 2056411))) (node (node (lf 221195) (lf 3293515) (lf 221195) (lf 221195)) (node (lf 8412526040113757855906) (lf 954848892573876252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 8412553062806469427246) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 8117306057544056471560) (lf 16175128805) (lf 16175128805))) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 4094009357) (lf 1135012668878323776) (lf 4094009357) (lf 4094009357)) (node (lf 12027736550504451858438) (lf 891787500996575240) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224480056518695862450) (lf 8117306060842591354894) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 1080971123422527516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827363070096) (lf 6862972507520915324956) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1513271053890756686) (lf 806232304564568090) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114833089) (lf 8117459208518689669180) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 1035937878545055816) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504365) (lf 8412553059507934543912) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861148) (lf 990895284127760444) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 918828892453732493) (lf 3391835) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515783) (lf 1080950781652107294) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 954865383637680186) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 7305550241306580729868) (lf 2056427) (lf 2056427))) (node (node (lf 1243039680132481042) (lf 107212585435160) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 3288719375) (lf 9664659552) (lf 3288719375) (lf 3288719375)) (node (lf 14027399367) (lf 720652914179440652) (lf 14027399367) (lf 14027399367)) (node (lf 16443547829) (lf 8117288053041151606810) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 1135014319085289502) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702859460773) (lf 9297996768450533867548) (lf 134702859460773) (lf 134702859460773)) (node (lf 12470404365078758055954) (lf 1112503467505221658) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 2617548835) (lf 126456924258400) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919687724) (lf 1144006672785539112) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139652339712158) (lf 5903588682303826657288) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 927837191354310790) (lf 3359079) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879653543) (lf 900814493138354220) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421873) (lf 9298240002412830916708) (lf 106115691421873) (lf 106115691421873)) (node (lf 1648379043114500142) (lf 6493992581253686394892) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 7895918115861830975622) (lf 13087408248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 8855148807692109463576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794253) (lf 936825696293617676) (lf 1794253) (lf 1794253)) (node (lf 8389615675) (lf 6493992592248802672672) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 878307491996762156) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023609) (lf 85769960816668) (lf 2023609) (lf 2023609)) (node (lf 47834326425623) (lf 891800695136108576) (lf 47834326425623) (lf 47834326425623)) (lf 3260687))) (node (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894308389) (lf 702645114417414168) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 864785692898099244) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 6051225685288554807304) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 114910844559501) (lf 3482023) (lf 114910844559501) (lf 114910844559501)) (node (lf 15772115119) (lf 1026919680751468596) (lf 15772115119) (lf 15772115119)) (node (lf 7121298999747529801888) (lf 720650715156185096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007667) (lf 6051225688587089690638) (lf 1007667) (lf 1007667))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465167) (lf 806241099852414990) (lf 5436465167) (lf 5436465167)) (node (lf 14020088513050675216444) (lf 7305703376888051138596) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551816850933027094542) (lf 107214061633582) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4362543129) (lf 8412471989217083588638) (lf 4362543129) (lf 4362543129)) (node (lf 117661972889752) (lf 1112497970618089508) (lf 117661972889752) (lf 117661972889752)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 18144022470681) (lf 1135014320964337722) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819341499) (lf 6862972514117985091624) (lf 12819341499) (lf 12819341499)) (node (lf 1810525) (lf 1112503468981616688) (lf 1810525) (lf 1810525))) (node (node (lf 1206988891270258698) (lf 3244369) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412526040113757855876) (lf 1080949682140479516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1135002771931267118) (lf 8523341883) (lf 8523341883)) (node (lf 15503794345) (lf 8117360100739585015816) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 11879686285) (lf 1080973871396290632) (lf 11879686285) (lf 11879686285)) (node (lf 127008023044231) (lf 936823497270362120) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121131093) (lf 8117360104038119899150) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 878296495940796446) (lf 18143888236557) (lf 18143888236557)) (node (lf 417827) (lf 783712105122873372) (lf 417827) (lf 417827)) (node (lf 132505178546321) (lf 806234503587856410) (lf 132505178546321) (lf 132505178546321)) (lf 139654890127552))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 7822284270745919422504) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703500) (lf 936857582130823238) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 9961593097067773902854) (lf 3195229) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786647049) (lf 783718703803252776) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 8855337980866691924032) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389435437) (lf 6051225687487578062860) (lf 8389435437) (lf 8389435437))) (node (node (lf 5838675991) (lf 107213927612460) (lf 5838675991) (lf 5838675991)) (node (lf 11879702695) (lf 131951059992688) (lf 11879702695) (lf 11879702695)) (node (lf 13490512009) (lf 738667312688955404) (lf 13490512009) (lf 13490512009)) (node (lf 1040503) (lf 7674584209669826576410) (lf 1040503) (lf 1040503))) (node (node (lf 6241361933) (lf 878300894658461736) (lf 6241361933) (lf 6241361933)) (node (lf 1098979476296319140) (lf 864776896805077020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134419) (lf 806234503990509600) (lf 14430134419) (lf 14430134419)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 1351843) (lf 139651063988320) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899516968988) (lf 810742497369554988) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 193520556802080) (lf 7305541231908302716936) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 114908697059469) (lf 3539303) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653541) (lf 94567664648236) (lf 11879653541) (lf 11879653541)) (node (lf 12953575601) (lf 114361222750288) (lf 12953575601) (lf 12953575601)) (node (lf 1974385) (lf 8117306059743079727116) (lf 1974385) (lf 1974385))) (node (node (lf 18143619768329) (lf 878288798956634136) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 8412490000317058220056) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925327) (lf 1112510063635562508) (lf 1925327) (lf 1925327)) (node (lf 17114833147) (lf 8117306070738196004896) (lf 17114833147) (lf 17114833147))) (node (node (lf 8117414157133615939724) (lf 1026927928967725100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564839) (lf 8855464061865049227292) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 936836691409895456) (lf 14430134471) (lf 14430134471)) (lf 3195157))) (node (node (node (lf 92919001391241) (lf 3293511) (lf 92919001391241) (lf 92919001391241)) (node (lf 10773348927599370608674) (lf 810731505474502680) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 103915996946589) (lf 9298059827641410191404) (lf 103915996946589) (lf 103915996946589)) (node (lf 827429) (lf 7674539163777948139528) (lf 827429) (lf 827429))) (node (node (lf 114910844690577) (lf 3473779) (lf 114910844690577) (lf 114910844690577)) (node (lf 128655344107682) (lf 954865385248292922) (lf 128655344107682) (lf 128655344107682)) (node (lf 6778691657) (lf 738665113665699848) (lf 6778691657) (lf 6778691657)) (node (lf 2007267) (lf 7674539167076483022862) (lf 2007267) (lf 2007267))) (node (node (lf 50029859676187) (lf 774704900767711243) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318390276241) (lf 9297915703657241051164) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027448519) (lf 846754803257671694) (lf 14027448519) (lf 14027448519)) (node (lf 16980549853) (lf 7674692301558441803812) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014166282395) (lf 900827139937992756) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 6862999530218191224862) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 1112503468176310308) (lf 1794139) (lf 1794139)) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325083) (lf 7084360464600666636328) (lf 12819325083) (lf 12819325083)) (node (lf 68725718605909) (lf 1112510066051481648) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 95118293082253) (lf 3195219) (lf 95118293082253) (lf 95118293082253)) (node (lf 6912548903) (lf 756691608480841758) (lf 6912548903) (lf 6912548903)) (node (lf 12953575611) (lf 864790090944610356) (lf 12953575611) (lf 12953575611)) (node (lf 16174882985) (lf 7674737322161552801800) (lf 16174882985) (lf 16174882985))) (node (node (lf 5704491027) (lf 3408255) (lf 5704491027) (lf 5704491027)) (node (lf 103915728511141) (lf 1080980468466057300) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 990866692798906376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389566517) (lf 7674737325460087685134) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878299) (lf 878307491057238046) (lf 4093878299) (lf 4093878299)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 1080978823360118928) (lf 792718204798894106) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16913400000))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 106113677893777) (lf 116561319755860) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311925) (lf 9371810772940340330536) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 990900777659367494) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920688686960707141640) (lf 900812294115098664) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 35738222010401) (lf 1135017065582624840) (lf 35738222010401) (lf 35738222010401)) (node (lf 200119438573612) (lf 7674539165976971395084) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 105015240155279) (lf 5829873772398985314328) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399305) (lf 1112485874379390988) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 7674638252865355120666) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638235) (lf 954870334661230632) (lf 103914654638235) (lf 103914654638235)) (node (lf 466967) (lf 954848889352650780) (lf 466967) (lf 466967)) (node (lf 696403) (lf 806241101060374560) (lf 696403) (lf 696403)) (lf 3195149))) (node (node (node (lf 1188972293469052934) (lf 3506497) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1351717) (lf 1135032463510175844) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 9371756731943835041836) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 5903597689503081414664) (lf 6913040483) (lf 6913040483))) (node (node (lf 97317584773263) (lf 3260781) (lf 97317584773263) (lf 97317584773263)) (node (lf 101716705222793) (lf 900815592649981998) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559225) (lf 1112466082901360648) (lf 12953559225) (lf 12953559225)) (node (lf 7583965233) (lf 8117360102938608271372) (lf 7583965233) (lf 7583965233))) (node (node (lf 31338296188937) (lf 878304192119652376) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914795126824) (lf 6641539521041959993372) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1053962173398220994) (lf 720654009127665678) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846250171) (lf 8117360113933724549152) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022454295) (lf 1135014320024813612) (lf 18144022454295) (lf 18144022454295)) (node (lf 2023575) (lf 9298239962830412316700) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 990879886938439712) (lf 14430134471) (lf 14430134471)) (lf 3326229))) (node (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436579) (lf 711654512695427100) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 1080958476085887020) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 6936696422425988169736) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941055082509) (lf 1080966174814896186) (lf 26941055082509) (lf 26941055082509)) (node (lf 21744091220) (lf 792708309194244104) (lf 21744091220) (lf 21744091220)) (node (lf 2023651) (lf 6936696425724523053070) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 878307490923020316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751733905) (lf 6862963500321660567580) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893165199) (lf 1112497969141694478) (lf 13893165199) (lf 13893165199)) (node (lf 1139548161054572732) (lf 8117504231320823922724) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014166282383) (lf 1080971125033140276) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 1080950779504492574) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 1112510065246175268) (lf 6107586587) (lf 6107586587)) (lf 3326241)))) (node (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026805) (lf 9371756729744811786280) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 936852081955274803) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745435815) (lf 837756401773658142) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 1080962874132398132) (lf 12819325103) (lf 12819325103)) (node (lf 126459139653800) (lf 5903597691702104670220) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 5704687641) (lf 107212852920331) (lf 5704687641) (lf 5704687641)) (node (lf 846773498580074636) (lf 1080981567977685078) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 4899528713) (lf 806229005090111500) (lf 4899528713) (lf 4899528713)) (node (lf 16980549861) (lf 6493974574551758274586) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569883) (lf 1026927928028200990) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094074917) (lf 837755299040804892) (lf 4094074917) (lf 4094074917)) (node (lf 5839167571) (lf 891811142845382682) (lf 5839167571) (lf 5839167571)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 864779649745649808) (lf 1080981571400237142) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723570810925) (lf 92367030583336) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652608213198) (lf 990906275217506384) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 783713206245908614) (lf 3514795) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318121824421) (lf 1134999474738790440) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779568160) (lf 1135023662652391508) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8523751471) (lf 6936696424625011425292) (lf 8523751471) (lf 8523751471))) (node (node (lf 10671546515) (lf 13087408224) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 745483) (lf 891789700019830796) (lf 745483) (lf 745483)) (node (lf 206716307161144) (lf 8117414153830718210074) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 121508719730843) (lf 1135014319756378152) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515699) (lf 9371900838335818137628) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 846775146974248992) (lf 14832804051) (lf 14832804051)) (lf 3326221))) (node (node (node (lf 1188989886728962057) (lf 3195205) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 29140078338083) (lf 131954482544752) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399599773) (lf 8412553061706957799468) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 7305550239107557474312) (lf 15504023779) (lf 15504023779))) (node (node (lf 97316510998665) (lf 3211631) (lf 97316510998665) (lf 97316510998665)) (node (lf 6789194545579406164104) (lf 837768496401563700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 806229004821676040) (lf 106115288670369) (lf 106115288670369)) (node (lf 16174948529) (lf 7674737324360576057356) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 107212585041944) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783085) (lf 6346436651858344083484) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960239378572) (lf 738668407637180430) (lf 120960239378572) (lf 120960239378572)) (node (lf 8389615677) (lf 7674737335355692335136) (lf 8389615677) (lf 8389615677))) (node (node (lf 17044242358287) (lf 900827139535339566) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639465) (lf 6346436652957855711262) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 1112492473059868708) (lf 14430150809) (lf 14430150809)) (lf 3162395))) (node (node (node (lf 7379454317793767399558) (lf 3162443) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 99517413499013) (lf 810733704497758236) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 1080958476622889004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007367) (lf 6493992579054663139336) (lf 15504007367) (lf 15504007367))) (node (node (lf 188435) (lf 3473785) (lf 188435) (lf 188435)) (node (lf 3288702989) (lf 105562780729408) (lf 3288702989) (lf 3288702989)) (node (lf 56630151012359) (lf 846751504722788360) (lf 56630151012359) (lf 56630151012359)) (node (lf 2056371) (lf 6493992582353198022670) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 1026906483658555403) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320616) (lf 8855211860285916020764) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 62128917192777) (lf 1112503466699915278) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089211) (lf 7674737344151785357360) (lf 2089211) (lf 2089211))) (node (node (lf 10671579287) (lf 878307492936286266) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 1112492473865175088) (lf 14832853203) (lf 14832853203)) (lf 3522851))))) (node (node (node (node (node (lf 286739) (lf 3375401) (lf 286739) (lf 286739)) (node (lf 12819095695) (lf 1026927929907249210) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558541550665754) (lf 9297933724652820332584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794203) (lf 936845484885434416) (lf 1794203) (lf 1794203))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 8412490009117514285188) (lf 963856091828633628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 8855337970971087274030) (lf 8523358271) (lf 8523358271)) (node (lf 15504023753) (lf 6936768480020026228744) (lf 15504023753) (lf 15504023753))) (node (node (lf 5570256915) (lf 3375485) (lf 5570256915) (lf 5570256915)) (node (lf 11068316686594672459788) (lf 954873081829687368) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12027736550504854511622) (lf 1112497968739041288) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007157) (lf 6936768483318561112078) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 107212853674012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 720660610760835098) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114734785) (lf 8117504244514963456060) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 88521357631633) (lf 1080973874818842696) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064504349) (lf 837761897721184296) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788973043740) (lf 1112510066856788028) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 918828892453707908) (lf 3490139) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 86871083253790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 102262635233338) (lf 17114325151) (lf 17114325151)) (node (lf 8389533797) (lf 7674485122781442850828) (lf 8389533797) (lf 8389533797))) (node (node (lf 1243039680132513810) (lf 107212853870620) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 3154436111) (lf 138548129792096) (lf 3154436111) (lf 3154436111)) (node (lf 14027399367) (lf 1112477078286237708) (lf 14027399367) (lf 14027399367)) (node (lf 16443416757) (lf 6493992588950267789338) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521677) (lf 1144021518340046878) (lf 51129505521677) (lf 51129505521677)) (node (lf 846777897163571364) (lf 9371783744745506291740) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430150867) (lf 990890334647713818) (lf 14430150867) (lf 14430150867)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (node (lf 6644080675) (lf 131954482479200) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899919687708) (lf 9372080988917983051816) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1144034166482518174) (lf 6051162634893771505672) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 79724190736521) (lf 3408231) (lf 79724190736521) (lf 79724190736521)) (node (lf 11342766217) (lf 94567664451628) (lf 11342766217) (lf 11342766217)) (node (lf 106115691421857) (lf 1135032458745413732) (lf 106115691421857) (lf 106115691421857)) (node (lf 1648386740366983214) (lf 6936714439023520940044) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1253401) (lf 138551552508028) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 8412471985918548705304) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925325) (lf 1112503466565697548) (lf 1925325) (lf 1925325)) (node (lf 8523833435) (lf 6936714450018637217824) (lf 8523833435) (lf 8523833435))) (node (node (lf 846764701413228684) (lf 900827139401121836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564851) (lf 1134992876326617116) (lf 1564851) (lf 1564851)) (node (lf 1540295949585891350) (lf 1112497970349654048) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3293455))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528894341157) (lf 711652313672171544) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557073053) (lf 9298023798844391161900) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 6493947543058389352456) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773257) (lf 3359091) (lf 97317584773257) (lf 97317584773257)) (node (lf 102266259734690) (lf 1080962876280012852) (lf 102266259734690) (lf 102266259734690)) (node (lf 1630403) (lf 1112477078017802248) (lf 1630403) (lf 1630403)) (node (lf 111830139851395718072385586) (lf 6493947546356924235790) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 1144021517937393688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783057) (lf 756690505747988508) (lf 106114751783057) (lf 106114751783057)) (node (lf 647239) (lf 1112485874513608718) (lf 647239) (lf 647239)) (node (lf 16980599005) (lf 7674638258362913259556) (lf 16980599005) (lf 16980599005))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8120705081) (lf 6641602572536254922782) (lf 8120705081) (lf 8120705081)) (node (lf 14363033752) (lf 936838887815667748) (lf 14363033752) (lf 14363033752)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 35736342749213) (lf 900827140743299136) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559963) (lf 7084333443002902364200) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555817045) (lf 990888681219186736) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1206988891270258698) (lf 3293521) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1368103) (lf 85771571626012) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9298185929530488422446) (lf 4228243487) (lf 4228243487)) (node (lf 16175112393) (lf 7305757404690416893960) (lf 16175112393) (lf 16175112393))) (node (node (lf 945853788618670227) (lf 3539325) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12684992677) (lf 1135017066924834888) (lf 12684992677) (lf 12684992677)) (node (lf 8486466157489772093634) (lf 1112503466297262088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121131061) (lf 7305757407988951777294) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 878297595452440606) (lf 33537319477275) (lf 33537319477275)) (node (lf 417811) (lf 9297942725255005323292) (lf 417811) (lf 417811)) (node (lf 1080978823360118984) (lf 1112479278249050138) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17047716032))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910161) (lf 116561319559252) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860061) (lf 864783493874843688) (lf 68723570860061) (lf 68723570860061)) (node (lf 995415378645057692) (lf 1112503470458011718) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 9961593105863866925062) (lf 3244381) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31338833158153) (lf 810740301567524904) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260897) (lf 1080969471202164800) (lf 35738356260897) (lf 35738356260897)) (node (lf 200119438671972) (lf 6493947545257412608012) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 2080563219) (lf 107214061830190) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 1135039057157390448) (lf 12819243183) (lf 12819243183)) (node (lf 13490512009) (lf 792710503654096908) (lf 13490512009) (lf 13490512009)) (node (lf 974951) (lf 8117306067439661121562) (lf 974951) (lf 974951))) (node (node (lf 6241624093) (lf 878304193193394216) (lf 6241624093) (lf 6241624093)) (node (lf 1098981675319574692) (lf 8412580074508629049372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8043744303020015894674) (lf 738678307805233184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260681))) (node (node (node (lf 22541666164743) (lf 3375425) (lf 22541666164743) (lf 22541666164743)) (node (lf 15235063971) (lf 1035953271707844708) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187765) (lf 8412526040109193527340) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401323032608) (lf 7674476113383164837896) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 88520417992841) (lf 3178861) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716168319113) (lf 1135001673762045996) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575585) (lf 630578718045208584) (lf 12953575585) (lf 12953575585)) (node (lf 925777) (lf 6936768482219049484300) (lf 925777) (lf 925777))) (node (node (lf 2214797321) (lf 878296495538143256) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446957) (lf 6862999526919656341528) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794243) (lf 693632411363393550) (lf 1794243) (lf 1794243)) (node (lf 16980599019) (lf 6936768493214165762080) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 1035935128222482476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564823) (lf 1026906485001322524) (lf 1564823) (lf 1564823)) (node (lf 1761479) (lf 1112503467907874848) (lf 1761479) (lf 1761479)) (lf 3227925))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348927599370633253) (lf 837753103238774808) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 139100905971885) (lf 954857685445673004) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789605) (lf 8117261021547782684680) (lf 15369789605) (lf 15369789605))) (node (node (lf 6493974569610265067656) (lf 3506547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128655344124066) (lf 102264245846074) (lf 128655344124066) (lf 128655344124066)) (node (lf 178127595274312) (lf 1112479277041090568) (lf 178127595274312) (lf 178127595274312)) (node (lf 2007251) (lf 8117261024846317568014) (lf 2007251) (lf 2007251))) (node (node (lf 32437673615379) (lf 878297595318222876) (lf 32437673615379) (lf 32437673615379)) (node (lf 132503030833321) (lf 9371702679952213475356) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712335) (lf 891790796242968590) (lf 1712335) (lf 1712335)) (node (lf 16980549821) (lf 8117414159328276348964) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805829787) (lf 954870335466537012) (lf 10805829787) (lf 10805829787)) (node (lf 12953526453) (lf 8412526032412612132894) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 990882084149420068) (lf 6241869907) (lf 6241869907)) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 810740298346299432) (lf 16845856923) (lf 16845856923)) (node (lf 51133398294557) (lf 891816085010481203) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 112710479126669) (lf 3342675) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154436131) (lf 774706006990356510) (lf 3154436131) (lf 3154436131)) (node (lf 12953575599) (lf 8412580087702768582708) (lf 12953575599) (lf 12953575599)) (node (lf 131956832239816) (lf 8117459179931387346952) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 5704687635) (lf 3441023) (lf 5704687635) (lf 5704687635)) (node (lf 97318390243469) (lf 116557897203796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 1112510063367127048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564565) (lf 8117459183229922230286) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361947) (lf 900827138461597726) (lf 6241361947) (lf 6241361947)) (node (lf 1466515) (lf 810733701276532764) (lf 1466515) (lf 1466515)) (node (lf 1080978823360086160) (lf 1112485875318915098) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 106113677861009) (lf 1135023667417153620) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311917) (lf 8855337967672552390696) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616360984732) (lf 1112510067527876678) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 10920724715757726105608) (lf 954855489643642920) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35738221944865) (lf 1026937269984690260) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441600794668) (lf 8117261023746805940236) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 10671562903) (lf 109964250185800) (lf 10671562903) (lf 10671562903)) (node (lf 11745419407) (lf 6641530511643681980440) (lf 11745419407) (lf 11745419407)) (node (lf 1646729) (lf 846775145632071692) (lf 1646729) (lf 1646729)) (node (lf 2023639) (lf 8117360110635189665818) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682651) (lf 1026927928699289640) (lf 121506840682651) (lf 121506840682651)) (node (lf 516135) (lf 8412670146501176623132) (lf 516135) (lf 516135)) (node (lf 7852499029) (lf 792721503333777440) (lf 7852499029) (lf 7852499029)) (lf 3244301))) (node (node (node (lf 1188989885655097350) (lf 3522881) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 24741763391523) (lf 1144039662764933220) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399665325) (lf 7084387488397454164012) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778806307) (lf 6051171642093026263048) (lf 6778806307) (lf 6778806307))) (node (node (lf 114909770817679) (lf 3309933) (lf 114909770817679) (lf 114909770817679)) (node (lf 12416589993) (lf 954858788178526254) (lf 12416589993) (lf 12416589993)) (node (lf 106115557105825) (lf 806222407751811080) (lf 106115557105825) (lf 106115557105825)) (node (lf 1974481) (lf 7305757406889440149516) (lf 1974481) (lf 1974481))) (node (node (lf 10330428900450345598984) (lf 878307490654584856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124835161333678124) (lf 8412426952121298173980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832771277) (lf 806232303759261710) (lf 14832771277) (lf 14832771277)) (node (lf 16846119099) (lf 7305757417884556427296) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022454287) (lf 878300895061114926) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 1134992876326813724) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134423) (lf 806241101328810020) (lf 14430134423) (lf 14430134423)) (lf 3424537))) (node (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413531813) (lf 756690508969213980) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 1135001672419639340) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913024071) (lf 7305631303900850290696) (lf 6913024071) (lf 6913024071))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288703013) (lf 102264246042682) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 1112485874110955528) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 7305631307199385174030) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 900827138327379996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132503030800529) (lf 7822194192156302082076) (lf 132503030800529) (lf 132503030800529)) (node (lf 1695887) (lf 936826793187762190) (lf 1695887) (lf 1695887)) (node (lf 2089087) (lf 7305757426680649449520) (lf 2089087) (lf 2089087))) (node (node (lf 10805829775) (lf 107214464286772) (lf 10805829775) (lf 10805829775)) (node (lf 12953526425) (lf 86869472444446) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 846773490995847216) (lf 8255135771) (lf 8255135771)) (lf 3359011)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10625612834976808796184) (lf 954873085252239432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026797) (lf 7084387486198430908456) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 936852088599216188) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 774704907479523460) (lf 3490135) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503532199) (lf 900806796556959774) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 8855464075059188760628) (lf 12819325087) (lf 12819325087)) (node (lf 131956832010408) (lf 6051171644292049518604) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 5704687645) (lf 107213926793227) (lf 5704687645) (lf 5704687645)) (node (lf 1433647) (lf 1135024763506229334) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 1112473779751305228) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549845) (lf 6936696432321592819738) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830093) (lf 1035935127282958366) (lf 2214830093) (lf 2214830093)) (node (lf 93091568025198314593337380) (lf 8412553052910864777244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 936833390257528858) (lf 6107603027) (lf 6107603027)) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 864779649745617040) (lf 117660831383638) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 68723570810909) (lf 1134999473396383784) (lf 68723570810909) (lf 68723570810909)) (node (lf 119861130412190) (lf 1112510068198965328) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 927828394321764486) (lf 3539297) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92919941079177) (lf 810742500590780460) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779502624) (lf 1135032458745249888) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8523669551) (lf 7305631306099873546252) (lf 8523669551) (lf 8523669551))) (node (node (lf 14429642899) (lf 125357412974692) (lf 14429642899) (lf 14429642899)) (node (lf 26941189365801) (lf 6641539518842936737816) (lf 26941189365801) (lf 26941189365801)) (node (lf 181425459019786) (lf 1112497969007476748) (lf 181425459019786) (lf 181425459019786)) (node (lf 2056315) (lf 7674737332057157451802) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1144021519011135528) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564857) (lf 1026906483659112476) (lf 1564857) (lf 1564857)) (node (lf 16443482325) (lf 846764698862321696) (lf 16443482325) (lf 16443482325)) (lf 3162383))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528894275619) (lf 1135039060579942512) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021021) (lf 837764096744439852) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 7674485120582419595272) (lf 15369789603) (lf 15369789603))) (node (node (lf 114908697043081) (lf 3285391) (lf 114908697043081) (lf 114908697043081)) (node (lf 12550791341) (lf 864790094165835828) (lf 12550791341) (lf 12550791341)) (node (lf 12953526449) (lf 1112473779482869768) (lf 12953526449) (lf 12953526449)) (node (lf 1007733) (lf 8117459182130410602508) (lf 1007733) (lf 1007733))) (node (node (lf 101715631349897) (lf 1026927927625547800) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526737) (lf 6641584557038233780252) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695823) (lf 806234502782550030) (lf 1695823) (lf 1695823)) (node (lf 8389566557) (lf 8117459193125526880288) (lf 8389566557) (lf 8389566557))) (node (node (lf 86440483642843358226989070) (lf 954870335063883822) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 3825639449) (lf 6641584558137745408030) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 891802890870874148) (lf 14430052505) (lf 14430052505)) (lf 3195163))) (node (node (node (lf 7379454317793767399556) (lf 3195211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 125906229502117) (lf 837755302262030364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 1135001672419835948) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 6936714436824497684488) (lf 15504007335) (lf 15504007335))) (node (node (lf 221203) (lf 3506553) (lf 221203) (lf 221203)) (node (lf 33538124849165) (lf 1026926277821235264) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736550504854519879) (lf 1112492471180820488) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1859795) (lf 6936714440123032567822) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 1026927927893983260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8855234388183685070992) (lf 774704905868115996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716473473078771784) (lf 990890333842407438) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2089151) (lf 8117459201921619902512) (lf 2089151) (lf 2089151))) (node (node (lf 105014032031887) (lf 900827140340645946) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399003) (lf 7084324435803647606824) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846135515) (lf 891809487940640816) (lf 16846135515) (lf 16846135515)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p45563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c32181cf030e0b7c5658783159d44260068184a1e70bec87950fd8aa60bba878c55720a542a629d90a91db9429e2b1855f214e43c40c490fd1eae3e0c06685590142002c0c580bf04023ce287ed0f1034243f2878d0f1214e158c7c190ff8ab2033487dc55f210143c685385630abe43fc0e9820121e243ec79f50f185f643c2800c3112001441e7b89105804a439612690e4a1ff429c17d90fd096e43fa881c0cd200143fe2b190f3a1fe43ca880c607030d43ce2af90df1d2a033435980c321e6234287fc55f0d66234446a890511be205c423835706b2112418f82ad07fa030c06280cd002a3dc418882e6a1fb429c2b1855f1eba43ee06685592101429e85390ed1eae067c76b50ed8356068475f50a78a76429c76b82fd2151429e29d853905f6429c0e9820121f63acc87686b2a1f70bec29d90a8a1f300e40698fa2a14f0bec85350cf91be211a853c55f0a7643344828817214e12dc1ab831f018a00e486790a91c99433e2af90cd120a205c1ab831f018a005c00a800b00260d6415482ad215a34ec69f8ec90d66234c46a88f311be217c423844d08920e641fe82890cce19bc33882ef0aa61a9427a87050b62172c2d750a78a76433c8538ebea1ef21343de50d98a764362833c53b0a72419a87ac311014d1fce46f87f2a1e7241418f881706ad43c6359853b0a7243b2456c905115943be0a7821ea1db233c48187dd20cd43ae46488fb122d43a606490d321cf002c05f462591aa3f8c31250e586220a0a871c0c3018a00e407c50e18bf6190a86fc039018e02fa86ec1331131436e01c80cf017d43660d2808ca1af181c0c050d598ce025458250d38ab60324868c1c10141433e7ab82fb0d65433646886b2a1971cdc3998646a19315142a090c78e6e1ccc31e50c58a8e0cdc12882e8a187093400f50c18386090285fc399051142f62088182a177063484880ff20bd1f8646f87e09feb05dc0bc812f1fea079285cc24d05dd42de2e7863ca16b1da43b78704a167058c2f450b1861e42be1268286a15b427c04550ab8ec60c140d890a98d66429e7d4808ca14b133c27083d6a147150c850c397072a007a84fcfa90d6542761548358a13704dc2f350999ffe1e5284bc8b5103542560fb863ea127224445985810a72188a848c081033e0222847c1f103ea0f5a2c3c6490b0d4236047908b9f521ac2322c8b511ad1906322854b0c8142262a685530c7d421e1c883f30755421602b90838f7e240c3d450818dae165283fcebb03363d52443c8870a7d41f6830888aa0f7022c2c090798f7a2134448507781161edc02c87ad91e61eb2821c3f500f524468218910a0eb1f04839c90511a141c60d38f36880f0e2c0b58406a0df0e2c203506d87860efc104506b909e41a64898910a0cf03fc0ba5065a0ae022a831c7c120c3241442e505f82ea41767d587b2a0b7022482cc4f120af1ef4426886490af215c42c890e904723ec4114837922620da82ac19b1cc5414e298858ea0a3058403b504f8b9e18fa826c1610475412e2de8704a0671cac1f0903291331cac3868f9f0e76410c44c4fb985660eec7dc8806a09307847fac3bb1fea1f9a414c1af1d6d1e963d28828a08f3afc28d8ec0a08b0e4423283ef0e420eaa821c91311e941061f5903b8e5640ea81fd0390571202e472880aa07b214c47cc8fb11f10ebe1c883aea0770ae439d90399016239447e503787220fbc1d5503587d61cac1c4870f04c240ce39d839f104223da818c4a7041140be0cb8eaaa05b1e9442b48e788e218b23ebc8fb0fad232e47288ca8f4f1e9c47386e6a0572144410c90b104120ae3d3882b0775202647d8808918b244c4624fc19f823e7a814c7250759409e29b902582c201ea3ecc51b1a051e8e3d187d8a047146c741502187261ccc3a98704a02b1cbc32a901487530e441d443ad87220eb280fc745080b0e2c202501d8a6e01e280dc263056540664898898a02f393c28d8e4ca02b13ec33d5013849a0ba2808d00d0245403e12582a6a01b21843e8c8df0fa1402e3008180874f0e441d3500996c630542138c1ea00f1c7c3ba500589061304801c3bb1f72213a800c0251f4d3ffe26f84cd07ad3ff62af85631e2a139c7fdc5cf0a213fe64698ff791e6217a2e4c7310b913fd647d882e8a27139c2894ff3862e028a7f8c5530c793fbe17a8fed81163fae1aa8fe98f6a241440b4fe781161e763db879d10be13ca7f2c7b91fc7237c4584fe18cda13ca7efc4f304da3f764318803916a200a7edc40f03da05fa7ecc4a307ad3f5e1928fcc9fab1d8c35a408b8102022a7e5c0e51f953f4e1568fd18a3a3f3e01780589f9b020c0574fcb861a3e9a7e4c33101813f1e00a800f1f8b0b6403c4fc38b8e3f06373889b1f7f242c47448679206219a7dec6d10d613eee1dd881f1f73244c4154fb7859601e27dac035015d3ece16980789f631ecc7d7c9030f7d3eb60ac83d69f57240c3ee4fa991ae22d43dd4fa78ab2028a7d2c7b7100323cc4004fa38ae203022ccc5470a9a16422cbc5970a8216621dac3b5077212f27d0c61b0e261d9245dc8bd11753e7e2ce85c69f3b1cd414f83d69f3712843a984189f33121410b84c09f2f1ccc7cac2a30d053e4e1f083e7192d3e4604a831c9f1f0f6c1c4826708620e7a7c6c2d7058a0f5a7c5c3db083a12ea39cc72b0e71) (q (ReplayFast.packedGroup 6 0x3fd28aacfe906b1454e19c83d688330e4c24f8418a2a345440d2818f03523ada8a8d1510362067475551519d86066479246258a721d8c312514f87261062866c9050eb2433289cc7f3043d1f763ee812312061f2a895c5592299449e25b8356a24b1a94382408d8ace0232886c31121ff093417648c991f6232240ec84d1039435607d9053828e048a658c5a70e09189631286b291d323a43734bb1a1aa2ec2591c11d043d211e0b283d69037199c33a86988fd30054143458b917a1fa229dc1d321c505de33386b0811b211c0bb881b011a449c3ac80d71c32386c2af81f7017e010c02086d721b1023640d8177108e44347c2808d1dae43fc893408d867a0bf47ab81a70a7602343dd88b511ae1ac43de884d10ca1d642af866d1ed61b5c591858b20a52c8e33385190f161e54350877f05a213922c5c4f10c362c8c2c58cb0a21b05dc8938177108e1d6440d85570abe17ec319862d031216c488680cd0376164479c85192286074c83387dd1206216c278510d9dae0bf476b85570bf6157c892915091a32344482888a903705dc2b18f8282ef211c8a781770ad644aa0bbc17721fe206a876c7ab0f9b24143e650bb828e08fa7fac5310b2d206e0bb86d702ee157c8298847229e1d8c71b8e3302ee1d642af881b03ee035c05f80430082436240dc847229e3fd43b182fb0abe14ec89c90ed096e023c3dd87b3116a240c46b881b10921f74358835906ae199c33682a9063e3dcc12690bb001603140e982012219454629d86330c5a06242d89059011d453e0bb85570abe453636b905284471ee43f9822290eb23ec43a514b8bb618f28a4c8f30f9d451e47c88b8a28b1f74481885aa287176c31f5141849a0a2289fc4eb0d46155289ec6a5225d44ee01c80d3017d44be3518704a24b146440cc6d70b1d05de423875902ee158c89782fb224a156c2fd863303823d7425b81bb1e7e062431685b10abe20640e990670fba240c40a87ed06ae087c18f814f226e3a5240cc1bb1e7e03fc0e08f5d031238ac86f90e11d2a3e6c0a781230f9e23cc40c8357063e030c0628095002a0b9a89cc7631ebd44de01c80c7018144d62fd8632a26700e401080c700f11fd642687f482ef211c0bb8563225f1d8c7c4512b8ec63c5a7fac7631dbd05de42381771fea0bec3ac853b0a7217ec319862d031206dc2d885631dba3cfc04680ff0f661edc48188f30fba1f3c0bc8429024d436685287949feb05dc17d88470ac63b7486c91251c5643242af80a903ee436c05f80c31d2a010c020831f011642943dd87b30f6e08f445a890311e6062440d87dd0f9e3fd286cc08b0f761ecc3db88b5120623cc40d87dd0f9e44942a2855f015207dc06786431d2a43641ab84391fe9436671585470a8a0c7c0628013002a0bbc7cd81b703013fd67168e290a8a082c3ac853b0a720d5c1aa84b3084612b421a82ab1fea3cfc0db8631030216c407d8126a177151c144839908860ff4177417782ee0bec4238759067a157c2fd85631dba3d7486c84b70f7622d4319881b06ae0c7c85d912f224942ee2af80f501f200e489541778ad605dc17d855f0a7614e487685631dba3d7478a808d096e1eec45a881b06ae0c7c06181d3040242ec79f5131802a0bba897d129018505de2a382fb21da05da896c1d3018944ae06291298402071a0bbc33d01ea03e401c855f0a7614e42b18edd1eba023425b87bb0f6622d448188d710361f7435883570cda0c7c7b880c503a608041268f3f05de0ff40bb50a783de435a423c847214e449e2b58f0ea22703fc090484785f6211a886d0671e81211e42391272226429c2b585390d66234c46a88f311be217c45891291e2e06bc886512981c615642af81c10142164401285191fc23c02893d0a70ac644962b58f14a247181c0c1512184a60bba88ec02302be0b3c03f5113a14e15ac88951178a6a165a889d0ad1d4925a64b4822f12e9211e42381a1222d43d601290f4a20f13ac382484785f6444c88391170ac6429c25b856b1e2a40043598f0111aa237c4239119873a1132883d113214e158c88b84b7220e037c88c831f0ad6447288fc3112025447672e86b311a2235448288df102e211c1ac8449055a0ff47808311223709341735119896e0d5c40b89052199441e25b86b311a2235448288df102e211c1ac844d05520e641ce9106a22f429c2b58ef6a22b09341415113a1da0bec853853b0d66235c45a87bb011a15ac75250fb836643ec0504843920a210a888cc29083a306a879c3f709c942a6852823ea14f158c2af90a7215203248798f830ab2444c0c49110a22743cc85390a90ac63e0c0fb80c90abe14e487480bf1f0a002c7d382f10d66235446f88b1221b16e431350f3a14e42a406485630abe43cc0c4910d0ab24446050800b221f07dc05f510da21a07ac0ca8f3ea21b062406490e9017e3e24009800b033a028479f90fb8a8a0602879d0a703ee158c85490a7019243cc2ac90faa1e70bec064853b0a7243cc35984ab119e234c48188f30fba1f3c11e823f0366051c79f80ff02f2107409050a9a1523b5c885c2fd215942a685385632152062417d855f03ee433448288172216035c061823d063e12ac1ab510ba15a3b72854d0a70ac60bec85480d70abe07dc86680c3120a0c7c40b8357095608f484080d703ee02fc00980c30a8a) (ReplayFast.packedGroup 6 0x102a201c38b0805171e39885c6917b1cc47cf473d8e561cf239dc72b0e751dee396877a88130e2c2044173810a05ca0bcc08502f105d604281748163020c058439f87120e7a059c083016502b604180ac914712047c5408981020222047c081011d21662bb915c8ff321643fc484190b22102407c859101d1fae42c87ea8fb721643ed484d91f6228a3fec8fb0ff91e8642687a0909721344254805909a20123f1c84d0fc51f5642687d48f9321343e44881920a2202419c90510651e6648287988fff24143ff4885917a221244fc8bd113d21e645e887884932394124481191ca204243bc8e510ed22d648588e89107242c441479f92161e7a454c90b121120e648588389127244c44947f792261fda3f2c9130fc9212645a8848912b23cc44a479b91e61e6a435c8f310d521fe481887e905f240c417479792061e5a453c90311b51b9e47886e6914b23bc37348a391d61b9a44bc8ed0dcd196e461865a912b230432d45f9915217e2449c8a30bf1221645385f8910722942fc45a5912e1692440c8950b4921fe44985a48a7f220c29f487d910214fa419c87f0a7d20c6442853e905f21f429f43bb90660eea416c83107751ff641783ba8ff720b41dd42498ff609223fbc7f704911fe63fe82488f3f1fe412440098f3e00223ccc79900111e863d080088f371e6c00447978f2e00227cac56901063ed228bc4e70a2d143e273850e8b5f13a42d7410f872e043a1d5c39107553e3e39a8f948d071cd434147198e323e3a28ac4e70a29144627385108ccb13ac332513b8ae244ea3dfc0d5066207ac061854d20251ef6748802f010202243de87b3109a240c43787bf1f6a02b418f81d3202642248e6c5c30a3a140203fcf7900fe469c76c43338b6218ba03fc3331f063de403f80d520bf01142ba8fc890bb02040c980ff20be023a03fc3331f063de47118e1f1e2201fc0c4885d0326474479d42e180320b840c251c38612404a46bce1f05e2093414382830e4a0eaa42ecf7906663e0c788885d23a5217e83087aa90bb01fc0c4860110ba3db4181866d01161eec3de88b5109a235c43291c290bb01fc0c48e910c0200a4040885d01161ecc48187bf015a074c0c1900b001a006408682cd10be4586184828690bf388c70f866f0ce2473242ec18910ba1464166885f001a45828eec6d90f25217e12682f11c46387c14382830cde19c41d581630bd616f48e787050d4a0bb242ece9100520624040885f001a402c0e980ad0f821efc482890310ba1ea48ebd1bb09e1217e12682f11d2200a404091d710be217447989050f861eac056805700b2074c0a382a90476476e14391d985061c9481b51d789e6199c8eac2cd050d474e7888f7906663e0c8e0807e8bfb17fc2fe50c38046430a8e8c0e70a5a058403e823905aa0b0c0f681e907ad470e27a86b70b62470a8e7ce231c3e0bc414182870e4a19bc8e6c4170e0901fe8e580e70a5a01fa8e5c0811d22022401487b312061efc05691c783a61ed62fd84cb8ae6413a199cf79234e3b643da8f11236e469c76c84cb06651f3e2a0854b0c5d132e0c48e231c3e064c2658f3a86673a4428e802f01aa388c70f87cf09c61b64120823d03ea07c47c6816307060ccc84751c38eb218c2265c0d503d6402c11e80130212132c26e80bd06660f5a470c8b511c11f3e8d38ed9010203540db8f3b01fe470c333866d1eda0b348de808f0f7a1edc42688f310ca21bc3e784f10a0216c42e191c723930c2414251c7873204848e2c1470bcd46f617891bca387020427991bf10be3db447983030f6e023a8e0c1931e7546fe18491bd8662093417390130a9a1a9420c80c2a12b15dc2fd9094a373096409047b59ef246dc7bc84e3006a020c70e8e211d2246e428e91b10db23db405782cd120a1ed442e808b09e20bc41be831f1f6a1efc48187a92377046c02b51b99d22020c70e8e2101121ed4482851d236202ba8d2c0e10ab646928dbc0e7236b14dc03f40af806a020c3d587c110d2015c02c80ad015e1404096848f23670a4c8ce51b1860619b47f351af8ea20bb28d6c0830f561f0402b80ad028e074c11c51a38076468a8d5c2a9235319d434d51a781c2156c0e091a5861a02928c8c0812321465606d9194a34700f41eb51a181c243462ad90d0a33f19b4545519d80b2015c1f48fb8a3371d6433386b6a3331d642f6862ca32f13cc7fc86b0a32b156c0e09193804202828c5c51b2316160a3d8c84d0f6146468c59188a31f170c0a385e4a31b06dc805518b9116389c04451898a3e160a8c3c8b511ae1aba8c2c31f05d101fe0b082d900fb01f4005807ea307155c2ca51818a6217a28bfc5671f053efe1dd86e71f7e20b2146c2d107ad0a16146800f050945f638e877483f707ec1eb45fd8bfa1c128bdc51922c945e630081bb2016060c0068013014e0b7c06251778a6e01da8bac2db07ad20d61dd8859106945ce0a385ea8fbf24143ef51218d4644828b8c3d700860cdc062516f8d421a7c32e8682a2db1b44046516b873245028aec607040245728b4d1691d7a3ac40c88edaa2d345a40c681a71e7945a67ad819b1e3d459e3d58e27920a1ed2712ce251c4e0f5a8b2c5b10bd5458e0a78056a2c307bc8054f9b85de237e1c98f9a916322c446f8860a2bf17ec317515d8302456e00980bea2b31d8c359515781ae))) (q (ReplayFast.packedGroup 6 0x22c3dd909706aa0d5c15887b31f561d6c10591bd11f63cea8ded067223a122c20284bd107221420f8c7bd1e2207dc0f8487f85fa46f47bc41f18f7a3c4403f8f8721863de417e91db00fe3e1c3de87bb0c8a1ecc78890c31ef20bf4040820b1c3a388435986b10eb61d7c2bb90db1d2221fc18f80c5195e07c243fc7bb11c2425c3d986c70d8a0d541ab865505620aac24384bd10a6232442687fd0cf616cc2f781050b8a21fa0f8cf3b1e2202043d9857710ce1eec470820b1c3e38747108e230026009c022804100863e0c41785ed0bde18440c381f10c8619543bb84a10dce22d436383d70fd623dc19183d903c61cec5fb50c381aa430a8dec0d506063db43df91bc8f7b15ac3de51ed9082246a8f5c00f05d1400e0588fcd06aa0d5c0198031090a0f8c80184bca3d316e427a51e789c608f28f0c6750d2d1ef603f8f870f7a06b48f08088a3cb238436251e383de3cea8f0c0810f6647060f78caf1e751ef603f8f871c3a38843de8f7905fa47048edc1ad011d470619282fd0f761ecc322909711c23ebc359835506ae0b543628fcd01621d6c14a848507c61dec01887fd122d44762f98bf581fe05e246bc02322391ef603f8f870f7a3e0c5fa88f10f761ecc3db864511c21eb446b86b10d66199c3ac84e3047a08ec07381471d2200a402a80570552146436c869b0f2223ce33a87770d81235e1818f6d049a0bc446b8e9100523ebc479511d859601d25fac7bd1f0601fc0438bf4995f17cc4174bf58ae6073c47dc607209d23ce7e6831f2026173c84447bd80fe3e1c3de88f1835a022246bc0e700460b2c8ed823c8f7b235c04087bb0f66191441781ad0f7a1acc30886d91785235e0c48089031200d419e80810416387471087bb0f6619144708867105e17c42f781f10cee1ef447586b30e221844373902d09c61b646578bf5090a12fa3dec2f106063db4166824d0f7a039c01188d7050e137488e82978d1e0e120f8c6c10a0e1ddc2e1864080ff07c48e7856b00fd07c60f882970da23de214bc07f120a23ec78841f183e2074c478807f0a7207bc42e8f3a83e301fc0f88f11120a3de4046807f0abe23ca0f8c8fb00fd07768db8e9080ff01fc0ee808903de470203fc1dd00fe0a5c0f851cf83ee3c420f8c6cd1c3e388c3688f7909c6473c78880d503ea07c47c683310705473e3d98faf03a6387c71191cf01ce0b641208383026e057c251832d07ad473e74882af805202b20eec07f052e0774157464f85fa022a157c6d11ef2022c04483031eda093416681931e76402c3008183001a04348e741dd80fe1b4414b807f1ef21ecc7d791e10f6e1eb487b86cd0c1a02041058e1d1c42138c11e823b01aa039c0a38f111d2200a402b80ad1f9a015418f832705520df41848f6d055e077479d900b0c02004c00d80fb0a321ecc433864f239a40164608f828c9f1edc8a487bb0c8a1ecc0408541226a18bc3ac85b10d6a049412f879683bb123c0ee9005106a22fc3278bad02da221a8f0c6cd05e20c0c17e8f6d1ef2138c166823d06fa0354073831f1e223a44866c0291f9901fe8668f1103ee01fa898c54d05d101fe478808b219a3c4403f88f1052e44c28e6c5fb239a18fa898c7bb0c8a183410586b30d621d6438891df063e44c48058601002618cc2a080c4a3bf238484b835706aa1b1c24383e30e8212f442bc8570ec944c618f9130a3a715d402280c4a26317ec2bb8643226a031446f854722614336478808b219a074c03f87b31f5e3fea8e8c1610bd1433614b88f100fe17ec86686430eee0b548e5c8dd2313389c04550cd8a82462489a90cd0f814646169807aa31315cc4858f82a11b000c05642d5864a1b1a14bc29705aa1b44846517f8a56144a846c1b71e7606247bc917f211a3c428bfc1f7120942362af85691f0602242fd87b31f56419c0e9904e85ab0a5c368908c85870b0c16a83d6a11b3de48db8f79211a3c448aec0d503ee430a8a1c575008a02fa861c3310aee030a846ce9103120a5c82d808f0f66219c7d781b71e7603fc04091cb00523e0c7e680ad063e074c3cb82430d76141c2e190891f36190282dc6cd05e20c0c17e8f6d1ef2138c166837d070a0c7c19880e71e223ff60448e91120700a43d98faf1f990a5e0db8f3b031223c404787b31f56240c7bc8297011a471c8334297852e3ff4788903383ee15dc86d4ffd920623c40c4808f0f663de47cf8f831f5e1ed40e98ffb864a02c27dac03f09ce430a7cfcfaf12170c947ca429792063de40c488f1011e1ecc3068e9112163c4414b81f71f0601142ba808f0f76238484b8645018a1acc475831f0e220d5415586c50d8e195433d8741118e3e2e4548764852f062474881b71e763874710808f0f76425c040802f0f6603fc3cb82970f6e1eb47e9808f0f76191487b80810d6623ac44387110cae1d0c2fa89138492225a14bc29705220d52485ce911f5e24260148fd692070624478808f0f663eac0db8f3b067a01fc83381d3120a240c78849058abe035405f804522fd240e0c487b31f5606dc79d906703a623ee2af85691f0623ce2fd904e91e30bf47bc807f0abe159c2b58f831e2207dc0228331018923be2bb914291db020482d48eb81024232474c56b1ff923962b0919091b715848c448c38e1e40ca3dfc3090f7d23062b98ffa8cf71cbc33d440b8716) (q (ReplayFast.packedGroup 6 0x65c0ba415982b2473c0ac81d300fe3b6444080db1d220abc3e0808303e2478c41951ed87ae04f609e8141003d22060ac81f103a601fc76c91ed11023a44010809f05e20c447b6866d23d2218c8fa8803000a009c01a826b1f060aa42978078a3eb05640e9885b23e73ebc0564881a3e60bc418683111ef23db415782ad0cda220485d51f38052029404f8547001e00941748f6d063e19b4059906323d147b60ac81f123c6020c0e9807f1db247b48f8c7e3110d47be3f087c5015947b60c481b304ba3cea8f1c5f323c507c60ac81d300fe3b647c391950ab60704748802921ea3db433691ef01c202b47bc87c10f8607c415691eca3df156c87a8f6d00520294178830d1ef20ab405687c10f8647b63ff90610f5a09bc27a811d00a947063e080aca37b1d6435a519f85520d52873c7230b8142ee53c83111eda42ec8cf50d98e4619ca861d14523d142ee30685b9150a1c8c2e0905b8dfe19ca801ccaf10b529ee18f8fcc930700fc00f497d8b9e143a4b6c4ab217522063e087ff20c209bc08f84f48a1b217c279425d81fe05d20acc07f1db2097478880c902b23e1c28686d11ef2430c28686d11ef2138c12e8f1100fe3b64064823d0a1a1b447bc84e304ba3c4403f8ed9019205647c381b31e7602142f980ff110e1f542dc87bda0a608fa286c25d1e2201fc76c80c922863e0c0ac8f870a1a06243de82f106223db433691970a3a3a4401090df0a82028242cc66d06223db2413c51d09e1143612e8f1100fe3b6406491431f061434413885912da260c1888f6d0cda465c4be85190a3a1a44748816100f921660ac8f8704ba3c4403f8ed9019214344138859105e233c358866d1eda21fe01291bc90b317cc42c8f3a904f143412e8f1100fe3b6406491431f0605647c3820b03663cec04285f301fe221c41787d50fc6233c42d81750d661ac43af85b90cda048c09384f102560f7c1cf851d104e1e8c0ab45c5863e02f2286c1591f0e01fc76c825d1e220324178850d014a027c2a090e68a1b01fc76c81b31e76021443f415980fe3b6412e8f11232a156c0e0815921a643a474881f10da200942ba8f6d1f0619b428e919684bb01fc76c850d04ba1b447bc80e1218601fc76c86d11ef20384271823d0a1a020c03f8ed903663cec2f985b9105e216c45591e90d4e189a12ec50d00fe3b6482d8f7904ba171453d87bd062247b22e2c32500fe3b641058e1d1c42036c74889090f821f1c839909711c21acc358835706aa1b14363875b0ebe195424383e3097a0aac42988c9109a1ff433d85b30bde04142e2888094f7436412e905b1ef2143403f8ed90416400c79d8a7b1d2247048f6cf6d0cda479e35891df9ff247a28e0c021237b0c4404f4a7b864a020c48487c114f629e441982df0bda060a801cf79064a020c70e8e210be620cc3e0881720054366286905b1ef201fc76c81b31e760c9486c510b8faa236286cc5f3010620cc44388dd0fc61b1c88e8749091a10148f6877a84bb416c7bc83250a1a02a403f8ed905ee09747b680db1d2224243e087c70fbe238436387772216062486c510b9ef20bdc7b6824d004a0bc40f8854705da404c24e833b07820b0414382830ce20eaa86cc1b31e7644741fe910d0a9a154c321505b8a1a01fc76c80e120b6430e18687bca0b7143403f8ed901c20974041905b2186233c469882f1fee17b42f98f3b0302003404f91e9062e436a861c07f1db20384358866d1eda138c36c8317059a0e1282dc50d00fe3b64070808303663cec2f980ff0b72221c3ea8123028e138c11f425d810601fc76c82f10f7a0974748802110fe027a12ec07f1db20bc43de8083005209723dec189014a027c2a2800d0302065c79d425d80fe3b6417887bd0faa21fc052809f0a8a003401281811eda3cec2dc80ff024e09743d0487f80fe3b640d98f3b0be616e4417885b115647a435686268f7b221c2f685f31e7606cc0c0800d013d143603f8ed904163e1c8ca855b03823a440ac832512121f043e3907303e21b4435986b10e22477a0f8c2f105ee029c0128f6c82b301fc76c81c11ef203848f3407f80fe05642b591ce82b307c403f86d10ad63de44828f1080ff05643d9807f11e23e1a0acc15900fe3e1c04091c08a17058429b85ea8707170c2f141dd916a231a0acc1f10da23de486181f100fe3e1c3de91db0f76191478881f10da23de4271807f1f0e1ef4366808102b2442c0ee86b50cce142c748803f05b20e0c7c1831f23dd142e3d990f70d9a020443f8f83110e17b431f850b0a1a1a5a0eec6d11ef21d640ee87b30d9a21fc7c18049008e387c71190d882b31eec3228f1103e21b447bc84e300fe3e1c3de86cd0102387c711905b0d6a199c88591bd1d22039c16c8383063e47bc7c1852f00fa144c0af81590d020cbc1eb51ef8f66219c3dd88e1006a20bc2f686430c7e1ddc2e186cb0a0219d428c869aa37b1ecc87b808110fe3e0c44385ed209d442e0f8905b0da23de40ee854d00fe3e1c0f887bd0f76191435a87b31f5e3c443688f79219a0c7c8e190db8cda3db282dc1f10da23de427186cd11f71d643ca487f9f5e433435d802910ce0204283882f0b8617b431f438381ce0b641c147bd835a416a0f8c7bd1e2207dc03f8f87035a01fc7c381f10f7a3c444828f790abe436c748910b011a0114062831f10fe) (ReplayFast.packedGroup 6 0x48de3368fbc82b3056478892371f9300e47e4529b828e01ea8bac2c722e94a560b2815d07ad45ae0b2815d22a522ce3ea88b283ff4a6c94a8ed9246e3db401181591e2200e403f8f59033e42443db91491fee07fc7c385b923d2199c169807b028e45ac09441ff82b23c4491b8f6d004600e4169807b028e05740b281fea54313b450a41ffa46e0b4c300807f1eb23b6484887b72292067c01181591e2200e470f8e2325424a7c0ff801f051215242a185510756454c2df8721018a0bbc0be8634a54348dc01181591e2200e470f8e230cde19c495081ff003e13a42a8870522a6105c17752a18032043438284170d4a454c17741ff82b23c4470f8e23049607fa94fc01901f60a241cc8120a52b3db494d8ed900fe3d6479d818d01121ee47f187b722921ecc7d580ff252a3e1c2f985b903e2188c10a8122a52b01fc7ac8ed91e76063404487b7229203fc2fd81c71fee1eec32281591e2248dc94a8f79004600e417e82d300f6051c09181210b620e643188759253e13b436886b6a53f13cc3339140a53b454c062529b8a6e48da8a9c33722a54a661029297840e0f5a94ac023007203447db529383a6191a7e4c0d11f914a462fd862ca51f24143d5528d8bae16ba896c31f225a087a945c6cd0d3d09d613a801ea4bf053c92b525582b215dc78852379d22497c92a8f8309ce056491b8f10a513210437352558a3a4952943c7590c5946e68dc8796a4ab3b6403f8f59033e00bc92a5253833e494a942c04100860f5a0ffc3d703fe4a0e20a818683f707fc0fd525fa4be3a4403f8f591db2067c76c802f0a324952940c4e725013ff62e785730c0e18fa0acced900fe3d648488ffd1f0614ac2738159250300fc46041598f6605647d78ffd1f063a44938c0290ae6181c938527f83a618fa0accfab1f5e3b6403f8f5902b23e1c0d38f3b0be6075c0ba800324c547be2f981d723de05d293ec0fb024549ee00a8288a4f320ac40382b89ffb49e403f8f591db205647c3926d1e7600d40d380890f663ebc3038569015a074c3db8ff722923ff405481d10302004c07d85b923d2048c336814724ee3db293cc07f015203c47488f591db205647c3926d1e7600d40d380890f663ebc3038569015a074c3db91490f5a020470e814f03a201540c080fb0f2e048412c88c3151d3ff676c807f1eb205647c381a70a3200d42b4807f1eb2387471088ed01121ecc3db85371f5e219c3d68e911ffa02b4280850300ae07640ed88bd05360554939c8351141496e0e980ac82b33b6492d815924e63e0a93bc02300ee01ec16580f4a4e7139c9398027118149d602483d6a4e701fc7ac90910f663ebc2b985fb24e3173c31f81d324c715ac056506783ae419c056525781fe048a8dec5cb0b5d056603f8f591db205643c0d2590f81056603f8f591db2496c92b926d1e76180401a85691f2a02b40e9819f2122402c3dd87b30f6e003400c80fb0c8a219c7fb92710a3a3a448de85410a8e18fc2e185070cea1e040ac9263063a0b6434e52719db201fc01a856901522a0c28191b109e603c407a86751eda199c16c828724df0dcc34d526d806a15a4935c1d7031a499e05692659f62022292bced9006a15a492d807f1eb2062404487bb0f661edc3228faf10ce3fdc7ca85fb015a074c0eb8f3b24ae147474891bd0a8218fc2e185070cea1e049318f6d060619b442347818cea18fc2e885cb0c860c7c76c925b1c3e388c33387811eda0c0c423c6bb0d611e0601186710cde0b4c8108705030e1e04009807b201e211a8ded26524ce3db4181866d09ea16c48de862ca4cf008c1699266a4d319d434e5267864a3de48b0c24d22c1499618f866709ea16c43168759064a1ad43578f7905e20c0c36682d91eda0df4011824d208a0a0a92bc569006a062404487b30f6e3fdc43392570a0646c42798e910cea3db4333926385a61a7292dc52b1db2496c7c15261829e299292fc52b1f05497601480568f3b1e74044525b806a496c28c807f1eb214dc8b18e90a4b701fc7ac87ab24b3389c8485257831200d492ac07f1eb2494e04492518f6e493e3d69162a49b0ba4176829d093a0cea925d05723d149263e887b8a48f1a0428a524585ea022a129c2530cc946268c48f9480eb008c03a5243865a0ba2920c751083148fe0b088d6a31346243e0523d83de060291dc4ab06b148e62739237808a230291ac66709e548ce3058417030948c61548058a45f093c33e8664a45b0064143522b859a1a82914d20d00ad489e0b18240a44b0bc404552238c121c12910c19304b9487e0d685b911d9475e83087ad23ad16a62d486050e0948760fb9142a43716e409145c583a6171290ccfb11f293eb627380451f59485e2738faca42b232c4165213863e0d52908c0bf00820f5a484c56b1211483e017851d0f422194278520d90be13c2905c5770c8548261f883aaa40f17cc0bc4fad8a5623020afc15f1f59481643290f70111480e280920189e247fe433885aa30b12748a749059c4e02220acc035010202243d98faf0f2e3f34121918480ff01fc76c8159120a03242b58f10a3fb16e427851fb8a3225f28fcc5190a2547de86181f0a3eb009418b809e80eb0b4c03a4905a3ea3c440fb890502b147d62b58158a3c715143214905920a450c8b68f78a39f14fc3f081f091030b441fd41f181fe)))) (q (q (ReplayFast.packedGroup 6 0x19b47bc82f725794b5e04b815924e2062405080a701960bc47bc90f51eda4b5633692bd8da2465a7c1c09703124af40ac80251eda3e0c96b80a5061a4b5296bd271257a05640128f6d1f06032c96acfd31ef14af67c19271012e06240ac80a101963de496a8fd31ed94aee2b4851d055e4abe83184f2a4e33c4403f8f59009a025c0c58f3b257a3e0c273927120c24abc00592bb00fe3d6404b818b1e76068c7c3860103124ad2957c0970312056403f92aea4e31f0493852bd812e01fc7ac81a31f0e062c79d814f1e2200a402681890ad2147402b87a91f5e0abc0e9900b001a4af296ac159012e062487a425f8e4a097a8f2d1e510614b4e00280589fa714747e952d18ea2453a967c2f721b648da7eecfdd04d54a6e065830d25354b363d88058a597081405f529b8662028c0608547002a0ba27e9cfd30cda143286dc645106142ee41a8900a00b19b427a4fc3806a15a40564ed98ba614422dbc5f10bde14742808057025a16da42cc837080916de27884f30a02140c2db86551f850ee629b807c84bf09fc1d44097812e05648028e231c3e00e401083b90a32031c03c807702ba45d404ec5770133081c86f4097a00a216479d8ed902b2097c2ad8f87012e0bc404e80992175025e1dc815904be156c7c385b91e2214648028021012e1f043e6906123d2199c86d40978ad200d42a3854502b2008470f8e23015a3e540e9831f05d60ba420a8019002a060404b807900ee05748ba48599e22056412f855b1f0e21642f98f830ad24a6a95cc3bf229d4a6e802807f1eb203fc0eb81750fc21f1405680351db1097e12f8f8310b33884802425f9e22097c7c3900525723de448587c10f9a41848f488590cce16e41dc851902b2401401090dba1b60b4c14282870732005494d81289f3f0254174485990b2056212fc25f1e2200d48028159004206ec05080dd1ef2029c1788fd70f8241cc87a92371ed9097e7888569006a01fc7ac8f3b01fe097c8f78f8684bf3cec07f8f110ad20564802802100fe3d649658f791f3e47043e5885b04864b3409384f50732097c3338f6d05a60a22966cf11077217ec9658f791f3e233c2d884ed0c5a1d6436886aea59705649529004a5730564952c02125493f5e2b58fd6877340141dc8ed99f06388601f84e71db10ee60ac90050772388495c8f10a2ef156c0dd80a09c4340140ac80350ad2388406e8f7922ee156c9655177a00a056471080dd1ef215a401a917725973e1c8fe885b1f5e3f5a8bbc3b90c0205640dd90051c4203747bc83251f2a1f0483092b49c430564710855b1f0e47f401a856910b6219c28085c31f5e151c2a2854107724014010863f03a602cc1928f79061a45dc04f52a387c21cea8bbc1d302fa02cc18f82ea9c430ee40ac9005004202840dd8f8723fa216c7d792a312163de21dcc3b91e2215dc80283b91e22056486f80c700720084710813722ed38860ac90df226e128c06380390042387c711853722ea01e270ec0c7007200848bb43b99e7601fc7ac8e1d1c42075c2b4803501fe470405687c10f861f7c830886b02e605d428185010bea17dc32c84f10b7622d4426889b1076171c1dc8404a39b198428b5005a39a401403f8f591d22053c9608f8309ce011495d85b923fa4b2643088650fa21ec495fd2bf02454b06017851d25814b1e28c85130a2219f42e6874f8c6618bc38f874f0e094afe0018056a39b40147d691cd1f054ad631785b109e14736748802f0a3a01fc7ac91630f52219c2b385010b86140c33b87af0fe61eac3ef87cd1f0e40142bb92b51e7608048e652b59f0e17ec802857700fe3d64748814f1c3a388407f81230b7616d431f81d3044205d42fb864b23f722ec452500580fe3d647488f1123f600340058011256a3e1c96285190a3a401295acf110ad63c4495a8f8302b200a403f8f59029e4afc79d81bb2016074c15787c30f5a4aec02b52bf80fe3d6495592bb8a32230295ac02900fe3d640ac85690a3a4aac8b18f3b0f5206ec7d7900b03a60aba8fdce911e2200a403f8f59029e056495f8f8309ce47ec2a0855b1f0e16e496285191182173c00a856b256a3cec96487c10f861f3483087ad025247a402a83990cce19b415492caa3f74afc7c184e700fe3d647488f1100524aec7c392c50a32230402385cf0ae647ec34086750ad64ad49638f3aa5970a247b652c98c0e15ac93f82aea58f181c2b5807f1eb24b1428c8e1f1c4618fc31e81d304061ddc15783d70bd21f043e383f920c223848f486c10cce1b3435052a3a5460562962c0292583458c42f91fca5774b0495f8f831d223c4403f81590ad64b1495d8f3aa58b146403f8f59029e03fc0eb82af0f821f3409185b12587173c2f152c19d223c44014807f1eb2056495591631e761eac0dd90610142029c07b83171fc23db295fce911e2200a403f8f5902b2147495591631e761eac83091fd1f0e156c95ec15900fe4aee0dd92af81424abc05352b98aee080486f52b78faa221a95ac0ff23dd4ace36292b191c21f1a957c30d01ed4ab60149066a55700a48b187ab0f521f7c7d79066a553075c15752a7822e09b2952c0dd25470c3405151c1810a00d40eb87992381495602a839905520a0a76cc52d1181056676c807f1eb2067c0ac41ff840e438a0acced924aa056404487bb0c8a07fc76c8f7905ea) (q (ReplayFast.packedGroup 6 0x92c14154338596039c1c254318cce0a12a17d33f11e150b60fb85cf018a145c320831f285719d43bb86c8a8530e2c2458834a84f0a5432ac6550cf550960ed82aea847158c3678584a843104417554158ad250528c7c7b70f5a1ecc433802f0ace015c8c78500a537158c2c151eb922e1dea898c0cb066247ac051800b001e44c406051eb866215042a391eb2535507e25b8358a83b15640728ff2a7fb15b49fe541b8be606440ba5419834a023aa0bc52109e1026689b809926a150564338faf006a4d1c05685c324fd504e2ab858ea823093420882eca81f15b42928590a81b00bc281540b845617a2a04c3030d61501e0c48332a80b155c8a65403817e08fc02080432149461e8c38862a80314c49ffc6d70b2d4ff62ac852901be16429fdc0ed0b2d1bfe37f86ed0b814fe630385d5021a16ba9fbc0c924394fd626882c907094fce0d38fe5011d22f609988bca7e315648c952478092491a93ac04724e94fbe044907926f14bb60dd92eca7db01b41fc8166a7d7170c8e253a18d9a4e829f4c5fb0ae618f29f3c52525854f96017851d00ad4f8e2b38500a7c30b3414253df85664f7681c873aa7b7450418e53d98db6163a9ebce2724494f561b382e8a7a70e7459b52938eee4a4a9e8c18d01114f3e02285750a214f361b182e6a4f7002c93d53cb8ade16429e4c6db0d414f1e29586a0a78b158c3698582a78712dc5d44f6d9eda160a9e0c1d702e543be0e990eea77f170c9dec569268d16062b28580a77706ac04453b9804a4ede18880a296432a0c54284ed15152c265848b1109da2c829dac571017d4ece2ad81c101494ec6386873aa72b156c0e280a698c300a4971805898a703fc9ca817896e70e4463093b118a610bc5b953b198c210a42138b80a75f0e746eb4c6187260e446308c49087e2dd29d1c39307224e8a9d6c76d0f29319e0e1847a98af315c6338c53083a318262bd3ad18ae10a462553ad884610d462453ab8a1a015a09cc50d275104d609c8135003d4ea62908056a10b00a48428fcca74f357c0148ceaa74b070c3b88630a747070c26d877108f14e86713939f9116160a9cec67106394e6e82b808e90b3216447a5399805200d47265397849a008c14453958fc21ee404753938e4e40843c753918e4e0eb29c7c30506063d8a9c6c8a912294e2e2df85fca71341a445b409381260c7401180f2a70f159405840b3806a15a405953858aca160a9c1d07d0b054cde99b8582a7030bf417b82fb1d8d4a8e38792a2a6ff20dc483537d8a6e17a29bdd06509e14de62b08582a6ef15947845375805201629b9c5530a8a029c00782eca6e300a4983536f8a9e0f2c02590a0998b1a5c16e827905d932a61ab92711f29327e6628ca90852327a9b6d1a300f50516006800b0289142628485eaa6d7139c71088c1008a03ba9b4c563105d4d9e36a8584a3e700a48f987b2a6cb0bf49b1c6d10d654d8601080db00ed4d7e0d688f11fcb3f94311535da67a146c9adc88b26b341848fe53578b6218c231bc0350a0518c631885450c6d4aae0c592aaa6ab15642c953538a8e0bba0a0c141026e01da9a8c07700f20a7494a534f8ae216429a6c1c5063202929a5c00d0141427e84f808ea6930cc426b8380a68f00d428053458c0e07bc31f5343a23a049c214862683e317cc0f853419162189a99fd0790b0946ce01490cd015a016402b848f02560cfc8d9533d8a364af299dc5470a8a10440c2801905d94ce60178500a66f41f4278533583360222999c1ad01124cc641787b2a55b053c0c580ff02461f2c7d78fab25594cbe00580130c0206ec2aa818505c6029a996c41103094cae4058896a6531c2c39c47db80a641020abc1570ca21f6c45f5327825608540ab4fd98dfa1bcc1518fd8a64b002c00a828aa6470c7c01380c4a643146c2c0531f8ab60704317531d892a453a98dc7130c421d9298cc0450aea030298bc48709794c5624284bca62711c4843531182fa1062987c485261b0f9c39d930ba07a12f2984c6d511b54c1e2b2858325b23f32982c0e501494c0e07080a4a37f0c0c04547bf8f7e46fa980cf6d11b54bfe184824d0aa618042ff901305da0cbc8a752fd862e029a97dc57f0c221aba97cc62f0c6e17b43ac92f7905e233c3594ff3804a3fca97ad2e1050d16de01785b6904b202c41252f381aa07dc11f52f18bf63d62977c1b725db180431752eb8aa618ba974c6a909e54b9e0d38088a5cb058c0ad83d6a5c747cc3d452e184861e6296fc79b0f6d443e2bb910ea5bb138c0f7823ca5b7138c12052d98f92224296bc8891f5e0aba8e0c0ff23814b1e0eb80aca57b19242c04805900a2362939c7b111213de601792529edb21ac4464f598aee18fa79dc6b11e233ea40454e91a0f2022a70fc5f3106505660fb920a812f49cc2e3407f80fe3d640ac80971e76387c74881590042025c0c4807f1eb2028405390f501ba031c1788f6d1ef23c442b586d1064a48dc46788d91f5e2074058820f06ad49c67d78814a17f004c03d4f878cce42fa7c1c0dd23e9387e04b815900fe3d6470f8f3b8ab6068c7c34e23a0c213c270fd271012e062403f8f591c3e388c0c581a31e763e1c3008f8309ce01142ba8555258e49c47c1857509ce025c03f8f5903463e1c0c58f3b25ae18040ac8555012e06240068025030a3db417180a50196) (ReplayFast.packedGroup 6 0x17f29c5c633271618c2acec03900464282acdc335018612641c042818326067c0d68f2484eb0a0413a5599850a41141c2522d801a48b2acbc391072a0a2a918c02724621fa2965c0412595426e1eb95632135565639a8737008a145aac9c1ad03563d6a82cd059011d45168fe914503e1564626e82d70709563e73d9057a0ae47f2ac6ce910b05562e8fe8f5eab13148428d8e76ab0f18ec2f355858e6a145aac1d2391d2d56062b39338aaff051c154805caafb053c8b18003024155ee1649568aaf30e5c1c98184aaef146c2c155758a364de2911c725210d182e3059222aae7064c044518585da461417455718a322302ab7c57703ee030aab6c011003a0a0aab5c577018955a61d08284aacf152400f55658e4a0ea2908d08f2421558e39b814307ad558639a8698aabf1fa4062555d8aee0302aadc19f0f3955664538888aaaf064c0b955498a3655249bc51c18ad24702833c18b20cd47be0c891eeaaab02146575535810254d2997c55b265d4cf62b0933c8273148409c4c538326314a987c709261d0b5636882d4a157020485548e98ace23a27e2c5351f894d1e2b49346a9c71c44a7155538e161cea9c7c2fd271d4dbe1e4936e8f7f03543df47f9871a1fe2124c38d04911fde1c687f68f3f0e343cf48c38712230aa9cc5352a7153561f094d4a86b008ca1a50fb819243eaaa8c4872991510607094408c6f15a431b5411861e50429a6c55b26994c162ac9304a37b180c8de511d832e4472a4dc55b293552b623194ac84a71a8c129539187e64e42989c7212625553eaa48582aa9b0eac142554b807e14a47db5549a0fa13caaa3c5370d41551630081b70c6507b60f690bcaa8715b4a095541892e0ceaa9fc6d10d8954f6169807caa771aa4362553981d63f1aa9bc19b2a6d3f160758fc49f6f008c7db5537871e0e2c90352df871e0e3496f8088aa6b0e3c1c68389035a002409354cb8046532aa99c4f30d52160aa98d24b11e1501e2789407011154be18f90128f431594041838f071a00a429085830f422242004c7d1001154b62dc9004aa570e3c1c49529829e0482a93c7630895549601793a8a57b4d6c95e55238ac2147ca06534f8aae4d3a91bc2f7246d548630081bd0c6915fe83e857e9fb706d47ed551d83de5472a8fc30b081a0cbc173551d8c0e06d40c0551b881a0baa9a8c0d326a1546687b88f09f6f03ac7db55178aae503a941c607250554562b79412a0af415c8ed5513a52a01ea828c039019e4142a88c56d0a21543e2b98554aa1b146c7f053f181be4fc2a85c021061a037404f55098302152c05f55078a62520a8d6c029235954162e79094aa071e9c95fc9070ec9441e2749106a127192429085b9029e068c84987b10faa4afaa80c14f24af062c92b54ff805e458aa7ec6671f7925f62b985cf12fa23cc32054fb8ac653e63678582a5af159496b92bca5db156c9764fdd9fba13caa7bc559061a4c12a7ac6db28254d1e28e9346a9e7173c2f254f18a324f2aa77c56525794b369668864a9db1b6c2cb546b81be511e29a946aa6a300e489d9351288d53ae0d681ab1d2553a62e8863ea2d31d143b25151a2a245a2a73c727210d53961f5873aa9c710f4133839ea9c30fb49d854df87d61cf2a5ac48d2969537641b901ea9b7014c15c54d98e121ceaa6bc29305655356387839ea9a71c841d454d1906e41baa67c137041153360e194b6a9970b2c14354c98e821deaa63c56523e747cc04454c591761942a61d0690ef55306410839ea97f1ceca5ec765297722a447b54558ad65152a5cd1bf20ae40127d2cfa504d94c36384930ca96f1dc4319528f80524a3c02c54b58e921deaa59c03100661ff2a58c2d301dd52be2d880ff024d52b63939036a95741a440354a99fee21f249ec93d003d43ee0f581b321f602840098541017d4d462519350828301e40a091749f4f037c7d34fe986b23fa404754a78efe07e43215271816249c41ab54a5838a18caa51c1a7011d528601183a1059e0a0aa4fc35507c60d5aa4ec31327290bce1799126a9370714a3854998376029aa4bc2c1292b1a04807532d8c024cb2a49c7730e0952462fd856f0c8542f630081bd2179523e029821ea91b1164a45c45b0c6505d61eb9153081a0b9a081c103025605d2a44c02b00a9521e022801ea90b0e841688282a907035c9a7548192120c94a3f50818ab2038c2b79080a8ff49c41aa547d81c651ee18980a4a8e30094a3854798ee207142ad9134a8ef19242c25475819a4002a39c0250636028aa38c31b014d05e607f87cd0fbe210c0918179089216c48cc546f8ece1c12460c4e7118151b61e982dca8d715649e550e98aee07dc874546987e60e9aa33d2591115519616d807ca8c715cc4be5455a8aa3f32a30c5cf27d1517e01f8078a8bb1054173545b8a8e0bb2898c30d2261076601881d90159516611e8029028e074c971d2e300ad515e0e9814704751fa600587e8a8ab1f1ca29c8e10d8d51462b3940ca89f008c8b050ed807e144a02dc05b21da0482a26c2e7289700640c254498aca00a42c1927300b13f3e28f88db24e63f3aa23c0391f453e9e0108fa6a88b061c00c82e6a8870c947f5cfeb011d430626b90c0a88306fc18c809ea87f156c0dd919283d304240f48180a87b0fc41d3543b862650e60df809ea86f0c3c8095435857e))) (q (ReplayFast.packedGroup 6 0x4dce0c8814f01fe486a92fd1092b9a01fc8ac8f88995f3a54368856724be39b405a8085195e3a6292fd1092b9a01fc74c915985f645628adc5770402456c0c3517389da189a88cd2371d05408e45787f1168f3eb4ad548af8a3222bc89987f105a60bcc4318645168e382491b8de8968f146488c88af915e1fc417988610fa2216c43186451da63b745a392371d9509760c5825c968f15dc6a18ed31d8200e47d586450a32008c169807b028e05940ae86d10ace454c0ff90e303a6080475a8085031603fc0f8882f02463b842f685b109da56ea457c0390a32139c2ba88af0132008485048af8a321fc417988630c8a3b4c6a192372b463b2a3f8c2f31fee223443186450a42146c45787f11f5a405c7448b47175748dc7404b478a42146c74495890daa4dcc2b19477016a3a5a3f8c8af0a32446471088af0a360bcc43087d110c6191476895b91d661fc491b8ec88fe3146c76890470072146401182d300f6051c0c580ff0242048c1cc84ed1f7a0bc488a42f385e60f2c1de83c90de21c044578d431c12372c3f88d0b0a3a38ac2738045214200946f4867305ba059c156866d029e2d1a3f8c7010de20e4428c8039018e008489990a12146464c1698de90ce6401433689f30b720e743f88e3a915f1464290851b115e3eb468148af8e021bc401c8e211a76031c010913321420b4c425cde10ce61f4e336893e85e73eb45d582f32b56571c28c884b0a3a3d744228f8920463cfc04285f32bb2571c28e87d32a5a3dc23e9c5b9032217cc2bb84f50fa61ab431388af2292497a3e9c31b0cce06442f9814f01fe048c3e987cb2292425c7d588af03e2189c31181d3042e1a9c1ac835705520c7caaf5023908a3e242bb82010c0e16e48f490050cce3dc4207807f22da0bec3b194e90c861ddc3bf828d2b5a1a743598675119e229c36048458ab617ec0a790231e7e062c07f80b51ee2401417b85b12b7e18b403f8759096e0e74226812122922112811d2ed2b9a16c48028f709097571c28c8e951cf2212c81190050b62574c73691730b723a628b9c2f70ab617ecadf862f0c5a01fc0c4875901fe12dc1ce844d108a45248b98120aba716c42dc92ed1d31212e74a884b1cda021405a8e990be6574caecc07f22da575e17d95d58ec64bde36892f6aba7212c736831b032217cc042802501fe16e48f48667049a0a2c1cc8567256e049a425c0250402573474c91e90346199c207807f05f612dc3b1824d06220a2c1cc86d1089a1acc42588d8881f181c0dc831b2246060420781092ba30a3491655cf800e049aae6c55b2b9706ec87a55c79d1614747be55a7ab4e1d9c3b6904b25d9571609b8109201552662ad9498ab5b1b34350866709ea47a42d892ed1f1156ae727916b8a3a3b72179c51922320bca3f8c1c500fd0bce28c8fad1756571476982f31d6a1fc476590050da216c404285771da63b0401c8567246e4b3c46788d311aa17cc2fb8fab114e45243f985eb028e05940ae81ff22a6094416382a7031603fc87186750242074c360839d044205cc2468405107e22ec32547f19da600e428c802305a601ec0a3816502ba1b4407f8ec1031615dc769824d22a607fc87181d30fe216c427685b91dc217ecadd88cf11aa3eac3f98173043e0ff425b82e7061e01fa3f8c24d09ea048c3339149050e1fc418795ab043d0bce2bb8bab1da63b0410090e3063e45ac76590052b8e01fc36892372b5a0bcaae3d0bd2b8d45ae2bb820122d6438aae4d2950bd5571e2dc8ee0ab630934ad855c59dba44662bb809897573eb4290851b1756405cac48e890daa4dcc73585632b863a5c2ad85fb031602d4740900505ee48dc2d888d52b7e18b48678e8f0eb212dc88c40b58bf6156c2bb8025049a0c44a4d90f501465714978864329d2172c46f810f221a154417380b5003d5716188824d0172447c17386a52621570e04285f328ee57069b48888ab7f156c2fd81c50c5d0a36160828ca6e71b5428d85210402181c2b191091d1e0bec25b81a126e6004c0c0818703760ff474b94770ec6222c4218448a6e7442474782fb0c0e080436a8577018a4dcc18f86752b7a41cc35886b30cce1d643b182532b4e3a5aadec8dd2b6d2eae2bb851b1f5a146401c8099208e3b4436a95b91d662eac7649005246e16c44678fab0bd6178c0b2815d0b9607fc8a9810f04a2062c07f90e30182074c0328173003e0ff42a882ee975714642bb80991d663b44823803900460b4c126807b028e05940ae81ff22a6062c07f83cd21c6074c5d584f523d216c476f85fb2b76233c46a8fab0fe605cc10f83fd096e0b9c1878ed6ab773ef435782f10eb243143164bab9d66062c12680231da2199c2769397050e0c3c76b81c709ca539c25b8baaab73146c28c857701323b4436a82010c0e438c18f856322d63b2491b88cf114e56de36395b58eee190a8b5c0390a32008c169916b00f556ce0dd86010c6909ae3369237100a09aaad8c411061e0b9aad7d0e11d3156862dc8622a6e7031418f95a0a2130c4c20881b926764dcc88480a6ab5b41cc40b55ab896e01faad4c6010305569e2ad81bb271507fe1eb915303fd569633682f70d61568e02285750a2217342e980990a261a0401182d31f6a01ec087816503f6454c87140998072031c0108098ab430d5c36288a71029567e9c5862f0ee6) (q (ReplayFast.packedGroup 6 0x13cca0b8717111a1eb444488671f9e4ce4a9286790b3a04b40aa82b3100e20ac3bc87a689ff0bcc27f95a309fe026417986f71c8e4f1444687ad1bba15d4a7f8ec89bbb13fc17986f70132391c9e2888d0f5a03e468f86f7278a223c470888d0f5a158c36a80c1063e1b1433a94ff22fe3b2237bc6d52b2913fe27f85770ded13fe27f82f3013239140228dd91d7d1bde27f82f3013239149e2888f11c21b542b180f90dee0c7c36286751bb245fc75f4dd9a78a34964459061282e16c444687ad1112219c2b18d21a6724faca9246f78daa158c9e28889111641cc830941709e61c5c3348667111a1eb443393191d7e3f3ca0693392a4a19e4158859d025a1bdc80992310a9a030237bcd251a420bc418786b31d7a1d7445a88f70ff61cec1918ad889ff15dc17986f709fe0c7c9e2888d0f5a1b544478d1f0ac62384362867522fe0bcc37b84ff063e4f1436a888f212e449c44687ad1bb253fc76b4dd9813203e405f82f30dee13fc19c8337278a222c83094170b6222343d6830f029e549469d8d8f213513fe37b809901f20bcc9e2888b111a224442190610f5a1fd427f8d1f017913fe27f8d1f804e458a27fc1d3049a4c64060854d20260bbc178830f07fa53fc27f8ed68def1b5404c82f3278a222c4479061212e1bdc18f91271c960ce419b830f0aee026407c82f31a3e363e16883a1246a0a1268fccd125960f5a37bd3c511221fd4444886711164184421856301f24c6472686f7004e14042e195df008601049e2888b20c2081c00584f30cce13c42d8824d19a20f5c146828907e6179a37bc24d018202f42a681d320260bbc178830f07fa13fc725417b849a0c3c1d0828a82ef236c04ed24f111902661798099013a351c7068177253a37b20bbc021018e1bdc1ea817a813b0264399873705e60274063802102ee1b3c68f8dd90cda465c17880a30a82151431e4d1f8042031c379831110fe028c2a0854721be44340e9931129360c6c70a809f037245146cb41778042031c37b83d500721b5468f959502ee36c268fc6f707aa347c2b186d50042160c445888f20c2425c7f08e1d063e449c6ee91090626363c9ca95c31be938762bb91369a3f0084063817b807205de188824d10fe028c2a0854321be007c0bd810e82df1e9c47a409d8132386c69a8d3f0daa1584abb88891c3634fc2b08577013a432c2f68607105e021468f409d8aee1ccc39b82011a3e02149b485ed0c7902660b780991da6008470480390aee027489b83372bc2544a04cc16f05e605dc70e85770a6e02629e1d29d1e950266010803901321bc438090a12b7637a20bbc16f02ee3b2c179929d9fc222bc4314177804600e40bb85371f6505de0b78d431d8200e417985770da20b4c8c8814702ca057494e8ee10b7247f40d1886310c219143e8812903fe0e640bb529d807246440ae816505a614dc94e820127854a762bb8d4325394f0e7608eb5031617ec0b280231a8602e4103929504964f0c18790c5a18a0b9ca468282a78701fc0e384e52785464601185372321579e2f99368ab5b126423384e49c3b3874af38039018e00840b2815d067256b2af3d1370a9a447aaf2c4351185578e3369196ab5b0cdc1eb83112b5957860638577013a4b2c8ba55dda0720adaaedc391072a0a22addc6730cda288aad6d0a301452c8e13b83f108da0e9a0b7c2f302de15dc29b8b22ab5740e439e4b238042031c01c8099126e428215fc2cf057e0f5a27fc4b7164505be71082f302de3b442b084ff1d8a3f847fb888d28cb1b3cabb41778496008ca1a828905e205da905c5370d393ab633481dc89ff1b3c0b782d30a6e388476885611a6634bc17995771116223c444906111c2219c27884f30b7616d433386692b7505be17986d502de1584ad684ff1d7256ac7f044ffab5a05bc2b086d505e655dc445888f1112418484b88e11fc213fc18f91271d8e1b1c3bb8339066e34ac29b929528ca577485e8ead010a4da42f6920aa8cb02e4a3295da89ff0bcc0b786d52b5a13fcaefc57721c5577695e8ecc89ff1584abb888b20c23f846948d2d1112219c44788e1007213c42da84f30b6216ec33495dd2bb6094416384ff054d577629b81650bd5576e6959298ab771a7427fc675006f140c27f86c1000200dc9b487471f8156e64158807056d56b60b785610daa55dc44488671116418416982f30a6e158427884f30b62199c34e8675070613fa591c4f103422c8c221416f8daa3884179816f2b2a3b22893c2fb224d544e29b951282df388475f803905e634e469e93c5111e093444887f5212e222c83088430f9a41cc16980230daa14dc03d814709e216d42dd84f30cce19a49cb828707320bc418786b31dae1d7425b81a1109a0d5c10f8443024220ec191816f081556ae7fb888d2aed568e36a8eb92b2b19b417b9196a4bf18ec3c75133840242f23f8c4a5092e1e3a179c2f30fe2386c811d0231a1e147471750238a42146c6834e1b8aea56523f8c2f30e6e14643f88d471c1a44cc1698ded115e218c80285b10bc522be32292368fe31cdc39a85190072145437a86e9078a146c69f8e05018e44cc16986731bca0eb433682f715ca2b241ce83131c350bce81188af0fe20bcc43087d110b6218c3228fad2b8e497caafd1190a3a48dc7b8525f8c8a32bc28e8f5d0da2497c79f80b51f12) (ReplayFast.packedGroup 6 0x15d4a16513791164184865d1fd1dbd42be69085829bb3027404c8dd90ac61bdc36a85831112219c85786d50b0622343d6888b20c213cc3338013002a48c417886d50b06222c83094170b62223c47090731fba15dc0fb85fb0c861acc3bb8759061e1b1c31688df063e4d4a857d0951f5a170c99c8ec89bb3158c6ec4d219112222c83094170b6222343d68d209123224499c4dd98daa160c44788e11bb13f7e2ba917e9bb315dc0fb85fb018a432c321409d813a376489b8e509bb302746ec80989fbb07ac8c64dd98aee07dc84a85fb0c86170c2e787771c9a158436a9577111e222447088670a02009c85780c48b0f11f416f847885e7539c1d587210c6109763b8879482f30b1c29b95630bd10276819809880eb033c01c816100e902661798099013a09742c381791ea637647b38fe10cda218c3228fdd1f023f7c1808fd49fbf01fc32391091e692116180814f073a06844228fde9fbb156c2bb8fdd1e6a08048bc4fdd9ece3f8443087d11fba444e0c7814f073a444a7eecfe110c21f4403f814f031603fc09185b12b7d37660bc8f530b0e13fc6578f8096a737742794b4389e62cee7fc86b4908b001c090417982f237346e480a9108a3d848fe85b910c621843228fe302063c8c884807f05f61d8c0d786270c5217c42f786b50ca219ac33491fa820747f44308fe30fa2216c7d585b9032e03fc2f99145223a048c31181030916079432887eb8fd622fa422d3c32b9a3764791440fa13613ca0bcc587108a15dc0bc840f1e5a0804303814f195e3dd40dd92ed0c7e176c2ee8b4316a6084459d440f8b0e05e427f840f10ca1ec465792c8881f13fc7d684f30cce103c8b68caf1fb94d6e43385b7105d3f762bb8f431f120804303802f22c61ea443385010b8618fa207ccaf004a0c6cacb8e3f1e86080420741798b0e21140bc8fdd195e3dd27eec58702f23f72978c567105d4b4e2b388329fbb191c7ee88650f624b268b1802f1f5a3e227eec64701fe062c0a78025010a13cc3338fad1f1200bc8b187ab0f9a1e64090824307320c4414541799bb205e2422cfe10cda0bdc15688651fba1ec49694179829e05e443287b122c6017401782ad1f5a3dc20bcc18b029e156c7f084f109e6379c6f585b10b7616d43348fad2b7e45b4422807f005e0bec25b91630f561ea43d7817910ce1fcc2008501043e229444f88bc9bb305a405a4caf829e47f42dc81a32591191e8fe900d26e5161e2c3886310b63a2c32291191f5a32ba2c3c4f11fc23a0cae980b523fa3a6229ed0cf0899097604e82f30132393c760825d10ca1ec42c3916284bb02741798ed30da2565404c8e4f1d8213cc278866b0cd2161c7d68edd23fa16d477091630f52219c3d587df1a823514ac094510b8619e4978820104ba3ad429e85f701fe225c12487968b0f009c01792171db909760e9820104ba3ad204ec09905e602742b185870c8e37647a286cf1f7f4e0c7f04dd9a9f23efc445888d20c21eb47f0814f2a4a3eb47b246478b0e191c6ec8f55250f1b3c927d35b0b0537667df94f9111a1eb47d68dd8910b22144524647a9f23efc44590610c8e505a7dfce730ac61b3c8e28e8d273e1b3c2fd924f1f7e39f2927c55b1fc219b443191970c8a0c043578e870eb252928e2c56325793efe830864709e13766849814f2a4a3dfa683c5b10bcd191e2d88d068b0f3efc32386f70b0e37647d68f489f7f191c2c38fad278a222c8308fbf238a562a7dfc88b20c213cc334866b0cce505c44687ad111e425c83986d52936493c6e28dc11eae0bec3598d350eba0aa402e805906b20d542da8153029600b42418fbea49f222c83091c589e6199c36a92869bbb199c6ee47f5a82e54942d891c48b0f3eb4323924f0fea1bdc36a95a32612161c7b955a38c8e493c3fa888b20e61bdc36a85631a4a3dcc8ac95c3225b3dac8848f2a9a43219c69048918b86179a3fac6d50fea160c7d6855b22da0714ad147f59f5a191c927888b20c2505c2d888910fea22343d6888f212e1bdc36a814f22c6549401385772b7e3dac25b81a1225a449aad1c7712269493e323924f278952362a3911ea83f1d6431852879bba3f3a0bbc02f02ed493e445906109e6199c44687ad1c3b053c6ee805c9a0f4bb405a4cff8eda18b2323c6471c36339c68386d50ac2160c44590731c3a345c8ac8cff2b86442466f4e1d8dee13fc67746478c8e387437b8e709c3b387473d9137a3fa3fdc44693c4a1bf0214af34e1da93639d417d86d5278a156c445907320c21acc27885b11a65191e32393c50dee1b54445907320c213c48fe85b11d0a156cadf8e7f05f634cc35946478daa4a6c2b1888b111e222427f88e1212e418436a84f30cce191c95e86d51c3a3a4a323c4f30cce009418d959723fa093469a817b22120b047378175010a01049b485ed0aee08142e88647018a432e3bb90af863e1b1a84dc6671a69387617d941f1bbb0aa469ac025062242ba699c5fb250d1de633384ee89ff156c87a81bb0169044e0898796813b026417984ff1c3633546938d351a7e4c24017809c89ff0bcc27f87791d8a34be7f08d1f9fee2234a7d47798aee095404c84ff1c923aec07c82f30d9e158c2c1888b111a41843d684f30cd2347c2b18583111e23846998d2f01820c7c36286c70cea1de48bf8ed08ef3158c2c1888b20c2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc41828f77049a07fc8a990c49a0b1ac4ab586b282f31b540bc41f58e3a19ca0bcc0b703ea05e25d5c77b271219320fac519247105e604c80b70a32146c5d581790a42193c713888b0f76238432287b305fa02042b1858526d23ef435987430cd619a43088e970bda3414680857703ee56f4321831f06421ddc37386c1002619547ee88c71cd617d445a41798206033c0b0807d055205e498c831f05fa3fb20bcc2a902c2033c01c82fd0c9e1eec322909706aa0c7c05e81f505b605e491b8de097573eb45d5557f8ac61b125d5d57f0132193c3dd8645016e146c2908bab2afe02dc290851b0132193c713888b2b12341468087bb0c8a1ecc17e808104aa560aabfce210132193c3dd8645246e02643278e2711161eec32287b305fa02dc28d8521010255fc6f18ddf1e92560e2b1936526d23ef4a1194770e2213b4334864f0f7619149b287430f6e452484b82fd033e2214091821d02a205241ab835906460c84adc557f8ac600e48c8815d02ca0b4c0118099016e146432787bb0c8a15dc47082fd010e09349b28fbd0eb2199c34e9397050e19d439a8391061e1b040ff8777079a13943c7556b8e221d0c27686690246221608080ff110902de36780b6a0a317acabf86a0816f0264828956b016e47dc7d69582ab1708ac2f55583860a46c42b185831116223471390610f5a022427893d71eca3ddc0f581931e6547de2b1958c816f3eb48fb9051013255ac7448e9106060c1473e8e8703d6399c2b080b69d233a449bc556b8d9e02648fb90511f5a55ac2b185831116223471390610f5a022427893d721223d42ab5c0810ac639cc7449559833e462aa92c42306ad54260e18630aa0b009c373543b8d4a0ba2a1cc583111641842788e27011222343d693d683d707aca29542d87de0f5a9ebc11b2a4947de81991f6a73f199c35051f79c42026482891f71ea24bde367856328ce160a8fbc6cf0ac246c4040918b23ee067c7a251f7aa92199c29b802305a61a745a3824b049e1a0a87dc6671fcd414604c8fb38c9e389c44593c4968f55249bc866711164f5c14340b78102064c8c5409d80463eca04cc099168e02dc28c809d273e41449fb95c6a0a3026405b8519168e4e7c05d809d20a239b428e93f71e7d414604c80b7168e032404e942d0a324e7c87490510a3a0324a1d955927ee43ea8a1c5f323ed43ee0428f891ee245b42f992cea0a302140648e990be64144a16943aa0a301fc17d876325ee4fdc8b64f6d804a50e25a3c0b7013a02648198b4690db51bc2e041038046414205dd50921f502de04e8099016e02ec08180252a123cb494e8f34820702ec04c80b70192027487d90d31e6a21b47a140bb813202dc064942d010a026405b80c90176450c04e90d302063db42f9950528765762a82cf671efa3f84978885a9edb3dd494e8f808207026405b80bb013a082c0548103019250e403f90d31f0238fc71d86d105f60c440518541232e030c05f8667067201041468d3490db1b44aca8f2d2872541205dc1f7013102de04c809d1da602dc0fb886d063e003410580a90aee40cc72786d11f5a02ec76e486d80161b9e2bb81f7018902de04e8ed301323db472780b70da2082c054857703ee4874887956f1dba004c18f80bb8dce3b84ac181031d6902de7d6809d1dba02dc18f80b9017621b2a29d411082206d42a9818290db027476986d101323db472786e71dc221b475a86070c7e170c8fe91ff2b0121b604e8099041602a408146e78ace42542fd85c30c8656043bb945310d902de04e8ed301323b7436895951d9607dcab58013016e1b9c75a918d1dc256c4a825583aa3a54164b6807e8dcf159c7b68e4f005e1b446a08d4501520214a828ee1212a17ec2e186432b021ddc434886d10de418496988e10f6213cc2fb85f50d821b1c02c80570cd619a4373867906460ac40a58834aa0b082c081496d8da247f47fc9158813b026404e896d0a32148428d9505019250b482893f71d115416064942d0a36148428c86d521a6414487d80c927ee560c735943b21be3a3c4679158a73f0084828496d813202744b6939ea7071b3caf152cb8b722c1a4b6c0c9285a25b436780c90aee07dc88792cb2ade4e0c9a9804306720bc418891970cda375ca82496d819250b42b186d50b0622343d6888f212e03240fb910f2ade4e0c013831f05e24ea44b68356aab30c449c154a5a94a47f2a84c00b001a03240f581b32a11541697290a8a94b21847f186238be616e40cb8622a73f026404e80c9273e5294a1690fb21a6399c74694f9a1be216c8fe54a5813245e404e539f819240cc2b1939ea8730c6ca1c539fa73e50b6005910ea73f1b5406490fb21a650ec9cf93838192028c2a0943b21f607dc887801527054e7e1788311273e56547328e7f010a17ccaea539fab2a3a129c1c0a30a8a151c321935785da1d4c8c253538e6e1ccc32052c985f61d8c35b517f8eb24d5a8bcc0211edb14dc828409d813202742908f6ca26f45d40af807c9edb146491c9033202d3766aac86c6813b027404c8dd91eda3b54865c563250d3db686586cf1ed9432e2b095051da13db684a85c30b9e3b447b693389bb3026404e90331c9102762b19137008a376436a8583111641848659179013944de2b1809d0132376489b51798daa42ba89bc6d50b06223c47090af226e) (q (ReplayFast.packedGroup 6 0x27219cc0b702a63d4c04c833905e20c0c1828f6700fe09347068e092122067c3db87ad22921b9c01c802323220b4ca508283028e05741cc9153024256c407f8f348673026405b81531ea6022c2e2853b0f6e3fdc3d68e0d1c121b9c29b85391ece40142d883370672572229cc0b702a602647be8f5301161edc3d686e70a6e171429d91490f761914011919105a614e40a3908f0cce19bc3588f8f2515171604587b70f5a00e4373453b816e054c04c8f7d0102022c3d992f10bda1ee43f987b71fee1eb43dd86451ea6021c0cf86e70a6e17147b3866d200a54c435a86b10b623e043ac86cd0f2a17ac31684ab028e150429d821e8dcf3df4ae394ff1d15171605b815301323df47a980872bbe14e605b8153013246440a3819f01161ee43f987b7229202043d992f11f561eec32281d3043e14e41008f348a73074c8c8814704aa02640cf80b703e203fc2fb81730242048c103871b07b6107403f839f22ca1e9435a890f0ec905ee0db95a882b3136c0da823a82a73eb404c80b70dce193c3dd8645246e3dc417e8fbd0da217140bd87b72292425c3d384ed02a614e48b6824d061e07ac79f819301fe314c09183fd00a6484c173415381320bf432787bb0c8a02dc3738fbd02f61e9c9b292370cd219ac33386d11c5a38a42e287b70f5a238484b87b3010220bc3a1815906aa0c7c19083232a0a01540a9814b0ff622d43cf81010f2d056604c8081105e17b428c82a90d3a19d4360877702b11e9e32787bb0c8a4d943ac82fd1f7a19a43358e2d1c52082c3d9808126f6415c2d885b51f125424318807f22da06dc3ae882f1e7e1e9c2f688b711ea18b432887390a8207dc3218bf711be05c465346e781320bf42e2851d1fce19a4335864f0f6e1eb47e882ab26f63f4c32787b70f5a00bc3d988670f76191404092f126ca51442cf87430e5e044c33cc38d1225171605b88810132193c3dd864522320bf491b8e950ace3ef4334866b049a199c368817b11c2425c2e2851909da19e418f83550d8a0aa4934467985fa193c3dd8d0d1a121ecc04092f10ace19149b287430eb23ef433386d11a16343c3db914911c219e403f91591d321b9c009804100863f748528e6d0f1e03fc2fa8777112e1b0453880270f2d29c614c82488cf30c3cad88e6d032603fc373812707324c922e2c2fd0c9e1eec3228d0d1a121ecc04092f126ca1d0c7de86690cd61d642f6820b26f6415c2d8859f1d32229445a9509117623dc31686310a82151c0db86530e722c9433c82270c860c7c7cd417b8132193c3dd8645110202dc0bd91192abe4f0c8d883d99ef23dc20bdc8810132021c07c80b702f60f647ae8e291c5a026417e864f0f7619147de86670da21ee43f987b722921eb484b87b3016e02040a7819f0b8a13b409481230732000c02a82a9050a0c3c03f916d22b2341441745c5829e015cabe805d004e0e641548285061e01fc25b91270b8a087a1ecc25505fa14747f386690cd6193c3db87ad1fa20aac9bd85670c9e1ecc43393390b3a503439787b70f5a00bc02b87bb0c8a02040a781131b92092497893650e86225a0bdc64f0f76191417e8e951f7a199c3358679063e0c8c1908d091a1a39e404380f92aba002c021817b21c6577a0bdc24d07b20b440bd828900fe0fbc1f984b7160629c439d814921754e2633386968227044c02b5297a362015c0a78f4aa1c7342c1028d0f252d22068198e21007202dc04c88811eba438c0a3864f0ace14dc17e87bb0f661edc322886722923ef491b86671e96008c169869d0cea09349cb828707320c3c03f81ab024204a400184ed0a05438e8c88f4b246e236487b9244a11f021c34e908f033e4a7a847d08f0d063e3c12594aaa11f13ac127801e9103026432787bb0c8a013405b8087211e22042bb90e3063e48dc9c44881813202dc84788810c9e1eec3229408a957559c871540985fa021c2bb90e329fa0b4c0ae81650a6e1a7439a8f8f0e02454a440c5370c9e1edc7fb8039009a021c8c8857721c60c7c44093898cf23dc2862c5d126f9423e04c864f0f721fcc0e990c5028e067c10f84b7016e01fc04c80390402081c0ae81d30a6e193c3db9149009a4c6433391650cda37a47b88ded1bfe19e494a869d063e0a8484751658cce008c16995db22c94c6632787bb0c8a0bf47de516585a6008c0a385370cce1a7494f8735252a092c1448287003e0e64236897709da04a2862c099033e00e48c881d30a6e013405b82050402081c8628f711bfe19e403d831f001e423a862c64f0f6e3fdc440508f8c9e1ecc7d587bb0c8a0bf404380811ee2379c6f58f2d1f7a4bc433c80ff02e619ac33485f70bea0c8c1fe884d05ce20ec18e841b080937fe6f48ded22e922068b290048cf3193c3dd88e1212e191417e86d10ace48dc3639365293e0d5c36283552aa219e4a5582b685b7497c2f141ff8c02061a0a2c5d1028905e610983568207080420c40b7816e1464290851b02f2040c91c8e8882c705d41d084d302c62202081ce2102f202dc28d85190132381470085630d9e07fc08180cf02c23d9403e866d06060b1c16d88eb211e062411c41ff8a363d44367808121221eec3d987b71c4e19149b49149111651dc0ff8f650cda50220ffcf7f0bda15dc7a88e011bfe380c7028039010e008c8c882d3028e05940ae819f1a0a) (ReplayFast.packedGroup 6 0x23ee74085271d0518ee23d85090db2138c31d85190a3633f42b288fb06060c147408e7f0f2a1dc474288f10d9e1eec3d988e121be39940f7897c91f7022c3dd864511f54a2e36786b2a1c71b3c3584f11a2ca1e5267ec47b0a121b642718e570cda0c0c330c7950eb23c4435a463b88f61424040863b0aca46c436781eb0b060c144458e7f1c4e4184419808909e216c430b93a51d0918ee23d85092362395a23dc6d909c618ec36c847b0a3219849fd84e3059a142467e90e30f2a1a843ac87710cce01fc35a88d921ee484e0d5808ea1c71b642718305242533f636c84e30a320b3428d8cfd05e20c141be87930f2a1a7c39984a50ee20a8c67d8e8f0b9e3f7e97285e899fb0b3436c808b0f7619143ca86a10eb2199c36786b68cc31b64271863b0cc1182e30581868cc311ec16685090db2138c0408cfd05e20c141c280ed0cc23f7c74c807f0ad64ccc2f98e6d03de514a7efc6d909c60b341be831f0a321b3c3c986a10d3e1ddc3378f9728aa376601388c099fb11ec28c82cd0a121b647ef80ed19fa3a649cf953099fb022c3dd86450db2138c47dc6cf11f61aca330c47b0a320b3428486d919ae3364730866109c60e1418a8e5b21561b3c2cb8e5e8cc303b472f851b0cc2397223dc2cd0a121b64271847b1bb2438c178830528660e141be80ed063e097403f8cf98aca020467e8cf90d9e160c983888b111e00cc01a90611066238427884f30b3e55fc363866b0cd219ec0eec74703b9438e23d86d909c60b347f3808b0cce1eec470830906fa0c7c3c986990eee19d42b586ca9bb311ec16685090db2138c6ec82f128660e141be80ed063e487c74c8d131a2e1b3c98380351d2e14ac3304dd9859a142436c84e31bb21b64271863b21c549a6297945ea1c707ac7e9d0571d3111ee16686d909c611ec6ecc0ed1fa511ee28486d909c6438c6ec82f1060a50cc72d81c30ee24e9423d85b1082223b40c98e52a1c7142436c84e31bb20bc4a19921f1cc1376628481eb236e397a31dc30928651426040904b0c761424290851d1bb200a4871926906063dc47ba928b0f6623c2945c56b1f5e20bc05685ed03a6132a934d0e30052146436c84e301161edc3d6879522ca0aa402a81470bd617a438f916d8b4e17028b2d19d0e3a1a82892c615105d438e28c86d909c60b3487182f106fa1e4c350869f0e6619741518683242e1984005801507220a0a871c4e301161eec322916c9bb3142428e85210a3218ec82586d909c63c646bc8d7d1e2a44943308f030606477c8b246618db2138c3ca87930e9a0b34350869f0cba19c434087050eea173418a85e906fa129497245098c76412c36c84e30a1219848d88dd90a1a388e90f8f749bb346c4014808b26f61ecc3db88670f5a015c0a381eb0b6217ac2f3852b0b864ef47b846618a1218ec3308303243e3c12330c509209646c40f58f028a130b3436c84e30cc21424178837d063e1e4c3bb80290ad6388ca2a45098cc200a412a904b0db20cf40458fe726f61edc33385b10f5a015c28480588cc30b3431d904b0db2138c6ec82f106fa0c7c87187930eee1982871d21f1e3137660f582cd20961b640458fe70f66199c43391250d3214ac33a90e28c77412c36c84e30c760c146ec85212425376631d830520961b642718dd92426143601482f123ee0c7c1be82a928920164354850ca427097403f51f7805215949838e23a19a1aa49574dd98c760c14181904b1bb23c0c77f94fb274a222c2d88e229bb318ec18282f120961b6427182cd06fa0c7c3c987950eee1dc403f8661a9f6158c3678dd88c77138c825808b0f76191433085190a424594014851901161edc3d687bb0c8a1b6427193ad22da1e4c3ca919d055201540a385eb0bd218ac31d823aa33b1a8434f865d0ce545b628c86d9059a1e5435087590cce1ad28b2c6d90f2a1d6435a91258cce19b435082cd1e0519860458fe726f6199c33087b70f5a00a402b80590b6246c482586d9067a1426154814700521ecc43385e70d32170c33a85050a12389c44594fb224300a43db87ad0f663ebc7148e2d0ad602b486690bb8256123c193919c8cc346c40458e271116412c85d8fe70cce1b6416686a1059a1b64271866122330c241be50e3a8a23c52330c6d91fce199c166956121c64dec2d893a509c60d7c142922d072214ac3c987950d321d342528f8f05464b94ac386630cc246348c250e3a362022c713888b20963f7c85dd4fb1e053f7e36c84e31fbd425633686b4a11f389c82cd061280d412e36c80ed1fe93f7e1668fd29fbb15242a185949fa70c241c24f9b8cde1c1279dc5bf2095341631686330b62062482c4ca78e5a1cbc3604bf78dae1a82489c77f0f25220636b9050903300e4069809c8f4f155c40c46e785de448489245c58d9e3cea29dc2d321610ce6367919683d71b3c8fb4163a3623a0a0a9d4272aa21b0a05bc2a907320a1204cc24d0aea01147ef852b0d0214442e9816280eb3eb419c80b702a63df470580990a760c0c1828f6700fe07ac79a80752b8e3a2c14cc02f010203fc0c980890f3a23b43d9866b0cd216d443392f10f2e51442fb82990cf114ee19c80b702a6026429d8f67236240ccae3453b8132022c3db8ff70f5a02dc0a98f7d0f660ce404080752b8e3a2c4338e071c16159cac0935b0b8642547c045398a6e))) (q (ReplayFast.packedGroup 6 0xa142a986a5229e116422d8fd2901b0054005828305120c54333807f09e606949cd432b82060a641c082f106060c14741807f05af0b3456d4299901a0b5c14c82cd01161edc8a487ad06563f9a0fdc285073207ea14cc10302c60b5c04587b70f5a46c41c083310532474c7b8802f252d0a66081829907010f66185881285af20348d881030702318416682c505ae0cc46f391d307b1379e6f68de9253131861c0810318c1363e333955a99f30cc41c04c61860a01fc1788adb8662204a14cd1b11bd608047d68f2d05323dc2409c6d90a1920361c0810302c6204c7ae880d15b52c0636c869895b700bc9bd808b0b621ecc3db88670f5a56049f58056901b058c6e68303060a3d2c03f83312b620a6479141038702040c0f5880d11cb158c84887b71c4e3fdc445953290273eb41c0480d8d9e158c0b191b103d6160c7388305111639d471383312b6202240c98e628207040c0f5432b8cce0caa31ac6d90d410cae0cf957d073247220fdc19f2af9040e1c0832b02064bdc166830505e20cc40b194fd29f617b44458e2720c2022427984f10312199c2d88617050a20347ab845b1ebd040e195838103f60cc48e982f10c6a470c12686a502060b9a31ac33123a6011416694951c360bc412682e72a3e0e4c84887b71fee363c10283d683f70e040228e1b06560b3418282f1066252548e982cd02c653f4a7d85ed1116389c830808909e613c40c486670b62185c14281fb1eb6470c2a38635208a1b641be41fb850a0e440c4957b03f6116c140432b86564bdc8d881631e92203601786cf29f6239444591d711190cae1c092f70655143626c837c865713dc18291b10152058c19e8dab1b5e3d1ca7e94fb1116223c4468e2720c223843d6808909e613c430b866b0cd2167c7a691bb005a0cac45a85f722663c6a195c6cf0ac6231c40986552afe1b04248832a87030e042868163010e03c458091b11d060b3440645d78a562b12286c381010e058c0788b010a1a33e42eb802901161edc3d680590552203636c94088baf0cf46f3450d82c63be42eb93de87032c04043816301e214341c081eb2362058c19e82f1101a0b341bf837b0d9a4e14445906109e6199c33586ad050a411456d8abd05264104598480d9ce21b3ca3393848a1b0cf404091b10702159401491f70a1a4c94045937b20f641dc1f487b321ee0a4c1598faf110e2034056860f11760854326450d870215948d88b01010e058c07882f10a1a0b341bf86cd270a1e844478889111a23847d787ad194e46ca286c30505e215948d881630db214341bf84d905523d1c9478c61041a08442c0420d8aca222c444888d1c4e3ebc3d68089055e083492e43819602021c0b180f103d60bc49e382f12a0a1b6426c8380a78f0b34890c6d906fd2c06043816301e20c7c9e38b012242397c74a8e790ad200d43c08fcca2430c7c19e9559236257a4992808b0f663ebc7ca9120abd333e4aacc1631df24f7e7bc8f1496034f1c043816301e24f7caac8b0103d5556672e86cf0ac2058c72a80812ab14f7e9e3808702c603c40f586d923620c7c8fb816305e20c149ef95d909b23c3c7bc8ef4a7bf0bc4a828f0109b24f7c1c253c7810e058c07895eb278e397c73c91b11d0657b404587b31f5e57a40e981d71ffa39b2af4c31f0ad602c29e3d5eb0db2021c0b180f10bae00a4af4808b1fce1edc33387ad00b20aa49e355e9810e058c07895eb0bae33e6af695e88baf1b642eb82cd19f257b617883052bb2136403f4cf99fce199c9e34b0182c61b648d88b01063e0bc418295d909b233e2580ce7103d60c7c1828e7f09b21b3c58093852866222c1078904abd7021c0b180f10db214ac3678b0cabd346c4014816324a63d2aaf3c67528c5578e09b8166a3ef15948fb95999206022a887d5990d5a2cba0b1c163221e0354ab755e187260e5417755d9859a1b641c253df8d9e5762887c33102c5137618a957a866b0354ab7833503ee4d4c88780430aee1372979c3eb27bd1376972921109ba4bcaaefd57f11c2223ca7d55d985523f3aaeac33106fd574e3368b42ab9b03543df84d706620dea925d24b23b557260f784caab8f19b435855c18d6256f67fc84f4a117422c04555bb862a0df2adcc8610fa204a2ad4c6730d39422e336908aab4700540078076a47f039c91f5589a36e39faac1cfe30c4d55ae337956a8f9f1dac3b985fd0e0a16f42e687cf0b5e004c288556b8cfa094aa27c2cb289d400e80191fcaacf051c0945561857a0cb41bd555f8aae18caaaec1ab00fd4b8e01492e2aa13064c776550586060c1477f54fd810252aeae094faa8bf1eac3e091b288b7093480982e70a8e116c31a54338aca4e1496c80b0a8130c241bf4acb86122b2a9fdc30905d94f0e2fd9414a6b713cc999c66722c1379e04591b11bce37ac33053258116459c92e52af8e661e4a85dc5652b191a360f781b50822448a330c56b00521ecc3db8faf0f5a02b47e690bb00ad18ee93a88c08baf46c478145098dba4fea23dc6672a61058e8db847b0a121b64271863b02c60bc4181830519de33ac7418e7f01da4fec1c08385065e1a343498f8d0f2a094c85a85d70ade180c0f9863e82c71b640b1851927f63a0c33684e30cc133f6040886310b62194322882f21ee1ad430c808e82c71b6467e93fb02c533f68d885311d05) (q (ReplayFast.packedGroup 6 0xba27e9c66723513f2604587b310ce3ebc26e90ba9f773ebc43384dc9f4715b48274e2384a20bba70dc52b20a137ae17386a52639379e333845a9b7f075ca0d4d8f8a5e1442676c6672a8d33a6108821925c532ce2e785e691033ebc4404adba4ba1594a2b80ac8c2f185c41941098cce513a068c10305b20344011810901d61b6c29a8fc5161a00f401d8adb05e243ec9e44adb98d63ffc1c241098206034401182d9021232ccaae807f060a2b6a659c0d10206513c3338cad9a3e13ca56dc08f0f6e3fdc9ad41fb8cce32b2068c0d11fce199c659810281a3040c16c82f103f60344198912083f7058c084830502060b6456d807f01d61b6c29a81fa95b70c0c1828f4715b65412084c10302123f9c3338cb297ab0c545ea4cb385b232b636c954699331b34aa34c8789b20e12635c391072a0a0a5eac4d92bb10426081810911cb15dc7e4410985e2040c08488e50596008c07586db0a6a54e47e2838527ea0a0c01e803b098a0e441eb8b0d8e6a1a7a472c103021203ac36d853505b207ee8b28b0d0d562c3a084c1fb11ca042212ec4d904b92ece2d885ae91cb040c6c7944e821307ec084810302c6513c33384f30f3a216c7d78bb3243e064c2b58f611e4656c447290bc9767040ca27866709e63fdc44686cf270923960e98881863e02c2084c2f10206058ca27921f0cce3bec084879c83f70c0c0fd88e51766067c4408e229767040c1818adb033e14dc5ea8bb31e5a06f45414bb395b60c0c0cf88ed0b621e7435490910f6637a46f682f1010215ac41785ed17aa3cb40de933b082254845d981850ee60da400c810d0dcd2f5684887b31f563ebc833926d004e23047b84adb833e2202472c30311ca3c0a0fdc30305e2058c7a58ef1243e22047a6818903263c6c30090bd0822074c0c2801905ce0c7c0fd488181121e7471386a911164e12238d07925cd07ee3679432820711c408181fb01b20b3436d8331281116260de932c89bb3e5435d8636870315b456d41fb870211c408186db03f6023c3db8ff7110213ca0fdc04102c607ec0cf958e83f7067c23883090082040c0b181fb035639d21c0c38109ba0bc408186db08e20b341be83050082058c043824d05ce16243ce86670d521ab4142844f208a07445ea4589833e39d473d95b120a913760b18103008211c4178830509ba155c36d82cd06fa470c2a9819f0f3a23b433385b1050a411431644dd8db60b341be8e75049a0b9c0fd844f28621e721c0c4dd0b12067c23882cd02061b6c18282f100821e7433386a90d5a0a1490f83811d2516262c4819f08e20b3408186db05e21e7433386a9221d162623882cd02061b6c18f819f01121e743dd88e10cce43c42af8589235254ea26ec31f0082058c72a832d065e058c02084710ad60b3417883051cea338c6738103243e39ec0fd80890f3a1eec3d986670d5223847d784dd0fd21b147ca83d70cea14c473b85d30a2907ee6718ce70312064c73181fb2822180420886710cde1a940c2810d0e0911c6081847111f70364a00447188e20104643808f0f6e3fdc7f08e570082023c3db8ff71fc213cc33384f10f66040c2bc80810ad620bc2f68c9911f631ac9ff836d17ed32662b7941498d715e474088fb0ada1e9c742860f18d5321e0208163236236fa238c0410206058c18183051ce233b46748e7f1cae1b6c6df80890f3a1eec3d986a90d5a23847d78de70a6215ac0ec8bb31966321c238846b064e0ca464c8cad0e320f6c7dd4de78af20c7c2b586c51f2a3f3433a8e8111f6009c2b685129b7f067c7384dbb882250841738553289536c67c686a09b5f149c2b68592910314c4333922a901b0e44a1640418206010404587b70f5a4dec2d88fe70cce14c444040418206010440641fb8aae18041668285245a522c0c24041859a01041788daf01121e743db86670f5a45240fd4daf833e0102406c10305e220342b880d906623e8c00a82e90a8e36ae36d85310b2533e6293858e901b1b6c02091b1101a31860149252901b494c657802f1e0a14c4aa18f008a0b0aa422dc53117ed0106178804108b6036436d82cd2ba9116e0b191b1060a010419e845b101a14146dd8dbf2b2615ac330855725fe4164a2f480d805246c419e808125be02243ce86a910192b6e2939412901b1eec47086610ad6329a282c041059a1b6c0c48041049a0bc40b18505063e56c41be91c305ce0a042a3855308aa18ca282c56b219a42143e09061023613c2254d32b0565116e16686db060a0bc40b18ef5243e3bec084879d0cce1aa43568285070314c45d9847119650426126951f1aae356c0c481931dc656c42088601065a06140068109290a0f5a020c2f12362058c6d68db10db60e0477880d90ae20cc41bf959b018201047c6438182c646c436d8daf1b560cf490f8f4d0aae14c4a09855f0a96517c3309058816f053c02e80b72af90cae18491c30fd215340624299833e023a081c32b02060a646858d0f02c639e41c0857723623a0c1668cf908b6474c06180c51d2a009c0218041101a3f9c9bd808b0732199c2d887bb0f661fa44248867062a0dcc1b8807f034a12a41eb83f30d3219d42f385c30a0912a63bf84a92b5e0ff4a93445b99f20a64081838102c639e419591b11d060b3410382011cda063404787b71fee13cc27886670b620c248e1824d05ce) (ReplayFast.packedGroup 6 0x9c5c98d93172f03fc8f74b938c0e06e4abc4b519c221bc438190a10b8216e45174b4f969238446da86490af21bc41ca870307220e5c07a8d3101f200e42388e0109ce567400f8dd700ce17042dc95311936099461c4b4b8c0255e25a4cb370af251e46264b39838a156ca5b4b379b6a15e41de83cb072237e45cb86491c222d4410d8217043a2ce420e8423083e2d2c07c8167166e02545a44b4b8af22eb46264b399bf215e41c9839116722fb45a78b93169644a407a4b4b878e0ef41e581bb02ce031c1044b398af20ef41e58393086a10c46268bad02ce2d2c04a8b38975b38840638e011aca3f0c3e0907325152e7602f801e96a337e41e383bd09ca2eb41c88393192236d41de83cb03422e746798167029e2d425d6cdb5172e19247088df9078e0ef42728579072a0e441cb8bad13d631340d08b95012202540dd801f18960c046eb8c6b016a018407b4c4d80ea03d25d6cdf9084e37e41e383bd09ca15e45ce8ba980ea03da5cec579072a0e447108e0100ea146c07a8021275e0b4c29b8283012a2ea25cbcdf9078e0ef4272857907260e445cb8c951942284c2138425175a54846324b9787260e445cb8c93140a10cc2188b9d2a42316a5cbc391083a108420f8c4d172e27c4a90c095063a03d4ace80f8aa2302540e8542d860637ae8df87dd9f52438a000c00126d1173629080d085af06a4a16425d8cce1aba05bc7dd03e101063928704805b0b5c01b802d0d9e158c4728fad1c9a03440cf942f0a323a5c36c825d1d1e0c1447586670cda18d41668e80805b0b5c01b8fad0d9e158c472833d0a42010469785831a7a3b24445888d029e424c83087ad00ae3b7ca0b84f3000216ec2da86670cd220cc01681a103163b5c6f58eb2805b1b3c2b18583111a1eb444587cd20e600b405b874305e24a2a254c26504c2438a02ec2cd0a5618d2016d163005a053c02e957d2a5612a216bc03711ca0b5c7d68e951dba3dc40cf83030cda23ac848924b0d9a1edc7c491490b9a097403f4deb86620c2c89745cd829e0c1433693df000e3e9216bc5cd062a0b5a2e6c2cd11ca01fc2e68deb1c9e3a64182951101a137ae2e6807f059a00dc4728deb1dba3e24a9083052a23492c28c939e9bd7474c16686d9066209348e183091bd60df28e9c3312a4d173601b88e523a63eb474a45af8b9a16ba1d1c3a30ce20a128e9c2cd006e2394198824d23860c2417386a52a22474ca938418aa235444a9055278402474aa88c5191dba38bc9cf9510aa43010476e5505a516191444788daa75734bc75c45f9906a17e2687d3330d5d217e28d80d09027199c33a82a9160120161668c6a84db2014136432b911653ea01bd131006e23946878e4f005e3b040a7851d0656199c9d545af821a16ba195c85f06120cac42f42f387e60bca195c2cd0662093417391c306561b6440986a504024c741be44a987ba12a294cc2010c85343e01b885f09ee239416695051a1e39e494c8d250cce544606885190db245bc12e83d3078201fc0b383050bd60a642d89385a70a1eda692cd2501a14a664728e992532146423d8102aa0b239428e80409a4b1464081c2cd0c6900de081885f1a4a23946698ccf059a146ca7d888b111e222483088e109e213cc2dd85b50cce19a401b8675160100de43386cf0ace00da692c51b1a4a53ea9f5c5b127d53d6630382011eb14f5e445888d1c4e41843d6808927ae505aa25c10d237950be324942e90bf239442f944b1e963a0ca198ecaa897239428d81031c8e512c75c485fa926217aa7ec6d904b9525633a82a90d31524e28d8d2e8207146c4728102a917147ca25c02f2895517e07d90bca8bb1df4382545787821a0aa26c6d90f29512e367916324e64a6a928d251283150ce28e8f78801300249ef5421957e51a4535465b848e196a42fc85f11f6239473c851d01a2508242fc8fb11ca217c741851d01a244c4765485fa2622394a19851d005e3f8442f9162a86719b47278303033e040c14c88eb0a321eec3db86cd0c8a3fdc35a90050eb216c43ca85e30bd6137c09d8166a69f14c49a7539f8db24e7aa18c3eb056550b63b18628a84344c476048459fc221843e8866d108944be30081bd225d502618495cca80f199c47553f5938209944e653df83420e7409053c7873a09b27d2c1ab073a3e9404748d191a2438a9e1c7770c794e6e0118c6aa70b3fdc27a4f3d83263cf29adc4e32bb14cfe0e48a7888e311c499e533b81fe555a996d295055201f2995c00704d91dae3b594928deb1cd437486f52b514c9618582e8a6434cfc04552ff830e073a97bc1ab032639a294cd21f1d314a5e0149162a51f181c0c251d98596008c12691d9289d48ae3e8922aa45b0cbc15e522b85961fa414288d70732559a8fbc55720ee1ecc42d94068b5f16f42d751d7a4460a0a15ec2c9057a0f5a8e4c1d31f454516197945ca11b075c846941a8f7b47f443087d10b72451407f81d30f7946ee01f85292a2146ce2b09320a35304340c2426984d2000c0278120a267067c0d58ef49933199c64c512f88225132890c6db221f03ac88b50bd8822061a842c6db07012b6e014885b10ca3ebc3d88ada8ee718040e1841118ce06143b587730032043489782eca0f746bc8c24cf98ada33e283bc56f278541665869055807a45ba828cd711aea1c12827c36f06ca)))) (q (q (ReplayFast.packedGroup 6 0x374010898316a22cbc013803510964282597c02113063ebc2b28393072e02b40e98b2f22023672597c5651f5e02b40e98b51167e2cbc44590612a1a36325a8c31715e52cfe1c98397030e15149524aeb9c662bac7e1409b94ce1fb45378b3f167a15941ca839716a206e46258027006a00a46818cfb09ce007c012809b166633aa625cfaf16af0e541c98397015a3f340e9831f16ab43f40c34b5194ce1fb45378b3f167a3ebc2b28395072633740148fcd063e072c18c82e6967f2cdc6d3909319b92cf653787a911122cfc5a78b3d1a252cfe444885b14de1fb4533802113062cbc59b81b9167e22ac2b2864926ba16e416b8e18967f0e541c88e330a3613cc7f0866705b20a246f84b2f8042260c6d3933d1b3929be3f68a67078e0f2c56e855b041229bc3d48b3d254a3372537cadd0aca3ebc43385fb14da33740148fcd0996367428f95230d7605da536c55b25491fb653385651a3a2d2459b8189167e06f469b87ed1f5e2cba3f6c5790fda216c4448a6d1c4234ecabb851b0d9a13cc16c8cec94db0ef41e58393072203c46688167029e29bc10f841d14d92cfe6a58b3f1f5e2d425a7c64928452cfe2b28b2f9f860abc5978d3a94cf15945338b3f1a962d3c5a8c64917d92cfe1e383cb02d208240eb8565010603fc59f85f323e2506a59fc1d70aca2cfc7d792a91f86344c7198b418042260a59fc18b03ae05a43d4885b167a344c06e8021130629d471981cb06322bcca868df0967b00a40a793a8966b15940418e1e94cf0f1c1e5816904122d442ad8b5703ae2cd47f992a5077a0f2c1c8816714ce053c67d8ceb061a2d5259ac18b03ae0ef41ca83cb072603740b38b35062e00949e68c6a966b03741c98391166a02546258b5519d6053c5a08b3d084a2cfa625c0dd072a0e4c67d82e7029e0da43678b4496ab0e741808be6966b0e445aa8b35029e33ec1ce8cea96af0e541c98391269a071418c847506ce0b9a5a8c3c7079605a41048b511a6e063c0eb81690aca1c043788397175a4aa47e18cd11a763ed46958673038e19b45ab4bed9112508a5d6cfaf111217ec2658d3b1733146ca7d4b51878e0f2c0b4820903ae15941ca839306160b9c176831f0a9a154c36780b10f8e2384adb4b4f9f5e3eac8464b4983a60e4c1cb91011a392cde3039578965f38846684aeb83a60e4c1cb91011b4d2b86575840315c2338c2908b37165e432c6e94b3795c2338c29080251a5e36b2597cb2f038a36f41868b33100a36b2599c7010de20e4412a839d060219b43398c4e965f156c38086f10722029c5a58319062e36146de8dad0ce606541ce866d17312b8601089831b86146c06e86f10e060e4429b8ae1165e374c2e092ca965f156c9a68ff31b7a0e746d64b038bda132a575caeb08052bf61848af295d7348c5758d2301a2146c7108dc295e70b2c9cd4ae388062b8c57991311a452bce4728aeb8b9a338a571c40315c615e401647d98a421f62571d1310805260e1ca839709ce260a56ec1bb16952a76303915a9503074c880471b837a2d2a201cdb50af20f1c1de83cb07222cdc54e8d310806139438d86491c22067c84887b722922a0453e81bd1b2603fc0908215169d2a066da8a9d1a620f1c1de840309ca2cdc38d86491c221dc42fd90910f663eac0cf841b19961c041e4838707262a0453f8af9037a1c546c9933b17ea074c2fa85f70996540c70086830cee2bca540cdb5166e2a74201871b0c9238441e383bd09ca1dc420d8a8111ea241c9518ac716612a066da8a9d1a620f1c1de840309ca2cdc38d86491c221dc420d883720d252d4540890d158e2ccc3c386cf165d2b1e38a91689503067c41188f925462a042338a8e95031dc4598841b159a1d1438a840507620c0c1cf471b878e0ef4272841b1a6236d454084670e352b0e1d8840495032a240d3818d1c222d2c6c9471b87222b8c563830311862c92201cdb5153a34c459b839307222a04561871b1c2219240d38aef15c62a2424088a3109e20dc201885782d2072238dcdb5166e2a746988a81158637e41c983910c1a1c6c5778ae315ba1d1438a885711452b763b88b268e3737e4665838707260e4410b821d04361dc423c8477037a0bc46c9808f10ba03fc3dd87b30f6e17d42fb86451f56452499d81230242228c38d885310a2213445486691f421ad2561cdf907260e445758adf15fa19247088771160a1d1438a8765121a23e49518b02950336d454e8d31166e0e4c1c881a515022b0c5758adf084a10a404787bb0c8a4a2a561ca9d1a6236d40d2841b166e0e4c5618649042e38442fd81c72122456c3d98d651f5e531c7e18cf31c423802561c39307222bbc20e8ae2953b2d246fc83c7077a139459b8db507260e4454e8e110c922bbc571841d15f92a7659b83c7077a2d242728df91b6a0684540839507960e4c1c8839703762b0c56e8aef15d624cc9d78217043a009454e8a6f003e082401c816695872cdc1e383bd169213946fc8db503422a040dd857907960e445618ae315be085c5a7ca9b00ea0822561c425275e10741888ac295030e4c1c88a7f14fa10745404b49966e36d41de83cb169207142ad8b4b2326364c6798167031649825a4cdb51c22192459b86f10e0617042dc8b10966f36d459b8b491c222d3c5a8909319e52d460638d650aca0084708864916a2) (q (ReplayFast.packedGroup 6 0x489aaabc6cf2afd55562929238aa8715acaaa87b325cd54ee79888e51dd154e612691d6aa67146c7e44e918a363a42a95c03f0139549e06d81612a4714dca9e4e199116386444455218cea543e29b869ea093123c1f4829302964122a83c1c121e9528e0658074a4e7160c939925ca89b1d64271944ca49f158c92754878a42487aa3fc52127052ace1568ab2a8f741d4485546781be14d42c9541b86223e9a2dbc5b7110d48661929218a8330aa45fbc66717ed4276255909ca79b15b48a6539b81a214642cb53858a32487a9a6c5572a0d4be62d892f8a273093483d4ffb8ad63fea3e2d1390f89483628e814f241a497299ec56d0a4e1e9a980c51b09e14bf6074853527fd43fe18790fea5b3114c17652cb801a004c03c5261802a003c03c52598cda492a910c49d05d94816251833aa3e3128cab151efa70a023a8c7d20509e9456ea3f8fcca0bb488482e9572a25344c403a508d860a06ac4755051864a0d5a758c07501e5094e33a82529d4707448914e338c0e139ca874e198fbe3ebc8464dd3810217cc41787b3266919863d98faf121219826e1c1c528f536f636891589b5b07bc8c64d9d8daa51dc689c88b19db41cc8ac4ca39f52528a650c5b1231d326e0eb8fc2992f3b6c0cb8eb0992b3b3c1928ea29927030425180be99231d2420245ad81c24d3209fc5ad027e043a632c02525f9316e0dd91a498970c349814bf1a602548a2d4d2e503f216a42654be9863e2f9e1ca839306120b9a2bac0450aea144a5eec19312092ebe29093c525b224225d6c395072e139ca434b99836e2d2a5abd37b16a316c42854b4582c214dc2f24ad3a6b21f02568d1b701352a66472807488070e4c1c8831908051c6e0a385e88807135c23a4269800a09a204dc09b067a15e403a84028953425c89344038806026c254871b064a346238dc09b0e360bf436a8d57010212a418f83972bc2158c2a3855315321eec71386451116438c94594770b061d646bf86330312462c290866d1ae2335c7da8d5e9533026c38d82fd0532355a38dc4a9064a026a254c09b067a2a6c17884030af203d41e483c707260e4436a8b510e362d5c1ab835506762b44569841d168a49147d484a88e371c6ca11946716a11c6e04d833d15360bc436a8b511732100c2bc80f50c9235fc38d835724b2205a38dc33d07920f1c1e584b7042e35ac38d820906762a625ccc5651732022c05887bb1c4e425c4458357042e16125ccc7c10f8e3ebc71390971112023c1ab821b0b092d4604d86d5067a2a6c1788403078e0f2c6918d190aca2d2493880b1096e3ebc69b888928ee352c5a88bac969334640eb8b4896af205c71384030116348a5a8c71b04112d164618ad880d301a4031801e95d73e5c34f4a978f8e425c19291268807100c5a0809b067a15e438086fd0de21c0c03a8a9720a22b8c28d86f71abd2a5e38086f10136100c5a08aeb168a0954339833d0af201d41e383bd15360c4c2728a97169f146c37b4a9787260e4470c866d096e325c6518a9715fd2d1619e857900ea2cdc5718de0966f146c597c035155f1b545574aeb81360cf42bc807508062d046e18a9b0a360c4437b8dac909715849ae440388060c4c42544038806212e04d833d165e2a6a201c09b15d62cdc201833d078e0ef427283c905ba15e41788b4510960ab429080750daa357c9d38aaf864a4c1a425c39307222abc558841d10952d166ed8b3f8a421bda201c33d078e0ef427283c905ba1c04378839119c633ac67d84b7080619cc57f4b3d8866304a59bc09b067a15e407b8b2f81360cf4579c57900e92bae04d833d0af201d4571c31115352b860518adf8a8e44320bbc51f02ed2ace36a8fce95370f241e3839507260cec1734a97884e02545d7484b87260e445ff9009012a2aca201cab304ca2b7a04dc40315c62b8404d884b152e34645a88d5f01ba1c0438186f10dfa388482885370ce6146c3368b0a952f026c38087030de21bf44258e2120a22a5c4458b98952f026c4258e27237e2bf46af484b8136212c68c88051abe335c440c5211a5d201618b80251009212e2e68cd686df222c5a7409b8aca026c42581d7031a0dbc1788395072602243d9888105cd0dbe04d80d10136212c0c6808f15d615940eb87b31f5e02b40138fc31c4e222c3dc87f3078e0f2c0b48209010e2bcc01187010de219cc54d8067152e29d4551836f038e2a9423986a715512a6e38086f115e6008c339851907222cbc54d8aa3166e2a52597c7010de22bcc01186730a320e445978be917ce2f7459bc26516792cbe579806506e60dc45978b3728452cf64608de0966f15f410e8bf0965f08842be8b4495e714641ca839715e62cbc1b9836d00f6051c110857d1342007a597c92921412bce4c690a095d7212c0eb809b031a1ecc2b28faf015a009c7e194c7242e340a425c09b10be212a533c6cf285d212e04d884b14ce173466e4a679096026c2b28b37031242443d98faf14ce340c5ab8a6f804e485a533c393072e2a04a63484b8136212c3d98a67166e06240444a67a37e3634579831505e250646cc484b9c42212c7d7809b0aca0e541c983971b3a2cdc30081bd030e386484881d3060a1eec0588645063e0b9c18490e30cda3782425cfaf0136388457580d10a320b643f6c47b0c69026e38086f114ce1fb45378b3d0136) (ReplayFast.packedGroup 6 0x2af2222c08b26f61eec7f3884911321a9c22286cf00fd226655c8aa5163a2cb4344c13307d62262309c6cd0d122c245838613215a18443a1864d117222dc47c88930e72167c58b4613992a3de45418ad5153e184c7bd4b079ec63d3c7bc8b0f15aa2a7c583861b1ef702ac7544f79a02e00a428e8ea49ec73d3c64acc95202e14848b54c9595aa3d8c64a4f77a01e004c86b4f639ec6160c445888d10861eb42228763275239427b1ced312da3b827a7c0812662022a798c49507e60eac374872507225744116823307e60eac37590d726393c1e3b181af0b722eea6fecb791702186c5bb4b0387e60eac0b3872529952b6e9bf8c9091df0a7405c920484af0fe49f6806d28d904467b1807f04ae2c0c4778f4f1bfa37e40888f7715b63dec767c5fb1d0f14ac6fd4adb9e0e15945818e8700522b6a12bcf6304ae23bc7a7921d1eee2c0c0884df7a82a1ea2581c8ef1e9e2c0c97e807e960738847bb851b160644ac7674bdd82c20ee2581c8ef1e9e2c0c8198f069607095ca23807f1606146c5ee4b0380fe23bc7a791951ef62f742b291fd10b63fdc7d78867111a3e5431b86bb2aed23be1058b031ef623bc7bb8f7900fe37dc7678f3123063c1a798cf7900e937de7bc96011ef201fc4778f770a3637da477c8ef16063dec12b95172c02095c5818f7b2a2e01fc290814f241e4b8c95581d31ffa3cc27bccb0309ba3dea581cb0300fe3d8e12b940096072c0c5798f06960715949ae90931eee23be7108e8684af3d8c4778b031d9e037c03f80c71e0e159406d8f4f04ae4d747bd4b0396063d8e7bb8e2111dd2c0e12b8f7b11de2c0c03f80e91e9e4b9c0d387b71fee3de427a95d50cce57f47b14f7984ae16e47bd4b0384ae3dec28d921e91df2c0c47780f302223eb47bb48ef9d0e2c0c76782571ef623bc7a780d71ef123be5818ecf1d0e082c47785190a3a4dac7bb4b03960601fc93fc5592acd2c0e2bc8e8704ae3dec03a8f070052159456dc5b91605095e26e807f04ae3b3c56d80db018e3c1c5ee91839e9e483c28d9465111622248308faf09e2326c2d892ed1e612b6e12b8ecf23063d3cab191831e9e3a1c12b8ecf01923c1c0e084dd02223ddc03f85210b62505c56d822f0f69460e26e82571d9e082c9fd80f684af460c12b80871d61095e74380870aae095c07791f78ae2453212bc0d704ad460e26e807f1c423ddc8fb851b019e460c783520f8af21594b0051f78a3615e404391f701f137ee2e78dfb099547de7108f7722572bcc783912b1e9e460c7bd81ad0d9e4fba8c1ce211eee37f46fc95cd03263cc429b95f4a2572bcc7838e211eee37de0cf95cc97bb38847bb42579d9e37dc783825717b941de28e90769ef3487c6fbc51d17bb3ddc6fb8f4f0a4a15b42e793451e623de49e5858f01c63b3c8958bdd11b944ae36685250b9e37dc7a78f071bfa37e47ef81f90ad625f27bccdf71e9e15b42e785251bfa37e42a2863f1bf707e47ef4df78a4a4cf47bd856d2472173c4608f07004e15ac68387b325ce44ac7674d0781063ebc41780ad0bda49fa630c57101ae460a477cf791eee23bc03a8c611e0d23be2928dd924a513762b7940484af17ec8fb4111ac063a1c47784dd00fe4f5c040807f0ac214740178dfb1bee4de4b0287ab10d2015c02c9339028e170c683886521ee0224045811b0222483c12b80af2c01341e6839300ac0b389c83092e9011523be03f85611ef6147401793590f5621a4445805700b2503499c88db028e0aa433a85c30d9a179c2f486990b621c8c58181f711de180c2e056039d0e3d3c03f85610a3a4af4a198f7b09bb3b3c03f851d09ba13c42d8956325da3d3c79892ab2c0301d478344dd8ac21474017885b10ca3fdc3d8888d22c63d3c8748f0709ba4dd2111d2e7034e088a7efd2471fbd2cd62b281d7015a2cd43e055ff8042031c05154d384ee534a570c31115c148961698161232248943f455d58cda57529afc5b926bd57f6169845aa6574cac09355fb853a0cea6f5c66d1bd557e6393828a8f7b065c3de4b038a42505c42d88651fee1ec4446805909bb160c4338faf2bf2020c7e680ad068e074c26e8f77160620baafcd3c51e0d57de2fd85cf1182132c9f4804720611f763ee808eabeb17ec0db816103de36b40f4823b03060034009849522ea01eaaf9c77f0946190a975c54725d51d5e3ab9184ab07560c46a55f18dd61be433955ef879a0efc16e55ed8aca3864a774beda6d22fb2af5c8371921572630395c891a32344a1155e98ade163aa16c66d285957362b28081011257348c555d98a661822aeac30323dd57367dd87b2ab6f01f403c95af807a4a52ad6c007254d56a60e981f0ab374dfc837501b85260cfc80d54d387e2534a8f8c29d23e1563e245901e897f130c1d884be8dcf105c373557fa07a4a8a606c483090230329c0d381271e3b3aabed10300e9519e2ac9466958f10a4563556186125582abdc5310bd5528e11495aca65f005c99742d58ad60b529fdc0cd2945100e0df84029923123464846098aae4f2a1d1c2d1074516be30485ae94e309349fd48198a6a206232cc65914e153661f594d89b97026c6e540af8ad202ba94fc00d253d1d3e2a9874eaae715c42ac80cd0b21559e2b7914c8b5316a42f455638bf64c7aaadc0e52801556606c93fea9db149ca76522789c2))) (q (q (ReplayFast.packedGroup 6 0x154c87f4a87a71a1dea53fc0f500be03122aec2d3088b1fa404e4271888a15720eac1ad11e24924094417f97a22edc30d8bbe817b02f40bf81d5053a09c4a3441d5a08a07521d8c943125e0d1c49541d587e62b640bf83cd09ca08dc05e8a7f07622be41f98ad902fe0f342728237017a2bdc0ea83f315b205fc1e684e5046e02f45438ab095271d042498baa950f0fcc56c817f079a139411b80bd15de2b641f9817f079a1394105862112322e3a1d8ca7f07e62b640bf83cd09ca07541168237150e1884389842f0e8a2a14486890711f220dc20383b115b20fcc0bf83cd09ca08b411b8aa6880f122c20343b1971e4ec41d8906f02d62a52543c3f315b205fc1e684e5046e2c9c0ea8a7f15b20fcc0bf83cd09ca08dc10583ab0e0e18744bb8b3094ff0fcc56c817f079a139411b94e716320fcc56c817f079a1394a738237162207541f98ad902fe0f34272822d017a539c30f8a7f17e63294245816b085e1d148378841121e0eac3838a8494ff075430f83f315b205fc1e684e5045a02f4a73870914fe08dc5434a8f89265322543c61f0e12539447b88a915da2a16217916894ff2f8c610848b02d610bc3a2959b22d107561f98ad902fe0f342728233046e539c54283f315b205fc1e684e50466075411b8a890eb22a84105861b151e25de39c8919a28e19320eacad902fe02f40ea480d92e625e44c589870e1a3d3a0eac3f3079a139411b823329ce2a443c281d514fd0d0e4bf801e85e725dc00f41d5950a1c34547417fa08a05fa0c3cbbb2bd1060eaf5890722d105fea7380bd157a05fc0c1818705e60fcc1a1825f03aa2e7c5e98bb7179e2a847a741d5a9ce05fc0c1818705e6075413ec70b0e2e2ee20ead4e7017a2b6455e880d08fe12640bf8183030e0bcc1a18b9b07e6097c5438b07153e2a4c0ea827706390756a7381d529ce2b7c4c38ba317ae52d448c8579063a2a3c126827d173a03e256fc7391e9e23d456f8ba483ab2f645de8ba717b62d6c5b7872b0e720fac30d838b0e8a0a4c47a88ff106e20ac45d864d03aa102a549c0bd157a05fc0c1818705e608dc53fca7f151e3d3c5494b07976a2f1c5e487170d7a2f0c35f8bc10d162f145b38b7117912a1e5c38b8517222e2438b8f4f17190d0e0c1818705e605fc5cd8abd15b202f41a18a8729ce2c1c38b8b1f0d5a2dd65c18b751e9e2dfa58fcba517b63d3c5eb4a87a9ce2a1c5c08b7717062dd43a295eb120e3e845bc4a87a2364e021a1c183030e0bcc0bf8b9b157a2b6405e8a8702220fcc58f8b8917a62dec1a1833f179a2da435f868b17952d765c08b7717062dd45bf8b5d0e2657ac47a94e4950f060c0c382f302fe2e6c05e83f3163e2a1a550c70d0e262f5a488c9110e710bce11981c6830f061c2ad82f30466421c550872528d2008c7bb4f6387d6406a65fc33f162d0bce1798186971f0fac9d84b71a9ca2cb647a8adfa0d25322138c27104ee0b9a48cc917123223e445d87390c96186c5dc42b79e7a4ca20c3c183072220341e890a503962a7c0bf8b9b017a51a456f818684e709cc5e78bd70d5a2dfa139c73907d623f440582b705262e245c786ad16e1061e1f98167009a0eac3839469004a09547b180a7014209cc02f8b2d12de261c4b582930e720facaee4183901a126405e94e7197e151c2a98183030e08cc9899087001a1c94a34862d03a23dde69a8f6384ee4fb40514f4f8e723cf648894b4997f2e6c05e90b928d132de65b861d0c3e32ea65bccb70c4232fa64bc06d0d3905fe0bf880d09322af405e83f328d2059c0118c9700be0624179946922462eec54f8829014e09cc00f8f318a92153c3214c97a8d20fcc0b3802303120bcc8918bbb014220a20bfc189101a12645cd80bd046e325c0bf8183003243f264bc18905e651a44148689804a2b82222c1890d12111264ac1af00fd30e661c8621187d2eee2a091e2901b0fcc4064b9b87e6125c406c80d0dd20eaa596c3f3003e51a401181668cc7198c2958682953f0fcc54f4ad5845a2b52550c3f315412b6656c8b2587e6138c58d4b1fa2365592125c24b050d2c762a1854f0c5d20a64148b1d035a3cf258ec829192d2c6e29b8166962f0a4c9794b15852650c41f5870d27b92b6636c8ad8960f2ddc5cd842d17752b6684387250dd20e4435084cd1f192b5e184911a95ab126455b4abd8e66126c4064abb892e1cd4151880c9573297413a4ab7a51e0822550c23302cd07fe0e881ff038d20a60d5819510512a7e1d586ef021d2a1e5e88b9f085a2dea05ec0bd28d129d6310861f145d226618087632ba51a26310861f162118e6a18870920721ce205ec3f3092a02f4272824d06122c0a309c04327690b8e3a8931c817b08cc11b887f1e6209dc17180bc8abb1114544861b150911165488b190c3a2c9a171c23305e615741f983ab0e4a116a05ed4e707e60eac37586e9092a08dc1198f3106120b7c171827705e221fc98e880d0e4a1c1c82282f30732058411b822d046605a410583fd0956051c7bb82a5017a500434086070302006c2aa855f0c261e2c35086390a321114344889916291a263448b11150a2b5c58c8ab70c3e0d1c76a46898d122a7c39c88ff14ea22ec5438b1b0c3e193254fcabb164a2a3c56c83470c3a3b5253ac8f511fe406445d88bd154229d430e864c8d132cc458f8aa90d12) (ReplayFast.packedGroup 6 0x308c24083930722308c60b8c3d0e8a216495148b784e21b34255839307221d64576807f08f20624534820b274606fc0da86511c76350c6d088b7117e1844a2187e5205a314c42e83b509020792534c4ab07260e443ac8aed00fe11e423b83bd0796372c10e8adb02ce29a404a80f895b72a647108d791c5600d42b4832522b509c61388b1300fe1bc4381839307222b6c60a8c1f18621d1495188f711522b1c3068c2f1f4217046164adb87260e4426d87871b962c6c5fd8c13182e306460e84670e8a1c2456d8b5e96370e4c38a8b1b180a309c61e8c4508ce1d145b58adb8c3e2b6c3b24b1b8e2a4a8c47a88f720d222a458d8bfd1856308c233874116c22c7e30f876496372b1c0d18b1f08ce2c6c6044b1f96de2c6e24694c8962701fc1c983911626136c3c387891b96311c6148c1b180e310c3a4848d08ce4a8c5b688f503165342589c07f07260e445ff8c15183e30cc618877108e61e0c9518e3b16c630d447a81970e921234a68427184e20e4c1c88b0f182a307c6198b1198621e0c3878f4f18692c3e1c983910f0e1e246238c291836310c584cf3d254509c620d83c7077a0e4c1c887630ec22be43c384e5041609c4214843f1856308c5b0822915262f82138cc17183209c439c4af987260e4460a8429183d2bde1c9839122222bb61c98391084610d46094adf804a576a56cc6f715ab4e9c9838d5e959b1eec54586450b62507c35b4abb8a4200a42b286a90b064c1c583944911120a4c1f48faf1576406a564c51f00521594a8684f30d52160c9838b071f9e222414983e91f5e0acc55dc0ad100e1316247812b105502f62908b0680bf017c1f98b0f02cd017e0b08acd017a131402f8ac909b21184227827b0a7214dc88d8abb0d3e1b5c6264acd87e602f42648463089e0e44009803923462b549a94ac980be0fcc81480bd08c2118c01080a70a8e2b0e22790fe952b403427a4a8ba0ca13d2310c0130a71157627485430c661702262c3f32052017a140d4d907d640fa13ec70d0e7109ce8f485b92b7101ce14082731d6e062c761405f817a0fcc26280bd08c2017c13e87270bc201ca262c4db02cd11967d787ca875b009404f427d80be4e4405e83f3046e4fb40b38065216108b60698a9882ff159429092e280d719b4766405f845a01ac54a80bd08c2118c1f9805f161e059c0c1827d08ca05fc05e846308c2017c1f98b0f02ce060c54a822d04fa3b0c0358b0915460844545417f898a02f4231846100be0fcc587816703062a54116827d1a9a01ac1c88499075a3b540bf8aee898b2c3c54a80bd08c6118402f83f302ce08b413e806b1592060c232c66d0aba3b321d6c0bd08c6113c1f984c511ca003456a427d80be2bdc05e4273834640ba125c1971d5d060e010809e80bf0fcc11b816700be019402693ed00d602f42308463089e119420d869d0d422aec3c3824b04e6060c65b8aed0d5a098c13e870b197e2c4213eccc30c3a32f20c1c27d0c420eb465c8cab19921c4c0c143ad8e120eb46128739150f52ec8b443ad8e120fac39d88f711520eb45428c848c4332ec6638c41191e1c341d6427d8d5a09f465a84ed197909f6385827d1852311c39c95eb11e909f63858263197e322c2768c8884e7188413e86ad16da098c139462196d22f3c5e88b890e120eb6149833f2081092e35087870d3a1cd42308463089e119420d839115be1324a89824b075a1c1c5ba86211586317c63f8c810e8a2a142468a8695871c2c39c88f711521c2c5618c73150a3162561c70b158613b46364ac391ee22a4542931b0e82318a310cc7b18e2317463c8c030e2618843a283eb297d08b60358a95017a1184231844f08ca106c1f9822d046e2b0c9f681670d420de425586a10f0e2d740d686cd010e067c7aa8c4d0116034c3dd8efb212e4142561cac3028e0e642dc81d4958701ac1168237152a02f41f993ed02ce019404386a106f22be48588aee957b0c0c92c44c588c20e4426282bf075a1ba416195b695631474068422d817a1184231844f08ca106c1168adf159909c68a38652845b02f4231846504e208b215fc2cb088908b603580bd08c6113c232841b16422ac43568b2916262bc43848745150a243448388f9106e2b0c9d8417f857e1112039c3f30aba0eb2035cb2507e601ac11b806f02cd01ae2ef806b157a01cc116864080e70fcc58d406b817a1194231827102fe2a54230844f08362c3c035809f00e62bbc566cac9159e2b3456c8711121a23e439c407380d602f423083f3049601cc0b34b11991a1874645417f961e01ac05e8465152a118423183f3164e2c440bf8b19809a059a588cf6916322c4458f4b27961e01ac05e83f302ce01cc8584b1f9ed22c7c73e417f964e05fa035c3f300d6059a593c57900ea14dc74680f704e12c7e037827082ff1464336817f1f0246c476a8559014d2c662988f66962315e40268ba904e12c3e26d80bc960f15949394af9860642c47b44af788c61194138417f996e05fa56fcdfd15ee2b7c63b4af78c42187c6374aed95ee2bb430f861b16c92bde61d8c3f0c3a2db2577c2fd05ee3b32576cc3916cd2b7e30e8c7295b32b3c5608acd0e1245a254fca9f0d412ac658c8b2b09da2c3a553c02127292a863368ac8953f3e7434b4a95817a118c23286312722118c232844f152a18cc2a390fe952b)) (q (ReplayFast.packedGroup 6 0xf241e3833b0de21c0c04d91950b820e541c9839705de154403485ea84e334ac067c001246d024e366827108ea024c23c80cf070e1d247d788a706722d04a7d888b111e389c839909701164a2c4208d1886731c3c19c866708ed1d26444929a8e1f4e0c6af890b1bc1033e067809a88f3026c23c80cf819e2f7223cc38708f2236487b80010a3635c45a0808b0e9100062b188cf114e329c46c881d1f5e0c9416a8fd706ae527c243800129661d1c8f54479870e438c945866708ee1c3c23c808b0f761ecc3b0d09711c21d84420c563194e3ebc19282d51fae0d5ca4f8741090e52cc8f54761a46e357a387c09b01b62f7223cd2371a5511de01195da812711d413880930d9a0f241e38075067611dc66b84790a32122446787b30e1e022c668470fa1c6199c91b8adf19d51226192839507263ebc4538fd71216555c0138d030cea0bbc2a6851288f3335c19290bb19a22b8c56c4477855a14840f594fb111622248398faf21c624243338d1915be357a23ac271012611d468582ad1bd201d46858d7912121f04713808b15c6350a23ac475153235e223ac27107920f1c1ca839101520cec23a8e3b08ee37a401182890cce260c7de947b1c5511de2b583250106095438086f1072a0e4c1c892370cda4b3c33988d3190617b41778ff7073a151c802807f0b621dc431644758d9a11d401080231a862af46f44475a3ce199c33695db1bd10d4e7d7890884e31b34704835308361bf4378870304e211d470887750b823c1a23ac09b0ac62d2c6c9808501fe065423a855b232a33cc23b928b11a6452423c93af25f2049a23ccadf0cce14845a144778ab62d2c6c9819501fe1d6431886330b6217b423b88cf0f961ac4093866715be4eba23bc08526d111d65a58d93032a106c1c88d3111d6199c84f808f0eb21edc5b986311fee0c742d89397282e33ca138c6cd1c120d4c20d809b0de20ef41c98391031211d470881c104e234c44758667213e55343ac8761275e315c624878718aa3d3c628447581361d8c94588cf11b243dc8ed8d310366437c6c943539c12026c08893a309b6384423b8e0907260e4423a409387260e440498e0901360d4c08893a309b63844244847588f211d43ac928b11b243dc18991db1a611226088809b08ef06fc0da8d311b26476c86f87b286a7024c36686fd0de2106c387835304e238443ba8763108109c60c48e0901360e440e08d31063a23ac04786671c4e4e5c4458cf30a424a6a049c6cd0dfa1bc41c882710136082c24484770836024c12a8353063a07043ba8af710822be43b1878704520e7460e8c1715262f7a420caf7161e30ca1a9c39307222ff45fd841d08522c3c5ff40938836062404d83c9078e158c420885906a61d2403a915b06762ab40138bf91356024c850435388361bf437881c10eea2bdc1a9881720e645643588df10cce2b7a42cc41b0dfa1bc41de839507260c7c19295e105ce15343a481c1062202543ba8df11abe030c57b8763294630ca420c08f0f76191484b86b315da0d623a4c0751a3111de04d839507261d2418f8841274606fc26d885908ee0b9c1878d2a88ef158c04d81b503120e4c1c8808f0f761914359875908ee0c3c6c68dd31be1216604d874910824e8c04d81b5037e0c7c19280751a3235fc6a88081248a57842f9905d0f66154c0e992f1099635c2420c32500ea35aa3a4c18907920f1c3a48075067635ac5fc9443155a025469b47498e92026c10583c9078e136c4208075067521061c98391181e2fe46068c0b07b611cc25e8c1110a61c54411839e8e931d247f7809b07920f1c1de83cb1a6e158c0e081b31c4a36642f98085259d1d267f7809b274606fc0da8d4b1a3a158c04285f306aa20cc40b448989121c3e1c9839115b64024587870f085210bc5af470f87260e44609843f16c112261c9839110b2122460f8c1316c21e1c3c48c2b184e30a461187410e1e4a8c30f94bc89132164366874910822c445898489091612341a9881720e61f7c3598b1b18621e1c6224b1b8e8a4a8c47b88a9081207c45634b118f122c42589c8590e922104589901f18652c4e3c38c91203e311a420c83b108223e448792a318621e245b58c43158e187c61e4749872230545af87870f12307460c8c1b182e1d2424687090c3e10149bf876490b3026c105839307222164609848118320f9c534c4bd116f214c47c873c90b3026c10583db10b2120425e8853109e23e441b9069254622dc3c18b1a916f407c62148598956026c10583c9078e0ef41e5839307222ff45b08859185211e453488b71c4929a625583930136082c42c8393072211e461388c304aa44d42ad831c916f0e4c30f8c2290b30f6c3c18b2484e31b341c9839104e212ac42c88b7041629a456d807f08f21e0c58983db16422c966158c272afe4c5a590c3db090212f4429884f11f241a49518b1ba96a3112589c3930722304c60c8c1d07ce2c2698b906b29692b6e1c9839115b6108459e4adb87260e445af841d16c129a637e86f1031229a403f8af70eea070456d4a69831206fc56d48b790b209c43668dcb096e29a445b4adba13e350a534c4b700fe1acc4678faf14d230fc2398c0094d3085c7fd80751af122de03f84ab07260e4423c87710f0638ec45b821b16d62d7c5b08b0916dd22de0d18b6690b309c445b8aed0726) (ReplayFast.packedGroup 6 0x12f2302c6050c79260e12b82551185240e09a805e90b3117c96847d9828e01f23b0c0cb1fe51d2616c926882bf057c01e803b226d057e03b8079058e057a387c51d28191bf60729354872f14942894339867209c41cb80e50df90e5e19c838704e20e5c3a4876101a23344691870f0a4e1f64279885b1f5e48e468c8b490052498a3ecc3910cce19b49f08d2a8e1f1d24138876101a2348c1c38cd1072e0e4469d87d91a322d2438792bb0cce4f823ecc3390ae209c406c8dab072e0e541c9945a8ec30e5c19c851900d20e541c9945b2bd11d26138833901da1bf60348ff4872f09c438086f1072e0c24339439784e20c24138839706da1bf2387ccd11a56348c69d8d190cda2d2495d46fd88b60ce2201c56b110d0e5e19c838704e201a41cb939b19a234ac69d866d0a3a14c45854397867201a46d785570a8e0bc41c3827107920f1c1de839507960e4c1c8839720be0bbc18f835d080619b45788ae515fe107469b95311c49100e6958ceb1abe022c2b58902872f0c2c138433984e20ce41cb807f06160ce41cb807f08061bf4138870f0e021bc43a48bd50ce51d261c893e11bd22164550470f870e09c43a480f08dfb0ce41cb807f0806372c13887010de20f1c1ca83cb07260e4437e83190ce637a43368b931b421c3c89882e71af208240eb8aa317de0d8c1308be48e1f09c418c83871b96342c1de83cb02ce053c5a6440384e2100c4c14397867209c41cb86fd1bd20c3459946fd900a09c21cbc3870672342c13889831a86372c182808b0f663ebc3878d790ad60abc95481d3072e368219cc2710dfa1d2489886fd04e2026c0b1838700d2334419c8d2b28fe0bc49a48760867309c419c86fd8d9e09c404d8163070e1bf468c8cd100521484697930717d234aa37ec6cf01360e1c13887010dfa1bc41ca839301c2201418684030ce60b9c9d9831f0eea1f64290888115a91f660348393072233ac67d866d193d0e1e138839507260e1c18687d8870f1c04378827115fa19cc54088e5009a01a41e483871536020406881630a32026c6668d791bd221648df856b0cda0b6454587bb0f6643dc34d8645105e19d434186b50b3e196c27b87130e8622d4439852295372a046a18ad104e12a061388069221d260e13881631a8524162d8957a8b27014c13745298386457a1cbc393072e440223bd0530bd10ce61988be684e3164c13880751ac909c629484770152164c7048cf31c020ce46eb8ccb070e09c428f87039f9202bc8308ac88a5311dc67985931c121c0c6b285210a511c0e2c980748a53485c294859308ee38242b28cf3005234c419c8dd700161c0c05681d30f6a2b8a381c0290f821f0c71387ad0116016417882a918d511de19c8dd7072e3ed470083391bae008c2c98e09072a0e4c1c882d308ee0a0c33382f10a3613cc43290f715da2ab4570459387920f1c1ca83930b2615342b8833b05dd164e4828adb00d2164c381853319e524163818cf30672375c0118a9b1b6a260c7008393072e037c0698d311aca49b401a8d9315024a3c3e0818912092b6e3818cf30672375c0118a9b1b6a260c70085430aae1564851959d1c2234c40138d65034e49945404a9b8e0633cc0748069222d1c0e54d8d310e06002c56d8db52866380429288c095b72a6c698806915b638442ab8c61173235946c9819301121eccaf490770a4e380256dc70300162a6c698921f0a3214744608e008e0714c454d8d310e063804017851d15b6494c6da4adb95b61c0c700851d0672013454d8d31199601a41c38ae71aca4dbc057908f15c52b9e2b880d70b252b6e3818e01009a2a6c698806907920f2c851804b2866455c6da470395b6155c37887030b824f9a571d21f1c212b6e2b680690b1d2a6e19c8dd715c60ce4a3a8dd68a530ce46eb8025175a2b8a19ccadb15ce0ce4294856d168234c454d82f10cda492c3d38e1086732b6c5738b4115360bc419c8e0895cf2b9c44587c11c02159c1e487010d062b6c12a80690de219cc57a8d65006a2a046da8af728ca382257bc53501d2165a57ac069153214d434b4ae795ce359470090612a1a38242b88e2715360bc40458af71a612b9e8398e2715b62a6c178806907920f1c1ca8393072202a419d82ef0a9a022c69883131bf22ab457b8e090d9e4a2c573842915e92bde56d806928cd2ab606f80db15592a062b48393072e02b464d8a811b252b6e56d8e0919e62a6c178947e95db022c6984adb80d214c41e48255077a0b74378919c95372a6c56d4adf80a246e254dc393072a0bb42a391f715352b6e03a8a9a80d31b6403482f115362b6636b8074955b026c70448599bd20c0c6a147d9a8b64a923b0c76106060c146ed47619a560c0469b474981960354387c02d1b9501a636c806889131474650937a88f306fca3e40698dae01a2138cae31a61024e192856b22b501a603a80691c12024c15486cd1af20c942b5915b06aa00a401a88171a1638ac7138b410116350a0f5c08b22ce3f42034c6cd01261a2c348869500d20f241de82dd055207ac01283112b2d07ae138857503d6334468c84758a4251220f5c08b0f660f241e3833b03d61484679848919ad09c63ec81eb19a23f3c69d406985a6026c034903304e2375c19ccdeb1a6109c61c3833904e2346219cc387011642b43dd87b30c8a1d82034c09b22f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ac0e881c70ece105c4de8423135d2d362738b551ded2d262738ef7003a00445aa8286965713ac2748d5b1aae2cac5a48e9d16ba2d345ad83a516952d365a68b5d96923a742a7854309d63bc43368303142a492c3398efb0e461c743164b5b89ce3bdc00e801105160a241788b5585520b4c0f58e54969b2cac27584e91ab6355c3388b4b88261c125a4cb491de219b450a84eb0ce61c944f5872314222cac08f85b912ea071477d4b499656007400884e929360c6c77d85b914222cc62e086712bf12cae5a08b311dea2cac5908c4d12692d062a1854922992cc62738ef70a8615245988b3d8a362c9a598cef516562c847798a0f16622cf43478a14967b2cac3368b3386223bc2598c5430a92286436a8b2696432c945904b2b8aa2150c00889c505f60c141808ef31d3a3bc4051911f1f960da477c86cf14312ca68d78704964f453477c4b2589ce3bdc00880170a36147477c8fc51ca92c86068830d1d392c6e07f85f30b7247f442d88611f561f447f193429627156c0534b1185e243ea41fc48b20de07842c5883e961f0a4c1a282b290571cac587882b11ea1cf2587c2ab116e1302585c48326192c0eafb92170ae64cba57fc565235905fe0bf8f6f2ab601fc57f80dd01c239fc8498f4695ff556c03f817f1ede2bfc73f88e500423bfc5818f471616146c3a48f6a9617159495e4b03ab122bfeaad807f0a4205fc7b78afda3fa148468f417f82fe469c7a3417f8ab605fc57e8f2882ff44c477f8b0300fe05fc06e8e7f061a2bfa581c1bb29ed05fe8988eff234e3d1c5818f29287e06ec8bb8e7f001a053c0bf4b03a34e3d1c2ad8afd95fa4a9473f4afda2622bf477f4aff829e2bf479481bb29324c14006807f02ff402c0e9817e95fb4aac28c852100fe03943044af5807e14bc03d4af185ee044237ec2f7055a1bf220ac415065e2d52203c745080d22be1fa829d05b91a9628d85b7a82a216a29dd0c322391416011853a88271a9420990fe86a71c841d542bfa4120a2a092c50506a6008406382f11f4e0afc78e82f705f63c6c78f82d315fa2a9c8728d351e423c941cc86670a5e00fc7da85b923d201ec07d8861028e1f440924353818e0afc78e835305ee3c6a1a9ce630a0a031c17882bf1e3a0d4c2a38559223e3c8c18f86d50a4255f49b88ee286a7141415f8f1d018e0bc417d8f1f004a093473190f506a60a2c22c82e7063e0afc78e80c705e2141436882fb1e3e526c7928d831b0e55f42dc8ee3010615ac48487c10f8e1f0c3e4906111c21eb443584f10b6e1b1428c95e71e410d4e28282bf1e3a031c17882fb1e3e526c79286672afa47a4771835310b5141606382bf1e3a0bf4755422d862257fa063c0c71d560afc78e88af1cc6022c713888b045a3c849848f230a3a1edc7fb84f30cce14140f540c7818e3c6c15f8af11dc60c44abe4af1845a3c8457a8faf111222bc731822d1e420afc78e93091e4614c457848af818e3c6c457822d1e42506c57ec2bf1e3a3c8c54c85611dc62bd457ccfaf11122bde36a957695eb0afc4858f1c915f22bc7554ac58c224d92457c2bf1e3a1b441168f21018e3c6c15f8f1d01163a443d98f231f5e20644858ee2845b031c78d88af045a46ec09f8fb4845b22bc0638f1b00460b4c9348ac5045a3b8a562cf23115e031c78d802305a649a415f80a901ea22bc0638f1b057e3c741698d8315c2426c7de48af915e2bd42958e63057e3c8c0638f1b00ea148407b831115892bd645780c71e362bd4a3a8ee295eb149c7318af1857e3c7436889090dfa15ac19287c10f8e0aa483988e11f7a1b1433386750dae1a6a457ceab115e555475588af057e2bb60779400915f398c15f8f1d0c9e389c4458f230a4253ea3f6c02926ea420c7eb46fd8da25202063c0c71cc61fb437e8eab0a4214747918f210ab24f32063c8af1e461bf475582bf1e3a360c57680c71dc62b8491b4aed857e3c744578f230daa1bf475580210fda146c91b80751e4223647719269103a0c948cf4ae18daa0002457c6fd1d5600843f68519057e3c746c48d8527fa4d447908ee312161f0483992368fdb0afc96a8f1c8dfb0afc78e808b115e1eea15fc6fd1e460afc78d87ed1d5637ac3f68eab057e0c0c78d47ed8dfa3c8c3f68e6305b20afc78d88e51dc6020c06e802124d219b4790851b2a1a218c42d8ff70c8a223457682f10146156c5708f2495db1bf479182bf1e361fb473182d9004203749348f210a364e0a15fc7ed1cc6239437e82bf0596008c6c48d8515da3c8401f852d24ee05747da8309049a445409f8b03248e547ca894aed8dfa3c8c15f885f1d550afe3f68e6301ba3fcc2ad8f251f06062418b82cb004614dc15f8ae7a4c201f43338283028e2b961cc827295c3158c36792fb26d11fb637e8f230fda3aac57086670cda3c6c571c2cd1a692b862908cac8fdb1bf42e68f228dfb14c437e91211cc51bf63f68f210db614740688eab0ade1bf23f6c6db0fda3c6c2b685270dfa3aac181866d151616c49f347eda83a3aac6c482cd0db6034428c87ed1e42147473190551f6d1fb6a0e8eab01a2146436d82cd0ada504c3f68f2495b7097469a4ad5804a0282568c61b042a2a4a564c3ed155b1c24a5f4aa387ce083e107931494ff29fc07c4aa187ce086c98593b08947128c8f64a9b8e2a10d41cf4a81843a) (q (ReplayFast.packedGroup 6 0x404a282c4b7034a3fa2259c7370bd112262a585450b21094e91c95f68327136c3ca40e98aca4c8204cc189033e064c092809901d208e412992f71cda1dc40b18e6719be337436a82fd0c9e3a443db86311cd63fdc2d885bf0b7a401473284132ad61c12129c23901d2067c0c9812503560624129848900fd094e129819f032646dc092425381d2067c0c981250356094c03a84b289131dc426d81610a6e12242f444b38daa0bf43278e910f761ecc3db8645212e23847fb81610a6e17ac2d884f5200a199c2598f390a0a3caa259c2fd0daa00fc8c88d8b1dca21049b24489a4be413217ac64f20f24d9a129c6cf033e064c09280e904722a6477381ab022215940b082530f6e389c7fb888b2aee3ccc01f93a5232216c48028f2684a705848df8f2700464894169866715ea55247994239832606b412982391e6d094e0d68193033e049404c91b71cdd08e60d68193010e20a404c8e6f0c9e1eec3228239246e3cba11cc02305a642c4333931881d302640cf8193024a06b4043818904a620a473780e91b52369c0b0853300fa08e41208597055212ac26b84d309321b3479b91a300ee008c79782f522aa4912129c099033e064c09281890aae12242598cdd25ee337c3b5866501ae193c72987bb11c21b4419293190ad61b1433382528ccb155ca078e6b0a62520c729855fa432193a259c0e92bb112262ab819f0326049404c81ab03120ce424480e902c604446cb81610a661dac03e95a30b32165c34586910cc912260b18e668133067c0c981250356062404c855f096612249a68ee88913155c9a68d531aa21dac24481631dcd1226376864f0f76191417e8d511aa614c49b284891f7a1d6477586671122557a259c55f0966067c0c981252a12058c03a455f8966067c0c981250abe058c5928f348abf067c0c981250356157c592816302211dae9c5959f0b7a1daa2afcb250abd1f3e3e08fd68abf14c40c48193033e049404c8aff0672157c3e78557165603b49e54b2b8a3a3cca2afc2550aae02043e7855f165636546c88f33015e423c2f692d28f9f155c2b68b212ad61f3c9c54b2b81da135ca2c90c08abf157c2b4859101da3cca593c7370bc52bfe0c9819f024a058c0c9819f024a2c9c5958aff1e6614748d84aff80522bfc9224b2b8132155c67c86cd0606422a593cb2502c63c9a590c7370e6a143a561c75926c902660d68193158612cc7a180871052067c0928b211dde3cdc6d48da705fa193c3dd86450a62122491b8f411e5e0c3c04c4b2580522c42590c029032606b45618f371623193c57fcfb11fad2b0e0cf819302c60492491d3d711b512ce29084b29123152c2a985fd0cfa199400a8512896717342bc804d010e064c0cf812515e603cc0c484b305fa36546c88ee70aca46b48308abb09e512ce2bc804d010e2bcc079808b1c4e222c57f93c51dcd0e9630d8ac6857f0fe42f4416f8622093415f8d34822712cc0b7866711223bcc0898e9d05fa3f9a089c3a506260e9408985510a86007400892d9014d22461d284d902250e9608985510a86007400883a5164a2c8474e93d501450e9677a84b31de60bec4488e9d074a271c49186d113a1248e347816e91230bec0b7866709663f9a1d2cb331de612cc94e416f822622440b78ef1074a3bd44918301139a2c8427283ef073a27ca1d2c1130aa2150c00e8011074a3bcc5928e9d0632028c053836708a60bba1d2c16f1de22244089854f00360bdc4e6846708a20c4c4bf81851d3a064c092416f874a0c3c0b743a5874a004400e81131586248c27243a58226150c00e8011164a0e9474e828706ea3fca561c3ef07ea0a22491c1130aa2007449148918226154400e80110cda3bc4448828705120e9423083ef158522463368ef10226154400e83f5059a2244561c4e51247125424b82ee912319b4778816f05e20c6c5a68e9c82df044c2a8801d00222b0c14541138966044c778816f1df2224494e8ef2912300445928fcb1d3905be0b784b3195905be089866d1de1044e0b7811306223a7458884b389ce3bdc2a1854916790e9618b8b251d39044e0b7866702263a7425984f310ca43dc32783a4896705bc2738ef709d6007400884e9002e356c6ab85190a3a3954169807b0ce20a0c5a590868227139c77b81130a36147477c8fa71ca9044e00885430146029c00e81131caa3e9c06e82d31df23bcc14184b30daa271c34789d0822713a400885430ce2029c0c4866704aa139c77b801d005e13cc43088650fa21ec402c82a905060e6408985b10b82049ca4c80ff0249044e2738ef7005e199c27988650f62015c0a3885b10ce044c2988ef90ac22242089c4e71dee00bc008854300b2029c4e38923143e12cc08985bb05224bcc514416f965605bc74e8b2706222d242738ef70a86007400880a3050e0b4c72a80f70a3a14c44e34b49803a004418b91d4964f05bc74e8543003a004417880a705160a1c25982cd1de512ce1788551003a0bec77a845905d905be0b782fd074b2c94779416f803a00446aa8d5916921c1c5928ef3169a0a241d287210e4e3bd42598b27136e26f44da89bb0cd21d742da816f0e752d2627584e91ab6355c5a48704964b2c940684b279de6139c77b85430a920d447488b2696932d2404384e71dee104c77a913316423bcc5a68b5506a23a4422d8ef896ab) (ReplayFast.packedGroup 6 0x2f6e2758bda808313ac274839100812e8e60e8ba28fa71f4c49a4c39926a0b7c3e94c3580e6249a5d2c0bf125e250c5d28c3389d6139c14f4c318a9e15240f78642985f0fb439d4c2787da0f9450d4bf38e2a1c244fb4b618a8600440508b9304650b762298926856f0a74aa040c19436101450540bf85ba02fc3c38948817f0b7415b84950d160d6c05f95fb12821afc49740bf85ba0fd403480170a92030405f91f10a9e12362a487870c790ade16e86910f0e25242468a6114aa0adc506448d8d220b743c389490e82251449f8933091a308499442dd86b61b5c16e8551003a01d492644058e8a120421184048fa7251449983e70e7612042118b6085bb0b7434887d286d70f9c260885311f21cec384870b14a90b7649a894706d60d6c16e894497a7139c7b3851b1ec90b7634886950aa2004400b95e512620fc45f9872727220ea403b845705ba0a74711436b86d609dc49a894712620954af28944979f295450a8a532bca27ca1b5c691128e24fc356892c86bb0d744ea8bd313a10d765e786ab0d5229521adc35d067a13ac4a38c2712860b344a287090e7224048168c2d0d5619cc496872506d60d6c4988935125e0f6c21a8b4c985b30b44a14c278aa200748274aeb89d6139c1498295125e3e3c4a0435d928e1b644a189450e121e2c613892515d624dc1ae8687185b1a9c49f435d928e1b643ca878b128a1c2419e892b18564bcc1ae892f12862e9635d894086bb095436c892b09d6139c1ae8f97125a1a641308ba50ce530ae27584e705260a544978f9712812bae4a2892b067a14643ed8aeb052624ba613c9470db21e5427184df09b2007400d8011002e24f44958943128a536447a90190a8615246d58c23185224dc2be94d911fe22ec6134c298bc2177c49c893b117a578c4944c2780fe1d8c3254c2589d61c1c38887090ce6294a611c011002e4072610d4c311e9307e12a8672983b10d421189e89837120421184ba84c709541314c0f8102303a098c48f02612c3e1f18b0e983319bc9174be18ab6370a1cbc56d072d101e21784068cc70a8433148ef86c623ba5a3c049292d0d961b28be0910b146c5a3438f871e221260bc6cf2b85305617f8fa48ee72e643b94c1385a637fa3a7c5470e9d3046586916e981f15848c5402d841600b2606c30923b12b7656e95a684d70bdc1354c0b8aa20074604c37105d12bae27584e715d52f2e498892d08ce04644934267979626dc4d6826713510f764da89df13920f744f74bf3927e24dc2768938904b2fcc51743dd87ba2092603c54f0a92300e0f994e89803148474b4bff803a004400b801b12f608d449e4bfd8c1a17025fdca3709da295251cca2d14ae13b451c49e393c613b44ef499d933a13b44cc4bf9944a1a2c4d94bf389da290a5f7c4e917d31c9c2e04be793e2047c5174211842227bc08c895a97cb28cc08f89f4818f006c0c4854f030a283452580c713492f8e18988de97c31294afd4bdf88e6007422f426389d6098413189f914aa2f6e392867297b32584519811d13e92eae00e80110e3a2eaa5ebc5312bd12f4e35389cc979b150c0088bcc97a320a44934bcf94a21ab452f4bcd814e08d405143b38e3e170215dc4eb09ce3e3a15ac2bb07660ad25e5d3f504c2098c4f94bc98022005c8134bc7a03222f222ac45508d20bb25e2c49505dd2f06399874d220d2a6e1ed8a9a977f186c4bd4bbd93a6298421b8a1a9773147c0458e27015d08962a7801b044a4bfa5dbc62324ae08540f84bb58be64bc25d6c6d32b190a7e14f868297571c841444ba78a6e03e222fc45f05d92e963928930974727ac21489fc973f4a84508442d885a107c21189d4885b27142168a1c884b2e744e2842513d52e7620f841d13812e6e5cd89c3087a28325cdc425085227525c9c5430022028c23380a08b0b19242c24b919c3251da262c935128e10d449842b3898a201c1594b8d8a3657321fdd2e507f52e260b0853726c12e1e50e89f9083a283258dc19516352e162b49266970725d44fe842f14392e0601f8d8e96ff1c4ca814b7b9d6a065c7704b6987820eaca1a4b6596d206845b24b7989e6418c8664b77a68247a236fc6df0ef5092e36882fd064a3fb211cc23904963b5258fc7090e822c7a5bac3bf078202e419d4229893208a42724b7387ce554c81e8b4c96e3125c1b38b6c96df0d4415983b709812db611b90f280031b44000928a96d7093418794a096d3564c5b281af1d852d9e3a88774859f0b3c011807d24c20fce1f9828296cb2d940cf81a31db52d96ac98ebc96c7181c2bb9298904b1c54130839f104a0cfa457c463206d0d861b088ae96c3537447a4b5f87ce1cf25aec62b200d127e0be849f10b111be23794d296b709dca1e482ba54623fc3d1821d07c20e24242812b10564c9a119c23321e52d561fa836b09c9215e1058856969b120c25d4b4b87de11842724b49a1e6106c4614b3d87ce130481e955295930a5415c433f867e535a44fc31301e5145e93a851687771cc41dd889f0b9120fe3a28ac882d705ac41f41dfa50a0312098c0ab0262077a599c94b12e204744bc4211823e046c4a940c782d608440634b2b92d625c4132897e964b4fec0394aff8e5e0a6c2624ac98c3e2b22448c12b285116162b28e190b091bb6241829307c649e2332c909064a15ac959459184f2))) (q (ReplayFast.packedGroup 6 0x1cc20f847308de044403f86d5128511be261841f044a24dc105846f0fa601cc23989330ea2127c8be8929127e121459e89448fa724cc4a182df069224ba237c41d0fa6089403984c3083e11cc3ba874d128601cc261841f08e60c7412a841d126e082c4a48931296a4c4c2378917123624944958809205a0f945b7441f82820894957807309d613a44968339216a26343908b67083d263611289370416130c49684e902824abc03984eb067242d40888b9d0f262f0438e8a57156e27344c6848516792ade21889f50d5227ca4c6c9c3093e263252bc9f70862274a4dbc4c525461cec38689ee8d0f1a1c22fc49f0c850896261822500e626dc00e855108bd26de261893700e61e0c61881ce8edf13ac339422580e624dc26184730ede1c745b3868f044a250622b85ea8edf01cc2618473063a1dbc3c1894117561dd439f8457128a0f9c4db955313f625224dbca57136e28c45c789fb890e30824a3c2df13c12506039846f098611cc18e82550ede1e0c49b89410ea24c4479849418416251c1f3894113e6281c52b841d262e40aca6a494793ee298c50583db083a2c224a0c3e70416554c47a890120d240b44a089e9098a0894500811d12a9250624084bd083a52d44fd492d925a0d3c4a1441f822224b420f8932926f130c03981d10aa22f7a3edc47308bd1f4e039872112611dbe0a089348987130c2a789270ede01a419c957912863f7436a809916f51dbe00e801b0022005c49e876f028224d4493841b00e62f044a48945090e2a8422a89388edf1dbc03944c380e6153c00d8bd12af248cc49384c31262135438f811f127113562a784eb09d215243ed44c380e6153c27584e90a921c843ed42dd905225e20a0c073208a007400d8011002e01cc16e89390e3e050422a893d0c1a24c410589190985115627485c0828301cc16e89390e3e135449389370a8600440508551003a115427584e90fa6250438283bd028125061e283d109c924de2a1801109aa028416e80730a9e13ac2748549067a138c26c83391272249c38f87d30fb7431c38247d38a9e006c3a88767030a4542343c949126224cc79e84c28c731c7c5e044d580e60b7449c84c58e3e115a261d2a31289115e274862b0b810d6e5f3897a85bb01cc27584e90f121e144a18949128a1c3435e8f4f125e24cc1c9875105be24b416e87050e3a1aa449f42dd8a9e15248634229893204dc55b4141878e139203bc3eb052a40ea039c07712560504039894705ba24bc1148935069624b416f89450e121f4a114c945128e1c2403b892b07d61cec47a906900e60d6c00e8011002e006c3c38949127a2a3c49494b512660b7c49684570882106c21e892704520fbc49844578e821c241f5873b11ee22a481a8fa1163e24c449c94ad124d0b761a289350f0e25244a2849107d61c24596873a84c3147461a4141928e01dc4958073003a004400b801b128a0fac39e88f511ee240483488a9205a2bac31c893d02821e1c4a48a8f12520984a5a893284c3251c039878712920d6c1308111163e0b72130c25500ee106c1308b61174a57c4988426187de0e9a0a0c01d0036004400b893d04aa01dc495894507d6251c1ad89350f1e3e644948c1b126609842628437028224b2130c111097e2d3410d892f124e0b7c22c892d04c224c20a0c54300221d4c22b931101420c72039c0730f2902fe13f8bda80e701cc05f84611876251a05fc07309860fbc05f83a70756050412a8707125e2c5c4a244c380e60fbc05f807300ee13ac273892b128e1e2c4a28c2b1f2e18e434c82552ac908ce3538343085e281a0a0c077125502fe03b892b128e01cc03b80bf07de250c1a6892d08c2097c61640738282251c5f98077017e153c00d892b1286251449894e5069a23dc49688a904662e4c26d846708a2249c0c2893300e618345634233828208cc1d8c9430daa3f7403f4233828201dc4958943069a24b41d88931128e10a416f8932828301dc1ad8141187209544958947128a24c45f982610986249426a841b174a13142148233092a24ca26ac141187209544a2894717e601dc495893104c2130c49294d9120240b44968c2307d60d6c27584e70222135434f86870f1a24d47cb8b4d125d1a1e2a7854300362e4c2338451124e0614a5b823889ab01dc4958947128a536447a90190f2a135426d8c28898701dc495894729b223d45758281120240b449683eb06b61f6c49b8687128204445e5814f098624d24a0c94112620e244a3841b174a10a449995f126220b7c4948aff125d30e603b892b128e25145758638986b146c7454c2588ba281a5d2c947126210fc4934b8797462e1a5b0c92b1262099449f4141985a251a05fc92b12860d4449a4077817e251c03b8141128e02fc61d449793a210f44fa43619382230c4e9414184f230b203bc947174a150c008807706c230940a08c390145050605f894706b6050424b40778282251c05f835b00ee125e18e8c3a80ef251c5d2835b0a86004400b80a305be30fc3498c2500ee1f4c24b8b608283251c05f84eb02821bc43398c2c828330f45d283611726136c24b854f0a8613ac0088017003630fc33986930e461ba40a0862d217a072461a4c3f928e02fc6164c3d987a251c61287d2987b2e9405f894705be30ee4a186ab12590d0e00e8011002e006c1a186a71309) (q (ReplayFast.packedGroup 6 0x9de3c182f307c60f9c61383db137629844b189f706ca282c3a28423097e21444548fa1146a4e4413b827b13a61ab452943658e6613ac274875320420104393841e85e71e0c17984bf1f32130420d848309020d944f3898f13b210e43a9931112dd0d9602f878305e612fc260848309020d9439e88ff117611fc034873300e60da41bbc4e70ca2146c2908f511d12301c8ba8bc886cb2ef41a3c9e505be282a179c05f10a6232447c88090e7a0bcc02f8a5309d6139c1a38a590d163e5c4dd89e50cda2c3a1a3c3650a3a509c1a3436595920d1e4dd807306ee1b5c03a836513ca0a6c32a82610cda0b4c5e942f38f06214c47c873d14c2215445d880909ce1a1452c82f3068e2b2434889ba868f148428e86d71eb90bce039869113760a54a6d82b912c6148411886530c3e261a02fca2100be283c1a3845714520f9c261845f0f0628ac35c88b7003a004400b801b183612fc7cc89ff083610e44cb875326220bca35cca2b141e28a41f380730aa2007400880170036082c10d821705e6265c25381370e7a24048168c1b13fe1d4c315c17d2622082422e80b905d1130e5078a2114520f9c00e8011002e006c3c784c30436085c10e82f3132e2564989849f13da26dc4ff903d1145130e516848714520f9c260884f20d2214c47c8a290dbe1cea22bc05f068e115c5078a2114520f9c3c18a2b08be130c39e88f5120220dc81686b90c56265c98a841b086a539c4f6462b80be283c1a3845714521e0c515845f07ce1cf447a8837026e01cc115862a8d7301cc1058217132e04dc315d3ed13660d2c1a289c713ba0b7c20289fe898728a45158a0f07ce288450f861b276223fc45d84c3042e0b6c4cb44c38c9a288222fc5eb141e1e0c51584eb09d2117c21a842313da27fc393902088bf28845148a0f0f0628ac3848959185e240481688fd101608741f3807309d613a49878b0b097a265c4ee848113fe23bc81082df0e46130a22bca0f144228b42438a290f1e0f9c22b845f12b20874534445f944228b42a7854908be287c26ac5dd0c79117e1f38487003a004400b801b27622a8447a890105e640b498b8217132e127caf589fe88af01a42a7854908ae1354315931313da107422f89fe8c57106c2a78543003a004400b801b05e618bc219842113da27fc3908b6689ab106c00e8011002e006c26294e705e610cc4f6445789d6007400884e9002e006c2f5871f09661c143a889ff0842115c179434780be1e4c1a3805f0f290d1e1a3805f141e28845138a2907ce4abc2a485430b1e13ac00e801109d2005c00d8bc1216a1c743908a2313da4a8c47b8901104240b438c89c7072227fc16f89dd06922dcc7cc8433132e127c1794391a5462404816841d114601fc37b88c2868f017c5078a27145213ac273839107261bc419c89ed13fe0d2420e89dd1f2e230c12a86730d2d017e02f878500be1e241a3446b80e6150c008846b08d2136c203c0a718990d1e5168a27068e13ac27386b91f1e28921a3ca2d144e1af44ee4281850201ca149c3671811017e039805f05030d9c3f8405f89aa15242a187870b1e017c4ee84e709d63e5c140829d0d3d0a0603a954080bf28ac26a8a290e121e1c24d807300be2db44ac8c2f11ea20dc14084e507ea04e609c869e850301cc2a7801d0022005c00d822f046a265c1798181080e237c4ff413989d6139ca2b405f945613543c38a270936136c02f89590fa61aac4e3405f8c5628ac26a8a290f0e289c2a485430b1e126c510854f09ce051c2ee813b0d0e287c316805f1366186c4f6834705263dfc7c08b4904ca0a0401781388c5728ac26a8a290f0e289c2a485430b1e01cc27584e70c5628947cb89dd0bd208dc34389b3068e0a4c140804d17521fc660580728c5713543c385490a86163c31586870bd11f4e00e8011002e006c5a5846713da0464179468780e60dd40368237175118ae33a84d50f0e1a7a26ac4d5136628ac51687410c56289451483eb05761cf44ee88f50922530a315ca2b145a2884039801d0022005c00d8a290f161c241bc873911ea23dc83488a90d7e2a3c4ee89970fe208bc5ba84e5083652d458f89ff08a60bca26aca2b145a0aa426a8a2717f228a4384891100e61afc54789dd11de265a26ac6cd0f15130e51489b31446271c7b189dd05761a72239c3e70e121cec47a90692aa1107e1128a34876339dc28d8e78844b28a42768a52828309e433940a187221c843824073828224d40508073083e18ac49c84eb09d21db43b3822512620f6c1d8841d12660e4c24f870512521cdc49d90dd12890ec603980a10ece1db43b883b0883f0284039854f0a86249c317871f0ee21d9c112893108660ec626a806907620ce21a9c4311385089603980a10ece1db43b884eb09d20e4438283c506a5028603980110a860894050854f0a92107c3c18687044a107c03985430022028405187831292050449a8473128a1c8498984570eea249449c873f13f6538220fc01d0036004400b893d028201cc7ee841f12620e443908bc10f25107e0a089351286107c03980110a86028c05084730fa61074237c6d500fd0896112801d0036004400b893d02820cf4039841f12620e443908bc123b9107e0a08935128a0f9c03992a3120240b47cc88a3125224cc24f8927043610cc25f4225828224d41128fdd0986) (ReplayFast.packedGroup 6 0x27da08bc05f00d202e40ff80c100ee0ab42dc84ed0a86153c3c1862d17e61ccc27584e909ce1d9439f8705022e1b5c3388f750a363dca08bc68517e61a4436b811713e226b430d834b068a45a44e089d705be27a208bc5430a9e1e0c31686cd07b6045c52489bb0c360d2c1a28ac7068e274a08bc25503120cf4039873d11ea04742dc8117118a2b1c3b286e30e860bdcad288eb119e234c7d5914917ea0bcc4e789a9123e0a548dc882f09fa19ea179c095063a31340da8eb6855b2fcc19e80730022005c51a89ef07ce1cec47b882115360ab434886d7136a0d2c4e48095189a3ac4118807a855b19b451840c183fe017c03480b904ee0ab4060882506d628d41f387090e7623d44808837205a101416d875305e50dae02f82250e1a0f9c39d88f511ee240441b88a9205a10147d082db0e7e0bce22c9311133a085c98a42db940213b450340c18e6613ac274872720421c145f7873f0c1a03041f38aac81832fbc3068a530e221d9406089068573309c54042ad84ee1e0c2a785430c660ab41128bef14690ab605c878304ee07fc1f387090e76240481683e70a9e150c319805f17de0a2410782da851325e4276897e84ef1ccc15c40c1906e03020ffc05f01721e0c03b873314c2292c1f3873d11fa23dc4808877104240b40ff868514b609dc1448a0d090212f4105821b042e08744c489a512ca497c52084fb055a27e415cc77d00810ab619e807329aa095412b89bd06960ab44ea8523012a15e462642898f060cf4399807309d613a43a9902100821c8c4fc8a37023e04744c489650462260c4de834b068a275416f89e684ef1e0c19e873300e6154420d8277141a1d4c02089f9086210cc4ea898905be02544f3831d068a16444de4277883a10b405f89f883ff017c034878314c2292c1f3873d120240b447b882111ea1ccc27584e914aa13b451b81ff13f2099e393945c83ff0f9c3c1833d0e3227540ff94d504ca26f413384bd090612044f382df1419099e039820b043a260c4b241ff87120f9c03980170a92106c25b8433083a2624506875305be4c444f389a5018a0d144de868b14b62bfc4b283250462044a05cc06900be02e450e863908ae2e7a05cca1300be286c395807700e61d6438480b9142a13b49948a1111ea23dc47f8901104222a43d1826713fa09dc356872705e6271420d8b8303fe421c113895716b62654613932711220aac4d84267942a13b450884eb09d21d4c81084a10e4e27ac1f094e3138a0b7c13389db13d62854276841b087e453c4ba817d132a123c03989c512ea02544f583e107121cac19e86cd00224f6c154868b06b2285c40b829b15fe1f3441a812f024502e650987090eb20cf4399807309d613a439c88f7104222a415c87532042010439189eb1422047c4ba80b9083610f41b589c481730cf403994d504aa0bdc4e2845d1f2101de034805f0a9e150c27584e909ce02e45098a1b05121a1450b8457143a1c2439c88f7104222a415c90210e462844316861b0d221b644d88f7f0a3a01da1b5c09527390ae650e870913fa0ae417980bf08590bce3a28fa122d228443068bee857327ac4fe84eb17460e94a6a8a1104aa4362144c0b91426017c50d806900e613ac2748a1509da1c2c5088639143a4ca447b88ff11521e8c144872705e640844fe86ad138a0dcc15c841b1706539c1138b2312ae26544d88053184e4c9a144ca1300d213b45088639265223fc45d88f710422874399807313d609dc14483e129c612844e2837306ed0bce0348639143a286c3858a1300e613ac2748727204227f435689c506e607fc15cd1690222187c236897483ff01cc00d841b1706539c04a81ff24be17a2144c0690c722874509854f0a9227ac13b87530942099c20d843f229e25d40be89950c7e08542ee895684ef27ac5d182678cda535205cc05f09d613a413b820b0f06099c5248a4b07ce1c2405c8a430e7613b447b8901145e20848168c1b140a408439389f1086a538c5a68947139502e6524878314961c241f380690e6601cc1b5873b145e24048168c1b140a1d4c250804113e210d408e84bb169a0d6c4ae848513c2266c05c817d299d099e02f878304ee082c399807309d6139c10b821d04ce268c4b184a724be04dc51f82890d0a296427d86d90dae01d46268f7d04122b743248f7e8513099c13b8217134608744b181370436261c105807327da01cc2a884eb003a139c36c86d70d3a31347cb8f9e84cf09dc10e82170436017c034878304161ccc03984eb09d20f9c39e88fd10160bcc1f1845f094e1df438287270e461b6436b8075189a03dc0268073003a00442f4929500da0a3c14482b917a625ac04a826688ff04dc2f4445f8a9e152431f43e3a4be17744a642f380be0f9c39e8901205a23fc45d88f7115223d44628277042e1e0c179868507c61c942f1925f134a26644cf89910c3610d432584bb1f42146c1db86e30cf50f8e034873309d613a4a2e42f380be1e0c13b821705b70b6c4ce427780d2017c13b8a4907ce0bcc1b58a2f0e1a1cec480902d07c5115e38e8bc087c712fc26087830906120452589e1140a10dc16f89ca86d729241f384eb09d218e43918a4b20421c24502873b207a306a179ca4907ce01a452184ed0e1628bc31c836b0e760edc242848311ea266c4f088c524be0aec51d90151489)))) (q (q (ReplayFast.packedGroup 6 0x17c039854f0a86152400d858f0f2a030452f8a4b0afa03e426d811d05e2119c22889890c6604dc0c280c7164a08a208eca6108361e5426d84d90a92150c2c78073002227546269035014e26f4229868703c503e624d80730aa213ac00e84e900fe03e45cd90210e460ba451b8b71023a259207cc07306e22db407c8139826217aa07cc07306e22db40088017041d030603b8795093615242a1858f0172017c0398011002e0304523825f02720dc45b6895d01f210fc4bd8bff03fd03e617883990cce01cc273807f023a146c07c8a8b012a3b5a09cc139148d097e1cc80f908ce04e635589ca81f304c41ad40c181721c5403b87950a92150c2c7839901f229741f0873d11ee208445480c10836136426d839f04aa04e4233898502622f9209cc0730a8613ac0088673189a1c8c0538a3308a60e9450440c180ee03e452e805f01720f8439e88ff0f461e541cc84e70182146c290813913a2125c81a88c31d1e26e417b82d9022104e602f852100ee126c039837116da258499389a1045e13945aa813881f301dc3ca849b0a92150c2c780b900be01cc00880170afa097c133807f087e10a421e89871416274c11a80950ea60b7c1b88b5501f24c4453f807a84cf15f43ca854f0a86006c26d826708ce11443198185130e187c7b0818b1e85099e35589d284bf017c2be80770f2a15242a1858f00e6004406084d909b6097c2288453080d097e05c871500ee017c95188f710420f842be80c108360e7c12a88a90f2a15242a1858f03c61a1c12f84670262099c50089790c3e2b1a133c11f074a25ca12fc41b073213ac27386730e461a7c7cb83dd074a1aac4e141e38f2a154400e813708ce0bb209bc399026208444bc811d129504c62a782b8818301dc3ca849b0a92150c2c780b900e6004400b807f087e10a421e80c106e22db4098820f12e504c627584e920421c8c2f540c180e61544275801d09d22e6c810872305d227245b8811d129d02e603b805f0a86152405c80c10936163c13b89f517e627c44fb857d0e7223dc47f88a9117604dc09880730022005c1b88b6d12a6078c4b8820f846a07fe04a8b5500f603e20f1c61f0432194a09bc13708ce11444b889e90c3e2a1209bc9f502631aac4e0411787820fc460840c180ee1e5205cc07709d6139c52f8a6113f202e450e83e70182106c08b8f971866279c4de8349169a40f4a6f40c18182045e39284eb0ce609ec34f40c18e66010450e8753141a297c27584e71f2e1a0c61989e707820d2412f837d085a044205cc73300821d4c506872500ee297c53084eb09ce0fbc05c841b0752097c12a827b13aa26f434f842b069a3e5c4c489e7295a2c5451b40b980ee297c02f80730a8600442a48a4b0b1e15f403f84d909b61184231840680ef1e1c05c81ff018210d4211807713ee0d94505407780be07fc05c80c1086a108c21c8117086e01dc25b84ad08361b3409b8c1d13820bcc3a988df26220b7c47a81691322275c3f283450262024c0f1413780d21ccc27584e9041e099c09b420f8e6601043a995f104fe270a09bc70900be209416d81370c3625da09bc9c905be277c1a28b231369045e39984eb09d225c44b98753204201043938288818307fc02f80b900ee1b340608117041e0ab44bd813713e10ae6391855c826f4a8c08f88f7104204da156c0b900be01dc0ff80c1022e083c1f38bf30d9a1cf447a88f711fe231445488bb055a24844b8821b0c3e4c3458586530eca0edc28d857b0dc61d0c33d91e4855b017c05c807703fe030408b820f07ce1cf447b88210a9e150c3c1863315360ab430f861b12f21574391866d12fd0ab639e88f711522fcc3c180690d9a1ccc27584e909ce1d9439f87430e0a0894ad285b1023e233c394891d105e1a142bd89810dae13e47c4420f8a9e150c3c186330d9a139c524898713ee086c30f83db055a083c25e89a30906497c4f28a3f0576296427d85871f090ab64298823023e04de1128a9a822f07fc0608bf3017201dc19e873309d613a408b82ad149227dc1ed834714161d4c81084a10e46294c15c813710a6208c1a542b9817201cc24284831346279415d88ef0d3904de0398551003a12f415c820b042e258c4d181370c550d1e1ed807309021d141a38a5306c245a4356866d0c1a274c54d8095103e208441b885120de215c25e436187b601cc486890f104640b454d84bd05720954132820b12c6095c4dd434780d213ac27487230e0a57c412a8a9b0f4a243c5fe9168855b07fc0608bf301720f9c39d811703fe03045f980690e6613ac27488f711520ab439187050e7e2ff43b242ad91ee02e408b85b103fe030403b834706d60dcc4f9860d11ea20dc039875b0cda1ab41b08095055a27a4240906f10ae4c32156c75308ba0b7c98889d7055a26421b9c8f7104223d441b833d00e62a6c12a837305ee27342028095184a0c721b9c8f710420d2a1b5c821148627c41a5c66d15350d1e454882117e61e0c366876522d21cfc1128bcf15361ab44f4836108ba0b7c98889d7132227c4156c217161508968028ff92b49045e0ff80c117e6017c05c878300ee13ac27482ad09da045c3948825044a3e4c810861b0e7a2a1c16d411780ee02e40ff80c1055a01cc08b890d11f20bcc08e92a312c608c419e80730d221b5c4dd834b13a6025462642f396be) (q (ReplayFast.packedGroup 6 0x1d34050801d008201ac349828b00e601c42a180c100ea044475880f72bde029c0d98bcd10b202fa060c0730aa2007406040bf884a27f41a989e880ef0104035807300e2005c39984eb09d201dc19e8339216901de0398543002201d475880f7037e029a035c0170e661d34050956d00d61e0c2a884eb003a139c063869880d713ac0fa40178f061ccc3a680a1008214643ac80730aa2007400b85490f0a02fc03b818916ba025402f8eb1067a0db41af8339220e115c3b68bab0d3219d4177849f018a03c4068823109ce01ac42d886110ce3f8c06585b90c5227bc4ad8a351422266441589b481973b7c31b8ea880d713cc8fe806a80ef02fc3c282f10e661d34050804101f21c1c38f871d0eda01cc29b811d00ee2ea4065833d06da0d7c5b28b2b12d625bc58b898680ef01cc03b80f6823b006c28c80730a9e04742ef822b0302237c09b811f043627da08fc27d11ea240480c902d0272047c4b889eb13221084551411f8722047a09cc993117a280a09bc9ef146a28041c88a10823b561c11d40f98e9a010428c87590a9e150c5e08775067218bc2d884f110c619149b140bf8e66010427584e9216a0ce419e8075067a01cc29b889e80ef0c34078405f8a6e010603985430022005c03b80f90db2047434886d7008202fc09b807b00be4c4c203413780ee03e436c811d008202fc38e86d700e6150c0088eb1014e4c4c4a040418272010402fc0f900ee1a445e44041827203e403b86d9023a13ac38e86d700d2010402f84e909ce408c382876708aa04da09cc0f900ee1b6408e871d0d221dbc36b8073220a313208ec5430a92453402080770272047403985430022005c6268ba900f6083c114849516da11440ff422980821e3a08fc11f12e9086e08f8986841f01cc020807702722ea408e8011002e01ec62680750aa20074176804100ee04e403980950f1e006c1148f30827301cc3c78237046a04e208ec0f90d2201da07cc0410f1603e400e8551023a2c3403b871d09d613a4008820f18d62ca2107d165023b01043c5807709d607d408e80f900820b4c3c980730a8615242c780751d622f3407b411d81f201dc02084eb09ce083c34f821b00ee097c08e833d09d601041078bdb04aa1a7c03980170036139c1b38683051e099c55c8a630d7a2792133c3eb2b5650c212fc04100ee083c07c89bf0d3e26e4039825f06ce1af44d5425f89d6139c10dcf8f06f9083e03984eb06ea1e3438e82cd0ce5047607c804100e6154400e801105520a0c8b293d50f1903e6020879300ee13ac07c871d0ce609e4586811d09ce3044039837109d613a41e483cd0e0a2db43b384550bd50476020811d0f15078e4b98979131216e48b4411d80821e4c2a1854909b2163c2354113864a462203bc0770dae047203bc1130082017c27584e909ce01dc38f81e3041e1e4c034902310d9083e03b87890239078e10781e300e5083e107811300ee1c7c27584e910d9083e034811c83c71cd464b84b2830b1b640c240778082044c2a7854909aa01043c7820f03c601043c780730f160de403a820f0aa2007415b8bc500ed083e039854f0a92050203bc0410f1e01cc3c5837900ea0adc1fa868b00d2044c2a785430022061462684e5009a083c0538b4b0aba1ba438385e922ea050c12f807712c6261c08c89f680ef1ce447a88ff20d21e8c10d807684bf25444eb811912dd083e026878b0d1601a427481c50b821ba438385e922ea050c107873911ea23fc83487a300ee086c4f38a8f131d01de526896700ee269a10dc6bf14b62a3c4cf420f94b2298c35f89e483ff114c05341e38022005c03d8635030b2ea40394141845e190a089c14100be010451c811d02261b645fd841f00e6004400b81850dae01d462680f708e62e7c412932911ea23dc83488a9151e267424c81e3083643cc82184e483c713b403986ad163e272404a8288830b047436b80410226107c02f8bfb0e12047451c86d90e7201d403980f711ea20dc0c2868b058e293c35f89e30676550424e8b9f080a0b6a0c2c0410226107c02f8bfb0e121ce447a906914721d0434e82bb13c612443bd4113823a050436c81128283010409bc0730a9e1524ac586428227107c02f811d0f122e7c1f388250eb201a40208a390a9e152409b85eb0c86044c10d82892626127c4db8f3d05b5044e0e9848707ce01cc00e801109ce06140a0811305e20d0417b89e31e8e23bc143418589823d4442a851b2989044e36682fb0225050636681138d66233c7d78ffb15b2044a09bc4eb09d22c9c85a411d823a1a8207cc0410f1501de1f69326808301dc07c8041023b30cc34b40f9808201dc35040b9a2ea1a82050c4eb09d20282020c0770172047402087851431010605c8457072601dc08e8a090e661d3402089f501f2107409b411d80ee03e405c845706721ccc3a680410e3a150c2758549023a0d441a7858f0daa06144e081411359061602f84e7078e0f2c1c98e2b0a3a342c09b841d073a304c4d741378e3a13ac60f88c2823b047402f807701f202e422b83930e661d34020871d0a8615244f589fd254623fc2c78a13117615f409b8a110b72192a09bc4e90b8213143b88975084e01fa08ec785017103e605c8457067201dc52e871d09d61e1450d8351069e26ec0a089d2818f3e5c17440c186c60ba205cc0b900ee) (ReplayFast.packedGroup 6 0x1acad2866704be3d22133c2190af203dc10dcb370435098e46f841921c1098633a920a843708642b0821b0a362bdc445907305f64e0c7de8ef10cce097e1698d34846b08d412f8f55041f1b3c7a89575041e222212fc235043215e410880f6846f17cc1174211846e1b54108825f2212004419280830ac604942f992cf080647944188f490f9219d44708ffb1fae1b1c0e980270eee0b4c320920b027e09d4882425f845e17cc020422f810608ba108c56304323bdc57b8211111108de10c8228846b08c47aa8111043215e407b82338ec63d4428d86cf29f634bc4458f4520e60b4c56d42318daa08641148233046a37041188f56846b086459b82338daa158c77b8ef51a262bda114c56304523d7a118d15905f62b82117c90b25a61f02115c75705d9086e10d8ef484533bec10dcaf9121508668988af284233bec107d0df0081061686f8124826f2fc414d851f1f9e2c1c1f482b2815f04dc0c280ae83ff0b3414386990cc618d20f1c561023d061636785610a3e2fc47e788132a9d02be09b851f03c6061475d91b103c6061475d81371b6e36cc28f857900ea248c77980af177241849744185826e06140fac51f1a5d06160f181370d9e06120f1c6d5026e158428f90ae831b00bc2b0851f11b63f3caa7888b0552199c97a41859e8a158428f813182623f3a0c0cfbb10b505ae35291fc826f148409b414186d2304209bc1371a5e3d2209cc2fd175904de09c8521026e034475f4139826e3afc2908f5105fa15e403a86d521763bda08cc5eb023217a209bc521026e0b3401285630d9e4cccaa741378a4215e47a880750daa3bdca24856502630aa408fd09b2a9d047616687e882370a3493d41198e4632c207cc39d2b9e4f1a065c2611efa148474440c78da21992062c43f08762b3a060c01105420a9400f40bf81022b149b440a18022155c2b78555227e431c3a74095812a06348384095a0fe049203bc03d054d01ce077951680e336b446f406f86022bc2035cae10d61017e28f901680834424092401dab6a515200dd1e10a0d005e3be878a802301ac00b801b008200443c7877d0db201cc2c68551003a02fc29b8077012a06cc0df91848023004436c8041017e005c020801b00e61e3c02f822b2b0d017e2a785490c7e177c11d4011802e006c36c80730082163428c80690d9a153c2a180110a92139c2d880bf0bb614dc3c780770e6618fc3be81ef044e441c053872706262f8c02f811100fe023499b406b802e006c3ca405f8036005c5c3401b80be006c02087870a9e15248a5401b80be005c0398551003a01043c5849b003608d4a56806b00de4f5405f406b80be0104039801b295a08d40358371012a01cc2a18549229a2e9a035c72309d6007400886730d260a0a00dc05f002e04c402f80410bc2176c00b806b0f1601cc2a7801b01820d0c038820b045e136c0c088df01421a9c51e8a09134204b43a2842f02d502861a18a4314a2294c5038233107d01c6039801706ba0dc405f804080df01cc11a801106e2119c04a8b5527b501ae00b8a6100be01042ed854f091a010402f801700e6153c2a184eb0f161ccc24d85e112ca0fb439e88fd00e2202c3198235295a27e4035806f08ce02843be8f3a80e3005c02f88fd00e22fbc4fc40719016005c020805f0bc225941f680730232262411a806b018a01be00b89bd00e62754131833f017e0d9c4f3406b80e6005c02f80410bc2259408c8989046a0dd405f405f802e031c065806f00be28dc51a8a2f12b625e438487390432246202fc05f00e2005c06380cb00de01ac27584e90b7603e44c48987130a09f447b86a7115225fc3929021206e106c0f140f98236258c4b0827d12ca23dc45484eb09d21c4c353895f150a1c94810895480d7032c063806a819701041408073046a02fa063c04100e60a0411b80be818b119ca8840c192c21a9c4af40bf80e6150c2a4914d018101c63c3805e80df01bc51b89890c3a292a037ca75177e25e202fc041002e01cc038805f00de08dc0c2878a80bf01c400b854f0a8618b43c58695017e136c270805f0d1e01dc0628d35074d031603980bf046a01aa05fc073002e01c43c583790181017e25580730a9e006c06d84db046a08bc0c0882905ba2ffc4b4805f129501c600b80730b1a1e2a02fc98b15a2262200bcb41002e02fc3c980710aa200743ed807100e6154400e805f00ee061404a81b320f502fe0388073046a010414080c080e3005c0398551003a02fc3c9829300e2010403980c18a6e2ea205fc07100be0612050c3bd06720cf427240718036010403880bf0bbe00442ed8543014e005c2a780a1030208ec234904505c6084440640a18142005c03980bf0082177c2ed87370416146427584e9045e1e4c61886cd00d242d4920880d249e158c2c1888b20c213c4aa787170236258c4bb895c8143005c03980a1017e01042ed87370a9e13ac27485491862190c117879300d242d4920807f101a32540ca8f42817f153c00b85490c79028658e854f002e15248a5804080ef01dc039407180e20104039853700ef1b647584071802e01cc2a7854902821e4a035c2111665005e3c180170e661d34050804100e6150c00e801100d601c4349828b00ee030419e80751d6203dcaf780a7036608c45e6885916ba2f6405f846e818301dc00880170e66))) (q (q (ReplayFast.packedGroup 6 0x151c7b68317004a44c412691c3230a0cb437d86eb02de0b34882908707560f0cac8810f0d1e007ca9e804a86d74b94a01435d8c9202ba149cee51566394a0c6c08709ee04341b982930262078c1b580e123ea06240128805062e158404286cf29f6222c3e680ff2a9e063433382cd27c21fa41cc8121028e235c19a8e6083c70a4c098803501c23fcc2a383170d9e0dd2098c29306e6078ca93813083c71b3c18381e305a60d72149c37305260cf419c8377066a0d3a1bbc37305260c1c69791b71d090a4e2bc80751a5e0a4a1bad52f260d0dce2b0928686d744c477743698d9e4cda1b3d19506cb13dc1b0c08702790d7e0d990a686bb15e403a8e8d166e39821adc0751cb10d4e5a78e5686a334bc77e434f9a5e3c121a6d48d21e90d261a4855b0ec2009418b9499059a526c1269161220a19c491183ab07860f04025801f027e043c2d585e68697199c1cc93e0869300942ad857909fe03dc9db42a18a6e56da098c5610af201d47308f0d0daa04c2086c13d015e026c19f82a10692212c01a80831a9a1b3c28d8b37060e55d49838ed51ca2222c444831f20c24b4c7d7886706120934a2785ed19364ef4a1d86670ce219bc75b85c309de0434382434990963aa2150c0af10960a8404d83490695078e28d81e286971b3c01a80830a362cdc1839575260e3a3468b888b11120c7c18b82cd20c24b4c7d788671a6a404c2f68c9b277a199c338913d1cde170c277810d821a2eca150c84b05420d26169851b29f6222c830840e8543146ca7d888d0f5a0a821a3d0b129ce450219fc579006e2bca152c7630d5d04f609e851b0ac20cfc01a94fb166e0c1c6978e471d8a14dc16c86d905490cfe28d8579067e34bc74f43438a6e0b648b2434185e24e540374307966e1584367851b29f6223c4708ca71a5e1e8409b413d827a18342b080af0a360d0404180350d9e2cdca7d8d2f260e222c447888906520c9c839884325a623847d78867194e326c0ec93bd0b46171c44e889b1142204444186e50e861d2c41a86b3060e12d41cd81a1088d0d0628d855b0af21b3ca7d8d2f111641cc830948b067e395c27880210b6256fc9488eff0eb21acc17882fb0146037477e431386262a9a19fc03700e90cae1ea83d104124d4a179c4b715f50aee1858411288904f6057884b027a524c766413d815e212c09e418381ba0c640dc8182827b04f415d82f3292600d4010809b1bea3da428d80dd05b24a9418685470d9e4c1c18f82eb05d20dec24a801504a2544a179cb4f067a02a414942e38cce098216ec4cd12250aee09e949305750b6e00393c6857715e454c8f048573394c8848e5a81f30c040d080f8856f2a5c485413d815e212c057813d0a360adc697851b067a3a146f78df3026f00d4a7d86cf11124c1c7d781371f850adea4991311e0904f6425857900ea0a4c28d82b7057255d409e94ff1f761ea215cc88b20c2543215bc57900ea2d3c78642b3a52a0ab600690be854b222c444906110ce13cc7e98502854353fc730429b8eee2eea149cf69166e3c1211ac1a9032239a20b5c0851c3d04f63698e8c815f08d40b58ebf015e39dc1498dc70136034428c942d1e92513c333813d1eae0c142e2413d85b20c240119115049a513c5b5951f26da56dc13f9295027a56ec3428076852705ac11a8ebf1ea202bc73b864f0f663ebc3dd864505263bdc2bc80f51fae009c29c92371e910a4e05782351cee15e454c428f862a1432144c195024904f616c8369065a45ba008c01102790a0600884a284ff00444814135802204d213cc0112b3909de0088554803f004400f42758336049211ac23510be02bc11a851b236209dc17e8e7304ea3d1213bc57900ea3a44a9986d51de509d6011824d05a61b3c442425f860a044211ac16b015e39142bc90470d9e08d49d58561289e199caa7425d8596008c29c821b002a475c3f442358af22a6474e8b371d7508c633a938909e508a6169954684370b641dc42198632060c165868908b24412108c2d90421083e169920a82d705ac11a820f0ab602bc10c92a51ced08662ad8ff3254a09fa107c16b0ab608d41079193038a08647ab825f1ea108660b5855b046a083c8c981c50432086c13a8ef2841f08640578e551cee2cdc739416b846a09dc10782790aca05ac7af86cf04520c640c18189037216e4092933721be03fc28c87cb05b21f640914229846a09dc0108f5f1b8e026c7ab8229046214647e382d92b6e4b2c119c203082908c63b186cf1a5e53ec7a4888b289e41cc12e422984ee072ca8542119f8e01e403e91452b5d05ae108851b254a15042a2816a842300d428d86cf1a5e4c1c7a6831f291a4a92107c277043208a41188211041d08c610c822904ee08c41198110845308a47aa427984323bdc77d851b219509de10c80af1cee395473d8b371ce609e413b427fa92639c211ac23501ba02bc73b82191caa159428d86cf1a5e553c738827b8cce2b8a13cc083221204942f9851b25a60caa13bce750ec6146c69794fb0d9e099e738888b004a0b348398d0e846b08642bc80f7004208d4a4e826704323bcc7a882350af203dc13ac51b006a008469786cf1e8a4c1c169824d06220c7c69a910505ce50eca4c867125720eaa133c235043215e407b8021293a099c7ab82190af203dc12fc6d304323bdc6e082fb15c2) (ReplayFast.packedGroup 6 0xddc0628ae908822afa1bbca7d14f210f45484375827e007a1b9c7372b090d9e0d1836086cb15947bf8b911e650d868f488b12b410d6e2dc8b76867f0aa4aa3433196360442149d0872321097e2da85bb116904de99a92e7024904c696684f2822b0c1417e811080bf017c42f81150262158428f813709ee0cc444594330b0602bc366810d04be0a4a198c05f0a3e15847139061011613cc35494388593135c12683312a3e5024ab093250592153490841b1851a1a7208ac1150d9e017ca9982f110be2e340c480350a3655d44448aaf1f5e3e54182831f022236ec04c411580be146c08a856101a215e41ad4137867e0d840d88b3700be217c28f813704aa384c707870286c3017c0d8851b01a2017c08a856102723a320d8c33f00be217c02f8b8d06c23ebc7e181d30a36026427b8471015e06c409b856128a604e408843618a36216c44484f10c3a46ca19fc33f06c10d6e09c835a86c3017c2b085790a3601d409c921f1e19045608a833f90be017a0fac2d302c2078c1568fda83db0304341411583da00d40fa813700460b4c367811483db07d402f81370ac215e427b851b00ea04e41388d67035a02640d5819f1e1a07b4088430782c2078c0e184c7047507d628d805f026e0b4c6078c990f3907b605781ed03c70b4c011853702c246449b6803d09a605de1d083fa822b017c28d8081026e15849bc9337110a222c08a92e0816b303488c405f82ee00d409b80b503c6017c0fa86cf29f64c1c444831f1f5e219c7e193bd03a6170c1b341f583c605dc18381f483c7013419f8137059614dc28d833d03c605dc3678083026e09542b094fb295622247d7886703b24ef42d185c7113a202c15a86d9186d0cfe09b804d05a614dc28d81e3041615e40bb80a9016a03d401a86cf026e09542b094fb155e2ad444482b51f5e219c99b88071f862f1c9de41fb8ece18b20bbc33f02ee146c36781fa82ef078c1058579016a03d428d94fb1112219c36781370ac205dcaa78e410cce0b4c29c802704c2140a19fc1e304160cfa0fdc0b503c604dc166856102ee553c0fd8e4086a3454cad841e389ee02bc05a857906a20d940f1851f236e405a0f1d4fb111a1eb4444888b20c246dc0f188670ac20d8499c41e3a9f622244338faf0d9e04dc05a856103c6390428093071f86170c18f81d306cf42248e14365826e0b34a04435189ee02bc57986cf06a2146c2b085831112219c09b856102c2464401385010b864cdc2d88b4486a302d41a8805f8af213dc02f43518ac2160c690835086c3170c3fa4351816a39045978e4883eb02d459b8e4883c7009c01a923f1c8104f69ac8868826f04dc0fa81e309ee0d4409e80b522ba3a7a09bc0b503ea0d446948d2d06c2147c0f1833d026d07d60fa836083e703fc0ca8126828b056c0f9814486c313dc1a8813d03c602d4a4991b71c8d0d4e2e885e886a3146c06881e286930c143ee433b83861daa199c7310a0d0aee30382ba845b1a3404c41e383c608b405a94931d8908b6116808103c6146c2b0857900ea3bf4a998b8d0d9e55d499b83331116185c7b44333a71e0bc45c680350102146c2b09575260e222c444831f10663ebc8978fc302da3c9a149c08b0f6e3fdc27986670f66219c0f59495281908b628d91b083c72d3c0f180b50af201d459b8e9e83c7158428d8138829706ac34681108263158428f8138821b1dc40c940b589ee04342ad80b5026200941494131810e13dc098810d010e13dc0e0813c826304f405a91a5021902ee126831100420b4c14391050ce20eac5b483bf067650ec8a7911a816b146c086814b03c604c405a84f7072202bc05d835083c7043405a81bb0c02156c19986d50ac24cda098c10d016a06ec2ad90f5021a0d9c098414b8ab6572c05a4131821a156c05a81bb21ea2cbc09884f7010e04f408680b5037618042ad86330eb236b40068b1305e20dd2098cd2f1cf9043e07081b323e90436098814b010e13dc08684f701c247d40d9810e8263021c27b810d0a3604c20c6c30d2841057e0c6815e8297146c0a5418d83f242a20a5cd2f06e6052c05a808709ee3c1405d810c8297021c27b81e30219047e0d980e125b902d627b818d0ab6052c05a811f073600941a480af045a3fcc3b080dd2916394a116c18d029602d408f839b004a0d2427b80af0ab63b9c3678177045a399a1a4d1a121a63b9a08fc4f706a600940c683612342047c026834886c3052c05a8d91023e0d4c12a8d95026d047e1a98025031a156c27b811f05273fcc8d08292823f02d40a58e6706a6158416986cf023d0d4e1a980b5029606341b29195060e399a1a9c18d0ab6021c27b813d0382312a05ac0b529160dda05ac0b506ee082c0c6855b07223fcc06e8352816b0de40a5818d073602d4a7d8361111502d605a8e5887370ddc1c8c20b06c90de61bb8c9b1f5e2224a7d4377831a13dc057856106d3558c2d8836886eb1b3ca82429381ba0d220a5c18d0296158436a858311160a4c1a98361a0c20b4c207435389ee0d22149c4f706c2052e0c681c1232a156c0a5835321ea00bc19e857900ea2abc149414b86a62acc0a54353831a07048ca855b21ea2cbc8748352829700bc07f80850ac24c2436a888b111222345f8879910ce1eb499c80570296021432c889d25a617d42e3416fa262396a087c0e11fe6)) (q (ReplayFast.packedGroup 6 0x482a11dc2fd01161ecc7d781610452464211bc5fb294d044e089838d0795044e1e5802301b6006c03486cd05a6044c6be82fd046e01fc14a90b12a12501a11bc2fd05a6008c04590ad0f761edc3ac8645212e45247fb8fbd0cce45041cc823708ae0664a57850a846f0b4c01181b70c6216c41a384f10a3207bc11d411385fa022c089823687c714bc0e1843f274a136c3b88b8121da169c633847d0cfa4e4a1e5d03301b60f8c20791950795103e1f18e2100be0bf404584270f6e3fdc20744279bc6377c2008f0087c7036c1f191951d96006c3668b5104490f8e06d850b0b6246542138a8b1c4219b4237415f85fa2a2a0acc5b71fc1036e06d903302b2057c22f8ea902c2017c76f803f23220f8a22fc15f00be056400d86cd08be3c5ca16838d1e09117e02f847300460b4c1c8845f0c9d11ce577808b0f76238484b85652b1a14640b0850b0bd2169c1d990e7064a0d541ab82a90956482ca15878e88bf1ecc7d787bb11c2425c718845e82b305640af83cb02c214dc28585e906ee11ca1e5ce2109010566710815902be017c0d695310b72575433384731e0105660ac82f9aa62199c239415982be006c71086cd009a0bf404580e90f761ecc3db87b90c8a425c4708fab22923f8c0d685b921560f2c24282f902b24354a8e44858b7206b422a448180be34e475280cf1d9111c617d82fd1dad057e23880db803601a401dcb890076036c5ee82c70a6e058401084b302bd11c600d850b02c24df42d385b10d9a11c411284811d9511c67108a990036142c0b0937d0b4e16c436684710903439c239c16126fa0b4c8c8850b0b4e2fa493d4471884e0894237cf7102263c0a236c05f1d9111ae2b28ea488d310dc22044619532008c0b0843700be3c22214c5610a3615fca8643e39d9a352406742dfa30e47a214ac1c30c0210441f194110d461d3a00dc2df003508a60138fd68173189c093842908a9006e14a801b00be02e4086ce211da102e602f8e210a1602e408685b1022a2a2ca16866704523d9222fce35006111562f980ff03e244743138123024e563c1ef883b0fae4c9a1e5c2fd00be385c1e5936487cf4eb4a3742959c420f9c00d903300be115469f8edf1a7234ec752810d07b63b5c17d80cf00023b243ac80230529117632784018f7610043d9445588aa043405c445585fa006c71086d507ce082c04682f50c9a22e447c850b0b622a2c33393292a8e31f4169831c87cf183405c415983de056205cc1610a6e12cc1f386f102c214dc28583db017110be2b2926685f3017c7758d9b019e3caa00dc01b05bf05848ca80210a6e142c1ed84b307ce1bc438f82958a6e1e5421791750735092e3bb9454836b07bc0da823c846f1ecc7d787bb11c2425c7148e2d0061006e00d82371da63e04086807f022a142c2d881ab23de575433382291ecd08de71082370da2058429b850b0b62089416f8eca846f006c81982370496043478c424ba6320a541254237a066388403f81610da2023411b850b0b6214dc1128f0305bf46441699058846f1b4417c82370312023c3dd87b3212e23847d78ca7121638a40184237864a1b4417c81ab24262e2c5be909f0f760b7c84b95251741006e81982371da63c2c00d868d1e6a17cca8c83a6803738847be90331e1600d42b3816100fe04543b192130f761ecc32288670a6e4df435a85c30cce006a11bce212066115434684db08ba3a9c76e82371d69117647887bb11c219143d9808126ca1d643c8877705aa3c545da8eec88af3cfc0898eec88ab01fc710903308aa114617c845123b511567538edd28f636f2228c7bb0c8a36f2223c86f0f9202ca221d1090221110602f8ed0887f15042a594cc887b1cd428a443b959a022a200d09711c23ebc01843ff89b60c3c3b9425f9cba2cfc780424580be3a9211dc1b7231a08ec84e82ac829303fc0c5866d073a4f1c9ef8443048a091c0a8814908020ffc12f87fa887314dc169866f0d4110de1698af4817317a42d383b3085e439c05c443587e214846ee94488807100c48444338f8202c2218c547249910be3ca849b0f1510b6a088098885706849e943eda4761e5214fc697053e1a8213ec73d254609f41f68128884f0bdc17e8eca884b426c1f844238a9a5042210c52f2a55107e926910482b714ac0ad85d30bd10e3601182d307210cfe447833f111109b633680cf246e0e241c6826c85b70b6c9ef40cf8daa0bdc0674419864a555a20ac2f711a10cfe000909711c20f2a14ac667067d00c617e86d1064a15ac98c824b1fae0b544858ffb293e1b1414a94270062124c90a440f96a240121c1c4f50a0e16c41c14407824e22cc31344059ff6100e3e483a687f715ac95443f18a42553a1f7d07d23d10ede3058019076d097e1ce80ff04be049a1f5c66723d10f9e2f5916d23a10dce295837306f10f8e0da91a8814317ec0504095810e02521dcc52b07710ede37d83b687c3021480143dd8ae642da0fdc5ff03f50f6e0ae90c48457154c115421981ba08621e8c08125bd0e9630183a487971b4442043c7868a1bb21dfc2f90a090ee691c8b02876f1bcc37343a98ac6305a1d3c08308050e96085928c874330047c4439f815e3d721cdc4cf09c205849b642cf804601e416791a286cb3df478483651ea10e4601f852d20490de693a8ed907ad0dde2d390e6818b) (ReplayFast.packedGroup 6 0x17c7bf93f7012a3c320dac0450af201d402f81b5084a3c220dac5212b9206d404ac563012906d62bc807529f23b9a04ac5cf0ae60ce490b82c90a56012402386cd164217a4852891325c90176022805d012a3b5475d80450a42017c76881b51d4257b496b82911d5d0256a43805f1efe3d54290856308e63c34014820d012a16047fe8ce9087506d602f8fad1da10176022852100be01747bf921f1da101762bc80451d6201d4290805d09b606d419f8521243e0d3e05e8f0c867f3b543de8eae839f066c476405d8af2011475885212b92073c414852b1505011602e913100ba011419ac5790059011602e8339066a02bc022833e80bb0d3c18680bd00ba0d3c8d3855b0a42158c1dc80af00be1b3ca7d8d2f029e0fc4445888d1e020b3433387cd0f5a319414293a903120e64001952887d317ec1f4447586720fa62b990c71d9d0d3e2e685210ac61b3c69794fb111a1eb405e8e9f00be3a941f886670a420c249189216817b1b3c2b1852129f6223c4708ca711123ebc697802908ea02f43d09307055e04ac1f48329064e3ee202ec05d22620d3a008c66300210d3e1a7852115f910d62b985cf1a0d10962b280830a421b3ca7d94ab266e0fc43d0888b111e185483988e12516329c55d434f869e01721c6c04707190d3e2b1834f059a1b3c212434f8a420d3c02f84810ac6148401488811e9a10d46f98def0d9e4c1c1f880bd0a56173c1948327157605540a683bb061a31a2240c881090210d62b1805f1e2e3dcc3678434890b47140574481867215cc2958b21056d0b262909337017a16c40a38cb280bb0ce4242805d090217342bc805f1a7e00b416480ae8903173404685630a42017c69c8d3d1d4a1b3c24094fa80bb158c24286cf0a42553c333805c890b17342908485091b017c6978ec8890b3eb42e685630a4234bc36794fb1d9a3a7c6948d2d0903553c99b888b01062aec83988330c2a1aca23ececf07710c1e1268413061e0c1c0ba447380be3eb47bf40959e6e02547aa81d7298d0b2606a82c90f7d103e2078e4088e306ec30085af0ab615cc2e78e33265e431c8e6874e88df1b3c3e388e10d821b143bb831f1fe20ba222bc52b242e115c129439b87363b3a234c52b242e173c02487e90ce216a42f14461a5621b0222fc6d92131115e0098588888f458491691c2887f0c0c1828f6a887b1cdc21e405b81fe06541ce805a8473183411c419d83520674092443b83a610ba213c02d0249103e0168e4487c705bc73a85851cd10f2e3d983b3804e341a1d1c02724b50e6e39a9462872322247d7925b1ff90e3616e8db0856f1b6415b4347861a4c0c04f8545001a48f219fd217015d0be605686d903a60be2183c3a30e090ade29592170b9e0ada17cd35305ba14ac2e784cb0c76178c30184df07661e5215bc0490bd20b74972429183a63ff2125c6cf2155091691b90751ff5064607f85f303220d848f49143042a404211dc6d11b7a0c9446c881d224d07d63b181e38cda2cec80241618da20ada0afc05f1efd044e2f983a6821b111c9de408d80be3b7a00dd033003500ee2b093768037006c034803b0119036e2f9819b1fca4cd2046c15f011a017c086815f03c6044c02f853702c212cc00d808d00d2036c8c8830703ea009c0e98099085e118206dc1c300361b3471080db1ec9078e0af808d03c6017c08641e382c2057c04681e3004610dc02f82f91efd078e0af808d00be078c02f8e21157a3dfa0afc113011a3c2c769815f03860234706801b00d21b340b0853701b63d9c0119191060e07d421b802703a602645c28f7c81b719b406d415f8a6e057a11bccfd2009057e0468f811da63c2c706801b022601a40b08abd1ece008c21b81f51efa3cd42b48dd28227057c089808d0036058411b823b1d8a008c234423b9d4215943668fbe846f0234088830516ad057e089851b0a32006c04686cd02c2057c768803f23223b142f5806f0cda16c4ae0415f82be044c04680810a320584306851b00361b34105823704aa008c1699191086e0ab40138f09022a1594074808b0f6617ac7d785b11b5a3f34545864d1e660c9c33488bf01fe1fe43cb4237a71e022c3db8ff70a32058428d85eb0b6240140f1ce211ec9057e089808d0a3604340b0851b0222006c366815f004610dc8558f7e82bf058428c811100364e3c04587b71fee1b342f585b1200a42ac7b44113811a3b4c08a8b57011a3c2c046811501161eec47086450a32006c70680690d9a15ac35987590d62199c3368f6700460b4c1a340db860610ea046c075011a0f2c01180db02260b4c1c881e30036465402f8d3f00d2057a0f1c2d300460e448ca824500360c948ca805f1a7234fc169802300d21b34238833f000253ec3ac8519073605843c791910eee009ca2a415f887e08dc0f14113811a036c8ca8ea70796006c366832502260c3c26d877107c63b743c780350495044e1e582d3004601fc1c8808d01b60f2c8ca8ea71dba00d417d856b064a0b4c041825500361b340b08537055a36b4485822f1952456ca2a8eb501fe1f043a384ad0ef641cc3cc891b0d62195c14887f8811b01d408983cb0046036c169808d21624e9433385b102bd023600d802304760b4c03486cd05fa022c3dd8e270c8a2384445839100be02346ba93c50d663ef428c87590cce0d1e1cd878f11e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4de2bc81371c8a103c59a8e42826f04dc3d98185068e07320b9c17302df487c0b7417381a239420b7d1c51c89003e0488095067202f40708319288206fc9818547001e135c120823d219207e492192e4817b02f404a804500be058c72640bd8122025402280bd2882002cab880e11eda16b469790cb1d0902f604a8045067213dc106409182de02f404a8045012205cc0dd818f015e156c632805f1d023a3c18681a10d9e0c0436c8b7c831f02f40b783b902e7017c05e8095008a05cc747805f1c9a02bc36c8579066a03c4a1683050d9e2b2c7404173812205bc05e8095008a05cc0c78563008a392c2b9816f012a15e41258519005a50b4a3188c10f6a173c72d8e7f0cea005401381d306120b220c7c17323a6063c2b294610f6a1ddc0e986cf242e14ac0139463015a19d4230418f9c820694068942d060a1f7428c8e570cce2304184811c82e715cc7228e750ac6474c72a80d1060a146404585cf07962302048c045012a02f40b9913100be066405785631cd63974747818f03ae1b3c36c82dd012241b410495e30ba2179c2f485b10a324cda048c05f0ac61b64367830d1d1e2fac5528b5906020244740824d03fe0b3414186670ce20eacaa7819d8a32045a0ccc0bd02de0ee40b9c23500be02f404a8045033a02bc2b18e6b1c9a3974747819927a2075c3d9842f1f5e3eac00180b102e60c7c1fe942d15ae3a020cec045012a02f40b7823504ce15e40788e431c8a103c2b181d7033a1b3c94d8d2f1112391c7d78309049a0b34058831f28762b5c98e837a84cf0674068424b81a2392a11ac0bd012a3eb419a80ae833b1464129416f812a01140ce823502de3a4c8988e610ac6017c74b85730b9e3ff490b852b0a1e074c00a80270cea092c0568e85062e11ba125c6cf0ac6017c74b817f04ce233a0b7c563008a025405e819d046a092c324805f056e05bc7479423238a222428c8faf1ffa0e8c46042679f5e29bc056424ba26239542b280af1cea0c343b18573049614647fe88c10b9e518c0e9831c84971b3c2c18d2f04cd08d605e8095008a08d47288e930af21b6412580f1060a50b43678acb1d09092e19a8e7a846b067405e8095008a08d41258e751c96396c1a3c56514cd092e12582b78c92508c44588ad0b720b5a125c24b1c8908d619a91d3015d07361d48e52833b011405e8095039a08d428d8519061a44c40ce8579056e39ec7378e610ac60e8419fc1d70ae6173c4609463063b00540138675059311bc05642b78a36158c36783e30ec60c740928e531cd60adca3b4235a2620b220cec19d1d2639ec0c78e6e833b067411a8e748593017c1648e971cc2158ca7d82b78ae6173c15b88888593017c2b194fb29f222247358e530ae6173c15bca6f1a0d073605e8095008a15e40e69151056e0cfc07882c90db22a3219fc095008a146c28c8579084e48e41d883a907410b262be8a88856f034415b8e5082ff0c04ae340bd82fe02548d3809502fe011419c816304f60b2405e410d861209342a0854714e2404c8c288df063e18145dd85c303a60432164c16319aa3b3a13dc5790a320e6c80b417f808a09ec04a82c901c205fc19f8e6882ff025402282c904f63a4c2f9816f01c2065c2dc834702fe1a241fe8bf5069f1f8c1d34347a00a437c42d427b812a0b24070827b067f06cc1a3427b812a0b2407080450af20ce419f827b0a360e84186834e84f7011419c809505920cfca26830d01c209ec180935b1d0909ee9c18b4304f63a121a7c5730b9e485c0058015014608ac2a393570c790cfe8658763061a06bc28d85190d9e0c7466f8e6b05be518c336867d1cca0b34234431d8d9e17cc86f88cf115645cc35742c9812a011416481630193017c06442c9808a025419c82c902c63942164c2b70a36083215bc0d129f2390a106c16319aa0adc72641b5ab923a5a064d5c91c9902f602f80d11c99025602280c9017a025402f83b91d11032604a80bd0af20324868800b036a146446080ca836b011404a80bd01924ecc2ad81c115aa39f41789382819302f4022833900be3a2402e8045012a032472c856506d202f60228e8d0af201d40228e590aca017c74480bd0a32230401386cf036a39cc59a94770722399a0dac04500be3a2446080270b9e15cc2b295c91a0e399c3e585b9032e03fc23b40bd808a017c74494f91cce57248e28e72812b01142bc80751cb2159404a8e8d00be3a2405e85191182518ca3087b5004e19d43bb81d3015a1b3c23040bd808a15e402f8e890ae601d472c85650b9e485c01394fb1a0e222204ac0451c92025473992e70ac61ecc02f8e890ae63eb490b85cf0766396204ac0451c92011404a8e8d008a017c7448cf704190256022857900ea396402f8e890aca57246e98e6680bb14641cd404580ba01141648095077202f204ac521012a16c468f9416812b01742fd8045017a15cc86381b50af201d42b182c901ee14841a7831d0312025419f431d86724bac31887710eda1d9c3828c1906390d3e2b985fb0baa4fe41d293e9206218fa18ec31d271e175a19fc045017a06d4290818901121e743db86670f5a386a164c04500ba17ec23a80bc841b0ce476740bd8af201d402f80bd1e1106d62bc8075017a3a8204ad3a10111017602e80450af201d41a7857900ea148421291c51de501760da804500ba) (q (ReplayFast.packedGroup 6 0x33fa073c0010af2006c07380e8826f0b2c011944f061254e2074c0010af246d400d40c99d8e524c76b40bf86823d9417d8f6a817b1a3475940959c420002022c2fb008900360128311049a003400f40918be64792022cd9d03521892018c60704ed003e2959462801b526409f40018af2003c19e80450062025404d8ba900be00042ad8091017a06ec8bb8ad5001a402c0e9824508e23a0205ec00f01220c94000809500be1b4c0228031077234040578e6b019e075c7408ffb29361f1c2548e8e812300c42bc800f067a0254000807500be01140484001801e025402f8045006202fc05e80c90a3204e46808e970002442474740c9817a025405f800f064a017c3698045278a577c444872f1f5e03147fd82911a0102f604a80bf001e017c02281370a3204e405780bd1d2d02fe007833d0af201d402280310ac6032472a8e6102d2367415c4095801e02fc01880952ac616c4074851900be1b4c11281c10ab6011409c90f51d0102fe00786d300620254ab185b1044a07042ad8579067a01d402290f51cad02560078045006202fc192805f02b607bc0d9816d0a3206d404a8d01019e3a0400094531d1d05b60ad800f017e017c19286d3008a577c39780c52b9234020adc00f017e017c04180450062158c09b85190272340474b8e6b019e17cc0b58e81080a575c46e81d31d1e0b540df829b28e104e64609463004e19d47eb92b1083104de007832501061b4c02293c5155e52acaef888b1112000c39787df1f5e03147fd838b1a22336c0b69206817f15e4007833d00ea011405f8e532b92017c72e40bf8af2003c19e8075008a398466c8cd70062158c04285f3259e575c72b8e5b037e51c42a0854500be397405f815b294e136c024828d02ee49d2074c6d30ac64cda05fd2171cb902461dc8e5c801f02440189479012200c4884800e812b158ca3188c10cea004c95895568027004c013925b21ad003e05f80910062025418c800f008a03240748519026e39ec737805f1d2e158c19f4137808a003c0748519017e032404186cf00be158c09b83a90c9251dc7358bed111e2224460857328c6173c2f688e11f5e009c33a80ad25261b0209bc0e9001e02fc0648519067202542b180af024a23040b580270f820be2074c00f017e032436780910062025418c80450ac64a6c69788891f5e432c73d8e851cde075c9c3831f2a9e0d3456b866708b24f82064c0451caa073473040bf83be00c205ec3a91cd5017617886b2808b00c42bc8045067a01745d48075017a156c9dc80310af2011419e805d00ea02f402f8baf0772097a05ecb3f0a42158c3699337278a22343d683f10cce2ebc2dc8efb1c3a3c1202ec5210ac61b4c99b85b10af20cf403a8baf167e01740e0855b263e17b430094ab010a43d4772405d8a42158c369933700be2ebc0cc95c900be2ebc290805d1e2e53e4775405d8a424f142b186d3266e16c444687ad0a5653cc4608147004e4ea2018c05d0af2017c05e833d00ea02fc7268e410062471c7fd87c711c20b543bb9460818b0c9404186d300be158c9e28aaf2956577c447803311c2553c99b82d50cd619a432a859f03b900c602e80bf0af202f419e80751c8200c4722805f1c9a1b4c2b18e5128ee223c44488e11f5e15cc20c8fd70cea009c8fc816e817f15e405e833d00ea1b4c02f805d0062158c04082fd0272193c17a85190f761ecc84b88e11f5e4da465385ed017e0c942008ffb06ae085c67040bf8ac639741ee88f328c502f602f805d006215e404a8091026e3934057802d285a03c45ea8e8080bb00c42bc8521008a2ebc9e2833d00be222c44680751c4e1eb43278ea51d3a29bc8b140318af202f419e8075006202fc02e8b990192333c66a8e41019e391c14a80bd0af20cf47588031017e017406480751c82017c72686d319aa333c0678e470a5616bc30081b703d22e6472582fb15c21acc3ac95450c62489c2a085470b7e306438283ab018a0b84919841705de004c0bd8fd90a25032630686d30416158c064805f0af20cf403a820c80bb02f42bc833d006202fc03a805d19a2334c6678e431c8209ec192808500be1b4c2b18aaf2956577c01985f50bee553c32a866b1d59017630686d30416158c02e80c985fa193c17a90ad0f761ecc4708faf05aa2a4c7fd405d80be15e419e80750ac6335c72e805d027102fe5d7805f0af20cf403a80bf1a363a9468c8ece817f14847d94031817a07fc05f80c9017e02f40ff868d0ac615e419e807500be1b4c106832505fa069401880e8841b572472e40bf817a07fc02f8563017e3a5c7268dd31cd502fe05e85630af20cf403a81ff041a0c9404186d3017e394472194f90be61464af391e4817f0c9436985630c9e0bd4018c7bb0f66191484b88e11f5e02fc0b98d11006108367208e611ba6394a000c2fb0ec600020ffc05f0af20cf403a8521175e07fc7d98ea483ff15e419e80750a422ebc9e2888b1c4e57243278ea929f23a6a0efd13101290696a758088833316e478b418f896e43ba0c2c29d03bd05ce396872f0d9104de048809529fa15cc0078091012a011419c81730a322304590800b002a012409b8e51285a3a1418a951f290a0de209bc5790a3248e4a3186751182009c00a85cf0ae604dc7fe81d3030a103c2b180ad061611ba0c2c1ad011210bc713836f1ca9) (ReplayFast.packedGroup 6 0x8560008f88841b00047be41ff800238ba0f9c0011d3107a60008e7883c7000474541df800234320eec0011ecd07360008e82836f00047a541b580023dd20ccc0011d9506460008de8831b00046f6417b80023b4a0b7c0011a8d05b60008ef882bf0004781415b80023c620a0c0011af104fe0008d7681cf000478a40c58002397a057c0011d4d02760008f0a812b24243e09061080617b495a408d87fa4cea035c1ab0075017e80681f2807f2d9c886403b873a04a409084ed000e3052000c0011c4200fc04e803b0af20234043833d189a017c0008a9900d635cca168f012a46051c0cf86d50c9e389c44587b722921eec32287b305fa02042b193c50fba4da49b2942f0cd619a42768743071e048a01fc03b013a02340008579153201ac0438095015e108401f80f4815f0004169805f1e12067c02f85630d9e50bc78b80d10a3218d4a7e866706923c3a04ac0950076017c0008579153201aca168f00811b00042bc8163003501ae0008e210076023436a857900020cf400d80af0aca0bd417e864f0f76425c3d98faf064a3fec10b8356807f00fc297843d004610dc1658309289e4454035922281373ffc36c83e708bd02360008e210076023404d800105a602a40438579003603d402f8f511c0a008c1c38565018a022c3d98faf0a6e14e415092cb004e4b1c0568f3303a64a0a062c00105a602a40438579003603d402f8f511c0a008c1c382f1022a104c88a90b10e4a199c337819f231e1c142d886212379026e046803b01a2146400082cb00460c24a2791150ce219bc16586d92a1e30447c7803d051e0a4a046c03b00be0234a168f64811b00ec367815b015e1594a17808d285a05ea046c15b015e017c068851900020b640cf94fd0c6a10fca03407d8ab6031203cc0dd062e0972035c023086e0cf41c3824d2a3e4a541968b46808b008c126833716d60a0201dc0010af201f403c80751c42023401d806b0136039c2bc8001003602bc02f80451e1e0ea48848eea808b192436a804481cf00042bc801b1c4202bc36a856528ee222c067d06105a60fac69a409b8af2000400d8e21015e192402f807501363c0433680011c42017c20a8f00813715e4000801b1c4202bc02f86d50aca16146ce947711164184a96912c80d715e40008e210076017c03a8f17019e000471085790002006c057805f05a638c471b8f170a6e026c03582fb1f0a442469a910508263d0433783990232075c0c580ff028e3fec232812080d71b54000806b05c60502067c0011c42017c71880cf1ee500ee2bc80750d9e0004710803b02be017c0738579003602bc324836528ee222c456907308860b5c27682a481cf15e4000801b1c421212046c579000201e400d8e21015e01f403a8c4d011a1104073805f0daa51dc75288891f5e04fc114853880f300040b680dd02de00040b680dd00420cf41c388e500fa0b643a491b70a6e02bc7e380790dea4b2cadb8027031a0d740cc866d0322146c0d28233036a3bac0d185f306c106d60138b352a3e3ce20d2c763060216e40f14191800246dc06e80210e920d7419e838705b214dcadb92cb1f8e02bc7f0889910c23fdc7f1888d29de188c11981908333000447291c50a363c0459a82331e55063600080dd00420b6429b8079004e1bd419e83872b6e3f1c10d81470e9246dc057817b0332146c0c6951f1f09063600080dd00421d240bd821b028e106c180839d0319066600080dd00421d247f0885b1f5e06640d2818300be3e120d2c00111ca0694a8f8f12834b159402f92c71e8106667f088610fa2218c401866d06020b6a0c8c00101ba00843a482d911ca0cf4a9d8eeb063210a43668c8682f7017c7b941778b7206420b7c317043209720b6c00100fa056c0b682cb1c42023400085371c4202bc3249423111641849cf91e882db056c02f800100fa3884057808d1d92192433683ef2845056e8db800081cf158423540bf8bf6431c3b5409d81ce000471080ae80fb039c03e809d017e15e403a80010177526c0108311293202ea05fc00100425274000857900ea388402f86cf000200842fd80af017e056c0b68f0f1e0235bc6b984b702fe089446988d50b62452440090cf25da0524775416d84da0c9402f86cf0ac6156c7b58ddf096e2b84938928b03ae1d6479581bb0c65056e02f86cf0ac604447b28f090cda05fc46888cf11a63ebc8a48801278e0b6c0028215015905063678563064a106447188e1103a1f2444783571ff6085c9b340c5837644d204ec09500020504011815b00fa1b3c073809b0af2017c7688d3f1a7234f403a8c4d1d4a03141928519013a0b4c150802728aa1ddc3b884c90f1d050603e814082b701f407380010282388436780010af202bc02f8ed11dae34e469e8075189a3a9419280c5224e146440a809d1f5e08a20a0c0011c4204fe2bc805f1da23b2469c8075019e3a92064c6af22fe13d203ed4fd012a000403e80c9027303742ad8ff2819301f407380c900be000469f809b0a6e0b2ca278309049a04dc338866f02322da40a0943a81930004165944f061204dc60682972a7901f607380af000201f406e80c908da123433683010a32438c469914910023fdc80285b1027217aa03ec0e7000229b400082d9015e0324236866d06024e0c871851911a601f48a488010273051c16d40e98b7e))) (q (ReplayFast.packedGroup 6 0x16ec35a884704de1d0c32d950285271cbc39885070639044e08982d9059a0732089c07f060a0c7c36c8635161a199c608869f06a613d442383d3078219fc08c85b102ce178c09b85c30a0e086205ac0010ad649ac0cf926721221ecc7d78fcd064e0c7c0ed83d103b21edc8a487bb1092200c87b823506d208a406883a705b2044c03f826f04961b6405a411385b20f62029ce211ffa08d2000c0bf009a00a4000805304da494c0cf856b019649ac8f982910525014e00080bf010e0e243c08908800f001c3db8ff70f76200c95384f4800300a405f808300020c0c8df94b90cda1eec3d987b70b72200c3d691491fee08dc03f8053033e053c02a95ad2371014ea7e82668003034428e804d017e0d840db839f0ad60b34000811308ae099a000c309017e021c054804d01e2020c000807f01120c143dd87b32b322aac322882f063e014c2f6829486c3053c01490910f6e1eb402a82a90f663ebc7d590670f76191487b819f0152034428e8519067a0ce405f8087009a03c42b583a723e643342f681d3063e0d84184911b06f60a5424a830500fe56c4268835d0c7608ca14ac30906f6446c14a845314f10d8610c8ffd04950a5618491c314f20dfc535837b0a8e074436683f701d21ac4333954c84df0c140cf95d5034a01ac13785b502a21d742fc4113817e23c43d98faf21ee15ac0d682950226049214ac1e923e610a4866429384520da41b2845c845b0cbca8d40fd9a661ad205fc56b01fa02fc116829302c60d8447887b31f5e24246e995c904510a4e1c8822d817e013407e816300522c4424680cb05260a5412a866104590e462b580bf2b921ed404c8490845b4eec044822d00fd0d4e37586f9082e0eda11bc39d1fc219b42c9806a8297074c2448fa281fb412c2b5856f017e00a410580831622052c0d688f10b7254c4a9a84751ba647cc3d987b7046e19a43358faf105e341c86685f10bde173c19483271c0619e4452879b0b1603f20a5c0bf00522c442b584dd0a621b5caf4854506a6052c04c43538ade00a404491f30f66074c4338d071f46170c9a38f7e83bf01a41f441c39e7633fc38241aba36e006a05fc163017d04461eb92e506a502fe25181df19ea10ec678820b017e044436b8531035654541f341aba7761ee47f181ab0b7254c43b18470817f077c2518cf7017e1ecc8df88f101120ffc73e40bf83be128c2b58083105e17b421d83390ad615bc1f58dd307ce155c0e1913f017d077e251820b0c9e0bf40ef87bb0722191484b88e107ce36f420743ff87ce0ffc04c44a9864a15ac6ec8fcc894746dc247449f8cce2b94141449da27e1daa1f6c2a907d9077e00d81de8937442412f4499805a0b5a24bc037073d124e36883572aa21b1a248c1d323e5123e97e801a84eb069c13a448d819646c40ee406f80fe01bc17d81dc850341b414044859bee4a5a240c1fd29d111c6335866908e111e67d787b108e511d628e91fd10b6219c9a385c30ad200a468344739f863e5492e904926e911c63148627053a17c42f791fa881702a457641b18cce06c21e3c40b294907860d281cc81fb03f40f0426f8cda0e7422683c704dd0e0ea8786670cea0e0a237d2fd1d7511b6336817688d703fc0c593c088d3020c2f981d7239d119614b82f703690a260d0828888c306640d2827686eb0084a1f837488ab1564071940e888307cc06e8276887f15341269437061e007c91091a2887b156423c443b8036078a21bc6ef20b50e2616b826d05c60bbc22e42d58da20c942b584b705f605848939271102e20540ed90731f5e229c3598fbd1fae54fc16a866900665324875867a82e7077c1704121833e0c942b586d105fa193c58891cb0f6e000c0b9914902420e2422e442f8a6a1e9a215d10904510e6e485839b1ff500c62b7803088530c7c0e982ba86f3552c165802306f1109e884807e86f314d436d8378884b19b48028301167510660b182e0882b36f43b19582881f0c9436882d50d66527c1ab931720d65542205c19708a90526180814883eb0c040fa425184a2490a08cc4b3023110162dc8bb686df08bc2f6836e87c715ac04183e2880337446ea845d1ea904be097879687e33394670845d1ce50fbe98c8f54846f0c0c336823687d71a3473343e79d1a3454688845c86c30cd419f845d052d077e0f181df06c211721f1d4a920090f2e7ca839e8767077448481cc87631a3411a43a9a512102a1c8c64f0f761ecc4708faf05aa3fec3bb8390874b4c647a243a3837601fc21583a18ab60ebc39087272b650e6e0eb82328723074ca48438f865e470a112c6d104490de682c8fc486df1b441928035121651543e1877710d64efc31e4001800255720abc00102ad0da60008da286cb00046cf4361800234221aec0011b490d360008e3e80ff000403f43498002350a1a3c0011a810d060008d44867f000471e4335800238e218ec0011c590be60008d7a85eb000471442ef80023722171c0011b990b860008e4e85af000476042c980023ad215cc0011b9d0ade0008d7c854b0004325429d8002194214dc0010a450a5e0008f80852b000470542938002381a13dc0011c1909de0008ee084db00047a9426780023d8212fc0011dd9092e0008f2c848b00047a14235800239b2119c0011e7d08a60008f348437000474a421980023dc210bc0011db9) (q (ReplayFast.packedGroup 6 0x173c46080270ad6341a0bcc0fb0181052e0a5918e82a316e48f4814b9f0e04a205fc1fb038502ae2b58005000202fc04380a91c42052c0558073a10a01ca0a5c005242e009c0008e210a4a02fc04380a9035a0544077814b24cd05460d68005242e009c00086db17ae15148e492668157001490b80270002173c2b5856d017e100436d8bd71a0e151c3d991bf277602247a6842d1eb5004e0d6921a800b00140098151015602fc0bc8ab11ebd05e605581ad000214c40098005017e2ac42dc95d502f23d22009c0ab009a004a0a8c0ab0002013405f808701522bb400081138db614c4a8a40ab800a000405f8083015639dc0898e71060619b49258e7b02a252e2089c0bf000a02ac089800101a2146436d82cd061205e473d94130a9a09446084179859a0004a9886672791044e05f83f08157044c00280bf02f202ac6e08dc508ba3d42055c001017e021c05481db015607420edc0bf0002020c33694b9060654c41f781518b62155c0a841d18abe3d120bcc0010a660b649e44113822600140bc86672a62199c05f84010abe09c40e88db90b6216f42df918f151652e489e8115013250441d241d1817e199c2af8271000210042ab853301062c9c0a882f1060604541d2802305a619c433791150bfa239c3b5415181161eec3d9864525e2466435a41138cce000489080bf000a4c647a840b58db62f5a058c3051fa901de2de944a8027000405f80870815001600084dd000a0ce484887b71fee45243d988671f5e1eec42488030c8a43dc0cf8083016a15a401a943324da3e547e181d907a202c40ed801300ee05e40a881131d0905460688519000216e4a9886670db652e46778e650ade181c0a8863482f344840004113864e09bc9784077802602d484887b31f5e000436d8f95063e044a009d0910f663ebc05a8fc303b6074c7ca831f10ce15a401a80b1033e0f440ec926d2866001419c87b71fee45243dd88491006191487b80bf0002021c04181791c2a3cdc746832725e215bc3038d0704de190c2e18f690a0e008c169824d2b6219d40e88ea300ee004c250951282f302fc0008087015254c490f86670a320486a00845b0dae03bc34b82c700da1a0c37f957a816b001400080bf010e02a405a8f7f0b7254c4a5c86671eca02ae0559400816b001419c909121ee000405a85b92a62550c09086670ade0e9ca5c85ed1bca3cac36d845b02a3120416e8f8c824302d4a9886671a4902d60688519000a0ce484887b31f5e000471b856b016a3dcc18481211d2e03ac1658599071e0b3a090d0cd063e1b6c089d1c30a8e2f5a05ad09121ee0e9c3db8ff722921ecc7d787bb10061914000866d29720c0c35a85b50b761b6c8878e9707f608dc14a40b18e5e0cca055d4b108b5001617e90910f663ebc7fd87bb212e0012029c47b08b5001619286d102f20482000c00500021f04713864e80030014485800105ea0c7422e4001800a3fec0e98fd7004e00043da8052800b0ce405f800504da02ac05f8035073e000471081e8815702ac1858001017e07a429b82d9057215ac05880b5031206b46dd8267065e0cb41598588816b022493387b303a63ebc53d82ba8163000405f81e905b215ac04c80890f663ebc7e6831f07b102ae05f800103d238841cf803500fe15ac06893bb0a321ecc3db82d90db2219c7fb83832a8d014e71088c1270a07ca019ce21046900160cf8001017e021c84887bb0f6e43dc3228ff700a600140138035074e02d401983050162034428c829b10f6203c15a80ab11820862055d149006a0a6c43c88ff04fa0c241668c048067000484887bb0c8a1edc7fb8053000a00d487b83a7016a000c8a4819f017e021c019866b01560344058cc4d02e6083421081dc815713b414d8123024e21cc0a894c08067000484887b71fee13cc0298035053621d445c8873115221c4462887b0f76191487b83a72a6213d42dd85190b6a1ee43f987b31f5e23840cf80330eca02c43574033806a00cc2b58faf03b21b8c37086e50e8e19ec15286cb065202ac41a8151044102c601a8027000a15ac05886bb112a230417a831d116902c605881d7112502d618194b90cda3f8414d85b90b76305435a88730e863e2a029c56b21221ecc433800124d6067c93381d300a60a4c7d78fcd064e076c1e881d90f6e3fdc8a487bb1092200c32290f7010e0e9c13780b501a21e740b9820d03ba199c31b82d304c102d6000909121ee1eec322880310921edc8a48ff70ad61ecc7d781d924d6067c1e88fcd24ce076c193886703a6014c14983a704de02d418f851906a619d435d811300fe0aec18f95b103b9044e2b58339000202fc043841b211a044c3338173041e07721a9c5190002424487b87bb0c8a200c42487b722923fdc2b587b31f5e0764935819f07a23f3493381db064e219c0e9805305260e9c13780b50c0e0ce405f808706a6044c626817304f608340ee850700460b4c2e186410efe56da1a9c001212243dc3dd8645100621243db91491fee15ac3d98faf03b249ac0cf83d11f9a499c0ed8327074e09bc0e9886701060d4c33484ed28be45243cd812304920544416435383a63fdc00080832a6213d42da83610dc642f407d879b0fee0924438889d06a50d86449888310e2226c1a9c29b117a141a14ac74311264afa137c303297219b47f085b90b6a) (ReplayFast.packedGroup 6 0x1fc01981f5036e033c03c81e8819f15ac067885b10ca3ebc3d880fb05de0b8c0b482af08e6074c7fe839e81f7033c42d80290ad6147421a839e819f16e4884807f03ea06dc8f491fd0a32199c0aa40aba1b608da019c0ab0066069403f40ab80de00cc03f80cf04da07bc07d803300fe01bc067826d1c42083429b80aa81f700cc03f806f019e1d8c0ee826d0ad6183405480f708d208a40128311049a21fc051843103c1033e6de88cf019e3ebc192823b1c420f2a067cdbd119e3ebc484823b03d100ce0fe8033008316e4112403380de02a407d80332212092c18d9473075a151c344824d08b2107a019c041015203dc07d803302e6092a019c1fd009a4424019839b019e1f02020c04101f707f4192856b010617cc07d819701fe16e4201853f0fa21f847f18123024e07c4ad0812b07be055a0fec1fd00de09b20fec56b08d210aa0f7c22903b317cc07f834f1b7d05f61668283050e0e643338272802341b42e7822f0412004428b403f9a6a44143929037227a00fc5d8409f803a03b40ec860d22120c3403f809f0ec605f416681e082fb03b4884807f003a07640be8ffd03d905f6076830d0146151c04f910900fe00740ec817d05da005446081ed834a02ac10c41e1a2121a2469a910502fa1c94911903716ce29cc582821315510766884830d00fe1d8c0d281b7059a34d488286670e4a40dc11e411b80420b0c06e95b6815b046c0ec80ed061a05cc03f823b067215ac30388c1009200540138047228a0f5c7fe81d3015a1f1c47094630cea173c1ee87770d961b042f482bf063e1b341fb837c83b31cd4a3181fe823713dc055c17300fe08ec07680ab023607641668d35022f199c03f8763059a19c488283ab022e1b3416f41d980fe4b040f0411ba582078a055c33900fe02ac08d81a503b9046e08d82d90de902ae03f876306220b4c69a86670ce20b7c5b480aa83671b6416e4173a21203b20aac0250572372c28e839f1182518c7fe8015008e19d4101828d018e0a1c18b826c82a3053c92a9528823714dc010830d01ba084202bd06100ad03ee0eb816b086503b6000856b003a0b5c2dc811b0f561f0407682e10052458c28e92ad055e055410b40ed803a046c3e08097000203b40cc85b91c4203ec3e8886102a103ee29b80010596008c2dc82d70346513c33786d92a1e07b407d90530559054608484f48237000407681990b72007416b81a3015222b43e687df20c2101427884f505921464333811b05c238841698151028e54f431a80f482a30b4c01185b909ea199c278851902524a7c0a88399049e498414281ed24de03d208dc51902de0d2428e814f042e04a47fe88c10732080c0fe811a81db16e407687c120c24012076c5b9000215ac00e82d701da085c71082e1255a0abc0aac291059103b600e809704aa00d42b5800105ae18345cb8fc31f2a0b240e9831f0576118403f4097800205ec484890b0195015e28e80290ad61eac3e0886900ae07647ca9425268e0554193809681970b847108216803b020c2b580ed003a17cc41788ab0be616e40cb944d0c4d0076076800100de00741a3834104160b24ae480cb042d03b6000801d00de123c0b9817b12121bf420186d10f8206642f685f304c241cc16487771b7a07bc321842300fd032e8db82e10a3a47f442d847910c902e609185190e3501be05c80ed091e00740f1806f019608a4ae481b3041a11d42a090f4819702e400e80ed091e15ac04185f302d60e9c43e882f11ba1f8c7fb88ab0b72065c8f483e103e2189c28c80cb03a61a9c4be406f8172007407681dd0cda01bc11485f30b720f8a037c1dd0b72442403740ed89c6038400e811f01da02e419c823900fe06941258ff30a8215146018547004a0c5c3b1835d2026111c1978667057a08f616f86cd070908e608f835d014b03840df84d70632029411e82410a8e07e412892e4846f0c0484a40ed89c603b2117c573164218ea076c5b9032e03fc2f980e101da08fc0a381230faa0e9a076c5f303a608da05bc19701fe03840df84d7047a09040e98147016d02f618b834a817302f448487c120c202e48fe851901d908862f693c30d9502f605c95c9003a00cc2b5816b0f82007405c95c9006602f428c84a881730cf4247801d0442086c01a87cf20e602e46de83b100fd02e63ef87cd115a16e42f980ff032e188c05c911c844315ac19289090f821f1c839906111c247f428e8221246e0862110d0730da21b1c8ac816b0eee01fc11981bf044251c200ed081003902f68fe88611fc61f4442d8fab0b722c6c1e3401d8ade000400e904b0ad614c405e822f1da214741f08eaf268a170c8fe91ff268d08be00085cf2b923abc11c85f30b7203fc1d387d508ed02f605e80eda8c619d406340bd92121f04839856b000203b428e8dbd02d602f476b40ed95a6242200ed04b0039024607694ec803b000497e856b0106392419285310da20074ae494631c8619d4048401d80024e64726822f00021b44192856f0bda17cc72181ef003901be03f806f0ec606bc1ce86b511a64524400932a84c300a41929454846f0e9c3f181f0844307bc5dd420f83664d2c1af41fb8a4a518a002c56f0009076e0478fa926c90746162825106e23c420e1c305194602c2055c6cd18210016068851929e9000605590910f66000400285250ada)))) (q (q (ReplayFast.packedGroup 6 0x106c180839d084a02ac11b81c70b76167c46988d502d2200486793c708961134123874b095e0ea200cc02929fa01240008057042e46dc170851d00320c7c03f805903320b3400091b705c21474065856b0db201bc3bb94551f9a3eec3e3885b11c213cc40d86ca80b30c040524019814e01240008057042e46dc170851d005205bc19c8059013e06647f0885b1f5e219c059958103a6170c320908901220ba4175801900e1029e024800100ae085c8db82e10a3a0bc41848199014b5134ae9409f8092000402b8217236e0b8428e816f067200a402c81991fc2218c42d864510ce514435d809102fe01fa048d4fd0051016656b90130eaa15342a386a31e760cec977826280af00a419c83e90092000401485cf02de0ce42959217248e518c12980470cfa01dc04d4049822600a600e80010ad6012476a805700b23b7c00e800104ee024429288c10016173c72880290ade35346a580a90db657a42a284cb0c7a129c6838011119e049a02cc01d0002016476680571ca209dc2b785310db657a42a2851d02b1016600e800100ae394413b856f0ad6020c18485310db657a42a39013063e43343e087c700b220cc4708edf03f6173c33a822080af0074000912104ed012693f8049014a007419c8297003a0d34000805703e61104010809e80af00741868057042a15cc2e792170a56143c00580150cea043418f82e705d250ec2a38553014e4c44265410d8ad6020c86687c10f8e20cc470822080af007402b81b500fe0396180866d0a3a13cc0c0919680af00741a68335067e15ac012831701ca0854166810d0a3a458408886670ce244f4279859b00ad04468b090130cce0c7c5bc410d803a00040f9844104b9039618b8025003a173c1a682cd242e14ac0d9801524ea0fcc2f44049814a007419c80e5052e0d3413380e1023e05440f98049036a3fcc2a2810d1d0e0852086c51d0219012600e80e5052e029403f826702a207cc1808049042a19b428e944d1685012600e80e506720a5c0528267023e0d3490b85cf0a56005402490b3022207e4265830d0455054600e80e5052e46dc13340e5aab600748408f54814b007407280a52ab610f47aa40a581ca0ce400e8297069a029413340e5803a0004072804d00420e1ca358297069a110418c80a30a8e08b416c82a081cb442400e80e5048a556c79b40e5803a07b407281511d1a50740f9415186360094041802907f61f043e187ad0f9a03fc0c592e102a1039600e81b51ed2039474241ed803a07b4746955b03e507b61fd87c10f861eb40f640e5a556156407294f083db00a4041814f00aa1f3407f818b0f320964a9441d983824b6c2f0931e83a301f403f4187a9fa01fa03ed2ed00fa05f62d88759084905e687a83b320ea1aca0b9c3010cda1f343ff906105b63f84802814722f5055e0b393ed02470f046084121967201fa08bc6d70f2503ce1ea83c502ce12ca065c001005200d406540ed81ea123c07940598f8621ac01a85690a3a140c9a386750b861f043e190610f5a497402c81470bca0aa42d887790d35030628e929680f31b5c34f4033829e048a00ec01d24fe00ca00ec033003a4bf400080791a46349c2b78e211d7e00d4890846f064a1b4436b914d0a8a242ca2a87c10eee41cc31e878b1b7a48dc2e58ebd1d7210e485a40658b72388497e85330c1a1b5ca0081210cce045c8f4814700ca01b443080ed18221f4493e80c080f30074710803300f24bf4299860d015216e40d1815723d221843e886d72802048408b814700ca01b4091950f02f230420abc01d1c4201e401992fd0a6618340548667024101e603c801c81f70b4c076c6d72a1d0076076801d067a0ce4019860d0ad6055c09380fb119d055e00e80330db614c4af490c9067a0ce40d9856f0a8a05547c6869f1b6219742a38ff5209602a41048fa3030e18fc608877d0b961c1433881d082ab174423f94e8824f06cc36d85312bd243242a2856f209612047c68db10cce045c0b383f707821e543c98c110eb2459438e877d11821ad43ba800b002a0bc4a424117a3020ddcabd40fb83661b6c29895e9219215142b7904b1f5e0abc0e98fa3030e53a43be8f8d1b621a7c608865d0782059c08c40ed8002007419e833900663354298904b0db639142b795e901f615140ec8e43090206cc0768db10cce477c35a40fb80020074019904b1c8a1b6c2988cd5067a0ce4306856f2bd215142a381d91c8612040d98f8d1b6203ec3ca879322ca1c743be94110ee903ee1788cd504a23ffa076c7590ec61e5426c8e4a819f0f0c1e7804706e502f60248681072d007601985310152007407793fe80f34484019c03301d901be27191dc806701bc0678079024a03fc0cb85f3006615ac04185b9074e20bc1f187d510b606dc09380bd23d1033e0ec8079019e08d41ae8033067a0ce405492c52582146411988c10016011c07d81b31f1903ee96082330ae60d7419e83390c1a18d40d9801109964b0c30190e6819f01e4019833d067215ac01080dd08d20d7404fc53705b206ccadb407980660c34884807f0c1a1d8c03c809f034a0734012824d059a0a1c14186670ce240dc16f86cd0f2a1e4c3be8774813f00cc01080dd0a6e027a056c24d02f901e603c9109015a146496240ad80660c3403f80ad03da009412682cd022e0a1a03cc5b92212) (q (ReplayFast.packedGroup 6 0x3ef4a0c8354807300e42b880d321f20c7c64985350da2569446c90f7103a193c1aa8d4b1a9a4cb2022c7bb0c8a2fdc7de403d80021b447828ea9248a1eec32295a4805300a4000815b01be14d42cb803580021b5c0ad4029953215c436b9466803b00040148e6103e600d472886d1003900d62b880cd0ab21652014c6d703e50076006864f0f7619149b287591f7a199c84b81f30dae0fb422d401983a60232007c2d12ad1003600082f1001a003c0ad8fa705fa3aa2007c2fd05e2003c7d38aef04f243e489d8d4d05f6011476d400f867a01d2006c00103e6398417882fd05ee39448818e848003003493f8000801b003400c801d005207cc0638675006a003c10a403580320074006802903e61bf40da800112121f04830851d16a61fb2014c019001a00740148e210ad61b441928215006a242ca2a87c10f8e1ddc83988e12a7e19d401e8ca9012612ac154878f2336482a01ec029003200747108215001a0c942b5833d091e099c48587c711c254fc33b86750f824184839816100fe1f24368803528aa0cd419f800108ca0b4c90591090cce0e9c12286af09ea1d1c2fa8b7e805351ac000c00d0032007400083250ad600a47108edf12161f1c470953f0cea1f048398277246e03ec76640298032007400082770ade003472880c70cea07ec76f851d06dd0066024803d00520064006833d0152545c1c081df01dd012600683250da217ec01e856f218e00a400c833d000202a49cc94551fae01243bb87c11a763934a48863d20e6418429880c70dfa050c30486751d9203bc11381f903620322024c019000200a49cc800d064a1b442fd803d0ade0cf4054945506de1ddc28c851d292218f43048cd10b9603bc11380a0807b00a400c800d00020d041a380cb05c21b4419294551fae100c06387770e8e1f043e1946120c21eb443582170a3a4f949a3867709e213cc096859d0cd63f02014c01909ba0004006833d091e02a407680970f8241cc91b81990a7200f4a9181650a6e0d24011816f05a656dc965926105ae00a403f83250da2032ca2a8777061e10fc2c4840d21c20a0488d40198032156c0068049232a0704ab191350b621d64112805905e20bec589807f004a015c0e6851d0129016600686d1067a05e202bc00d0092558c2d882250ab607042fd949b043206340c8857309390126006804900ae00a403f949b2b7e16c411283b90431015e1dc839e8093003402489090a3a1f043e190610f5a21ac27893e527d64d1a024c00d064a15ac2ad8083009201fc17d802900ae06dc9679237044a0e7403e88cf11aa16c409282891f5e433c94880b30eb205c42254057809201fc01481e9001a0cf405480ba80930034368855b038a526cadf91350b62242c3ac82250f820734839805d154d00a616a800c802f14c403c400d8092003402b81dd0052005c02c822900fa110a02cc017005217ec09080170052003407f805703ba156c025826d0122078c29b80590b624a442f58759028e08dc88593de80b30e7402f900480af005c014800d015202ec00b8029001a156c0f180572b9608a202bc029002e526c03f855b0122541c136404b8ab60704ab1817d2269003601485fb002e2ce403f855b01520034399806f065606ec03e8c650319003636c80170052156c2fd80e916720ce402b803509ee15ac053804b001a07a402c8025062e0b34a4c823523824b1c12187c105060a1c83083ab0cce06742794059802e00a42fd8b3900fe156c0748339039a0ebc3368301073a01f41868c4f2be210dc339865f227a4612025c6d90366005c014855b0bf603a4052400d802e00a42fd8b3900fe015c02c800d01ca06da006c6d9005217ec00b8b390ab603a402b84f70152009418b8c65059a526488288af07561e541e183c120da44e4025800d2111016600b80290bf62ce402c8317002e00a4012949900ae17ec2ad851d241a12142d8854d22724a4202cc017005217ec59c807f00ae0164048824b0a3a211202cc029002e4bb42d8920d00af00a42fd80170ab6015c02c955b067207fc59c807f00e20e7c053821b0122027a053c1b30a6e0f6c08d40a5a3420384012814503b23e348ce4091832a03fc0a783fb01221f043e687df2a521074235409f846606ec03e8c65043102460eb87c507f501c602b8017234e00a202cc0290bf6005c2b990c7067211f202bc029002e09c4024827b08fa083200cc56f003101262b78029002e00662ad914c802f000400b802909ba05ea00bc0490002006416b8057042e00a42b58059059a005ca7e807105c2147406087ab0f52418443384f30cce0242038c537026e17aa00bc0590092000402b82170b6201c427a885b10ce0b34024800100ae085c014816f067215ac36c80910cde3cec3b3801681231b640008b012a8e19d438782e080e30b3400086670db22c0431a95470cea1464170920128a10166024800100320b5c01481990cda01642d884f510c6218440187d101f2061a02cc0490002066402b8217012201fc18080590eb2574c28e82e10db20d0a02cc00100920164048807f0a8e150400c82d700ae085c01485fb019605bc19c856b0c62071c24081b30db205cc22f8f8d0f1621a4196877d1c464c4431f85c3268e141ca9082e080b30124000801905ae00a42fd8347068218bc9488759030e0624336856b0106) (ReplayFast.packedGroup 6 0xc0c53b800715bd002600481a1031601fc88480de801300a4038804d04aa006c024814f001206ec300910900fe0e8c1d0839d2b8a059c1fb83f9172a12dc01180e90db24bb42f0919c801300a403880df009a002403f866d00360124adf85b1152a5402004c0ff010a006c024814f22261f4443083b900b2147401784f30012096c02d404d811a006c024814f01e616c405f949b004a013403f80df0512021407f929107721d6402c851d005e4f943d587cd108641843cc952904860e64094811d07fa1a24882831122360d8c07b411d88920bc408e41298732009425b8023062e047691a828a817f011400d8049286601642d8852b04a616bc300811100ba55ac05f40f3811a006c024814f0066013406f95010fa21ebc1dc80a3a7ca0162026c025003652648bb831701ed00ce046801b0092053c022819f286602248c788ed00b21edc33385190f5a4524019812900060e6402a82a924f62302014c029009a006c2dc803d029e028c02292e728660754a9887b700b20e6433387ad242e009c02a82a904ca49ec04640ad823a2302051c01b007a053c0d1910900fe069404680250622028c05680f6809b44a40168074805300a406f804d007a4b047d68232809b00a454c80de805300a4010c021007900a62f9860d00520134096817726e6191c33387cb0fa214647d587b910c203cc5fa92e707fa04dc09c833d0672230436c838c827301d45d480450d1254b4046413780b244a410b4135a47223a4022808d0996002c00a831b0c062cc4961412d8a3a191a090c0850be64adc92b411f8a324f8a000c0011a9d046e0008d6c8227000474e411180020ada086c00103cd042e00081e48213000478640fd8002396207dc0011acd03e60008ea881db000474d40e780023b9a072c0011ca503860008eea81bf000412f40dd80023542065c0011aa503260008ea4818f000478b40c580023982060c0011cb502ee0008d5e8167000472b40af80023582055c0011ac502a60008e54814f000477940a580023902050c0011d41027e0008d1a813b0004787409780023bd204ac0011df5024e000816c81230004784408d8002057a041c0011d3d01f60008ef080f7000478040718002056a037c0011b0101b60008d5880c700046b4405f800235fa02ec0010281016600080e680af00046ae404980020312022c001015d00fe0008d188047000404e40219532006a00fc04d0019006e000801f003605b401080af004600fc022815b0092426c000817709350126000815f000214dc01080af0cda007c04e82f7008a056c01f8fbd119e442412f80850be64bc494080e6808b000401f8021062602ba01fc001004202bc00f809d007e056c36880450176057a022c001003e027400d816d00fe12dc17c813f03a205fc12f88d311aa452440090cf029100fe000801f013a006c0b6807f096e0bec0118021015e14dc0d487630b7200fc2f581471b7a011446a83990a7900fe0008021015e16e400f801b02da01fc0d48023007e051ca738045800202746de88d3229204a41ce910502bd00fe000801f003605b403f87630352183404e84b705f6008c01080af056e05049be85a71b7a2354867803f089a0e740af40238002007c04e82d302be0aa41358243044a16c401080af0a6e17ac2f1806d00c616e41ba815a8043000400f809d05fa022c3dd8645004248dc0af40218002007c04e801b02da0bf404587b722921eec322808701da14dc011824d05a654f40a3819f02963ef4126866709da42c48a0807f04fe0bca00fc0490002007c3dd80450042023c057403b8cce034428c8634803f000401d815f0092042400f404980020084057803b02be008c16582b702820bc4182807f289e093488a8b6b2a3e468c02483d7065a446c153844f0d0a4462024c001004202bc01d815f049a008c0a0830500fe2dac15b951f23460b2c09a804900f5007e000803b02be191401080af0d6a1d6402288eb0d9a007c6068794803f000436686450076057c165828f000200ec0af831500460b2c15b8141289e093488a805708262dac196872523460f5c00f810b1f35015e165944f06120cbc333911b0d6212543669118808b000401080af033e011201dc03b0002008405787bb237d00ee01d8001004202bc022819f2baa16c402b85ea8077000402c8021015e01140cf830305321edc8a4854701a20adc0a0814702ca057401d807f0616094411683d680b3000401080af0cda0c0c9258001004202bc022819f0002008405783032baa16c40ad86450cda03f202bc001004202bc024c51901a10086000804902be008403f81a514da056a010c0010092057c010804506324e540c1815b08da097a024c00101ba008416581391f060c5c0ad8189009214645738444809300047c181890272056c06e8317008a01240dc85b904be47f40bb88610cce48aa024c0010272056c03f87631f0603741658045041607840e54045800246dc0b6403d8002031403a9131083200b40f4403988122b02014c1a30316091200ec2fd03b50036006801d00520004786829701a65002014c001003a2394890815a803b00040f9800d1d1a23ec730400d803a003401c8a990052206401cc0010052056ca0d8ea90a6a0b4c022808a805300a401e8a990da200a401e90f90a6a0c7c19b80391d9a022c3dd8645212e))) (q (q (ReplayFast.packedGroup 6 0x4d7c00980610fd60a7202fd04b0093012c0178035007e017c03f868d01be066c04487b71fee012402c85cf229216e48fe80ff017101260d580490b72209a02fc04b006a00fc02f804b006a00fc228802e806b012c003402f809600bc003803e805f00bc025803500bf058c011403589ba00d2017c03509ba012c0d580490c9e1edc7fb87ad0f66219c02e803500be0fa40338059028e00bc2f385eb0b86047a033c1ab0096012402e83e90145017e2d881ab0096012402e8111104e3b3c02c40358096017c01a810880bf012c0338163007d00d602580710ade019c01f800d006a01bc02f82fd0da2193c3dd87b30c8a219c358866700d215140358073008a031a039c51d03d646aca28406b8a6201c2034cbd700e100d6025803480cf49fc03840618256042a026c7b71fee1ecc0408567224a209a025c04b008e013202dc18507ad013602581f726a615dc06b956f2806016caf984a5009a190202dc0d703ee4d4c309857706d501362ef84888097457403a401581ea005407840418dae0082018c021008200c4721957301c900c6020802101ca00c4aac8e668063012c0188e6e8097008402080e50ae21e9a020c531004100c604c802101ca15c4298914d0dae151c17e86d10062199c33686a11cca0aa47f583bf063e50dc734403180421b4417e86d7013202243dd864515164b2435b86151cd21d6430d804d00b500760f480a9006203640668e731c8a0bf400e8e7b0da242b43ac86d7009500c60188e45003a39ec0f4934f015100c60f480a9226240047398e7100622f840208e7a806302a48988e7303d200c409280851cea018473d85f31b7a233c978806680c302a48988e7303d21b448008e710c121464aca40318ab215c41008a9d00620b94061404b8aae17ecaf485191a0900760f4801d1ce61b7403080d0803b02a40f48081035a007417e808f0f66012c033d5551ced012e3b18e750da207a497886d7009501860f485192bd207a428c95151cf6020467380a919c6151c2cb80d91ce60bf4368864f215a42ac3dd87b31cea191491b8e7100964bc473b8575279e306434085d50bb20c1a025c7590c2218640268bc2808f01a45eb806900c214c42a3804707920ef41ca83930096331403c4061867a0ce2025c0691fea14c42ac85450e020f24341936b0b9e502c7d1404780d215bc1e491171c4214cc2c78c1100ce01848514025a096009419c80fb25fa14c407e921f229a151428e8091008b529c2e78fde804b15bc2bb801b0092001c01f80810ae60164012809325ce1ecc3db92f11fee183c41340258ade15dc003803f0ae6006c02480590a3a058c01186d105fa4dec30d90ac802b239400d4007a4fe011c0228049010e005401180070c1a16e4025807f2212037c01281bf012604b40a79501195e016409087cb0a3204d47d595a8804b49fc0038045008e023400a80230b72012c03f910901be0c6c01294710a8e0934926910d050e0ff4333853a80971b44024896d035e33b428e84150fde01642f980df2b923ff40c78092800f49fc023808d00e2156ca838006802b49fc0258071008a0124023808d00d6043c049814f03460c5c01282cd002a485c9608058802b005424f87e880d749fc0258071008e023418b8025008a012403594410126037c0bb812d0c8e199c02c8519015901ae93f804b00e2037c0cb85f301fe011c046831700fe1d8c2dc80a10696101a025d27f00e5011e93f80470046012c06f806b00e201ce2ad91a7000d01ae33685b9034a05dc03f80b70125012e93f80470046012c03881a5084d012e2ad8c5b000f001c0494047808249fc023809300e2156c025807f044a16c4294404ba4fe011c049804b00e1011e93f820b008201c42ad8006808b51ac00d403f80e6011401f80a506f201ac08980bd01f2068c01f80a500ca011201fc047019202f407c851d027a02fc0768607008a15bc2408047019214740678073007e027ca2895810cea170c31e863f094e0a3403c40bf808e032428e80cf0ace02f407c8045010a17cc0b592f110d2216ca2886d7046101ae02380c90ace02f407c804525fa0294017851d00d60f84076406b808a15bc02380c90ace02f407c93450b8602fa023c5cf008a46ec05285270ada144401380470bc617a42d881472451011e022856d017a00fc04f85191c4202942e78511008e1b5c8a6940127ce17a42a285b107ba18fc035877f299e4dac6d881270cce56f2067c531008902860cb835a8107197408c4073814201140399121014901ce02280730192020c298851d005e19b47f0813110b60aa443394510cea01e2050c0a1010619b417b86d1017a479c07c40bd89ba0112039c0450dae03a403985270ada00fc04f80bd019e165c8a680ef0a8e3ffc08b879522ca0db41b18f8d09420baa039c0450a4e01cc07c80830a120104050407380e600fc1f4407381d201cc02240e9810601142b691210142011411285b9085e03e205fc5b9240501ae01f809f0a3a37ec064405b97861a9c1b3404d88361e54660846708c631d464e82f7118500a617e808f0f7619145618794801317747ac40078052006c0388049029e0134004804501e2067ca19808900b21eec3db8803229214ac129800700fe0bfc1ce806b04d24942003c0890f6e45243d98081003601240de8a65150657140b383f90cda) (ReplayFast.packedGroup 6 0x35424c400d805a0002005cfad000100260168496800f44c40004003a0be00060008009003e000c0008535000e002c9ff80eb00c9002e0018189035a4fc401f400989ba000e00d8001801200140008003000e00fc03885fb0026017408880d11562146402c82530ae6173ca31848100ee491c33e809a801300140018007007e008c17e864f0f7619147de92370026024ca19803300b213b490b802724a5000e023856f00260004002927f007e000c29886db016a43c486480951562031c84887bb0c8a002a001d27f00262bb2000c0030002001c01f8013001200740538093059a014a004c0070002004c0048aed00450026003803f25ce1eec32280130012023400a82cd17aa01fc01d80b080130014003803f25ce1eec3228009015602ec55880d100f614640054009859a379c0039531007d000e0038abd007d0006003803f0c9e1eec32292370da2001c01f82fd0c9e1eec32286b111c242ac00186690001000e01f833d0c1a1cb4397811b015e1b0c009831f01de01b40d395b1061e4cfa000c007067a00fc00282fd0da242ac32787bb0f663eac0009097005e1ee43f987b7215a43dc04080190bde4bc4006835906ae0ac41918003020200243cb802b00521fea004c005000e00fc36882fd215a193c3db90f70f721fcc3dd9097005e0cf485587b31f56000400c80810bde4bc4006835905620d5c1918003049220f400440039fee02040d38003001e041c2d081050ffa1f9c086948f09e1003e2f7879b049220b40a6821f0b6604cc2d240038bde000c015804f0776088c30d85a4801b001c01f80050c9e1ecc00c80810bde4bc419e82fd0da242ac3dd8fab0002425c01787b70f5a43dc01281a7096212e4006834500221e7c0078031000617bc1dd8020806317bc04080550f2e08742d093f2801b0bf4368864f0f76425c01786450d62238485687b301020d542d988ed00a200e400688c7119a1e7c01888348073245448b879f0ffa00c60828796804b001c01f80810c9e1ecc00c85ef25e20bf436887bb212e191435888e1004a120c24383550d86509c01488c6805f0c841558354804b0064012802990720022012c6d1000e00fc00290ab0c9e1ecc04085ef25e20bf43dd86450d621edc3d688e1212e42b487b8915118e214444d800d097a0ed41a283e500aa000c2e480218b66169200cc007067a00fc00282fd0da242ac32787bb0f663eac00086450d621ee43f987b70f5a238484b90ad0eb61d7c4268897116a245c41d88cb001a0c8c1908679001202040d3801106b20ac43fd814d005604bc10f4011868a0042004c007007e1b44855801900120076009807c8033004c04b401189721fec007c14d29110036368849306ae0d542b3815280131b44003803f05fa42b43ad90ab067a0c3c009803f0c1a03bc00481c904ea29e2004c169082200e2000c03f071654dc02b80630002004c187841101de2b02002c021004a003400284dd1ca10016012800d007e004c010856f2aaa001429894010dae4534abd85450022055a002c00d004a008402085b1007e00147248cd119aa15bc1128e47001e390c303848116c63d6400480450efa176c146869f0106116a007c025001a004c00e8021007e55547268567010a17cc97888870f9622ac3f18404801b001400682fd0026007401080fd2aaa3a24040856f21221ecc97885ed001e004610294e8801f003417e800501fa00841818e7d05e233dc13881150a620934007801102ea0b4403c4011849a010c1608337054d003e009801d001a0bf400290910f663eac67b8021060639f4138811501fa5554178856f001e0f041e682a306a245c488d80190061003e126868302ea1974007400d804214c4009801d004215bc00280250dae1e9c9ff858f01de1514864808b001a1eec3d987b711c2219c7fb802904e23eb40228e8902aa159c6e9803104022d8c7ac802f0eee170c33a80108053008404587b71fee15bc3d3800d23d2004c00e80210ade1b5c2c7854502aa009400293ff01de01147d680470f4e00340d38667153e00f401440458ade081c3bf8642807b0f041fa8c10805f1a5c03c866700b613d41fc89048023159c28393230d9500160128013003a00bc01f8005018a034428c92e70f76191400880c10ec6070c11b8667020602ca008c02f00260074012803f000a031401080d10a324b9c3db8ff70f663eac2b793d90a8e0044a9680b2802329c4a0883fd223a00c2002c021004a00bc002803e801715bc9ec85450db6545400982dd11823e8c093800b002100be0178021006b03647fa402f8db60082012d27f0079004e025801300be0114048804908aa00fc01a80e7005e16e401280da808b004c02f804b00924bf407e803501ce00bc28e8045007e10f419840458026017c025804925fa03f428e802f006a039c2dc81ce806b00bc02f804b00260124022803f0b7200d48ed87b71fee4bf4ae480fd104e024201ac04b008a00fc02f868d0229004e0258013008a00d401f404580921564071820e806b004c17e8049005e012c36890ab25fa1b5c82b81ad213e1d640c980c10a3a572404e40138092012c009803525fa039201ac049009600bc01a803f0c9e1eec32286d717ae151429880cb01ba15bc9b2804d008a0382009c02f0be6012c10580ff006a00fc32782fd18a621743db848b2292)) (q (ReplayFast.packedGroup 3 0x439a013d57b001d009622d800e8047006c1464021aace003a00fc6d7001d0076298800e8037011c007401182462c62004c0190a62011c00886ff053d00160048004800f001c0aa40118bd61a841fc86970bc604ec7ce400d800e45342a280010a621b5c00880130efa1e2c08b8769007a003200cc4dd001d0056a00800e8003011400040038006095a008d5550001003e000800300e9003600184e48013034c00040078aee0002001c01300023eb40008007092e000c043800c800f000401a86db0002000c04380d10a3248e400480008007000c00380350001001e36d8003800e00040018013006e085a001c0010006) (ReplayFast.packedGroup 2 0x2a0014009800b003a007c01085452192003400380010006008c00b8025182219741e08b190035000e0108545000200740038015003e004c0058009086e0064013800300210026004800e800b0014007400d801a003a000c001001d005e00b800e8037006c08c40198032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45563 : (runProg 6 (evenMask 217) (s45563,get4 s45563 0) p45563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h47 h54 h55 h74 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s45563 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u111 Z765 111),Z4480,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1457,(R Z5320 u112 112),Z1457,Z1457⟩,⟨(R u101 Z2311 101),Z6458,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z929,(R Z4757 u8 8),Z929,Z929⟩,⟨(R u27 Z1554 27),(R Z5507 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2630 116),Z6797,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3864,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u54 Z1113 54),(R Z4855 u8 8),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1787 u33 33),Z5993,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u121 Z2943 121),Z7086,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4172,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1251,Z5100,Z1251,Z1251⟩,⟨(R (R Z2033 u8 8) u38 38),Z6148,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u111 Z3253 111),Z7661,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z799 u8 8),(R Z4564 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1503,Z5354,Z1503,Z1503⟩,⟨Z2348,Z6503,Z2348,Z2348⟩⟩,⟨⟨(R Z295 u69 69),Z3724,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z977 91),(R (R Z4777 u8 8) u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),(R Z5656 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6889,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3922,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u55 Z1155 55),(R (R Z4883 u8 8) u112 112),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u34 Z1831 34),Z6041,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u121 Z2979 121),Z7298,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4240,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1344,Z5134,Z1344,Z1344⟩,⟨(R u57 Z2074 57),Z6262,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z829 u112 112),Z4644,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1520,Z5406,Z1520,Z1520⟩,⟨(R (R u111 Z2431 111) u112 112),Z6713,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3769,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u116 Z1019 116),(R Z4801 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1631 u64 64),(R (R Z5847 u112 112) u124 124),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6938,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4032 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1203,Z4925,Z1203,Z1203⟩,⟨(R u101 Z1889 101),Z6069,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z3106 57),Z7364,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z712,Z4320,Z712,Z712⟩,⟨(R u91 Z1380 91),(R Z5173 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6313,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3384⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,⟨Z894,(R Z4724 u124 124),Z894,Z894⟩,⟨Z1537,Z5452,Z1537,Z1537⟩,⟨(R u121 Z2525 121),Z6742,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z393,Z3824,Z393,Z393⟩,⟨(R u85 Z1073 85),(R Z4828 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u128 Z1651 128),Z5969,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u57 Z2919 57),Z7010,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4108,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1232,Z5076,Z1232,Z1232⟩,⟨(R u37 Z1959 37),Z6115,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u54 Z3176 54),Z7462,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4396 u112 112),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1398 27),Z5196,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),Z6366,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3510,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨Z771,Z4500,Z771,Z771⟩,⟨(R Z1472 u21 21),Z5326,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2320 101),Z6462,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3689,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z933,(R (R Z4761 u8 8) u112 112),Z933,Z933⟩,⟨(R u27 Z1564 27),Z5549,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2679 116),Z6820,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1122 85),(R (R Z4861 u8 8) u112 112),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1799,Z5997,Z1799,Z1799⟩,⟨(R u57 Z2947 57),Z7109,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5109,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2044,Z6236,Z2044,Z2044⟩,⟨(R u128 Z3305 128),Z7770,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z806,(R Z4580 u124 124),Z806,Z806⟩,⟨Z1507,Z5361,Z1507,Z1507⟩,⟨(R Z2355 u38 38),Z6569,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨Z989,(R Z4782 u8 8),Z989,Z989⟩,⟨Z1603,Z5694,Z1603,Z1603⟩,⟨(R u54 Z2766 54),Z6895,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z3984 u8 8),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u55 Z1168 55),(R (R Z4891 u8 8) u124 124),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1851,Z6045,Z1851,Z1851⟩,⟨(R Z2998 u124 124),Z7309,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z687,Z4256,Z687,Z687⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u121 Z2096 121),Z6272,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z852 u21 21),(R (R Z4664 u112 112) u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1524,Z5431,Z1524,Z1524⟩,⟨Z2450,Z6719,Z2450,Z2450⟩⟩,⟨⟨Z381,Z3787,Z381,Z381⟩,⟨Z1026,(R Z4807 u8 8),Z1026,Z1026⟩,⟨(R u128 Z1636 128),(R Z5861 u124 124),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u55 Z2831 55),Z6950,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u10 Z566 10),(R Z4048 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1210,Z4953,Z1210,Z1210⟩,⟨(R u101 Z1894 101),Z6077,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z3118 57),Z7402,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4336,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1384 91),(R Z5177 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6317,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3390⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,⟨(R Z904 u2 2),(R Z4735 u8 8),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1541,Z5465,Z1541,Z1541⟩,⟨(R u54 (R u34 Z2547 34) 54),Z6768,(R u54 (R u34 Z2547 34) 54),(R u54 (R u34 Z2547 34) 54)⟩⟩,⟨⟨Z397,Z3835,Z397,Z397⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4836 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5973,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2930 121),Z7057,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,⟨Z1237,Z5082,Z1237,Z1237⟩,⟨(R u37 Z1971 37),Z6125,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u128 Z3188 128),Z7506,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z751,Z4424,Z751,Z751⟩,⟨(R u27 Z1402 27),Z5216,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6370,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z781,Z4520,Z781,Z781⟩,⟨(R u85 Z1481 85),Z5338,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩⟩,⟨⟨Z284,Z3696,Z284,Z284⟩,⟨(R u27 Z938 27),(R Z4766 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2686 116),Z6831,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u10 Z460 10),Z3880,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1127 85),(R (R Z4869 u8 8) u112 112),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1813,Z6005,Z1813,Z1813⟩,⟨(R u57 Z2951 57),Z7120,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z675,Z4204,Z675,Z675⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5114,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2059 u112 112),Z6245,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z814,Z4600,Z814,Z814⟩,⟨Z1511,(R Z5370 u124 124),Z1511,Z1511⟩,⟨(R Z2378 u112 112),Z6577,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R Z324 u8 8),Z3746,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1006,(R Z4787 u8 8),Z1006,Z1006⟩,⟨Z1614,(R Z5770 u112 112),Z1614,Z1614⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z6921,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4000 u8 8),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u85 Z1177 85),(R (R Z4901 u8 8) u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6054,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7332,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z691,Z4272,Z691,Z691⟩,⟨(R u27 Z1363 27),Z5146,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z6296,Z2117,Z2117⟩,Z3359⟩⟩,⟨⟨⟨Z151,Z3615,Z151,Z151⟩,⟨(R u85 (R u65 Z868 65) 85),Z4680,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1528,(R Z5440 u124 124),Z1528,Z1528⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6725,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z385,Z3811,Z385,Z385⟩,⟨(R u116 Z1030 116),(R Z4813 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1643,Z5954,Z1643,Z1643⟩,⟨(R u55 (R u54 Z2863 54) 55),Z6973,(R u55 (R u54 Z2863 54) 55),(R u55 (R u54 Z2863 54) 55)⟩⟩,⟨⟨(R u10 Z577 10),Z4068,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1219,Z4991,Z1219,Z1219⟩,⟨(R u101 Z1899 101),Z6106,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3138 121),Z7425,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4356,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1389 91),Z5181,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6325,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3417⟩⟩,⟨⟨⟨Z186,Z3652,Z186,Z186⟩,⟨Z911,(R Z4740 u8 8),Z911,Z911⟩,⟨Z1545,Z5475,Z1545,Z1545⟩,⟨(R u116 Z2582 116),Z6779,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z401,Z3841,Z401,Z401⟩,⟨Z1095,(R Z4843 u8 8),Z1095,Z1095⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z5981,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u121 Z2934 121),Z7068,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z634,Z4140,Z634,Z634⟩,⟨Z1241,Z5088,Z1241,Z1241⟩,⟨(R u101 Z1988 101),Z6134,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u128 Z3200 128),Z7531,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z755,(R Z4444 u112 112),Z755,Z755⟩,⟨(R u91 Z1422 91),Z5264,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),Z6378,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z790,Z4540,Z790,Z790⟩,⟨Z1496,(R Z5349 u124 124),Z1496,Z1496⟩,⟨Z2339,Z6498,Z2339,Z2339⟩⟩,⟨⟨Z289,Z3716,Z289,Z289⟩,⟨(R u27 Z951 27),(R Z4770 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1585 91),Z5613,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6857,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u10 Z471 10),Z3885,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1135,(R Z4874 u8 8),Z1135,Z1135⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u57 Z2955 57),Z7146,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,Z4220,Z679,Z679⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R Z2063 u112 112),Z6250,(R Z2063 u112 112),(R Z2063 u112 112)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z825 u112 112),Z4620,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1516,(R Z5383 u112 112),Z1516,Z1516⟩,⟨(R u111 Z2425 111),Z6605,(R u111 Z2425 111),(R u111 Z2425 111)⟩⟩,⟨⟨Z334,Z3760,Z334,Z334⟩,⟨(R Z1014 u52 52),(R Z4795 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1623,(R Z5804 u124 124),Z1623,Z1623⟩,⟨(R u55 Z2811 55),Z6932,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4016 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),Z4909,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1879 37),Z6065,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7344,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,Z4300,Z705,Z705⟩,⟨(R u27 Z1372 27),(R Z5162 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u34 (R u10 Z2135 10) 34),Z6304,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3620,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z885,(R Z4700 u124 124),Z885,Z885⟩,⟨Z1532,Z5445,Z1532,Z1532⟩,⟨(R u57 Z2503 57),Z6736,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z389,Z3817,Z389,Z389⟩,⟨(R u116 Z1034 116),(R (R Z4823 u8 8) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u128 Z1647 128),Z5960,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z6984,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,⟨(R Z1227 u8 8),Z5069,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1935 101),Z6111,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z3158,Z7436,Z3158,Z3158⟩⟩,⟨⟨Z729,Z4376,Z729,Z729⟩,⟨Z1394,(R Z5191 u124 124),Z1394,Z1394⟩,⟨(R u111 Z2214 111),Z6356,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3437⟩⟩,⟨⟨⟨Z190,Z3658,Z190,Z190⟩,⟨Z922,(R Z4753 u8 8),Z922,Z922⟩,⟨Z1549,(R Z5496 u124 124),Z1549,Z1549⟩,⟨(R u55 Z2613 55),Z6785,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z405,Z3860,Z405,Z405⟩,⟨Z1109,(R Z4847 u8 8),Z1109,Z1109⟩,⟨Z1771,Z5985,Z1771,Z1771⟩,⟨(R u121 Z2939 121),Z7074,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,Z4156,Z643,Z643⟩,⟨Z1247,(R Z5095 u112 112),Z1247,Z1247⟩,⟨Z2011,Z6138,Z2011,Z2011⟩,⟨(R u55 Z3226 55),Z7635,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u111 Z760 111),Z4464,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1428 91),Z5313,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2299 u47 47),Z6450,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z766 111),Z4484,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1468 u21 21),Z5321,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6459,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z930,(R Z4758 u8 8),Z930,Z930⟩,⟨(R u27 Z1558 27),Z5515,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u119 119),Z6798,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z3866,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u54 Z1114 54),(R (R Z4856 u8 8) u124 124),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1788 u33 33),Z5994,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u121 Z2944 121),Z7087,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4173,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1252,Z5101,Z1252,Z1252⟩,⟨(R (R Z2034 u8 8) u38 38),Z6233,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u128 Z3292 128),Z7697,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z803 u8 8),Z4568,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1504,(R Z5356 u112 112),Z1504,Z1504⟩,⟨(R Z2351 u38 38),Z6504,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z296 u69 69),Z3733,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z980 91),(R Z4778 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z5657,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6890,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3934,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u55 Z1157 55),(R (R Z4885 u8 8) u112 112),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6042,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2980 121),Z7299,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4244 u124 124),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1348,(R Z5135 u124 124),Z1348,Z1348⟩,⟨(R u57 Z2076 57),Z6263,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z830,(R Z4652 u112 112),Z830,Z830⟩,⟨Z1521,(R Z5415 u124 124),Z1521,Z1521⟩,⟨(R (R u111 Z2432 111) u112 112),Z6715,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3774,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1021,(R Z4802 u8 8),Z1021,Z1021⟩,⟨(R Z1632 u64 64),(R (R Z5850 u112 112) u124 124),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z6940,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4036 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1205,Z4927,Z1205,Z1205⟩,⟨(R u101 Z1890 101),Z6070,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z3111 57),Z7371,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z713,Z4324,Z713,Z713⟩,⟨(R u91 Z1381 91),(R Z5174 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z6314,Z2170,Z2170⟩,Z3385⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z896,(R Z4728 u124 124),Z896,Z896⟩,⟨Z1538,Z5453,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z6764,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z394,Z3825,Z394,Z394⟩,⟨(R u85 Z1077 85),(R (R Z4831 u8 8) u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u128 Z1652 128),Z5970,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u57 Z2923 57),Z7053,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4112 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1233,Z5077,Z1233,Z1233⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6116,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u54 Z3178 54),Z7501,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨(R Z748 u47 47),Z4400,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u27 Z1399 27),Z5199,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6367,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R Z4504 u124 124),Z777,Z777⟩,⟨(R Z1473 u21 21),Z5327,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2322 101),Z6463,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3690,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z934,(R Z4762 u8 8),Z934,Z934⟩,⟨(R u27 Z1565 27),Z5557,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2680 116),Z6821,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1123 85),(R Z4862 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1800,Z5998,Z1800,Z1800⟩,⟨(R u57 Z2948 57),Z7110,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4188,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2050,Z6237,Z2050,Z2050⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z808,Z4584,Z808,Z808⟩,⟨Z1508,Z5362,Z1508,Z1508⟩,⟨Z2374,Z6570,Z2374,Z2374⟩⟩,⟨⟨Z317,Z3742,Z317,Z317⟩,⟨Z995,(R Z4784 u8 8),Z995,Z995⟩,⟨Z1606,(R Z5695 u124 124),Z1606,Z1606⟩,⟨(R u54 Z2768 54),Z6917,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3988 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1169 u21 21),(R Z4892 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6046,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7311,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4260,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1356 u74 74),Z5139,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u121 Z2100 121),Z6293,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3604,Z139,Z139⟩,⟨(R u65 Z859 65),(R Z4668 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1525,Z5432,Z1525,Z1525⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6720,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z382,Z3789,Z382,Z382⟩,⟨Z1027,(R Z4809 u8 8),Z1027,Z1027⟩,⟨Z1640,Z5907,Z1640,Z1640⟩,⟨(R u55 (R Z2832 u53 53) 55),Z6951,(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨(R u10 Z567 10),Z4052,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1212,Z4954,Z1212,Z1212⟩,⟨(R u101 Z1895 101),Z6078,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z3124 57),Z7403,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4344 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1385 91),Z5178,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6318,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3412⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,⟨(R Z906 u2 2),(R Z4736 u8 8),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1542,(R Z5466 u112 112),Z1542,Z1542⟩,⟨(R u54 (R u34 Z2558 34) 54),Z6770,(R u54 (R u34 Z2558 34) 54),(R u54 (R u34 Z2558 34) 54)⟩⟩,⟨⟨Z398,Z3837,Z398,Z398⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4838 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5974,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2931 121),Z7059,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,⟨Z1238,(R Z5085 u124 124),Z1238,Z1238⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6126,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨Z3194,Z7513,Z3194,Z3194⟩⟩,⟨⟨Z752,Z4428,Z752,Z752⟩,⟨(R u27 Z1403 27),Z5218,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6371,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R Z4528 u112 112),Z783,Z783⟩,⟨(R u85 Z1482 85),Z5340,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2333,Z6471,Z2333,Z2333⟩⟩,⟨⟨Z285,Z3697,Z285,Z285⟩,⟨(R u27 Z941 27),(R Z4767 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1572 27),(R Z5591 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2689 116),Z6833,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3881,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1129 85),(R Z4870 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨(R u57 Z2952 57),Z7122,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4208,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2060,Z6246,Z2060,Z2060⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z815,Z4608,Z815,Z815⟩,⟨Z1512,Z5371,Z1512,Z1512⟩,⟨(R Z2379 u112 112),Z6578,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z326,Z3749,Z326,Z326⟩,⟨(R Z1011 u52 52),(R Z4788 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1617,Z5784,Z1617,Z1617⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z6923,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4004 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1180,(R Z4903 u8 8),Z1180,Z1180⟩,⟨(R u108 Z1862 108),Z6055,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7334,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z699,Z4276,Z699,Z699⟩,⟨(R u27 Z1364 27),Z5153,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u34 Z2122 34),Z6301,(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3372⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4684 u124 124),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1529,Z5441,Z1529,Z1529⟩,⟨(R (R Z2461 u44 44) u64 64),Z6732,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z386,Z3813,Z386,Z386⟩,⟨(R u116 Z1031 116),(R Z4814 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1644,Z5955,Z1644,Z1644⟩,⟨(R u55 Z2869 55),Z6974,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u10 Z579 10),Z4072,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1223,(R Z5014 u112 112),Z1223,Z1223⟩,⟨(R u101 Z1901 101),Z6108,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3144 121),Z7426,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4360 u124 124),Z724,Z724⟩,⟨(R u91 Z1390 91),Z5182,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2205 108),Z6326,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3418⟩⟩,⟨⟨⟨Z187,Z3653,Z187,Z187⟩,⟨Z914,(R Z4749 u8 8),Z914,Z914⟩,⟨Z1546,Z5479,Z1546,Z1546⟩,⟨(R (R Z2592 u98 98) u118 118),Z6781,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨Z402,Z3854,Z402,Z402⟩,⟨Z1106,(R Z4844 u8 8),Z1106,Z1106⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),Z5982,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩,⟨(R u121 Z2935 121),Z7070,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z639,Z4144,Z639,Z639⟩,⟨Z1243,Z5089,Z1243,Z1243⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6135,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨Z3203,Z7533,Z3203,Z3203⟩⟩,⟨⟨(R u111 Z757 111),Z4448,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1423 91),(R Z5282 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z6379,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z793,(R Z4544 u124 124),Z793,Z793⟩,⟨Z1500,Z5350,Z1500,Z1500⟩,⟨Z2341,Z6500,Z2341,Z2341⟩⟩,⟨⟨Z290,Z3718,Z290,Z290⟩,⟨(R u27 Z954 27),(R Z4771 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),(R Z5618 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2696 116),Z6885,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3886,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1138,(R (R Z4876 u8 8) u112 112),Z1138,Z1138⟩,⟨(R u34 Z1819 34),Z6032,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u57 Z2956 57),Z7293,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,(R Z4228 u112 112),Z680,Z680⟩,⟨(R u10 Z1319 10),Z5129,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2064,Z6257,Z2064,Z2064⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z826 u112 112),(R Z4624 u112 112),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1517,Z5388,Z1517,Z1517⟩,⟨(R u111 Z2427 111),Z6606,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z336,Z3762,Z336,Z336⟩,⟨(R Z1015 u52 52),(R (R Z4796 u8 8) u124 124),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1628 u64 64),Z5805,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u55 Z2813 55),Z6934,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4020 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1199 u119 119),Z4911,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1881 37),Z6066,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7345,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z706,(R Z4304 u124 124),Z706,Z706⟩,⟨(R u27 Z1377 27),Z5163,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u34 (R u10 Z2137 10) 34),Z6305,(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,Z3378⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3632,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z887,Z4704,Z887,Z887⟩,⟨Z1533,(R Z5447 u112 112),Z1533,Z1533⟩,⟨(R (R Z2511 u33 33) u53 53),Z6737,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨Z390,Z3818,Z390,Z390⟩,⟨(R u116 Z1035 116),(R Z4824 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u128 Z1648 128),Z5965,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2904 116),Z6986,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z598 108),Z4088,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1228,Z5072,Z1228,Z1228⟩,⟨(R u101 Z1940 101),Z6112,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u54 Z3166 54),Z7438,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z732,Z4380,Z732,Z732⟩,⟨(R u27 Z1395 27),Z5192,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2251 108),Z6358,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3439⟩⟩,⟨⟨⟨Z191,Z3660,Z191,Z191⟩,⟨Z924,(R Z4754 u8 8),Z924,Z924⟩,⟨Z1550,Z5497,Z1550,Z1550⟩,⟨(R Z2618 u52 52),Z6787,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u54 Z1110 54),(R Z4849 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨(R u121 Z2940 121),Z7076,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,(R Z4164 u112 112),Z645,Z645⟩,⟨Z1248,Z5096,Z1248,Z1248⟩,⟨Z2016,Z6139,Z2016,Z2016⟩,⟨(R (R Z3234 u47 47) u64 64),Z7637,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨(R Z1446 u124 124),Z5314,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6451,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z768 111),(R Z4488 u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R Z1469 u21 21),(R Z5324 u124 124),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6460,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3668,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z931,(R Z4759 u8 8),Z931,Z931⟩,⟨(R u27 Z1559 27),Z5526,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),Z6800,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u54 Z1115 54),(R Z4857 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1789 u33 33),Z5995,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u121 Z2945 121),Z7089,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4176,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1253,Z5103,Z1253,Z1253⟩,⟨(R (R Z2035 u8 8) u38 38),Z6234,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u128 Z3294 128),Z7699,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z804,Z4572,Z804,Z804⟩,⟨Z1505,Z5357,Z1505,Z1505⟩,⟨(R Z2353 u38 38),Z6510,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R Z297 u69 69),Z3735,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z982 91),(R Z4780 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),(R Z5677 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6892,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z3976 u8 8),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u55 Z1158 55),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u108 Z1849 108),Z6043,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2981 121),Z7301,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z685,Z4248,Z685,Z685⟩,⟨Z1351,Z5136,Z1351,Z1351⟩,⟨(R Z2086 u33 33),Z6264,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u1 Z833 1),(R Z4656 u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1522,(R Z5416 u124 124),Z1522,Z1522⟩,⟨(R (R u111 Z2433 111) u112 112),Z6716,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3784,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u116 Z1022 116),(R Z4803 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1634,Z5858,Z1634,Z1634⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6947,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z560,(R (R Z4040 u8 8) u124 124),Z560,Z560⟩,⟨Z1206,Z4933,Z1206,Z1206⟩,⟨(R u101 Z1891 101),Z6071,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z3112 57),Z7399,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,Z4328,Z717,Z717⟩,⟨(R u91 Z1382 91),(R (R Z5175 u112 112) u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2185,Z6315,Z2185,Z2185⟩,Z3386⟩⟩,⟨⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z898,(R Z4733 u8 8),Z898,Z898⟩,⟨Z1539,(R Z5457 u112 112),Z1539,Z1539⟩,⟨Z2537,Z6765,Z2537,Z2537⟩⟩,⟨⟨Z395,Z3830,Z395,Z395⟩,⟨(R u85 Z1083 85),(R Z4832 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1653,Z5971,Z1653,Z1653⟩,⟨(R u57 Z2925 57),Z7054,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1234,Z5079,Z1234,Z1234⟩,⟨(R u37 Z1962 37),Z6122,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z3181 u64 64),Z7503,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z749 u47 47),(R Z4412 u124 124),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1400 27),Z5202,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6368,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,Z4508,Z778,Z778⟩,⟨(R u85 Z1475 85),Z5328,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3691,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z935,(R Z4764 u8 8),Z935,Z935⟩,⟨(R u27 Z1566 27),(R Z5570 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2683 116),Z6823,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1124 85),(R Z4864 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1811,Z5999,Z1811,Z1811⟩,⟨(R u57 Z2949 57),Z7112,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z673,Z4196,Z673,Z673⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5112 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2056,Z6238,Z2056,Z2056⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z809,Z4588,Z809,Z809⟩,⟨Z1509,Z5364,Z1509,Z1509⟩,⟨(R Z2376 u112 112),Z6571,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨(R Z322 u8 8),Z3743,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1001,(R Z4785 u8 8),Z1001,Z1001⟩,⟨Z1608,Z5713,Z1608,Z1608⟩,⟨(R u54 Z2771 54),Z6918,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3992 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1175 85),(R (R Z4898 u8 8) u124 124),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z1853 108),Z6047,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7312,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4264,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1357 u74 74),(R Z5141 u112 112),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u121 Z2106 121),Z6294,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4672 u112 112),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1526,(R Z5436 u112 112),Z1526,Z1526⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6722,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z383,Z3792,Z383,Z383⟩,⟨(R u116 Z1028 116),(R (R Z4810 u8 8) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1641 128),Z5923,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2859,Z6953,Z2859,Z2859⟩⟩,⟨⟨Z570,Z4056,Z570,Z570⟩,⟨Z1214,Z4960,Z1214,Z1214⟩,⟨(R u101 Z1896 101),Z6080,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z3132 121),Z7405,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z721,Z4348,Z721,Z721⟩,⟨(R u91 Z1387 91),Z5179,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z6319,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3413⟩⟩,⟨⟨⟨Z184,Z3649,Z184,Z184⟩,⟨(R Z908 u2 2),(R Z4738 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1543,Z5471,Z1543,Z1543⟩,⟨(R u54 (R u34 Z2560 34) 54),Z6771,(R u54 (R u34 Z2560 34) 54),(R u54 (R u34 Z2560 34) 54)⟩⟩,⟨⟨Z399,Z3839,Z399,Z399⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4840 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u34 Z1726 34),Z5975,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u121 Z2932 121),Z7060,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,⟨Z1239,Z5086,Z1239,Z1239⟩,⟨(R u101 Z1985 101),Z6127,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u128 Z3196 128),Z7514,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z753,Z4432,Z753,Z753⟩,⟨(R u27 Z1404 27),Z5235,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z6372,Z2276,Z2276⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,Z4532,Z784,Z784⟩,⟨(R u85 Z1487 85),Z5341,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2335,Z6472,Z2335,Z2335⟩⟩,⟨⟨Z287,Z3699,Z287,Z287⟩,⟨(R u27 Z945 27),(R Z4768 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1580 91),(R Z5601 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2692 116),Z6848,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3882,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1132,(R Z4872 u8 8),Z1132,Z1132⟩,⟨Z1815,Z6007,Z1815,Z1815⟩,⟨(R u57 Z2953 57),Z7137,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4212,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2061 u112 112),Z6247,(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z817,(R Z4612 u124 124),Z817,Z817⟩,⟨Z1513,Z5372,Z1513,Z1513⟩,⟨Z2380,Z6579,Z2380,Z2380⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨(R Z1012 u52 52),(R Z4789 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1618,(R Z5786 u124 124),Z1618,Z1618⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z6924,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1182,Z4904,Z1182,Z1182⟩,⟨(R u116 Z1863 116),Z6056,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7335,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z700,Z4280,Z700,Z700⟩,⟨(R u27 Z1365 27),(R Z5158 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u34 (R u10 Z2126 10) 34),Z6302,(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3618,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z883,Z4688,Z883,Z883⟩,⟨Z1530,Z5442,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6733,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z387,Z3814,Z387,Z387⟩,⟨Z1032,(R Z4816 u8 8),Z1032,Z1032⟩,⟨(R u128 Z1645 128),Z5956,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u54 Z2875 54),Z6976,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z582,Z4076,Z582,Z582⟩,⟨(R Z1224 u8 8),Z5060,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6109,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z3149 121),Z7428,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z725,Z4364,Z725,Z725⟩,⟨(R u91 Z1392 91),Z5188,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2207 111),Z6327,(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z3420⟩⟩,⟨⟨⟨Z188,Z3654,Z188,Z188⟩,⟨Z918,(R Z4751 u8 8),Z918,Z918⟩,⟨Z1547,(R Z5490 u112 112),Z1547,Z1547⟩,⟨Z2594,Z6782,Z2594,Z2594⟩⟩,⟨⟨Z403,Z3858,Z403,Z403⟩,⟨Z1107,(R Z4845 u8 8),Z1107,Z1107⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5983,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u121 Z2936 121),Z7071,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z640,Z4148,Z640,Z640⟩,⟨Z1244,Z5090,Z1244,Z1244⟩,⟨(R u101 Z1997 101),Z6136,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3209 u118 118),Z7540,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z758,Z4456,Z758,Z758⟩,⟨(R u91 Z1425 91),(R Z5294 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),Z6380,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z796,Z4548,Z796,Z796⟩,⟨Z1501,Z5351,Z1501,Z1501⟩,⟨Z2342,Z6501,Z2342,Z2342⟩⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,⟨(R u91 Z967 91),(R Z4772 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),(R Z5634 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 Z2697 116) u124 124),Z6886,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u10 Z475 10),Z3902,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1147 u118 118),(R Z4879 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u34 Z1822 34),Z6038,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2977 121),Z7295,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z681,Z4232,Z681,Z681⟩,⟨(R u10 Z1324 10),(R Z5131 u112 112),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u57 Z2067 57),Z6258,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z827 u112 112),Z4636,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1518,(R (R Z5400 u112 112) u124 124),Z1518,Z1518⟩,⟨(R (R u111 Z2429 111) u112 112),Z6607,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3763,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1016,(R Z4797 u8 8),Z1016,Z1016⟩,⟨(R Z1629 u64 64),(R Z5814 u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u55 Z2815 55),Z6935,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4024 u8 8) u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨(R u37 Z1886 37),Z6067,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7347,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z707,Z4308,Z707,Z707⟩,⟨(R u91 Z1378 91),Z5164,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),Z6306,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3633,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z888,(R Z4712 u124 124),Z888,Z888⟩,⟨Z1534,Z5448,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6739,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z391,Z3820,Z391,Z391⟩,⟨Z1036,(R Z4826 u8 8),Z1036,Z1036⟩,⟨Z1649,Z5966,Z1649,Z1649⟩,⟨(R u128 Z2905 128),Z7001,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4096 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1229,Z5073,Z1229,Z1229⟩,⟨(R (R Z1957 u98 98) u118 118),Z6113,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,⟨(R u54 Z3167 54),Z7453,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z735,Z4384,Z735,Z735⟩,⟨(R u27 Z1396 27),Z5193,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),Z6360,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3441⟩⟩,⟨⟨⟨Z192,Z3661,Z192,Z192⟩,⟨Z926,(R Z4755 u8 8),Z926,Z926⟩,⟨Z1552,(R Z5503 u124 124),Z1552,Z1552⟩,⟨(R u116 Z2623 116),Z6794,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3862,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u54 Z1111 54),(R (R Z4852 u8 8) u112 112),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1784,Z5987,Z1784,Z1784⟩,⟨(R u121 Z2941 121),Z7083,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,⟨Z1249,Z5098,Z1249,Z1249⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨(R u128 (R u111 Z3240 111) 128),Z7652,(R u128 (R u111 Z3240 111) 128),(R u128 (R u111 Z3240 111) 128)⟩⟩,⟨⟨(R u111 Z763 111),Z4472,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1447,Z5315,Z1447,Z1447⟩,⟨(R u101 Z2307 101),Z6452,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z770 111),Z4492,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1470,Z5325,Z1470,Z1470⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6461,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z932,(R Z4760 u8 8),Z932,Z932⟩,⟨(R u27 Z1560 27),Z5547,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2676 116),Z6818,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3873,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1116 u21 21),(R Z4859 u8 8),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1791 u33 33),Z5996,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2946,Z7107,Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),(R Z4180 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨(R (R Z2037 u8 8) u38 38),Z6235,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u128 Z3299 128),Z7706,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z805,Z4576,Z805,Z805⟩,⟨Z1506,(R Z5360 u124 124),Z1506,Z1506⟩,⟨(R Z2354 u38 38),Z6512,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R Z298 u69 69),Z3739,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z985,(R (R Z4781 u8 8) u124 124),Z985,Z985⟩,⟨(R u91 Z1598 91),(R (R Z5690 u112 112) u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2764 54),Z6893,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z3980 u8 8),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u55 Z1167 55),(R (R Z4887 u8 8) u112 112),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u116 Z1850 116),Z6044,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2982 121),Z7308,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z686,Z4252,Z686,Z686⟩,⟨(R Z1354 u74 74),Z5137,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2093 121),Z6270,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u1 Z840 1),(R Z4660 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1523,Z5417,Z1523,Z1523⟩,⟨(R u111 Z2434 111),Z6717,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z380,Z3786,Z380,Z380⟩,⟨(R u116 Z1025 116),(R (R Z4806 u8 8) u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1635,(R Z5860 u124 124),Z1635,Z1635⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6948,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z565,(R Z4044 u8 8),Z565,Z565⟩,⟨Z1208,Z4946,Z1208,Z1208⟩,⟨(R u101 Z1892 101),Z6072,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z3117 57),Z7400,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4332,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1383 91),(R Z5176 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6316,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3388⟩⟩,⟨⟨⟨Z179,Z3642,Z179,Z179⟩,⟨Z901,(R Z4734 u8 8),Z901,Z901⟩,⟨Z1540,Z5462,Z1540,Z1540⟩,⟨Z2541,Z6767,Z2541,Z2541⟩⟩,⟨⟨Z396,Z3833,Z396,Z396⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4834 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5972,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2929 57),Z7056,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4120,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1235,(R Z5081 u112 112),Z1235,Z1235⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6124,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u128 Z3187 128),Z7504,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z750 u47 47),Z4416,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u27 Z1401 27),Z5209,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6369,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4516,Z780,Z780⟩,⟨Z1476,Z5329,Z1476,Z1476⟩,⟨Z2330,Z6469,Z2330,Z2330⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3694,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z936,(R (R Z4765 u8 8) u124 124),Z936,Z936⟩,⟨(R u27 Z1570 27),Z5575,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2685 116),Z6830,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3879,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1126 85),(R Z4866 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1812,Z6000,Z1812,Z1812⟩,⟨(R u57 Z2950 57),Z7119,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z674,Z4200,Z674,Z674⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5113,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2058 u112 112),Z6240,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z811,(R Z4596 u112 112),Z811,Z811⟩,⟨Z1510,(R Z5366 u112 112),Z1510,Z1510⟩,⟨(R Z2377 u112 112),Z6572,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨(R Z323 u8 8),Z3745,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1003,(R Z4786 u8 8),Z1003,Z1003⟩,⟨Z1609,(R Z5734 u112 112),Z1609,Z1609⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z6920,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z524 27),(R Z3996 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1176 85),(R Z4899 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u116 Z1854 116),Z6053,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7314,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4268,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1358 u74 74),Z5142,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2112,Z6295,Z2112,Z2112⟩,Z3355⟩⟩,⟨⟨⟨Z149,Z3614,Z149,Z149⟩,⟨(R u65 Z866 65),Z4676,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1527,Z5437,Z1527,Z1527⟩,⟨(R (R Z2459 u47 47) u64 64),Z6723,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨Z384,Z3810,Z384,Z384⟩,⟨Z1029,(R Z4811 u8 8),Z1029,Z1029⟩,⟨(R u128 Z1642 128),Z5953,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u55 (R u54 Z2862 54) 55),Z6971,(R u55 (R u54 Z2862 54) 55),(R u55 (R u54 Z2862 54) 55)⟩⟩,⟨⟨(R u10 Z576 10),Z4064,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1216,Z4979,Z1216,Z1216⟩,⟨(R u101 Z1898 101),Z6105,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3136 121),Z7423,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4352,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1388 91),(R Z5180 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6320,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3415⟩⟩,⟨⟨⟨Z185,Z3651,Z185,Z185⟩,⟨(R Z909 u2 2),(R Z4739 u8 8),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1544,(R Z5474 u112 112),Z1544,Z1544⟩,⟨(R u116 Z2571 116),Z6773,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z400,Z3840,Z400,Z400⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4842 u8 8) u112 112),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5976,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u121 Z2933 121),Z7062,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z630,Z4136,Z630,Z630⟩,⟨Z1240,Z5087,Z1240,Z1240⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6133,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R u128 Z3197 128),Z7516,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u111 Z754 111),Z4436,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1421 91),Z5241,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),Z6377,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,Z4536,Z787,Z787⟩,⟨(R u85 Z1493 85),(R Z5345 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2336,Z6497,Z2336,Z2336⟩⟩,⟨⟨Z288,Z3706,Z288,Z288⟩,⟨(R u27 Z947 27),(R Z4769 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1584 91),Z5602,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6850,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u10 Z469 10),Z3883,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1133,(R (R Z4873 u8 8) u124 124),Z1133,Z1133⟩,⟨Z1817,Z6008,Z1817,Z1817⟩,⟨(R u57 Z2954 57),Z7139,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4216,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5120 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2062 u112 112),Z6248,(R Z2062 u112 112),(R Z2062 u112 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z820,Z4616,Z820,Z820⟩,⟨Z1515,Z5378,Z1515,Z1515⟩,⟨(R Z2381 u112 112),Z6580,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨(R Z1013 u52 52),(R Z4790 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1620,(R Z5796 u112 112),Z1620,Z1620⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6926,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4012 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1186 85),Z4908,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6058,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7337,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z701,Z4292,Z701,Z701⟩,⟨(R u27 Z1371 27),Z5159,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u34 Z2134 34),Z6303,(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3619,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z884,Z4692,Z884,Z884⟩,⟨Z1531,Z5443,Z1531,Z1531⟩,⟨(R u57 Z2497 57),Z6734,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z388,Z3816,Z388,Z388⟩,⟨(R u116 Z1033 116),(R Z4817 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1646,Z5958,Z1646,Z1646⟩,⟨(R u128 (R u116 Z2902 116) 128),Z6983,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4080,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1225 u8 8),Z5067,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1933 101),Z6110,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z3150 121),Z7435,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z726,Z4372,Z726,Z726⟩,⟨(R u91 Z1393 91),(R Z5190 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2209 111),Z6354,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z3434⟩⟩,⟨⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z920,(R Z4752 u8 8),Z920,Z920⟩,⟨Z1548,(R Z5492 u112 112),Z1548,Z1548⟩,⟨(R u55 Z2606 55),Z6784,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z404,Z3859,Z404,Z404⟩,⟨(R u54 Z1108 54),(R (R Z4846 u8 8) u124 124),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1765,Z5984,Z1765,Z1765⟩,⟨(R u121 Z2937 121),Z7073,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z642,Z4152,Z642,Z642⟩,⟨Z1246,Z5093,Z1246,Z1246⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6137,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨Z3211,Z7634,Z3211,Z3211⟩⟩,⟨⟨(R u111 Z759 111),(R Z4460 u124 124),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1426 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),Z6449,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z798 u8 8),Z4556,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1502,Z5352,Z1502,Z1502⟩,⟨Z2345,Z6502,Z2345,Z2345⟩⟩,⟨⟨(R Z294 u69 69),Z3722,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z971 91),(R Z4774 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1591 91),Z5639,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6887,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u10 Z478 10),Z3914,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1148,(R Z4881 u8 8),Z1148,Z1148⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R u121 Z2978 121),Z7296,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4236,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨(R u57 Z2070 57),Z6261,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z828 u112 112),(R Z4640 u124 124),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1519,(R Z5401 u112 112),Z1519,Z1519⟩,⟨(R (R u111 Z2430 111) u112 112),Z6608,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3764,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1018,(R Z4800 u8 8),Z1018,Z1018⟩,⟨(R Z1630 u64 64),(R Z5841 u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u55 Z2824 55),Z6937,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4028 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1202,Z4924,Z1202,Z1202⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),Z6068,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53)⟩,⟨Z3105,Z7362,Z3105,Z3105⟩⟩,⟨⟨Z711,Z4312,Z711,Z711⟩,⟨(R u91 Z1379 91),(R Z5172 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2155 108),Z6307,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3382⟩⟩,⟨⟨⟨Z172,Z3635,Z172,Z172⟩,⟨Z892,Z4716,Z892,Z892⟩,⟨Z1536,(R Z5451 u124 124),Z1536,Z1536⟩,⟨(R u121 Z2523 121),Z6740,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z392,Z3823,Z392,Z392⟩,⟨(R u85 Z1070 85),(R Z4827 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u128 Z1650 128),Z5968,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u57 Z2915 57),Z7003,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z608,Z4100,Z608,Z608⟩,⟨Z1230,Z5075,Z1230,Z1230⟩,⟨Z1958,Z6114,Z1958,Z1958⟩,⟨(R u54 Z3175 54),Z7455,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z745,Z4388,Z745,Z745⟩,⟨(R u27 Z1397 27),Z5195,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6365,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3443⟩⟩,⟨⟨⟨Z193,Z3663,Z193,Z193⟩,⟨Z927,(R Z4756 u8 8),Z927,Z927⟩,⟨Z1553,(R Z5506 u124 124),Z1553,Z1553⟩,⟨(R u116 Z2624 116),Z6795,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3863,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1112,(R Z4853 u8 8),Z1112,Z1112⟩,⟨(R Z1786 u33 33),Z5988,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u121 Z2942 121),Z7084,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4168,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1250,(R Z5099 u124 124),Z1250,Z1250⟩,⟨(R Z2032 u38 38),Z6146,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7654,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨Z764,Z4476,Z764,Z764⟩,⟨Z1450,Z5316,Z1450,Z1450⟩,⟨(R u101 Z2310 101),Z6457,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45563 ok45563)
