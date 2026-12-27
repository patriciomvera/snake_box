import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s25922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (node (lf 3959808035) (lf 86871887822876) (lf 3959808035) (lf 3959808035)) (node (lf 14698602707) (lf 846758102933078024) (lf 14698602707) (lf 14698602707)) (lf 2089207)) (node (node (lf 900812294652502148) (lf 1035935127148740636) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564851) (lf 6420223628153316507676) (lf 1564851) (lf 1564851)) (node (lf 16980336853) (lf 107761669537806) (lf 16980336853) (lf 16980336853)) (lf 70927023841401)) (node (node (lf 88520954929301) (lf 900827139937992756) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114341567) (lf 9372063014101892137072) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 11812470816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326221)) (node (node (lf 10625756967207516225564) (lf 963886877818667092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 40136939708425) (lf 1343539) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084202577) (lf 1933488) (lf 70926084202577) (lf 70926084202577)) (lf 3408215))) (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 136350046027806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295802005) (lf 936838891574001672) (lf 14295802005) (lf 14295802005)) (lf 8523833403)) (node (node (lf 927837191354310794) (lf 963877533244899358) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362543129) (lf 9371783744745506291740) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 87970862596116) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089889)) (node (node (lf 2080612371) (lf 900822189384204346) (lf 2080612371) (lf 2080612371)) (node (lf 141300197744801) (lf 1112497968739041288) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 8781587015776552484896) (lf 1892455) (lf 1892455)) (lf 3178785)) (node (node (lf 11208532131) (lf 1026938372113596502) (lf 11208532131) (lf 11208532131)) (node (lf 1794255) (lf 1540215) (lf 1794255) (lf 1794255)) (node (lf 1153054011597390000) (lf 8191291225207982391364) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 13221798021) (lf 13221798021)) (node (lf 417811) (lf 109964048269376) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 9445615746041636225032) (lf 16711868629) (lf 16711868629)) (lf 141304224768237)) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222637234) (lf 9298239962830412316700) (lf 104466222637234) (lf 104466222637234)) (node (lf 70925010329681) (lf 882808890990297108) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751809)) (node (node (lf 12684861589) (lf 954870336271843392) (lf 12684861589) (lf 12684861589)) (node (lf 565315) (lf 12013649934) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 936856485639094340) (lf 16846282987) (lf 16846282987)) (lf 3408183)) (node (node (lf 6912548903) (lf 1080987065200279648) (lf 6912548903) (lf 6912548903)) (node (lf 5302181903) (lf 13289021510) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403)) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 136354475212896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 81373390077966) (lf 16711950489) (lf 16711950489)) (lf 70927023726687)) (node (node (lf 10268893331) (lf 954858787842981934) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022429913244) (lf 9372026958916594040896) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843409) (lf 1062971567783002132) (lf 1843409) (lf 1843409)) (lf 3326211)) (node (node (lf 999903581619609750) (lf 963880280748900424) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670170696942895236) (lf 90170691313696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 936856486444400708) (lf 69826438291503) (lf 69826438291503)) (lf 3162443)) (node (node (lf 97318121824393) (lf 1117019164512288870) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513262256791076936) (lf 1153057309192093790) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852433461) (lf 15839510622) (lf 7852433461) (lf 7852433461)) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304852) (lf 81372987424776) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1693423836756623476)) (node (node (lf 25840603750407) (lf 1134992877333479452) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564823) (lf 8855193845887406506012) (lf 1564823) (lf 1564823)) (node (lf 138553499271380) (lf 122055320911886) (lf 138553499271380) (lf 138553499271380)) (lf 70927023808625)) (node (node (lf 10805780631) (lf 1008913530995081268) (lf 10805780631) (lf 10805780631)) (node (lf 12819226783) (lf 135802974158899) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 999902482107449376) (lf 130307497681061) (lf 130307497681061)) (lf 3260687)) (node (node (lf 123708011454623) (lf 1026937276360065108) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399367) (lf 15839158436) (lf 14027399367) (lf 14027399367)) (node (lf 132507192107185) (lf 13154877508) (lf 132507192107185) (lf 132507192107185)) (lf 3162463))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1089541) (lf 1089541)) (node (lf 132504104607919) (lf 109962840309806) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 936845488643768328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 188435) (lf 1026927928028200990) (lf 188435) (lf 188435)) (node (lf 8120639513) (lf 9298113862040845713436) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 103365100077076) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002361)) (node (node (lf 1270064574955225106) (lf 963872584167505978) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 141300197728433) (lf 12013600776) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143297191) (lf 15839002656) (lf 131407143297191) (lf 131407143297191)) (lf 3408169)) (node (node (lf 125906229436579) (lf 1080981567642140758) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925315) (lf 936856486645727300) (lf 1925315) (lf 1925315)) (node (lf 811091) (lf 122058944790596) (lf 811091) (lf 811091)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 1466515) (lf 138551351017536) (lf 1466515) (lf 1466515)) (node (lf 15101255833) (lf 9445624753240890982408) (lf 15101255833) (lf 15101255833)) (lf 16980598973)) (node (node (lf 99516071190661) (lf 1008898684836642856) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115557187765) (lf 9372080982320913285148) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457250336) (lf 8191237155624174780436) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 141303956250849)) (node (node (lf 4228128799) (lf 1026927930309902400) (lf 4228128799) (lf 4228128799)) (node (lf 1728707) (lf 98417297752084) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 129755660976198) (lf 139104396091621) (lf 139104396091621)) (lf 3350935)) (node (node (lf 11745419427) (lf 1135030260728823904) (lf 11745419427) (lf 11745419427)) (node (lf 14027448519) (lf 1071965574978715718) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 15839313990) (lf 1728691) (lf 1728691)) (lf 3375485))) (node (node (node (lf 9740205143286557491204) (lf 783712106397941788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857884217955877012) (lf 138554572243056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253227672) (lf 7674566188674247294990) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711701987074490430)) (node (node (lf 14429642899) (lf 1008901983371526190) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 8855446071655795523656) (lf 4362592303) (lf 4362592303)) (node (lf 15101206689) (lf 1071986463619268628) (lf 15101206689) (lf 15101206689)) (lf 3514795)) (node (node (lf 1318945) (lf 1026930675532202056) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 135802303807520) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203907735787) (lf 1071964475265761348) (lf 140203907735787) (lf 140203907735787)) (lf 3342667)) (node (node (lf 101716705222793) (lf 1144040762276560998) (lf 101716705222793) (lf 101716705222793)) (node (lf 132506252353737) (lf 2023660) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114357) (lf 15973843054) (lf 16712114357) (lf 16712114357)) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 131951865233436) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916693) (lf 7674566185375712411656) (lf 14295916693) (lf 14295916693)) (lf 1693423836756623416)) (node (node (lf 1216014783430770703) (lf 810734803673841694) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023575) (lf 8486285986010308657180) (lf 2023575) (lf 2023575)) (node (lf 138553096568988) (lf 140747018862606) (lf 138553096568988) (lf 138553096568988)) (lf 70927023743041)) (node (node (lf 10805780629) (lf 1080962875944468532) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047669792) (lf 140754065293363) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 130307497435301) (lf 107762877497376) (lf 130307497435301) (lf 130307497435301)) (lf 3375385)) (node (node (lf 864779649745649816) (lf 1080980471888609364) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 114912455598217) (lf 1441843) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419347153) (lf 14899707998) (lf 141303419347153) (lf 141303419347153)) (lf 3342687))) (node (node (node (lf 172037) (lf 810731505138958360) (lf 172037) (lf 172037)) (node (lf 131953275027624) (lf 126455917625396) (lf 131953275027624) (lf 131953275027624)) (node (lf 14430134471) (lf 1071953477465128968) (lf 14430134471) (lf 14430134471)) (lf 17114816699)) (node (node (lf 14161207443) (lf 1116999920575774750) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 9298122869240100470812) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 129753379143700) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969585)) (node (node (lf 1286173) (lf 1080966174479351866) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 1153019920025387016) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720617126) (lf 108863463653446) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244331)) (node (node (lf 810740302977712260) (lf 1135024763170685014) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1053962173398139018) (lf 16577495108) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 2056437) (lf 130855037943876) (lf 2056437) (lf 2056437)) (lf 3391859))) (node (node (node (lf 10134560903) (lf 1035935126880305176) (lf 10134560903) (lf 10134560903)) (node (lf 11363716797751741530132) (lf 123158724870216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101239497) (lf 9445669789237164769288) (lf 15101239497) (lf 15101239497)) (lf 141304224653501)) (node (node (lf 7822230220957885309074) (lf 1116999921246863400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 139100906021021) (lf 9372026952319524274228) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 9445615752638705991700) (lf 1843423) (lf 1843423)) (lf 9482770506747171700928)) (node (node (lf 88521357582479) (lf 1116998270033264704) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940565910847266882) (lf 9932529684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 138554371817700) (lf 1153035864823038032) (lf 138554371817700) (lf 138554371817700)) (lf 3547567)) (node (node (lf 15503515783) (lf 1035953271707844708) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 16577593424) (lf 14966972615) (lf 14966972615)) (node (lf 8121131109) (lf 9445804931310846591046) (lf 8121131109) (lf 8121131109)) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 864776899690758172) (lf 92919001325703) (lf 92919001325703)) (node (lf 319511) (lf 139654889193596) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 103365905334286) (lf 1794139) (lf 1794139)) (lf 140204578824415)) (node (node (lf 1253401) (lf 1035935128356700206) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 9372026971011221946454) (lf 4228341791) (lf 4228341791)) (node (lf 17248821409) (lf 936838893184614432) (lf 17248821409) (lf 17248821409)) (lf 3211529)) (node (node (lf 35736342749209) (lf 1080973871060746312) (lf 35736342749209) (lf 35736342749209)) (node (lf 127008023060679) (lf 16577200160) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735759) (lf 129755661074502) (lf 140203907735759) (lf 140203907735759)) (lf 3293521)) (node (node (lf 828759099802173576) (lf 1135043454868357240) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131956429430990) (lf 17180917811) (lf 131956429430990) (lf 131956429430990)) (lf 16443547861) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (node (lf 855780697969049742) (lf 102265185058846) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1745045) (lf 9445453616455050592264) (lf 1745045) (lf 1745045)) (lf 1153058410315284664)) (node (node (lf 113811198828687) (lf 900827138461597726) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 7822257242551085383708) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 846764700808249364) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 10805780617) (lf 1135014320561684532) (lf 10805780617) (lf 10805780617)) (node (lf 106115691421857) (lf 1112477078017802248) (lf 106115691421857) (lf 106115691421857)) (node (lf 1062975421309026468) (lf 1062958374448578592) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162395)) (node (node (lf 1008911880453079192) (lf 1144030862913814612) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 745551) (lf 135805659381870) (lf 745551) (lf 745551)) (node (lf 1153054011731837136) (lf 8191246189211708604484) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 7674728314962298044424) (lf 122609976631495) (lf 122609976631495)) (lf 1711438235534573684)) (node (node (lf 46731190509587) (lf 783718703467708456) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416524441) (lf 9150611967044938924060) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161129118) (lf 936845489449074708) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358904001)) (node (node (lf 2214830101) (lf 1144021520219095098) (lf 2214830101) (lf 2214830101)) (node (lf 9445602264933595545760) (lf 891811142040076302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 114361827098704) (lf 16040960235) (lf 16040960235)) (lf 3473717)) (node (node (lf 1026919682161262724) (lf 1026943869671735392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449747535) (lf 1153057307447263300) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 114362497499206) (lf 2056439) (lf 2056439)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 139651399532616) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295834777) (lf 130851011411976) (lf 14295834777) (lf 14295834777)) (lf 16980549821)) (node (node (lf 1237015) (lf 810743599766863918) (lf 1237015) (lf 1237015)) (node (lf 139100905971869) (lf 9298167925027583557696) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 114359142055956) (lf 15101321425) (lf 15101321425)) (lf 3162371)) (node (node (lf 122606218043535) (lf 1144019867797536832) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377215173) (lf 129754385776660) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826572574827) (lf 17181212800) (lf 69826572574827) (lf 69826572574827)) (lf 3342661)) (node (node (lf 162731479343142) (lf 1144039662764933220) (lf 162731479343142) (lf 162731479343142)) (node (lf 14966972559) (lf 14898937907) (lf 14966972559) (lf 14966972559)) (node (lf 8389566549) (lf 15839395920) (lf 8389566549) (lf 8389566549)) (lf 3506559))) (node (node (node (lf 900803497552822404) (lf 963856091493089308) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564857) (lf 8855148809891132719132) (lf 1564857) (lf 1564857)) (node (lf 2056411) (lf 11812323342) (lf 2056411) (lf 2056411)) (lf 9445881521099733975230)) (node (node (lf 31338296188937) (lf 1144021519413788718) (lf 31338296188937) (lf 31338296188937)) (node (lf 8523341855) (lf 9298276029010826690656) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 882802294725836832) (lf 7181475939) (lf 7181475939)) (lf 3195149)) (node (node (lf 53328528777241) (lf 1135017066589290568) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 12617932964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 1071971072335528016) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473749)) (node (node (lf 876591) (lf 1144052853146370172) (lf 876591) (lf 876591)) (node (lf 5704933395) (lf 846754804398145544) (lf 5704933395) (lf 5704933395)) (lf 1040503) (lf 13087801408))))) (node (node (node (node (node (lf 155655) (lf 14362435670) (lf 155655) (lf 155655)) (node (lf 1342130966965370914) (lf 92369446043676) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 1171595) (lf 1080949681804935196) (lf 1171595) (lf 1171595)) (node (lf 1466535) (lf 6862945485923151052828) (lf 1466535) (lf 1466535)) (node (lf 16980386005) (lf 8781532962685419290638) (lf 16980386005) (lf 16980386005)) (lf 70927023841393)) (node (node (lf 84122774184073) (lf 954862086377865268) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 9372081028500401651824) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 129754184548384) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 106113677910173) (lf 963886881576763476) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453641) (lf 1466532) (lf 44535120453641) (lf 44535120453641)) (node (lf 202318730371182) (lf 15973351534) (lf 202318730371182) (lf 202318730371182)) (lf 3424599))) (node (node (node (lf 1597587) (lf 702645114081869848) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 138549069316126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 11006967816) (lf 16443416725) (lf 16443416725)) (lf 8255266875)) (node (node (lf 7600842271574514024582) (lf 1008893187278503966) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120705081) (lf 8265096193911231774748) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 1062937482922033172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926621089857)) (node (node (lf 3959676957) (lf 900827140340645946) (lf 3959676957) (lf 3959676957)) (node (lf 106115557171377) (lf 936823494652878856) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 122056528871456) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211553)) (node (node (lf 15235063971) (lf 1026938375871692886) (lf 15235063971) (lf 15235063971)) (node (lf 1925327) (lf 2023612) (lf 1925327) (lf 1925327)) (node (lf 958563) (lf 114362363281476) (lf 958563) (lf 958563)) (lf 3424615))) (node (node (node (lf 882795696851320965) (lf 963853892469833752) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1482931) (lf 123158187999296) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 8191246156226359771144) (lf 14430150809) (lf 14430150809)) (lf 17249050875)) (node (node (lf 83417800140907063963435012) (lf 900827139132686376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004373065261234) (lf 9372026939125384740892) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332689952801) (lf 12617678868) (lf 53332689952801) (lf 53332689952801)) (lf 141304224686305)) (node (node (lf 103364831715476) (lf 963875882702389312) (lf 103364831715476) (lf 103364831715476)) (node (lf 581699) (lf 16577052686) (lf 581699) (lf 581699)) (node (lf 132507057873125) (lf 13154680900) (lf 132507057873125) (lf 132507057873125)) (lf 3473719)) (node (node (lf 6912598055) (lf 1080987068958376032) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 16577511494) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1062971571138445382) (lf 2056371) (lf 2056371)) (lf 3539321))) (node (node (node (lf 1122313) (lf 711654512359882780) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711753881) (lf 1062930885449515022) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634747998)) (node (node (lf 10671562903) (lf 954870335063883822) (lf 10671562903) (lf 10671562903)) (node (lf 1135012671898681500) (lf 9298276011418640646208) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 2105569) (lf 15838904340) (lf 2105569) (lf 2105569)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 963880284506996808) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276495052932) (lf 96767761080352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332567834702) (lf 999906881227702340) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195211)) (node (node (lf 101716705222821) (lf 1135033559263707238) (lf 101716705222821) (lf 101716705222821)) (node (lf 1513271052884099144) (lf 1933363) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980582645) (lf 130856782774366) (lf 16980582645) (lf 16980582645)) (lf 10604339230)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 792721504474497032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872528070710259515448)) (node (node (lf 1215997190170861574) (lf 1144000076588236828) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 123159933780124) (lf 8781650056275731136526) (lf 123159933780124) (lf 123159933780124)) (lf 70927023808609)) (node (node (lf 10268893321) (lf 1026919680415924276) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 135803645329459) (lf 17114325167) (lf 17114325167)) (node (lf 125909316706469) (lf 12617777184) (lf 125909316706469) (lf 125909316706469)) (lf 3293455)) (node (node (lf 106113677893785) (lf 1035944471856726100) (lf 106113677893785) (lf 106113677893785)) (node (lf 114912455614601) (lf 16577822884) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363537) (lf 1071964476071067716) (lf 141303419363537) (lf 141303419363537)) (lf 3211615))) (node (node (node (lf 73733) (lf 756688309610414104) (lf 73733) (lf 73733)) (node (lf 132504104607913) (lf 136351119769646) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104419007622332438) (lf 999895883427069960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980598971)) (node (node (lf 679955) (lf 1035914785042776094) (lf 679955) (lf 679955)) (node (lf 12953526453) (lf 8265105201110486532124) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 936838892379308052) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002353)) (node (node (lf 1270064576834289692) (lf 1008908580441292858) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 141300197728417) (lf 16577003528) (lf 141300197728417) (lf 141300197728417)) (node (lf 1108016365720846534) (lf 130852622024736) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424553)) (node (node (lf 125906229469349) (lf 1080981571400237142) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 999906881429028932) (lf 1925339) (lf 1925339)) (node (lf 811059) (lf 8781650085962545086532) (lf 811059) (lf 811059)) (lf 3309935))) (node (node (node (lf 4764803079) (lf 1026904287253135384) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 8191291192222633558024) (lf 16711868617) (lf 16711868617)) (lf 141304224719085)) (node (node (lf 117110136316053) (lf 1026927928699289640) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557187741) (lf 9150485867354883948574) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585337444088922144) (lf 107762072190996) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141303956250817)) (node (node (lf 6375612447) (lf 1035933476740448320) (lf 6375612447) (lf 6375612447)) (node (lf 1859779) (lf 135802303709204) (lf 1859779) (lf 1859779)) (node (lf 1135039063399416036) (lf 999913477492162640) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375425)) (node (node (lf 15503515811) (lf 1135030264486920288) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 1153030368271532102) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 130855172161606) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 878297595318222876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417815) (lf 139654083887216) (lf 417815) (lf 417815)) (node (lf 1117010369560772760) (lf 87970459942926) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 115457101795695841518534718)) (node (node (lf 10671546503) (lf 1008913530592428078) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 9298167929425630068808) (lf 4362592287) (lf 4362592287)) (node (lf 17248821409) (lf 1153051256912085012) (lf 17248821409) (lf 17248821409)) (lf 3547567)) (node (node (lf 18144022470681) (lf 1026930679290298440) (lf 18144022470681) (lf 18144022470681)) (node (lf 98530627489893313900199942) (lf 10737836064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735783) (lf 936857585956028486) (lf 140203907735783) (lf 140203907735783)) (lf 3178833)) (node (node (lf 828759099802173604) (lf 1117024658312331376) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1080987069898670280) (lf 15972810803) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16980549861) (lf 17181802624) (lf 16980549861) (lf 16980549861)) (lf 11678081070)))) (node (node (node (node (lf 1138823) (lf 16107266160) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 136349911810076) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916693) (lf 87970057289736) (lf 14295916693) (lf 14295916693)) (lf 17249018101)) (node (node (lf 9961593105864873598982) (lf 837756401438113822) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361316282518) (lf 9150368772665060474908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553499222172) (lf 1153051256509431822) (lf 138553499222172) (lf 138553499222172)) (lf 70927023611969)) (node (node (lf 10268876937) (lf 1080971125033140276) (lf 10268876937) (lf 10268876937)) (node (lf 1441222253865320504) (lf 806222407751811080) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134705543946405) (lf 8781532972581023940640) (lf 134705543946405) (lf 134705543946405)) (lf 3408153)) (node (node (lf 1008894837821505688) (lf 1117009265149542484) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13490495625) (lf 1466544) (lf 13490495625) (lf 13490495625)) (node (lf 141303419347121) (lf 1933500) (lf 141303419347121) (lf 141303419347121)) (lf 3375457))) (node (node (node (lf 565253) (lf 878300893584719896) (lf 565253) (lf 565253)) (node (lf 131954281685166) (lf 139650057355316) (lf 131954281685166) (lf 131954281685166)) (node (lf 14967038151) (lf 12617580552) (lf 14967038151) (lf 14967038151)) (lf 16846119099)) (node (node (lf 945853788350218387) (lf 1134993976845107230) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526441) (lf 9371909845535072895004) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 103365905383444) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969569)) (node (node (lf 2214830101) (lf 1116994971498381370) (lf 2214830101) (lf 2214830101)) (node (lf 141300197630113) (lf 806225706689396750) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 114361021792336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309867)) (node (node (lf 1026919682362613922) (lf 1135024766928781398) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695823) (lf 1071964475467087940) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 140750642741316) (lf 2007267) (lf 2007267)) (lf 3506547))) (node (node (node (lf 11208302727) (lf 1080947482781679640) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 126457259802696) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 122054918258696) (lf 16711950549) (lf 16711950549)) (lf 17249050813)) (node (node (lf 7822230218758660702340) (lf 1134999474403246120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557138589) (lf 8265042170506912530496) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321425) (lf 7674737328758622568468) (lf 15101321425) (lf 15101321425)) (lf 9482770506747171569856)) (node (node (lf 105014166282383) (lf 1116999922857476160) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953868501719538221060) (lf 12013699092) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 138554573168868) (lf 14899511390) (lf 138554573168868) (lf 138554573168868)) (lf 3178821)) (node (node (lf 8486285992611741450374) (lf 1080989267981631588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 129756332187728) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 122059750096976) (lf 8121131093) (lf 8121131093)) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 900805696709787676) (lf 110512261111941) (lf 110512261111941)) (node (lf 974871) (lf 9372026936926361485336) (lf 974871) (lf 974871)) (node (lf 778331) (lf 882802293517877262) (lf 778331) (lf 778331)) (lf 140203773386943)) (node (node (lf 18143619768329) (lf 1080959577409585198) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341883) (lf 9150666047623862812768) (lf 8523341883) (lf 8523341883)) (node (lf 141302345375905) (lf 11007164448) (lf 141302345375905) (lf 141302345375905)) (lf 3227913)) (node (node (lf 53328528793625) (lf 1080973874818842696) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466157489772093634) (lf 129754385874976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735727) (lf 1071965574777389126) (lf 140203907735727) (lf 140203907735727)) (lf 3342673)) (node (node (lf 828759099802157192) (lf 1135043458626453624) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131956429430984) (lf 17181892736) (lf 131956429430984) (lf 131956429430984)) (lf 16443547829) (lf 12483387450)))) (node (node (node (node (lf 1204363) (lf 16912572540) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410598) (lf 109961766567966) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416773) (lf 103365099978760) (lf 16443416773) (lf 16443416773)) (lf 2056315)) (node (node (lf 783713206178758790) (lf 954849991749959710) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 8264979100320919928860) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 7231844334202947633172) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345)) (node (node (lf 12416458905) (lf 1144013270727770164) (lf 12416458905) (lf 12416458905)) (node (lf 141300197744829) (lf 103366106611720) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099004218327990436) (lf 8781541979780278698016) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195163)) (node (node (lf 1008911880453062808) (lf 1144030866671910996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 876635) (lf 122058407919667) (lf 876635) (lf 876635)) (node (lf 1153054011731837104) (lf 108864805060676) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 13221568645) (lf 13221568645)) (node (lf 434227) (lf 136351925076026) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 107761266884616) (lf 122609976631447) (lf 122609976631447)) (lf 1711438235534573684)) (node (node (lf 29139004497941) (lf 810740301231980584) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 9150620974244193681436) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918370892693662) (lf 999895884232376340) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358772929)) (node (node (lf 103914654638229) (lf 900825487919087680) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595480224) (lf 1112497969141694478) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 1540260) (lf 15906726115) (lf 15906726115)) (lf 3506485)) (node (node (lf 1026919682362613892) (lf 1026943873429831776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465167) (lf 1112503470458011718) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 1062963874556936262) (lf 2023651) (lf 2023651)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 1134990678310223896) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460773) (lf 123159664394326) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711852185) (lf 140746616209416) (lf 16711852185) (lf 16711852185)) (lf 16980484285)) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 864795044787683484) (lf 9371954901322555981888) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 17248821471) (lf 1062963871201493012) (lf 17248821471) (lf 17248821471)) (lf 3195139)) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026937276696404162) (lf 135805524934676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826572574823) (lf 122058408591454) (lf 69826572574823) (lf 69826572574823)) (lf 3162439)) (node (node (lf 1333096278779019272) (lf 1080990363735162982) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16040714383) (lf 14899634270) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 130855843250256) (lf 8389566517) (lf 8389566517)) (lf 10201686040))) (node (node (node (lf 900812293645844612) (lf 1008892087766876188) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515687) (lf 9150296715071022415900) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1071953477867782158) (lf 14967070931) (lf 14967070931)) (lf 9445881518900173848766)) (node (node (lf 10330428900450345598996) (lf 837768496066019380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953575611) (lf 9372063005305799114848) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 891809493980594208) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 53330676293657) (lf 1135017070347386952) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489704943750) (lf 107764153352260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762365821102) (lf 14899609694) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490133)) (node (node (lf 483363) (lf 1144052856904466556) (lf 483363) (lf 483363)) (node (lf 6107619411) (lf 78074452492296) (lf 6107619411) (lf 6107619411)) (lf 974951) (lf 13422911560))))) (node (node (node (node (node (lf 548883) (lf 14362894422) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7674512142180183867400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639)) (node (node (lf 17985404932) (lf 1116978478823964700) (lf 17985404932) (lf 17985404932)) (node (lf 1466519) (lf 7822176177757792567324) (lf 1466519) (lf 1466519)) (node (lf 16980385949) (lf 108861181181966) (lf 16980385949) (lf 16980385949)) (lf 70927023841377)) (node (node (lf 10268893333) (lf 963869285632622644) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 195720855199842) (lf 1071953479075741728) (lf 195720855199842) (lf 195720855199842)) (lf 3211535)) (node (node (lf 106113677910169) (lf 1008922874092453972) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 1343607) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 17181311104) (lf 141303419363565) (lf 141303419363565)) (lf 3473751))) (node (node (node (lf 1597603) (lf 878287699444989976) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 139648580960286) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 129753379045384) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 8855392004271011168284) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664121374) (lf 9445453623052120358932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785)) (node (node (lf 6107160605) (lf 954865384912748602) (lf 6107160605) (lf 6107160605)) (node (lf 106115557171361) (lf 999897532694511624) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012120989734) (lf 1062971568588308512) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277089)) (node (node (lf 99517145063587) (lf 1035945571368353878) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695883) (lf 891820490371940420) (lf 1695883) (lf 1695883)) (node (lf 1007715) (lf 1062963874422718532) (lf 1007715) (lf 1007715)) (lf 3457383))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 131954281152576) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 108860778528776) (lf 15101255881) (lf 15101255881)) (lf 16980599021)) (node (node (lf 99516071190675) (lf 954855489308098600) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451571470514) (lf 9298275991627431346204) (lf 137451571470514) (lf 137451571470514)) (node (lf 70925010329633) (lf 7305793440084505690132) (lf 70925010329633) (lf 70925010329633)) (lf 141304224686273)) (node (node (lf 1302559) (lf 1008911878976176192) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 806232304161914900) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 999907979934023750) (lf 139104396091627) (lf 139104396091627)) (lf 3506487)) (node (node (lf 11745435815) (lf 1117015862219309152) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 129755661099078) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 8781650087062056714310) (lf 1859795) (lf 1859795)) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 756690508633669660) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867253227720) (lf 792721504877150222) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 963865987097739310) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 9372062987713613070400) (lf 1564735) (lf 1564735)) (node (lf 1843361) (lf 130851816718356) (lf 1843361) (lf 1843361)) (lf 3449251)) (node (node (lf 8191210140627843072142) (lf 1008916277022687304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 96767761637408) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567638062) (lf 13154779204) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3260747)) (node (node (lf 97318121808009) (lf 1135033563021803622) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513271053890756686) (lf 1933491) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114405) (lf 140752387571806) (lf 16712114405) (lf 16712114405)) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 123155772080156) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745107) (lf 846764700002942984) (lf 1745107) (lf 1745107)) (lf 13872528070710259515448)) (node (node (lf 1216014782356905990) (lf 756691608145297438) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 1135030266031145116) (lf 15838855182) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 70927023808577)) (node (node (lf 88520954912905) (lf 1026927929504596020) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 2023475) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 1071960076145508384) (lf 134706081079493) (lf 134706081079493)) (lf 3326223)) (node (node (lf 123708011454621) (lf 1035944475614822484) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512009) (lf 107764153450564) (lf 13490512009) (lf 13490512009)) (node (lf 141303419363505) (lf 13289095238) (lf 141303419363505) (lf 141303419363505)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 783709907374686232) (lf 1409359877) (lf 1409359877)) (node (lf 105564995961000) (lf 102266661453876) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248573974) (lf 11812274184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816747)) (node (node (lf 10134659219) (lf 1080950781316562974) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 8855401011470265925660) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 999889287162609684) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002337)) (node (node (lf 1270064576834273298) (lf 1026927929907249210) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 106115288670369) (lf 129754385678344) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 140748226822176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457321)) (node (node (lf 125905424130181) (lf 1117010364661170262) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794187) (lf 1112511166905303108) (lf 1794187) (lf 1794187)) (node (lf 111830139851395718072385586) (lf 9445732872617296904260) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441009))) (node (node (node (lf 4764852231) (lf 1026927927625547800) (lf 4764852231) (lf 4764852231)) (node (lf 1387172460663054386) (lf 116561655005256) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14430052505) (lf 114358336749576) (lf 14430052505) (lf 14430052505)) (lf 17249050869)) (node (node (lf 6641530511650192507012) (lf 1035920282600914984) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139101174472891) (lf 9298059819944828796958) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450596896) (lf 1062957274131628052) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141303419248833)) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 1613893) (lf 882803943187972116) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 13959987280) (lf 131957302051044) (lf 131957302051044)) (lf 3408193)) (node (node (lf 11745419399) (lf 1144037459983581280) (lf 11745419399) (lf 11745419399)) (node (lf 16040730831) (lf 13959299123) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 140750776959046) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 810733704162213916) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516135) (lf 138555109113976) (lf 516135) (lf 516135)) (node (lf 1117015867253129368) (lf 9445453619753585475598) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358985951)) (node (node (lf 14429708439) (lf 1026927929101942830) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 9372026963314640552008) (lf 8523358271) (lf 8523358271)) (node (lf 17248821457) (lf 96768030408736) (lf 17248821457) (lf 17248821457)) (lf 3383707)) (node (node (lf 35736342749213) (lf 1035937874786959432) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 12013797408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058063) (lf 999907980739330118) (lf 132507192058063) (lf 132507192058063)) (lf 3211601)) (node (node (lf 792726454291169416) (lf 1135039060579942512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123159329751240) (lf 15973376110) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980549845) (lf 140753461313646) (lf 16980549845) (lf 16980549845)) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745093) (lf 1062937482116726792) (lf 1745093) (lf 1745093)) (lf 16712114361)) (node (node (lf 96217938911367) (lf 864777999202385950) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 738678309751357460) (lf 1826911) (lf 1826911)) (lf 70926889590897)) (node (node (lf 12416393365) (lf 1116991672963498036) (lf 12416393365) (lf 12416393365)) (node (lf 11806492703664705568800) (lf 806225706286743560) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008066820260036) (lf 9445615759235775758368) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424537)) (node (node (lf 8265006124671624773784) (lf 1135023663659057236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027399305) (lf 1441911) (lf 14027399305) (lf 14027399305)) (node (lf 132507057660081) (lf 15973449838) (lf 132507057660081) (lf 132507057660081)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 837753102903230488) (lf 4630683653) (lf 4630683653)) (node (lf 1080969475564880040) (lf 105565599039546) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038103) (lf 1071960074534895624) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 1144001176099864606) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 9150593952646429409308) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 882802293920530452) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969537)) (node (node (lf 270365) (lf 1135009370007896122) (lf 270365) (lf 270365)) (node (lf 7121298999747529801888) (lf 98417297702926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 1441956) (lf 1925227) (lf 1925227)) (lf 3375413)) (node (node (lf 1026913085091496068) (lf 1144031962425442390) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465223) (lf 1112519962998456388) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1071986466840494148) (lf 2007251) (lf 2007251)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1080971123154092056) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447573) (lf 131954818023496) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239449) (lf 1062971566977695752) (lf 15101239449) (lf 15101239449)) (lf 16980549869)) (node (node (lf 7822230220957683957892) (lf 1135014319756378152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139101174472885) (lf 8855446067257749012544) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 108861583835156) (lf 17248821471) (lf 17248821471)) (lf 9482770504547611443392)) (node (node (lf 122606352326799) (lf 1135012668542779456) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940559313576148996) (lf 9933086740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 1933476) (lf 1957999) (lf 1957999)) (lf 3195205)) (node (node (lf 1384489) (lf 1117018065000661092) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 135805525426256) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 1062971571809534032) (lf 8121131061) (lf 8121131061)) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 954848892238331932) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123072213014) (lf 7895918118056491204636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1827035) (lf 891809492772634638) (lf 1827035) (lf 1827035)) (lf 9445881521099734106334)) (node (node (lf 18143619751945) (lf 1135002772938129454) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228243487) (lf 9298240000213807661152) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 129753379242016) (lf 1859683) (lf 1859683)) (lf 3326217)) (node (node (lf 53330676293663) (lf 1117002668079775816) (lf 53330676293663) (lf 53330676293663)) (node (lf 7896134315035445444742) (lf 135805525032992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773452463) (lf 13960085584) (lf 140203773452463) (lf 140203773452463)) (lf 3375445)) (node (node (lf 385059) (lf 1144050654123114616) (lf 385059) (lf 385059)) (node (lf 5839167571) (lf 140753327513728) (lf 5839167571) (lf 5839167571)) (lf 16443416757) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 16913031292) (lf 1335435) (lf 1335435)) (node (lf 1071953480082833550) (lf 117658348077086) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295802005) (lf 882795696045457416) (lf 14295802005) (lf 14295802005)) (lf 8523849851)) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8120639541) (lf 9150422815860589019164) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 7674566191972782178324) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313)) (node (node (lf 12416393353) (lf 1144021519816441908) (lf 12416393353) (lf 12416393353)) (node (lf 106115691323553) (lf 882803942382665736) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 8191291205416773091360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277083)) (node (node (lf 319523) (lf 1008923973604081750) (lf 319523) (lf 319523)) (node (lf 1486246157188972610) (lf 1540147) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1085498367919390896) (lf 8781541999571487998020) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 483379) (lf 138550948364346) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 1062957273326321672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711438235534573684)) (node (node (lf 46731190542357) (lf 837761898996252712) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 9298194926834138529820) (lf 16711622809) (lf 16711622809)) (node (lf 9371950412022486253726) (lf 11812372500) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751857)) (node (node (lf 10805813397) (lf 900827140743299136) (lf 10805813397) (lf 10805813397)) (node (lf 9445602264933327044768) (lf 999897533097164814) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 15839232164) (lf 16846266603) (lf 16846266603)) (lf 3522869)) (node (node (lf 1368103) (lf 1035951068926492768) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 999907980940656710) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8781587036667273412678) (lf 2023603) (lf 2023603)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1135014318682636312) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460757) (lf 139652339056726) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950537) (lf 5903624714399380570126) (lf 16711950537) (lf 16711950537)) (lf 9445872513900345131196)) (node (node (lf 5838675991) (lf 837765197531136046) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730676) (lf 9150666030031676768320) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321377) (lf 8781587009179482718228) (lf 15101321377) (lf 15101321377)) (lf 3227907)) (node (node (lf 855771900802154638) (lf 954873081494143048) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 954873085387358340) (lf 1153019920830693396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856897071) (lf 1540272) (lf 62129856897071) (lf 62129856897071)) (lf 3211591)) (node (node (lf 97318121824421) (lf 1080990367493259366) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 16577708126) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 140751448047696) (lf 7852564565) (lf 7852564565)) (lf 13087473688))) (node (node (node (lf 7379454317793297612932) (lf 1026906486276390940) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 9297870667660967264284) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 12617629710) (lf 16846151899) (lf 16846151899)) (lf 9408965512754617893054)) (node (node (lf 10330428896601853558792) (lf 864790093830291508) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 936845490254381088) (lf 15369789603) (lf 15369789603)) (lf 3260685)) (node (node (lf 10625612834976808796184) (lf 1144024265844047944) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1646665) (lf 114360215797811) (lf 1646665) (lf 1646665)) (node (lf 9372022478413690945710) (lf 129757271687262) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539285)) (node (node (lf 876579) (lf 109961363914776) (lf 876579) (lf 876579)) (node (lf 14430150867) (lf 1062927586511929352) (lf 14430150867) (lf 14430150867)) (lf 974935) (lf 13423370312))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033524320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468943) (lf 102265050841116) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 8191020976244990836744) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 1171471) (lf 1116999920441557020) (lf 1171471) (lf 1171471)) (node (lf 1564839) (lf 8264898035527627112476) (lf 1564839) (lf 1564839)) (node (lf 16980287645) (lf 114358739402766) (lf 16980287645) (lf 16980287645)) (lf 70927023841345)) (node (node (lf 88520954929289) (lf 1008905281906409524) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325179) (lf 135798813253640) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 882808891795603488) (lf 130307497681093) (lf 130307497681093)) (lf 3244303)) (node (node (lf 123705863954585) (lf 1008922877850550356) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512069) (lf 2023588) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107217) (lf 891820490975920196) (lf 132507192107217) (lf 132507192107217)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 711652313336627224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849705) (lf 98967723868206) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672326) (lf 882802293115224072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16980599019)) (node (node (lf 172051) (lf 1026907585788018718) (lf 172051) (lf 172051)) (node (lf 8120639529) (lf 9150539909450900865052) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 96768030310420) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926084087873)) (node (node (lf 1270046982769180690) (lf 954870335869190202) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 106115557105825) (lf 9127223304) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 8781650066171335786528) (lf 131407143526599) (lf 131407143526599)) (lf 3375401)) (node (node (lf 125905424130211) (lf 1035945575126450262) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 1112497972765573188) (lf 1794243) (lf 1794243)) (node (lf 1007699) (lf 8781587035567761784900) (lf 1007699) (lf 1007699)) (lf 3539303))) (node (node (node (lf 1006706695) (lf 1008889888743620632) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 1062958372837965832) (lf 16711950551) (lf 16711950551)) (lf 139105067180221)) (node (node (lf 99516339658901) (lf 954870334661230632) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705688242) (lf 9372062967922403770396) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010214945) (lf 7674728321559367811092) (lf 70925010214945) (lf 70925010214945)) (lf 141304224555201)) (node (node (lf 2214846479) (lf 1008913531800387648) (lf 2214846479) (lf 2214846479)) (node (lf 1630403) (lf 1112477078823108628) (lf 1630403) (lf 1630403)) (node (lf 139104127639781) (lf 13288898630) (lf 139104127639781) (lf 139104127639781)) (lf 3522871)) (node (node (lf 15503532199) (lf 1117015865977405536) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 135805525344326) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 9445732873716808532038) (lf 1859763) (lf 1859763)) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 878294296783290396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002839869819446395028) (lf 136355548954736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008923978503880856) (lf 7231844330904412749838) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634616894)) (node (node (lf 10671546515) (lf 963877534318641198) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 9372081002112122585152) (lf 4362592315) (lf 4362592315)) (node (lf 17248821457) (lf 140747421515796) (lf 17248821457) (lf 17248821457)) (lf 3482023)) (node (node (lf 999903581552427150) (lf 1008916280780783688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630687899719) (lf 103364830847008) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332299202606) (lf 129755526856772) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3293515)) (node (node (lf 101716168319113) (lf 1144040758518464614) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756680) (lf 1933431) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114389) (lf 9445804944504986124382) (lf 16712114389) (lf 16712114389)) (lf 11275427880)))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 125354795368476) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 7305631303900850290696) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583224)) (node (node (lf 1216014783430647814) (lf 783713205909569566) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023591) (lf 8264925057125391384604) (lf 2023591) (lf 2023591)) (node (lf 138553499271324) (lf 130851414065166) (lf 138553499271324) (lf 138553499271324)) (lf 70927023743073)) (node (node (lf 101715631349909) (lf 1035926879670681652) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 135805658841139) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8191237162221244547104) (lf 134706081079461) (lf 134706081079461)) (lf 3227925)) (node (node (lf 123708011454617) (lf 1080980468130512980) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399365) (lf 135802975027270) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 13960183888) (lf 132507191877809) (lf 132507191877809)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 878297595049787416) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880040) (lf 123157382692916) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038163) (lf 129754184351752) (lf 14967038163) (lf 14967038163)) (lf 17114816731)) (node (node (lf 14161191059) (lf 1116979578335592478) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 9150548916650155622428) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 11007066132) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002305)) (node (node (lf 1270064576834289682) (lf 1035930178205564986) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 141300197695665) (lf 1071955126732570632) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108012517094375590) (lf 1071986464424575008) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506473)) (node (node (lf 125906229436549) (lf 1117010368419266646) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 13154803780) (lf 1925259) (lf 1925259)) (node (lf 2023669) (lf 15839297604) (lf 2023669) (lf 2023669)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1035911486507892760) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741530132) (lf 117661166649416) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711868569) (lf 1062963870396186632) (lf 16711868569) (lf 16711868569)) (lf 17249050861)) (node (node (lf 7822122132367603810436) (lf 1080971124227833896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139100906021045) (lf 9372026945722454507560) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088807456) (lf 8781532965983954173972) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 9482770506747171700960)) (node (node (lf 6375596047) (lf 1080969473014235200) (lf 6375596047) (lf 6375596047)) (node (lf 55531042054213) (lf 999897533499818004) (lf 55531042054213) (lf 55531042054213)) (node (lf 138554573168874) (lf 129756332064848) (lf 138554573168874) (lf 138554573168874)) (lf 3440961)) (node (node (lf 15503581351) (lf 1144037463741677664) (lf 15503581351) (lf 15503581351)) (node (lf 14027448463) (lf 13960110160) (lf 14027448463) (lf 14027448463)) (node (lf 8389599349) (lf 1071986466974711878) (lf 8389599349) (lf 8389599349)) (lf 3441021))) (node (node (node (lf 9740205152083657170948) (lf 837755301926486044) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516119) (lf 139654620758136) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 11007016974) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358887647)) (node (node (lf 14429642887) (lf 1035923581135798318) (lf 14429642887) (lf 14429642887)) (node (lf 4228341807) (lf 9372026969911710318676) (lf 4228341807) (lf 4228341807)) (node (lf 15101206689) (lf 103365100175392) (lf 15101206689) (lf 15101206689)) (lf 3178761)) (node (node (lf 53328528793629) (lf 1035937878545055816) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821732469624815622) (lf 10738393120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192058031) (lf 13288996934) (lf 132507192058031) (lf 132507192058031)) (lf 3244369)) (node (node (lf 828755251310133384) (lf 1144046256076603504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131955422773448) (lf 16577839214) (lf 131955422773448) (lf 131955422773448)) (lf 16980549813) (lf 12080734260)))) (node (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 139648446742556) (lf 131404458745999) (lf 131404458745999)) (node (lf 2007253) (lf 8781370829800298774536) (lf 2007253) (lf 2007253)) (lf 17249018041)) (node (node (lf 113811198697607) (lf 900806796221415454) (lf 113811198697607) (lf 113811198697607)) (node (lf 4362543157) (lf 9371729701549977747484) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034775) (lf 792721505279803412) (lf 53332690034775) (lf 53332690034775)) (lf 70926889590881)) (node (node (lf 101715631349897) (lf 1135006071473012788) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421873) (lf 806232303356608520) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008066820260004) (lf 108862389141536) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490073)) (node (node (lf 1008911880453079196) (lf 1135023667417153620) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 936859236700815496) (lf 2023600) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419117745) (lf 17181409408) (lf 141303419117745) (lf 141303419117745)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 864774700667502616) (lf 10000343173) (lf 10000343173)) (node (lf 131954281685160) (lf 109963645616186) (lf 131954281685160) (lf 131954281685160)) (node (lf 14430036119) (lf 7305793433487435923464) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 891809493175287828) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904033)) (node (node (lf 237589) (lf 1144016569262653498) (lf 237589) (lf 237589)) (node (lf 9445602264933595545776) (lf 882803942785318926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 15839133860) (lf 909419) (lf 909419)) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 1144031966183538774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 1153029268759904324) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 8191291226307494019142) (lf 2007219) (lf 2007219)) (lf 3375481))) (node (node (node (lf 10134610055) (lf 1116976279800709144) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 138551887888456) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852233) (lf 15838806024) (lf 16711852233) (lf 16711852233)) (lf 139104664527037)) (node (node (lf 7822230220957885309060) (lf 1144006673658003496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139101174472861) (lf 9150593972437638709312) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321377) (lf 8191291198819703324692) (lf 15101321377) (lf 15101321377)) (lf 9482761497348356702400)) (node (node (lf 122608365609119) (lf 1135014321366990912) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940565910645915652) (lf 16577101844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929895) (lf 15973253230) (lf 62129856929895) (lf 62129856929895)) (lf 3227973)) (node (node (lf 1333096278779019272) (lf 1135032463510175844) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16040845519) (lf 1112519963803762768) (lf 16040845519) (lf 16040845519)) (node (lf 8389566565) (lf 8781650092559614853200) (lf 8389566565) (lf 8389566565)) (lf 3441023))) (node (node (node (lf 756688309476966532) (lf 954870333855924252) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515699) (lf 8264852999531353325596) (lf 1515699) (lf 1515699)) (node (lf 1794259) (lf 999895883829723150) (lf 1794259) (lf 1794259)) (lf 9445881521099734106302)) (node (node (lf 31337759285257) (lf 1144009972192886830) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341871) (lf 9372026976508780085344) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 103365905481760) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 35736342732825) (lf 1117002671837872200) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486430125394151096454) (lf 1153057305031344160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017742) (lf 129756332163152) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3391829)) (node (node (lf 483375) (lf 1144050657881211000) (lf 483375) (lf 483375)) (node (lf 6107603027) (lf 5460875831733246869512) (lf 6107603027) (lf 6107603027)) (lf 991351) (lf 12886040640)))) (node (node (node (node (lf 1597579) (lf 17046790270) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410574) (lf 123155906297886) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416773) (lf 891802895300214792) (lf 16443416773) (lf 16443416773)) (lf 8389615675)) (node (node (lf 927837190347636870) (lf 963857191004717086) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362543145) (lf 9297996768450533867548) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 8191075026037589147668) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 6789122479188201341064) (lf 864793392365174842) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744817) (lf 891811141637423112) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820014244) (lf 114359947362336) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3326235)) (node (node (lf 811043) (lf 1008923977362178134) (lf 811043) (lf 811043)) (node (lf 1695939) (lf 1540275) (lf 1695939) (lf 1695939)) (node (lf 1153054011731607728) (lf 9445624786226239815748) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 954846693215076376) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 8781532959386884407304) (lf 14430150857) (lf 14430150857)) (lf 208915598884980)) (node (node (lf 46732801155093) (lf 864783496760524840) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528627387) (lf 9150666010240467468316) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 1071953478270435348) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 12684894365) (lf 954868683447631936) (lf 12684894365) (lf 12684894365)) (node (lf 9445602263833815416992) (lf 9529876494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 130854501515374) (lf 16040943843) (lf 16040943843)) (lf 3359031)) (node (node (lf 3154452519) (lf 1035951072684589152) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 13288128563) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 9445669823322025230406) (lf 2056419) (lf 2056419)) (lf 3473785))) (node (node (node (lf 13356032135) (lf 1143997877564981272) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 792714907807285262) (lf 15101141145) (lf 15101141145)) (lf 2089087)) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 1135012671898730652) (lf 9298239982621621616704) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025113761) (lf 122055723565076) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 999887088878010510) (lf 954873085252239432) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1026930679425286276) (lf 1153057304226037780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574767) (lf 891820490170613828) (lf 69826572574767) (lf 69826572574767)) (lf 3227975)) (node (node (lf 92919941079177) (lf 1117019160754192486) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078771784) (lf 1112519964743286878) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852564533) (lf 1071986467645800528) (lf 7852564533) (lf 7852564533)) (lf 10470121500))) (node (node (node (lf 900812294652502150) (lf 1035913685531148316) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2023609) (lf 9371657643955939688476) (lf 2023609) (lf 2023609)) (node (lf 16980386011) (lf 1071960074937548814) (lf 16980386011) (lf 16980386011)) (lf 2105473)) (node (node (lf 10330428900450345598984) (lf 900818890849321012) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953575583) (lf 9298276037806919712880) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 999895885037682720) (lf 15504007331) (lf 15504007331)) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 1144024269602144328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453701) (lf 114361223118928) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1071978768916922462) (lf 1974385) (lf 1974385)) (lf 3359063)) (node (node (lf 876603) (lf 139648178307096) (lf 876603) (lf 876603)) (node (lf 14295916691) (lf 738671711876186120) (lf 14295916691) (lf 14295916691)) (lf 2040055) (lf 14228217940))))))
set_option maxRecDepth 524288 in
private def p25922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2664492889b095a0a56318867884e709f413c808302d205c40ae889a84e307040df898b11c214c47328575131e1a444cc426f817e39ac3fd426b8dda1cfc13a421f8bfe1f9c00d801300161c5430c82bd0562087c229844708ba034c4c089051086258403e84f4843f17fc38a8619043e09bc13582b1057a0adc14a827108ae112c4c089051286210c4ce85e1017e05ec12787370dc61d3418842718bfe1c5430c821f04e209bc15e82b7052a1f9c009800b00fa09cc2208943108626744b0817b00ca0c440ed874f0f7a1caa139c5ff0c320ac415e801b0016034c1398907130a211c27a896484e717fc30c82bd08ce0ac415b827d04f2020c4d2827311fa20c434980db1236394444842738016006c2ff861905620af406982b704e624fc41b893b09eb02fc73542738016006c2ff861905620af4069827304e209bc13e827901061a4c27a80db1352226c728899889eb1a4c15e829504f209dc2ff8e7710be189433b86790aaa10bc25885cb104e13d40ba83110a461d2c734c7d30f3d26a606d80bf135239ac4be49a98c4a19e42588e6b112d26961d68488932b265434f893e9253245c34f88fc8e2b0eb42f185e70bd21c5449489048e2b179c2f183ad0e2a24a62238488907f20fc4ae806518451c562f385e30fce0eb424485e50bce260400e85e9001606dc00d801308c21174069884300fa258405f806517fd087e3f38295056e0af410f84570882114c4b08943108624a44ce806505ce05ec07f87150dca1d3c188421f8fce269415e82b7052a09e413b821f107e260449f844b088e25744c280650d3e1a4c0bd8995133203fc3128715058e1b94492874f05ce0c424d2c2b1057a0adc14a827904ee17fc41888fd120a112c22388ff120e0194353869f0d2605ec4888917123603fc3128711058e19dc37688fb0ae615ac39f823d05ce236448781bf0bf609d210fc01b00160ac415e80d3043e17ec73b80bf16a9087e15b827b04f21f9c04189a5043e250c4948e69037e2394111856f0aea26a434889b4843f1f9c7378e77017e006c00582b1057a034c15b8013089601f4736800b00260af4225807d088e1f9c4d28e6f1cee02fc2f0801b0562034c14a827d04f609e42ff83a50106007c10f85bf0a5e38f40b38e7912ca39d445149a59cde006c00582b1057a034c13e8279010639cc0b389a4843f09e413b82c7088e1f9c7378e77017e178414a827b0106087c73c89cd12561a4473489c1037e23a42b782229cf308ec0bd80fb0e771c5c12786e90e75087e13c8277058e002c00982bd089601f422382b10c2a17fc3f3801d0cee19e42b58575085e172c27d81b7043e1a9c49888f3037e39a273bc2bd056e09e42ff8837109e210c2238e71908e3934353869310a6217c312856b0ced39be00d800b05620af406982b704f209dc0e08e6f1cd239c4494c27904ee24a416386310c5626d434389b0934b004c005884f134a22ac05f844b00fa25b473ac06517ed39ce00d800b05620af406980131ce6213c4d280bf089601f4735896c9ce7006c00582b1057a034c15b827904ee07047378e691ce639c62238e71106a393431582c69ce302fc7384e7384fa09e413b83ad074a020c49482c70c6212cc25e84dd02b939c615e827904ee004c005844b088e01f4735896512421a4c163863112f939be15e82b70026002c4a18837089602fc03e8e6d927639ae0328c089cd3178411d829505ce09d439f86ed0e6a0932733c0fb04ea38743884e65839e15bc2984e638bc6186249bc3010c4a397c33c48f791ee07dc49b4e618b860a4a72fc3ad074a020c00f801d0026002c25a8e33030a0572603c5f304cd2fde0418bf7029e301a4dcc601061619e433d85c3041a0a4a10fc00b003e0d7c4238985137225941a7821e9cbb0dfc58f4e5b817632a272cc15d0969395e4a886a7138939561b385249ca71ba438b4e518962059a6ffc2451bfd393e121826284cf090c1334e4d908e216c34f88369c9701943ed49a193420d3c4c04e49822601f26ffc6311bfd27c634f89f09c8f1f4c3bf4e458c4a19da10fc0651839087610e8287043d390e2728111027a066a130c24304c10b16122862b05892c062df85168a3f38743a545198c06072c27f852c867f14642d9851e86770cfc13c833a95ff2b6c57b86a315f52b7656e8aff0d0e2c02720c5f10a2938fe35d83010cf10cbe15c81f0863f0cbc18f82929c7b10cc1ba47578f6a1d5a71dc2b303e20a1c19b442d8bfa10b21bbc34706ed38e64fa89c50d26254271bc2b30572066271ac1c70a6107b60f6827b03e538ce07180e1096a0eb40134e318106027a717c1cf09f614b2716c083013a027c03d807901da0c2415c8e008e6704c424846df8dbe1cca715c539076138a62ca83f09c4f0f341e782229c4b0c241494e23879e0fba710c7cd0f611d6e3e2875a9c3f09d439a8e1d8fa61cfa70dc2050afe08c270cc1e500f5385e026808e9c2b161c709c3cd07dd380e18686251c05384637b8e0f8f8a1c0a706c1070525382e3e287189c131c6c3e387049c0f0f3c04f47978f321e5a702c3f50851380e30084ad0d5a19e2700c603038e0a4a6ffc307058d37c62ee8df09bfb0f6c0514dfb834e06b40134df98c0215d46fbc1cf0a6537d60e3852c9be710f4072846e9be313dc2824def89ee148a304c5f70c11) (q (ReplayFast.packedGroup 6 0x90c1348265036a09e413e82ab02ba1cac350868b0d4a25644a7862511b3152432e472b90f624ac09188a28dcb0eb40a1848f003a002c0d886e5120e211c72d887a8dcb007400581b102861a8434586a50e5625a446c88fd106e1b9443849698c4a2586494891a91b30cec0a1865d19de131c6548d3902661654441472b828620ac43288bb0dcb05e405d8c9886230074005895d090e192432d83111056232443286a502f222fc16a88bb036202ec64a4311854e0ebc00f801d11b2090c16a82cf12c2211c495894510f61a8c346817705ce27044e683110c021d3c2e586e50e5625a413382790cee15ac19f850092d30a9c00e800b036a13ec4de81c103b12586352883710e205e409b8ca091b32444352892911fa0b3446c49119252241a46cc6a10d1624a447d89111236180418086770ae607dc46c495d875a123c485893705a6245a49bc8c90d2e234a48bc929120e1a5c48b4929854e17dc11d85d51243183c126890f8e2a1ee2485c90b13921a644a2490b8d2e1a944aa48ff81c6214e186815c9097006c005841901a9058e17f815c82bf057c1448162907f180449b483b82fe1be43e3872289eb0c3427a4785938a0eb41d282ab06720c0417f89f5097222bc24e81731a111d361d6814305b2122239dc00b002601ea39ac4e1091514c617d82c089eb020c0768e50857b0aac2fa82430579087e10f8816857b0b5420c826484df01dc1cb421f8fce0e9400f8013001617fc10f842504de09c415e845708b6179c229837511fe20c403e8619120e019413d82b70e9a23f448786a70d2614c4488856b12350af6138826f043e10942ff87e7075a0e9404184f5120e0af42f2861904f209f415b88fd12521a9c349891112361524312865d0cf209cc72c42bd84e2241c4818425003e006c1d684050bfe0ebc00e890b057a118c41880dd0e6a186413b8279056e23f449486a70d26244448d86250b9619dc2b585008e6b17f42ff85b10bc624a448b869b0d0a244448d83010cee19e42aa856b092a243c70281c11bde1c463c286158f5e1e9215ec5ff075a119c15e86190bc6122227ac271120610941d2801f0026002c230845d00fa0dd41ae883111fe01943a6890f0a3e13d4485451f8bfe17944b2827b0c3113d61a78c3a84e317fc2f482b10c3109be2ff87e7003e007400d80130016092c13786190bca179c1b181b70a3e118422e80d300fa20fc138884b09ea25a2138c27112ba20ea28fc5ff04de18642f185e7134909c61a78d4284df1f9c14c824b043e17f421285ff075a0e94041801b001609e413e82b70c2a0af4137845d08ae034c138851f127e251441b80bf01ba1cd44ac89a50c4a19e424a84b51c0a05743bf81690dda1c4407d4735884a0eb41d2865f093212cc66f451f884a006c005824b01a609f413c82770e76037428f8985017e178414c823b0bfa020c1278c610e6a1bb43bf8e05092a053c0b388a28a3f037413e827904ee0a6421286a70d26214c28f898f133215ac3a5451f81ba147a482ce470e21214e3498853120a26543128998920b0a6428f4853874a007c009837b0d26006c1d6840505320ebc00e85cb0a02214c25a867912d9214e34f80630106057440d83a504e61974283854907e20e5a139c3ad04e51cee00f801b075a10141d783a50106007472688471ce2214a138c21f084a007c00d83ad04de115c202845d057a185415b827d04f209dc3f382990bfe0ebc1d28083003a004c39d837b124209c4726884710a71a9c349885310be18942e586790a0212d42a4815d0cba09ce09f848a84e309ec13c8277053208ec2fe80dd120a26141388273132a1a4c07f89990e22189437682c70e7e24941738274924324fc41b890587ea178405f80dd01fa1c4c37188918eee102239dc26f08ae117415e8615056e09f413d82790fce0a64125823b043e17fc00e800b120a06dc490838d112224fc41b85e1017e037439d80fc92971c5438948918036002c12580d3053210941d683a5010639c406e894b112212cc0b389610d2625b628f899892c30eb421283a5096626144e688a3017e127c656494b929626144aec0bf195d252e14c823b02f61a9c07f898f0e26178405f82518dc61cdc1284905803a002c4b284fb070e06c428d474b84f609e433b85bf0a59147e2f080bf1cf109be15e82b704f609e413b824b043e17f421285ff0fce0e9400f801d0026002c03e837504de114c3a580dd0a3e01943a6890512ba252a482c065074a004c00f837504f62584482892112ca26f434989e692cb13ec297492184960074005892092c30e9400f800b07d6258435389bd188a3134297837f09f60d7c61d49618496007400589db12bb14bc27d8921836e308a482c27b04f209dc14c823b112226f40bd869f01fe278c38886250dda0b1c33b873f125e15cc17388ef037e09d2448c56b0a611d361b38c448a3f0a6411d893b12ca1a7c353869302f625e44b8897d0c4a0b1c33b89210ad60b9c4b681c104ea147c188474b884a0e94009801f06ea20dc726884710761a9c349885310be189433b856b109e0d9c7258c4484df087c212801300160af403e82b70fce092c2ff801b01a6119c13787da8e2b1f3439b426f803e10941d2801306ea09ec13c8299047617f406e826f12ba24fc032827104e603fc38886ed0e7e09d417682e705d6) (ReplayFast.packedGroup 6 0x1edc376877f089221e408d82b5109e20aa06cc0d90212038c702886302961cfa0c3c45f10e611241d28013003e0dd437381868e7709a422f873a830f047c5fb818710c51b9e0318381070a047c2778cd2884f09a4224845f08aa087c21384dd030e063c4d286e70bee1f9c3f188030fee1ffc3fd82a701be0fd434685d3103e183c41a87b70ad61bb4407877f06ce10aa373c8230fed109e44182690892117c22a821f11721b9c21384e10f3d20d630086250ce91e7e0b688030016007c1ae87ff0ff61d0e06f85f70106174c1fa84090eea1bb43bf842b106e20d20b6c16d0fed109e134821f08aa117c224889102261d0c26c879f0fc612b4446842712861a344da488d93321a3449f479f911a22fc256868d11ad109e24a87e3095a109c4be868d1275109e15383f50ba617dc30787b70f721bb4371877f0eee109c205838106fe04d460847438bee020c0af888d1136225c44f88950e860a9c2e9868d0c1e22d43db86010c4a1bb433c86750f3e0c2c2aa856b111e22ac0df8e54912317dc04188908dcf220c134844908aa087c2fb80830dce2246268815f0fce0a9c396889b0ba6183c3dc87cd113e0fd4448472d826a1cfa373c269056a22e422a800b0036035416a853106720bfc37388bd02462232373c01b001609a422a80d5056a0b5419c82fd1106112410f87ff054e17dc2e9860f0f721efc37186e70eee1cb420481d907ea06fc47248b984d21154456c3ad0921224e3e68776910704dc3ef484f87ea17dc418836710fe180c421886301be381424a849f1116189433a8e3f0ad621c435188829087020c0af80e3095a057444582ff0d1a21c241bc0df029e381241acc6906fe319a418c0830856109c06f849502be218a415c8890d3221c2177c18d05a6050a134c2ef04d2207a374c83101f909a610f82690d02206a134c7db04d220ac242821f0bee0aa441b8717106a05a40c487ef0baa1f7c3f180bb01b61ba407d4835905620dc38b8269090a020c3ef84d102be1fbc05d88350fc520de13484850036002c066882b04d2006c0058485057a033a41ac16b0e7d1c5e12182d5055617bc13246e98e2e1ba43e0860e905b180c4b2482b8fee0bbc10f85ab8d1a207a177c269043e16ac1774827817a1cfa411c6a310251e9649881f711e51d0e44a86a3115916ae27285ab0ba6189430084d1090619e4183830b124a07dc47045ab8a4a263c31286010036002c2688485090619e406782e5060e0c2c2d58743104e20d409188228e871d0c44a889b10c605dc05e8ca08e871d0c0b8816b10e11d0e39f874310de02f4492474381b608f409182a70bee21a40df89808e7f020c62e814f193d16ae45e888d02462192292c6250c02134471f44f58fa61eda177c60104d2087c2fb89a90602262c27284d1131e38fc33d85c10aaa245c462856b09ea173c2d5882b104e20b44278835054e06fc177823d0c1e1edc376873f0f3e09d429280d901be0d9421e88428b5717dc2d5888d111e22ac4498743037e0bbc11e86ed0f4a1e7c06c89710a4a0d9421e45ab8bee036c41b88bd11ba24bc3a181bf05ea1bb43d2879f0b56148a41bc0db055217dc11e82f10f4a22e446681c313011e9615485f70e861bb439f8275038206fc4774743855217dc4bc44f58bee234c42d84f511ea24d445989e3054e08f417882750e7e1d0c37686e70f6e1e9441b4917922e087a47ac083037a07040df89e311ea15ac1858222920f0a9c2fb89069353087c4d2c81b0d321fda4cec7af0e59265619e827b0431263e04184ad02bd262e1228631058d261644486951105260613a873f0dda25e63db860e92e3037406d889e922f206c34a881289eb037406d89b109ea22ca488c9590d4a273247ec74f0f771ef43dd48e981ba036c4ce84f51145232646489cd0d022722464c6970d1627e2462c083045224da42fc87b0d16222a41bc60f0b46148a188c9c10d122732139c1f711d109a610f8607075a006c0058311091612242348269028204f406985ef04e60aac19c83010e9b201c345881e84e7007400589690e9a1a84352894f106e256431284f50cba22542a4817304e51d364b4801d0016211c4a289cd0d46189427a89c10cba228c2a4817104e706d46774269843e181c1888469075a1224245801d001609a40a1874d05ae06c44b488c90d4a23f449f883712b202fc27a8c9502e62252134c2690d16201a134c3ad091209cc13488069063394c3e04269803a002c35086a504d216c4312885f12b21b940d8891084d3007400588c50caa20c44a78549036a245c12182689063007400586e5036220c4372891199521ffc05f87ee918b19742f788c5106320ac4948830918b007400581b112e222ec48888c492e324a43f74917803a002c0d8893f106e23f4488c0bf19510c4610f840d0832105420b8311122e04fc4ae865b1222066a4b4c68b0d1a2512488c01d00160b5419381b11a6d232648888c8926f15cc10e4531848a14c248bc9690dca25c448b893692e3121c00e800b0dca06c43ef896d826e32a24b4c90b090e06544b6894512d21a8c34689c1139a1804312830d0cba162433b496d803a002c350868b0d4a25644a786250cba15240da8d3a92d321ec09b8cb2920f076c307872b8e5a1ebc3df46e584860aac132431186220eb40a1848f058a020c00e800b0dca))) (q (ReplayFast.packedGroup 6 0x20c0af848502d91b9e0f984d10dcd1cb606f873e8dcf020c0af87e303e6121437586e70036002c3ef87ff0ff6117c06788270fb51bae373826303e60364041801f00160df41ae84e509c21344242815f0e6e05b439686eb0fc51cb60f9848509ca020c268815f01b2098c270873702da1e7c37388170016007c1be835d0e5a21d4438834f0d1a21f444585490c4a37fc19f877703560b6a0b6c16d0fbd1cde115833b0cb616820b6c16d0fc51cb6041815f0016007c1be835d00361cb444d834f114e1cdc12580c101aa3282396c72d069e1ffa396c7ff0f3e205c005801f06fa0d7400d872d016a033c06a87430892092c39b89a08e5b1cb4060880b0e6f152419f81ab0fdd1bae6878083029e319a373c48303e516ae3fb85ab102d14960e3852e84c7098c40944278036002c08880ce84c707cc2418262858b0bf42644263843e07cc29280d9043e0acc0f98485075e0e9400f801b0026002c3cf8427048617bc16a87170dce0b1413180cf08be11240c7854d06ea0cec19c865d044a077414582ff0b7e14bc47b86890dd5109e24287370106006c00580d509ca13440af877f0d12109c39688b48eff020c0af8993122a22bc060872c8e6f2214344888a8dcf17ac159824305aa06ac131421f843e07cc06c879f12a21a2437389588e27037c1fa842a8dcf380c44a8dff123e12140918870843f07cc06c86a3043e180437384e51bfe24cc4c788af090a1e12375c013074a0ddc041897513be26b445783671a2e051c64246e38c0212a433c82890879087e34886a301b21e7c4fa41f381b207cc10f879f0efd13260e282250431087e0f9821f01b10c4608c8078843f0acc409821f04d317fc731421f84d2205a0f9c21f01b2007400586eb056608ac16a83110b36167c2a481b9104607ca188c21f0cb6087c37582d505ae0b3406c822b05660c441d783ad074a16841ee880302d20c6441181f1051e07140e3857d0c4a19e424a848b10561164371886f11f608ec26446e3847a20c43f784c9853a175412687370dc61c4c3ca84c9108e23a405d80fa906321ec43684c9053a175412687150f2920ae1d283ec84e708ec2ea827290470e94407c39507d9200e06c86eb0456168410f82d505660ebc1d2801f003a002c19e828706020bf40f581f10afa06e41ca85eb09f6145420a835c8fcf10cc25a46eb8dd60c423d2c39503e11cf620685ca862303643cf881684e717dc14e8920849f0c2c2b981c50445087e10f8271049e036439e824f043e036412182ad0bde0994162831104560cec19b82ff05fa04f447b87e70f4a1a2c13947e792661a2c49547a5915e1e160918884849f036410f8243055a17bc13181ab04ca0ebc1d6854d0cba1064312848b049e031c09e82710efe1e1442b421f81b2087c3cfc5ff0dcf0aec731421f902e1f9c373821f003a002c3d281b90f3d1f9e373821f003a002c3cf87e703711dfe3bf89c113d61a944a7477f9cae1dfc35089448f3f1b9c10f879f0fce205c3d2c0d9075e0eb41d2824f0efe1a8430086250f4a25123f3c0d9075e0eb41d289c113d61a94127894f0c0218943d2c48b05660c0433b8337067208940c5857908de11a40e3837112c91e7e1d7854d1a791dfe35186a513811dde2f588d88e9b0a1c13c81f08dcf1b9c06c873d8dda205c375c6eb100d1bb6159830104560cda373c21f01b200740058311056608ac19d8337050e18640c5846f1c7607ac1ca85a10a9206e230cc3ad09150c463738e38843f121c10f42bd850e07aa127c3110d421a2c4f7421f8bda0b1406c821f049e205c30082bc849f03641278e3905df17fc15ec2bb0c31093e06c82b3049e09462ff8618849f0acc4e28933110a27d434789eb04560cdc17f8123115d087e42580d90bda093c15982c5043e1894128892b139a1a244e0822b066e0bf4139425185661a8434589ef04561cf419b421f8bda093c162865d057a217c00e800b04a21a84345821f13dd094600e800b139a1a2412842bd81b20acc30083010cee0cdc11285890f4a09a63508806849f212c37386250cba0074005824f10f625143518251843e2702127c01d00161a84352894f10e2087e2a481b912d9036610f80d90dd61bb206cc21f0dda0bbc12780d904d20eb4128874d0e2e0af4063848a8e9b1a2c4b088d68e7f17dc2e98e050c1e13d43bf4251856a0c0412882d7067109461d682508e7b0bf447b473b83b209d470e872685df0bbc376c0d9100d0bbe10f82ef0dd71a943fb46e792d22442213c91b01822662128c251107d0bbe134824f01b2087c177883f0e990bbe134818b01b20eb4128c4430915093e10f80d9121623241808269056a0eb4247818b12ba0ce206cc269043e0364127848504a20bbc4d242518fde24a43f3424f88aa02d4063824f0ba61754481424f849e1fbc11d85f70c1e09443dc440b8dd61cf2127c2a7053a22ea0c3c23b049d0366134844908aa087c2fb842710ca21d443c82a70ba6183c3db86ed0efe036424a84dd1c0a210c06f886281b31b9c441826908aa109c43a844910f20fd410f85d310ca0a9c2fb845f10e6183c3dc86e30eee102c3db86ed0efe1cec06c8111109e20c4444898510560d9c340887f1116180c2b583010cf50366224887908aa21d406c81868dcf087c2138865054e09a422a88750ba617dc22f88730c1e) (q (ReplayFast.packedGroup 6 0x1cea028c05111ad236618e82110469235e029829291a7234c067473b902601a4152873a91a7005403b48cd880e22fa464c37f006622f41f148c58056231237ac7490de9231645e88b8917f10940788466917b1db445dc6f9010922e61c183e2810336442608d8e80ff01fc0048080916b17ac32e4741868a1054020835c842b012c40941bb84ea16b47108740836706ec00781b2813f020c02c8215013d21e623b85ca8ea321e41de83bf1bad1d1e13a87510e8d1c6e3e3871a9167008406948af8fae22ae3dd8608914f0d141ae48a38de21be63e386f8913f13641f8489b86920ec244bc4d907d50d7e1a2804106bd225623a848a91230184013488f8c5e19e2446c30b0435222e027803700ed22265258a430d16291a441c41909111ffe26b84750ffd1ef608c81988f471ef43d1487f87fa172a3d8c7b10b5921f600b81b490f7005c0d8406f880e1242036c06f000201b2387c7b50e1d1e0e3de878282fb05f438cc7190f8a1c82335c4750cd5028604180a090f321cc6de83c31b6d21ce1dc83b71b8921c607a802d014e030a437c13d0915217e27483ec8ce703c4067462b8ce612e2161c62b0585216e1d888578696172a198c3310331212e27383f087230d141c887ea8e031d243804847882a122a41fc3b71b811c963d48724906311d425c482b8c0a180425948278506171c296474b8c02185c3a54823827e066a40fc1371061206e09b8826902700ac035480b826a1f6c05388228e3b1ea438e448d8832050424647fb883a033a198c32106620a4a3fbc249048e009a309c6130b951fce01987fa8fd700fc210835c8fb700c409c80848fa305440a982928f2b07046f744bb80820d8225bc4bb074212da2b8c3a3075612d22b4c5710ad20ec214ac601060e0a5233cc6010cf11dfe01d839306c11dde15d81f08ed318742fc86830abe19923a1c243018e0abc13242c1848a0b02381c0690e061f1437747378222066a379c83f121627c44e246ab84fa09e40b3466b89ae123a31ec769073918463aa876c8c1b0f842e8c7010e921dca172c4e5091d0b0618282c0843f087c272881b05ca361440386850d36207c4098dff0efe1742264c7b50de50b9610f832b10360b9442f81830fc60cac17283ad074a020c63884c9029e205c6ad86b5097113262e785f7065614c43f9861f0cfe048c3ef818b0fb60aa430684358f721f343e5863c85cb14c43f9818d03121f7c09187e2843f0ebc1d2808305ca10d426486cd043e087417e8219039e15da10fc16d010631941d783a50af6087a264cd8510ae132419e82fb0ba31fac0fb87f289930b9421a82b710b6206a21acdff0602263c26487e285cb05b40418c6505ca053c67f84351bfe0c04264c16d003a002c04187f3024633dc3ef82d303ee1fac67684c903610b960b6808318ca1f8c0af882b0d5610d4337821f8fd6081c682416d8e86206c10f816d02d20b5c2e8833a843f087c0b681690c220b942e8c5d102da05a435784351095184642f85d18e86206c10f816d02d21b1c172c82b0fc5087e423821f0fbe05bc2688806843f211c0b68743043e05a421a881b05ae1abc19d421f8e86121440d416d8e8605a41d683a50106087c0b6815f0e6e12cc1728955139218444fc869310e23612172c16d02d2020c1d6815f043e0e9439b84b301da057418282e5050e18143558495075e07cc6c284330fee1ddc2aa857b0afa1af44b2880b103e1fcc40b85d10bf2188433582a30c1a13d627a87d08eef05a40b686ab0fd6020c43741f38cfe07ca39bc169010605b40af87431036136c0f98d848d57020c3ca416d843e1d0c0b486ab1b0a1ddc39b816d12a91cde6c28743075a0e944398847097a112439b487382d205b445947778d56361410f83ad074a12e442388a3112a1a4c45a46ab843e0eb41d286ab0972212a355c4d5109518463088954843f1aac3a187771026206c356821f1b091aae3a18169010621cc35586b712aa27240ba861111fe22ca439cd850e8607cc40d4871889e1b4a437cc7910db081c6c148638bce1222427c5e705dd1dde3bb87f6886b0eb41d28083097212cc21a816290870c0435c833c8e87210c0b48083100e1d0c431886d0fb605cc3f1884f05fe0cd40ae82cb051a1fcc10c81f70fd521b64258743108618dc1d6886d08861222436c3ad074a397c18084b2909705a4041815f1095218e421863710bf0eb424747439086020c0b488070c6e0eb41d287f70d3e1ddc3a1817b1b0a1b4c0af87db089e12ca421c84309a2211a42dc8170d02207a421c8430fc5215e04182fd1329210e0b4808302be136c0b4884310561fda427c08304fa09e40ae482b810620aa3e9c7d30fa1210e268884310971f8c423c0830296051c63b484382d2020c4c7815f09aa3614343881e907f242c4a8483788e6053c0944831814e04a23aac7c70ea920ae17f833d04fa0572413c0a7010a208e09488039c161bda3fdc7fb01091ffe20c848a8ff70d4c3f7c7010e921d623cac30904320a340ae47858ebe1ed4383477f810624da3bbc169003e00740058013074a020c3a1815f09620c340ae8e33100e05ec3ed47438fc605d440347378fc605c43ed46eb822601e2373c0bf030d18464e4817b10b5098e2fb861083e707cc272816d8dd6098c0f9816d07d21fea0b6c0d904c607cc39b86e709a2) (ReplayFast.packedGroup 6 0xf5c3374e8f92d21bba4f8c5530a9a189c4f84e8d8dba1bea745c3d902aa0272744c155032d3a1e70889809d0b0ccc11b4e8392d21daa3b9c70d0ee5259605389649d031bd43b94e7f80961e0601587809cfb193c2444e7b8a220d8c207854c9cf31d7c3b749df8a72162410983db013e277c2a64e7782aa22e273ac3c5029a0242739c5390af539c6386863c9cdf02b41494e6d81e2034a732c41d01a5222e089888a9cc707541184e5f8f5605660ac809c9cb71d541aa4e59809a0f040464e57886e0dd2339c02f06a601a420386728f670f5402a83770f660dd272ac055068e0e343cc4e51853a182a726c207125d392e219852d06f5392605388a29c8b141c28685ca935b1c6c4d64e3f882a0e1c4534965868601340a3800712c938f626884889c73047408582929c6b1be43ed4e3388ea1344245848f082e103442dc64513ea216a717c14b101538b62f585169c4311cc1e186da8f5702743d58e309c3b0abc1324e17882627d2706c04f1285381e0ac815b05251eae18487aa9c0b00e40278e189bff1bc437c893e887710ec2024dfd8352009a6fbc14b08e6202a451c14b08e604a23cdc4e309111e0609c88a318e11dee02b8059052516b63bd85ac8ef31e6c3bc471987ea10a420488930f01107e49d850b083e21e41a2841901060f6426883b10912189c28980af1a1d09ae38c817e83b709ac39381da820b0454082829298d30d1c6344df5828a02326f9cd5b02fe1c943844def806e39226dec03900f136de02f82929ab70f140a6808c9a7300dc20c8113019d343e21784049a1301341e08147026a33de0468e11010933b6103809099a71954211849086bf0d7c2e54cb38a2224ca64fc5111275326602380688fdf1fbc0424c7181ea01a2634c53911ed319e15981ea98bb005c4f74bf7878a053c04841a5834a009a521c4eb091d24de1ed893693f304644a147ef8fde0d524fac53d13e314ec2e54837814e04dc41b49ef836206d4287826493d721e42e5853d0761279e3b0878a93c70d141d849df905a15e24edc431080927360ea806a86bf02bc20240d78a220d7a068c0d7001a03424dac50f0a1226d24e4c6450b952716283850d06b221e424885470761270627b81c10a4617743d087650a09226e32a864510f2226c2e549bd807a06d401080ce936b21e4247848b0c8a1cf24d8c9b10109228e451808493631bec264806891d3010428888e8935b1e2c25149a99c2224ba4d0c39300f12666327854a932b0104288836293271b5c36a86250cf9263e18386310cf9261627d852c93030f1c103887292fb0e8c2a64979813a015c14949338a7216242a6441b823201da207c53d0a76103c20d85ca91b300e42c481e50462236411b820d126625d608b8e0c86230df418849718dee0212337c66f096525b607380eb004d25a6707808c92cb1c140464961802a01e24aec43306e51b86370863c92b3046403f495580a201da3c4c7890f412546199858d0469253e01f83628a27142c28985ca928b179427d8516928700e40f2807691bb0c7446e493f8056021249dc03f08420d8a49bc2131c6124d6023808c9267237403b49318202043c14948c587a60dd245cc21307b60282439c047011d1f361ea805b01451f2e0a78837000602323e3c02101991f160f081e905251ed61ea805b01391cee015873a8f67013c71647b18c0a37ca3d7c3b511891e761da88b88c570f5c31547138bfa1c4a3cac5fb0f291e661e88e3c8ea317ec6f745238bf6148a1a9c34106a50d5e1a0835686a30d041a8435586820d52214c5fd0851199e2fe8e048c1717dc305460f8bee183a215c5fd085517e62fc86668cd317e433446638bf2198a332c5f90cc90da61a1836886df0d0c1b7436d86860db2126c23b04990dae1a1836a8587091416147498ea20ed443946e18e921b8238fc7490e3d1c363a4870c8ec31f1c3b040078f8e001a3c3c7990f0d1dee3cc877a8f371ebc3ce47898f9a1ec23b3c7cd0f951d963e6879a8dbb1ed436e475f8f6a1d7a36dc7c50db51b663e286d88ec71f143c445ad8f6616b21cec76507391d863b1839c8e8b1d9c1ce46db8ec20e7213ac74504e9001e36d80068dc31b8400346dd8dba001a36cc6d9000d24be1e08e168eff0d143bf476985ee1da2292c6030a4924ae3008e4489770d1425d46ed8d721bb2492c6011c7d24863018e2e923f180c71a437b868e0dea1b9c34706e5026e041809a9237020c6fe40a38106028a33ac6010ce90b1e12282c68cfb180433e46778c0219da202c349080919ee300867a81670924059426584860992297c6030a5d245e3018df68a67180c299452b8c0614aa48ac6031be914b6301852c86f30d1c1bc4375868e0dd2280c34b0a010d6e1a2835a86c70d141b14361868a0d8204ec0830139209e0418e06887b181421e441f868a107a04fc3db013d16f62de88268fd70d143f549118d7a1e7a06cc67f01b11ea6203848a8f1b1ea43c6490b80aa043401b8903871a01e247dc7550de1107e020841f0a260d8a47bc3d3076121e623c887891eb0d1c1c387ea91e70f443f348ef8742122a3d5c20b05251e3e3c787aa91d30d1420a836291cb19842b248e187b6084c2bc435d80760d1420a839306b9234e08688d291bb0cb402848d7809a0d0c37887050eba01a4035808d011e0dac06e82f5037e)))) (q (q (ReplayFast.packedGroup 6 0x90411f80331d1a3b1a7d7c0391f5d3fb61e4838b10bd3fae08c87229fd3135c2454def871a37ba7bcc03d1ef11ea67b087a91d8d3f9e1a087f29fcb03d40614fe388f23912787c04b1e1d3f861da83831eb13f7e2708ede9fbb196c0b08e3d88ea38f2168c2cd05a206427edc59507dd386601c8e189fb30f2c1f54fd7874202727eac0c5004d11fe23f83b09f970edc7e54fd389c20fc242bc34910ad39260998e489fa3016c3cc4e63840a398a7e7c58f1c253f3625686789f97130c1f04ed587023b527e4c38f0fd53f1e1e2808c9f8b0f2c1f84fc389de0fca7e0c04f126d37ce0a68df29f170f2c7c5490f830a3cba2eac5d5121e39427dfc67b052a0c0416f41878bbe061a7dec49b0ccd38762fa80cb1c393eee0e1855d0ea13ee6153860a91570aa478f47cf91561f3a3e4ce470f913ede0df81d88bab17541264fb585563ece2f78e4e9f63031c0a14faf83ca06d27d6c61d0bf10c0e18182c69f570eec4b4c969127d15961e38564862b173c18a4fa98a06101c1ab4fa78ca6123a3fdc00b00361fea7d2c28d04453e8e31085f89bff00ac0238dff00d53e862c48ea69f3f0ab42f981ab04cd3e7628187ee9f370bfc19c42b1856209927ccc2b10bd2393a7cbc3af0a9d1b862c986510a9d07ee0fd81ff0dc13e5632d854e900f202440380269f270e241f946eb806e1baa386c70d0f213e4632c85ca9f1f04d40424f23878a3c8a7c6c3a90af93dfe02583831efd3e2e26f83ec9eff3dfc3ce4f6f8d8a066a130c2af04c1158e02d87711ede1e3c1cd856292bb0f444ae45658aca023a7c4c4331e7d3e1e2488451091d3e161098eae9f07044c03f4e8f9d1e01a243ec00910f91596385878f0ac93e0627d852a9eb70f247ad4f7f9d0201aa7bece0f13013dee02781e903c21f4404d4723864e208a390c45100fd022e0a381810e461c8438d8e0f0122022c1cc800302513de612c81b09eef077c0d081b09eeb02b408180d29ee7079411b4f718a1e14242e54f6f87aa1dc43b5878f0ec612942508145084a028c1bd82050a42159a7b6c3b707c93a761da8e9c85e308f417887469ed7013c1ec87aa896b0f0425a48bf8df6132437b875b00960efc03488bf06d53da627787bc9ecf0ee41f14f65836a06cc0d1825b0b953cae26c8f2a9ec700bc1c283529ec300cc1a944b58eb6383c0268ed5011a109425a43eb89c20faa7afc20f041604243e881988a8b0eac2a284909ebb0f242708f5b87120fb27acc04b06d93d5e26983ec8f5304c43d44f5589da0fca7a9ce1f1d553d460aa87b48f330d1c1c387989e9f200c0424f4d80b63d2e1a387989e930c8c0f182369e8f11d43d648fd853623f2333c0df0ccd36de02e8db68ba300c404285d11de13d161e483cb08791f0e3e1860e9e8737647a0c37f1b913cfe23a83d109653a4674880688f631ec42324f3d80960e0403448b3807a22cc0dc4f3b83b23ce6395860e9e6f0fd42044f358c1a021247bc34711ed06ee27b81ba9e6704d47634f3180b60f541ba4f2f856a0ce23b2c7650f713cb61c283e09e570f2c1f64f29921e061a793c3c11da93c961dd83e09e47053c49a4a0f9412282c1a78a0e9e4305040684f1f8ba6182a78ec4ad1e370c3433d4f19838e01ea289c5131e2f01041b14f15808e3a3c0354f13827e0b7a788c0e302cd3be60658ef89e1f0e1401780689e1b0eec0474f0b87761c0e0238703011d3c265948385175d3c1e2b783769e0b011c0258b389e0704fc780c65309251f2e7058e0f078a1f2a77fc5851d4d1fbe01987ee9dfb03a40134efb8c0618042be4ef98bea099a77bc0e7004d3bd6023808a8f271f4c3c94ef387760f8a728c5d51ca13bc61da83e29ddf180c30085769ddb011c0354eeb807a0332737c03d01a2033c1218e6e86e310f41b8846e92d3011c4b486f6894f051421284a6896b051425a4ee980aa0dd2773c38506fe351c72a8c229dcb1bec37c87570eda0d4c1f08407097e124a771c04d06d93b86184821a80031be4707800101093b7e1e783ec9dbb19842524edb871e350a76cc2b903dd3b5e19382329dab01341b54ed389e20cac0cd4ed18ba20f92767c02b008e3b36439808d102601a417a80db037e1cea000c00101193b2e025836a9d9318441a94ec780660212227c38d00fa113c1ba4ec584e206c2761c56f0a5b073c296492580ca241a254c62509522492760c0270fee072414946278c4e18a41d84ebf85ee199275ec009002e06e275dc2171d73054c0504eb786fe0f8275ac4e907e13ace2ea860e9d63063416983389d5f016c1ea8e309d5b18743324eab8bb20a843734ea98ad219da16cc2d90e8523f605f80fa862b1a64151860b11fa0c52753c5390a9d3a9631286789ce3053c2398e7101193a8e23a83d707613a8643c864509113a7e2c483db0af139f673c879c8cfb0c3433e47ad89c639f22d4c40513e9160e2c187ad0f461e0c29185a9085115c61d1819f8ae212cc1868676833b067c0ce87288ce7132433947898f121e5214cc299049a076439cc99d0e711ca60ec87290a093a760258781005e0d04378875d0eda01a41b583e101e6130c0bc80850fe61bec38c87570bba0d5274dc15503313a661d5854c8e531d943944e978756122a74ac60b11fa0c4a638c02d18e13a4e206841713e93a4674083e08213046c08482928cdf) (q (ReplayFast.packedGroup 6 0x21e25c8c48f0926105c43c4b8187423e1a5bec20f01420bfc1194b61835e37f24e6c045139a21f20acc05702b12c9e12c813b16212c8e1a383970ff92c4619382e2961f0eac2a74b0d80b21eaa0a8c05b0f6a05443d54b098c06181402d837a960f154c2a2855082a7083c0a9809a947f01cc03f4a35982e160460c43e78cb60f9a3d9c60306f501ce757820f0f6a0f547e0804f03d21ecc039837706ea16f40768e008f6707a4757820f04161ed41ea83471f82013c04187f70f662c2c1bd86030a322df2519cf4b18a528c62a583ab091128b61df8eca825f04bc7e54a2799b213447248dd291f70edc459c4730db5200e12c88b3036603c40ea806c8e6306cc75e82271c61030e07a8c710006030a37fc1e3160d1b7e706811d07b2013c72f412b88e6052c09546dd848609141704633870a00f40d981b903aa008477580d501e2101c03688fb1ec518461bf8ef083cf079c03b406f80de2e421f3cf950756123a183c4c31ed90b461a9861107cd0b3e1d5855084730df47a542038cb6154a037cffb00de2e7204bced1010902261ec8155014101be0448eaf012e16542c4806f04762e04101822d123e08e4167854903562fac16e8a27146215841838a32859f0d34757839705a20c14050809b12f20b3c75e42d1847a28dc5938385179908e60448203045a2c345c081e303ba08e41498057013605140a886ff16d5080e044832710062daa044c0970b2616542c4806f044e082c10782290111026600880250361022610286df05a2140c5b589210a8608e411e823b1702022402d83d50f6a0dec04c8b0b04a628b2044c241047a08fc019834117d614dc10187310dba02245df804b16450266041823b0132054458882c704a618cc3f883b085a31b7c11c823d16d62e040d9825304e20b445848a3514762fc451f4b09859e25e407085b9058d200e1a08bd9026a200a583c253036525e61d1855085a3180433d83d901c103ae2f98e4e812f025c5ce40e78b6216fc28d40e18fa225e204bc0e7012e0384119409781ce025c11b80e1864e2daa04bc23901ce03ac1058b81041e020c11e823b0356078c3f88a2d160e2c2458683a3012e0a4c2a78dfb16d603841684b07841e082c0418095200903ae073823901d601bc74c85531fee195c32386511fea08cc105820f0cee2c3c0f1897d16122c2c5838fdb200638a2583c033160e2daa584c23916120272583c1d50472025404c8b0b02a21f447008b06961f08f411d8b6117d607bc15682b9145a28cc16881551d85039e0738b9c81d7084c1ed85391d3e24dc2bd823104660284075830d05663802073c23901ce2e0480082310466026c0f181dd062e2c2602b8b0e81cf2c240419001046208cc1598317161a2e0411c823b03ba06ac14987f101d6039a800c23920021b7e10286dea00b08ec0d581e30fe22c44073c0e71bf51b7e5f58537026a1b7a584c341161204d4746804512fa0272801c451161a27c414980e708093fd611e823b1fe9400610983db0a723a7c49b82310466028407582b3062e38027ffc40d09212c4611c8b0f961a0a4a583c37b160d2c2e30280ed05252c260a286fe960f2c1c5858b0f16122c442c08f7e9007011474646ff848208f401981351006021236fc23d047e00cc04286ff0dbe080a5f8c68d17e12f66120823d006604d404286f71c16049c451814501460f645ec4f6b8db21bba77bc65b027e19aa761cbd90cc22fc2472c3c311c92e6e797823696fb013c04187c500e63bda59fcf6b0f8a0c8c11b406f80de2e72044c0890e8a2efa044c58117e101be0448b3f173616542bf865b00de0e8c1ea85510a062efc5e6874580660dfc0978ef080df013c5cd85950cb608e411e823f006602747188205045240040378b0b0a6e080c36f86ff010a04c45be82e31c1a094c07187aa80df081411e823f06820ee476185510a0614dc10186df00de11c43a24ec3840a15fc29d8ec31ffe0df41bf8377177d40065cd858917d53ffe11e823f0a6a0eac10187310dbe1d5c37f87710f5212fc1f34b9b8cb602242a785530756140c0378b9b008a2cfc32d854f0a6a0e8c11e823f1c6208141014ffd872a3f6a7fdc089167d3fe612c81b29fef08f411d82371feb0b3416a8a2c9ce30f147384965878225927dfc8351f7d113e02a844e9c970f447254ed587823b522eac29d0ba93fce2eb824c9d630aac7584e9f84263a7a487c2ff121d3dd601b8f749eef00e47bb4ee387823b8a7d1c2f31f453c0e2758f029d670a747594ebb87b63aea687c47b1a1d3ed616a8fb49df30abc77c42d98bde0b62385c5e505dd0d5e1d1854e811302245c8406f80661cc436f87570dfe0d5c0378ec68113022429c8beb078e14d41a0823d047e081c385406f826201ba044c0890cb60d0411e823f0a9e16245f583c7040e14dc385c2030dbe1bfc38587451d8e04940484bf7897e123a5cdc0330682090411f86d91d1a1d4c098806f06ad2d9e3308a7194de292c34c8a7096a304bc1f147ff864e08da0fcc8dd033504be308835481130d04120823d01122e6c1e2814f08e604bc38e8709073a07e45fb4089811204dc5a881310ffe2d9a7f8c3cb1c513fbe1e584df1c512d9e5b380889007200c09340898682090411e823f1d1a3b1c37f86f70dbe382c093812d01123fba5b3c13516cd3fbe1cd82029d1b) (ReplayFast.packedGroup 6 0x12d25cec03719e609647bc80210226033243dc13b021a0c9c43d8191033607940a284bf1e4a1dac7078e591216351a498cd29027621ec45dc1e51aa921ee08683270ffe0644116857f028a081481f4633824218cc63e8c6f03ca3fe428181350fdd18ce0908c6b18fa31bc12c887a842301dc46e8236824300cc09086331b1e30cc63e8b9d17420eec1084633824222ec3198c4d1a9a04d43f78dff0a0607547fc46338c6604d401987ef010a140c37c876d1de615fc1014633877600cc62b8be317ce0846108863291770484339c03306822fec63781350fde02143f985030df6101c26488028c6722ec8214211877600cc0b58f2d02df05bc0bc8e8e824300cc1a086331b1e30cc6858ba3173e31f45ce8ba1077634ec82186f90eaa021409886730afe08440ea812084230d54281803d042206d40d089308ce700cc1dd8b9d1742410c37c808502621d5401e80471de641343b780210ce524c6498831d046d07f63a987591c1e1bd40fe473b897e0f82319c0330e76096472d8c6b1a3e304c5b78b6b0776410c37c8755010a0d5409885030c65396e12c813b164e196c0198c5717c62f9c6ec8c8d0c660eec2818e5b20851cee0198d5518de398c1aa87ef0ea61d643ab8e0f0dea1dbc39d8d1f024a304a39dc7590dea1d4c707813100660c9c841873b1899398e7318cf2a1071d5c3b7813b1e2b3c9477984bf0afe0f9a731cd4d1aaa140c09d803305a3196c1018e1b210215fc1d5840717ee0b4270dc65b0aa107f67768e6310e504960238eed07763bcc04781d51c350486023806b0dea3c54090812503fa18f27b5c5811ecd3b761e38473029e3b72090c0471e2a01ac0908f6aa103196c583507f829a3962771c0331a1137be02a8dee8e233b8c7938e59125e070c3a887111f7941f6149820d046a26f6180857a84230d541a98503080e26f2106c20d0421406e124901aa0f73d746a35079865208da83bc243048e06c283ac3951c313d562cb8f549f070e547c15073872a3caa108c2110525397e1aa83530a06101c72f4ebd84b23af468487cb188a0e245195071925e1574771506f879241ba72fc03d04b2050472f506f87120faa807c243201d41b60198ff904b23de4281802106aa3bac3ac80f10dea3262061c0f5018541ae32981429c8300f412c8ff91ef200840d18e4101a93b0e019813901ea1f6c3f786fb0a06132438780c380da3b0c061506982d63bca49ac50310f905ae1dd876d0ed61dbc37c8e0f099224fc49a816b1931419e19482329b7f038c08f4c518cbe2224346869314c131266248dbf07023142624c37f070a3122832c3cf10bd418e3ad8eca9d37022410784dd02aa4024745805907b23a6a830c1c11e770a9c79d4e9b821203841968e9aa0bf0c9c11643df89820f7a82ecc5b20b70e046e65059840e239282bc05506f11966324865910f2172c206843111de101400a837493f3079443e89f8a0ab07543ff505389ca3faa828c2090109413e5958b2905251cde2778736a09b2e745d080331de61db43b5876f0eaa383c26483551d9e140c7d78c3290f700f408681e510f6250a825c4e9091d1cee0238c99102603c40ea81910e7608b2747c0471d1d41261f48598a08f1dac3b78e0f09923b3a822c021001e0352821c6f10e0a3b3a820c4e5202540fe1dd8ef30ee602427c3c111027a10647c39024a07b11d425a503b827a234a81cc4e91d6a04f4477503786fe351a81ac37d206707944ac46d58bfe180436a4209878e011c37b86fb1c1e1324046808f041201a2817d02f033540c66db8f4aa05f038c0cb4ef58b2e13cc1f94ec99d920f8a39dc145040a3bd2104c0db05ea082439d502d8df21d543d44e01873e0fc239ec4170e7917e62fc814b1c01220e2708882a05704dc04250298282124a761c1d51d853c060a08f00a04f1064068502589ca106424942c3859a0b0a80ed01d19b1408e08884e5027a124c0ca8fb501a1401e0888419200d40861c08214816f02dc034501f877a22ca80ecdb91a3e39fc6264f4f826a3d3c2fc501b8486034a3c9c1a1036917e609a88a2899717e43c984caa0330dfc1c28c44a02f044c48d5015822610642375013827e124a808c13719c5403e1558292a01b04d409b8ca2a017016c1ea837717d73abc0e78bea8c57135c23a862a866313c4198425784ae0342096c71f025940263028601096d15d602d8574a00f04f406750058276096406845758866055426e84b706f615d405150038d5e24aa1a8c75506a1400670e82650bde124a0f3c6530dad045e01c811703cd3fee17e83369fef2c2c7fac5ff08d93e1e7d980d09edb02b4013417d829605f47244ee1860219ea208c4111dc1246e20c891a9de314a41bd49c180960ed4017876d0ed61dbc3aa875b09923d8c1aa8f59138201aa770c0af1a1d3b460d185008c9b1064271864d09153b0e12581b29d3f016c219837a8b5b0fd42d68f368ce319c431a4e6d8a060d4272fc0d5004206e205bc0b70db1185630a87be9c0305fc0528e6c9bfb1cac3054dfb8486091c0db4dcf88be11642444c1987720ed46e74c1797ca38e25f8c0e305252c2601081b09237096479044bd87aa2c2210bc4bd089212e20adc21702b6246a251c14b08e6128a5f5c7b51dc23aba5ecc1450f992f366dc838118992efe5c8848b0cb221e2326cb910c9a))) (q (q (ReplayFast.packedGroup 6 0x33643398cc319be196c1e2814d1d4e02441038ce48cd7080c499855312fa330c3278d8f1a16365c6ca86731c5204e46c88835090a198450b4211800e030c08180b7033a08440fe8cc30cd6140c3f781391a1519ae64589330aa607940d98faf0caa1b9413281a10fcd06760fe83410afe16540ce866b1a3e04e43ed87ef0fe61bdc28184071c16363c32d8e1b0756289c244466b80663bcc3b686f9010a1f6c098887b1a1507f6335871103fa24c46c741fd8cd61c4401981fd0fde021428186f90aa624cc3b6864f1de62d566ca85811b2d07f609b81fc8cd716542bf81fd0cd6363c0198ef316aa1db2335c5930b12165432d813f064e19ac588887b1ba63efc1388ddb16ce37720fec19d0e22330a0cec0330afe165466c8ef30eda1be4042813110f6330a05bc103000e030c5d081fd16de067405b8c1302721fbc2818203186502de02380b70f0204c41f3cd1f07ce342a0cec103000e06740614ba183fa2dbc6048cc30066196c1018ea70a0633941aa8f7d0ea52dbe03780330afe16545d08b6f189a347c09c80b696df0eec779876d0ed61dbc37c8e0f09921f6c6098b6f1d9d2e866048ca120d233620fec19d1742165475a83a31f2a0ecc019897d0a060d540fe8c329743313466c8137016d06760ce857f04222e8409b80b718652e860ce857f0422330a0cec3bb00de00cc779876d033a2d5637c902a833b30245aa90468187040c630819d18d604e4061800706821f6c3f986f9080e1db45d08ae9190d2e867e58c8908ea39543d68c85174232425f3c35506a62f8e2818407160d1c4609f83270cb60b8c1018f9f0ffd030e0818c6100662fec0ce8c6b02721f6c3f786fb0a06132438780c318dd0676003819d190e165475a83a31f2a31f20cecc7d020631840038033027e0b4428181370fdd001e0818c8d000e37640ce8c5719c61c4469487db0dee383c1ca8f5d1e56372483f8de08e2313a47f58d92833b338c80880b6800f338c0038c5701721c143ae876d1e4a3bcc25f857f0e2234a45f28be9033a364a388cef31e4a0d0409c8fcb0fde1fcc6f087111caa37220cec7ff027e0c9c0f481e1205e065c712823281731be43ed8d2920a6364a003cce307762f9c5f180330682011c05b819d06a602e405e8c99000e3c2a645c9330aa634fc3278cef0fb6242e37c876d12152e8e32781f49743131c5cec3b51d6d2e162778e2887cf13841f340b780660d0405b4b3b845e1cde13d87368423080c108887a83eb154c5878211091d03de0a38090816f1fbc3f980850df6132437b85dd008e37fc64c80f7016d001e37881f5000d06763aa904281ef03dc0ce4b27817a0d4a574c59515a70e5427083f2926313bc1ca83f2917701541c6807d112b0bbc23746a98d5212ca401c3cb09a640f23f3c22f0e6f09e41114121854a011c439808d037e04821afccd3092219141af4721851e088a377c475027a3fa2339c4d31fe118ce59c8b3b0b9512d61d5849087170ee464543039c1e1d6c38842f5806e40ea104c4d907921f9a090c0db05ea399a086cae90d3a2b4a081c0330242043408182090b2a31f41818c33026a1fbc04285030dee24cc4be8e0f1b2a3f6c1c58e4d1b190c0e5d0806f006604d43f78503126641446ca42099b26040e18181210b2a08241a681030fde140c4be8ffc8207165401b81310646079412c90771ef23d2411882371eee008418b8eeb0446389c08185391dde41f2181c4b5041108460988f9c841304340908033068208440378303026a1fcc3f78085080e140c37b86fb1266132410488031d7908266118033170a08246ab43238cb6080c7ca8b0f0a76334c28d43038ce60432108c10d18ae323410881d5026a37fa108c2110fde140c7fc8d54842304c48368d548323134c44a410d824206441818d0b006e04346c98ba3173e165439082108607064418181911a150c0e0908c3318fa364c2ca803320723ad420383b303fa0d4a0c8c12106060c8c0f281e10c6604ec0c846339cb60c8a0c8c10d064e06440cd8d550b2a08cc1848e2704460fbc29c89331d4e0e2c4168e030aed0c8e191813b0c650c8e01b8b6d16e234a42ca8231046e0c5c1918955020633cc14981c91ef118ce08683270ffe01fc1f4819a86070c0c098813b182631ac6ff87ef03aa140c7fc8cf286070484319830300661cdc0ea81f918263bb437886ef0eaa383c1aa85031266260469547378b2a1ffc609906d19e50c0e2ca8c6b064e08cc6378259164e0b6c32383028c67048469481f9864e1cda090c033024218cc0fc88bb1b1e364c1dd893102621fbc04285030dee051c4998e0f19da3652498cd93077600cc09a87ef010a140c37c8ee512661db43278d9512173dac6cb48bb806612d445d890b0262021437b8d090f9636e472a8dd292170d0409a87f30fde234e2038503210122ee0a0887b80660b4428183550eae1dbc78a44b5917605041a68e411aa907e6319812100660d0425a8d8f1a1607e409887f30fde021437b86f91c1e1d6c3b6890b1e4a3bcc6c68711a0e21c420fccb9f174607e4390c1e51a7507e6086803700ee1c840fc44b5896a347c09d810d064e066c39081e51a991c8608680370e42234a25ac93110f612d45ce8e5b83ca33ca25ac03302621fbc04285030dee1be43e5876d1a463c947798e55097e15fc68b8e9912fa) (ReplayFast.packedGroup 6 0xbc0a0865b17ce1d4c3ab86db0ede11c45fb8f2c94a71b7c5298d4d005e0e0472f87590dea00bc1c0804b00d203c448d4a539b1e28a6017838114523a7242dc3d908ea134441584750832104471e865510b528c61bf8c3a93fb0abc80046df8dbe042c62686df06ca042c4fe8bcd203927f636f89fd1a3e33640258da314a61e020cfc3a309a210bc0cf46df9462042c59f86df18ae30241bf83bf027223243f78b2b165215fc2c08503144e316a36fcb3f0dbd07be2c981ee96d3164c5134b3f86fe2cfc43d8e9d19c6330c5a5c65b14812cfe1bf83bf1a52328451f83e31e5a3dac2bf84bf174634b251fc76d0ede1be43aa84c9127e3d8c05e8f0e946327f40858a31147e30ec4748c5694a70df43a04a3f870639fc6658415132a338a518cd2913fa23a46884a2789c6193c5188e930a95079e19481e693fb35340858c23070633cc73f8cae935b11dc7f141ef8c9e154a0f0c651065207845b386d704160aec0f7495989861562498ce3d1a1e192247dc4c70b020f92469c3831cfd222e1c18da290f70e0473f47ab884a28b2399c10b18991b7e0858c1285b30a9c0ec410b8e6638141c9887b0e66383408c87331c0a0e4c085411d93ea386a085c73303ca00e483b810b0e6601cc36f8da88217042c0398d1082171ccc0f2888b11a61ccc702837d1f961db437c87db1c1a01cc0278ccd023a042c16c87aa91a71ccc70283930e6601cc02790751b4521ee0398bb08e3f1c7c72447e788e626b440f455988e6052c09a83c31e9e021400286f70df21d8c47d876d094a156418347918cb60b7238fc4a30e3e1e42399c0730e3b0d746a145bd8b0236ca2ccc37f1b9510fe01c907685b33814706845908be07941d088ef1b9e1eb432d82d9036615245cd804f041e026c17f823480e701cc1ca8fde80e701cc82980730232383469d41e98c0a11a20acc4e515ed01ce0398e0d03d21664107820b144d01ce0f48599041e10fc039888b17162e243e280ad0173050469c4073887e07a42cc820f00e616f47e0838d1a52353c5c58b891962352460c8139119215fc05c83d902b22cfa21fc1e91a790e765b98b75052507a60f485991c1a083c03987e703d2079401c90770b32222c7068931041e082c2de8e39023a16bc13281b30a0600cc1aa87590e021f6c5a541e98b32083c105834d073a222c11381e9022600dc027808308320c8c80d887b11a63dd404e895902c10e7651f8073071a24c42cc820f1f821ccc5bf8cab073a0f640ac847509a210fc41587c4873b0d043a48d4b13fa1c746ed853708e60e72399c65b00e60e342cc820f0b7a3f04399857f044e290421f876d0e920f8a520c0330df21d54042835506a604c45f147338cb6080c58781f50a06114439987ee947f3f0449885bd1a7e363c654813907721f6c3f786f90a061db451f8c8a92b3044c01b847509a21064415901b0f8924c667985991c1a083c03987e703ca00e483b8e0d041e082c5b48e38887f013c1ec809d02b22d9c7e0808308ea1f9c2688fdd00ee10fc00884b3076214f433b432382820c8a469c39f12fa0d5c2f5851b0b7613f47b6829290f703ac7d985528fcf196c027810b08b2373c7ee8fd68b3301cc2de804f1f8238c41d083d90fce16640f280751a7a02e420c8141092221ec2458653209208ca43dc419028212447da8f208b331f9c0278e31074201cc7e08231045a21ec70685990d8a373a43dc87b1a791f9e027809b1c6201cc2de88d303ca24c44ac8a410fce363a520c5bd00e6013c718809b11a6079449889590fce24c42de804f1c62026c46981e512b207a41d083b3006605dc7cd82330afe0f8c3b68a298df23e3a4acc3a3145124c672d88d3809e38c41ec809b00e616f4118822d0afe164c17f888b12b224c41d1803311a632ac6c78e1b0a060d543a98e0b13fb39246a548d3876600cc52983e319521db437c8755010a0d541a9813111a525660398231009e026c11682ff0b2633cc498ce0d01c60ad422c8fdd06711f9e0a0865b170107862c9906682ef10643d640b99bb234a46f08ce31f9602e43b6407380e624c47028b83009e38140a9895903c205dc0f484e50fcd24c603989591c0a2e1c5c18f7a82ef2e1c5c1897480e716f47028931174201cc6798225041e082c0198d4d16de351c1da89fd148205dc0bd8f34974324c4107820b1c0a01fc5b7cb87170638e25b3c59320f1289e5f48c169263013c71883a3013638142de86eb1262289c6798a29945232bc529c3b302721f6c3f786f90a061db44be8a3f8afe0f8a514c34d1b1e386c7ca865b01ce3e7c11582dd060a0b1a513c04f1c620f6404d807f01c608b450bc2ff02c124c602786eb1d5e38142de8fc11262247c6a78cf51a9228a45298ce31bd204e42ae85d0926338147e08d3d046208b443dc3290b3116f61be8fdf06fa38140278fc110f6082c10785bd0e6921ee757837d1c0a1cd22dec4bd07aa28fc1bb85bd1c7119263248f908b7316e473047e7844a06647fb8f5e8e6b40dc6a640af882602bc0674711826e3002335c13b0cb640921f3c80309a61bdc3a987a8842311d447941f983c60774149419d8222246a081c4191e01030e20c8734816f04ec0fc4007816e030c0038103042206720fec4e11c5106760ce81fd006619ac28183550fde1d4c0988e0f0e2204e41f347119942)) (q (ReplayFast.packedGroup 6 0xecc1da83b70772351c6a985751aad1ea669d8d350cb604d41e785951fb60df42a985030fde3b6a27fc1cb09fe14ba178c0db05e21f0a3c8c6990ba91b9e14d86e68f1317ec27b87888f170a2c14089f08f071e0c3c58ad70d222bea3c5c68f0d4e2b923c1c6a30d421a2456d46dd807a09640dc466f8d022922319cc5114c9140629d85008c1b0d1475145c99c620c2404e44038c9e3bfa0a8c3d502a103a620180e9016510fe1e783f08653011c7e343079cfa3f82030c13f00c10b8602d83d506ed0b4609e8111204d049e0938be480e701cc0034127824e2e7a124c65b202508e629c8ea2824f00fc00140ab82163602030c24504860c9c16d4043870e10541ad403f848a090c32d813f05c1000e5c9804316da00fc5a08147026a3eac030837d0156000c3ed8ec7162a1fac58e40ab81522e22030c3bb028e04d40008fab05020a140ae8007024e0d94684802900c202a41ae8b7a80c30a0c14280610155049e0938b1f163a0e1c50d40018eda00043b541279f960d745d28e55175502ae3f287e30fed000e0a381350dee382c1dd8e0f011a000c0948471008a396437c876d0f963eac140828502ba2c7c592823907760f840038a1b070e1ea2048c37f000d00fe5b68043007e2e4a045c5390b123e5201fc281050a057404580911626001459e8475007e0e0c59c84d111e500fe09a8091162624fc37c86fb0992001459e84750056171c2e185b70b92134447986331e0a39fc74e806916662cdc078803f015502460548b348117022c0548147077604d412486f71c1e382c048808d000607dc09342498fb62d245bc81ff82821b72045c135028e3eac140828502ba09141218a1916361e44187832903ee2cc4263808a8303091c1218511037103561c280068153079421f404396da2e4c054804317b63f4406a87c707062f0206ac3450216020c1ee85c30b6e090c1248181007e07fc59288bf083a034c06a87eb127611d426881411c7a3a8c22685470cde19720ffc181068a020c01f87f7008a00fc12182490056107406980d501e204c44d84181978206041da810b1cfe2d3c20a84d108ea38f424581310286183432984c716b906060858b25162a2c7c09c83b50e6612fc2638b31082a11d4423906b1c79010e0548b93021607fc021818105a20c1c3c5878316590c1e1838bbc8f1739fc5a784750f150b460c08b1d169a39fc5d2418183022c741c18ba483030e1472e404382160d1c04182470492016c013804305a222cc23a8181163a2d343d487db027203d439986fd07721c945d9817f04262f620c0c10b068e020c123824900b6009c021818102162cb47618b5891672c945d58ec3169d0b460858f0883ff02a45c9810b03fe2c745d58475026a24fc37b86f90eb61db41688ba500b60d1c04182470492009c01e8b7a8f53171c14184bf098e2edc219866f1c950b460858b1d07ba0b441da804b07060dac5d983e1084a12fc263866f176d07fe0ff810b060e2c945148bbc860f042c183834108ea1e0c1c2878b026a24fc3f787f30df2140c203876d0f523cb41dc893317911ea625f84c70912193c5e5478b870a0f7416883b51d3a1be43aa89c10f5212fc75b478382160f7445f85890a723e5458d4307978a28a459641ff81060a0414281ff04261f340b0847518d22f920ffc281050a07fc0b087b483ff016c2e382831c95060623a808300b6171c1418c691c9502ae12182491cc902a65c98281050a12540b0810b01060f741238249000a02a445f891f068e016c0148026815304d4239814b09860edc085821307b61f3458f8343015202ac2bd865f094a1e2c38d876103fe04aa055c539165902a62c48b2c800b11cc0a584c3076e00ac2ac8f4f026a001405580a9127e1bdc37e86f91c161d8c45987250eda04ac25184a50c4606047e5830705ce1a4433283830fae1e0c215491f8986156459748bf82162cbc1688b1e9147084c1ed85390b1215e23e3c10b0e8b0a0c1408277050a413a399c0311e69183658a860d127d1b7632d86dc8dbf04d47058e21000a228a354c0411c7d0c8e18f899285c70b440858c1305a21b7c1718d291276144467942e385a21b7c1718d291a220e0c1df83430a6e2cfc68542e39a3e0b4616886a90dbe042c0418b2b1652315c47489c518350b4635486df02161ccc51882e3183a28c41df803318ae0c8c3a288c90a0604c41688c32864715fc1918c1a85c7042c39986a918761b7c354810b18ae30cc0a0865b04b22904171876d06523dac62d47338d521cca28cc91f1f0214640da46a98dbe1f1c35488be96df1db437c8a53826a24fa354c6a9007e108409a802b0706012c1df83430f5e24fc2c086f70df61be43ad84c90eda3f840348fcb0aae03c436d901b08e2216c0bb8de48d53108409a802b0706012c3d7893f0b021bdc37d86f91bd61d6c264876d09c628b40348fcb084a03c46f0846907b211d43548e3c90b7020c42d48bf8f8e294c36f836502160e5c20c813500560e0c3d7893f0b0222fc2718db28f8f294c36f80830f8e2dbc6a08d8f17a22dd60a0865b0dba27161a281410cb61fac210893b138a2dce1d0849096df327c6d147c794a61b7c6c78d4f1b4a2f4c5ea8b6e842b00ac12c803d0096085403481d501e21f1c7bc4b6f84b205043f5842112760344285845f177d294e5148a52967f) (ReplayFast.packedGroup 6 0x1bba50cc13d14311f2e09a87ca8ab3130c01985588f971f2c37b8f32944f09c42374a1982220b444e084e51c86064c16a82ab05fe0cda4efc6f913bd20de41b8e091e45217e025885e806b0eec01a80851fce1fbc39988c906070c0c37b4417882e38f24f8c07f00f6014c71c43eb838a0faa246c49715ba123457047739f961dcc6ad4133829604ca24bc65f092d0e463468390830301040c049df806240aa3e1c3cd0f8527161a1901e913f106481146e7a0322f320a8c4bd02a1068e28481a28bc31784373462b8796227a0abc1570c55270609e902491af0f0446b49b183a23c622b1c3c30ac526b66fd8f64934318b41d8410d821a2baa4b0c38f0e81247e0a68faa919b051c46646eb871a1baa466c3bb008e3a0c796450187060ef4239902b04ba1bdc24d906289bf137c7e2426b813e3aec07041339c92130c09980f504d5068e0d185270a0102962c9864f161e029245dc3e31d023262459c93700b6277a42fc3b507063a4228bc5c50a2d20ee01d89a0903f00344b04785925e1e14793480b8ae60c2c33b400f802e003c03d47e3891a2b743afc48d0ebd125e3f18add091a125a3f1c6890d221a0c57147a9861208823afc69d16091236351868d0919125e344868115bd123634c8b0287d70c2458543918d021a2c56c432987fa07867a2885e824313841f6408d871e217a035c06b0242326201bc0371a9a023401980310056350c6578391184502361f58c6f03c2354c0468c231e461f8c6a1808d18460fac63780371a9a0ca427487a920f61c1c3af84c90e0a1d541c08ed51ec2233464c408d806e353419484e90f520fac63781e11aa63fb41f98d47009a128c08c8caf00fe125c01b8d4d091a02340a28d3504563da23f1c7e307d631bc0f08d531e460fac63787a90fd632bc0f08d53092f202c38243298f5233cc24b8d430fd632bc1ae8c2303c2354c1f58c6f029a0ca440dce350e09125e24b81e11aa60fac6378cf3029a1ea401b8d4d1a6a206c61183811a8e41bc2ca8d54903700dc6a681e11aa63f3c6ab84e115a6165c6ac871d898a198450f8f1b14c9125e0f08d5307d631bc679814d006e3534246871d18463a3c07a8caf1f92125c6a1471d9a6a01cc38e47a986fa00dc6a6838f0f52350a405c71b106d1ea61f58497800e34d21f5c4971a8600dc6a683cf01062e1c5c1838f082a0fac1ad8d550a861434283887913c5125e24b88b3092e04dc2518cae8bf30c940cd4497892e32bc2fc84a319e517e601b8d4d0f52355224bc0371a9a138476f8ec7092e00dc6a686fb0eae17e461184e109921bdc3ad802b091a0df41c48f611a8e101c43d8ecb009633cc212806901e202fc5068469145e04fc7cc4497806e35342fc8c2309c21bdc3ad8e0b03c2354c246880b06fa0e246a38ecb0936125c40f480b806e3b7c6a6425d8062206a056c13910761f6a052c64f148500de48f8c2303c20294679811909ca202c0988137195e34ec01b900708320b4478180af015a097413888bb087a11a2405c91f18460d746a181e11aa63b1c37b87cb18de17e60858d348947390c09e82d11f6a4092052c91f18460d746a1803303c2354c239848d0986052c09a8f4f10163b1c0528caf0dee1bf437c8d39006e044c20c8e0b0ec61c943b681410bf2128c7e58f99084a0df4235491f9aaa247c3b686f9005626b4679902b195e19ac69d49ad83c200146a9499381ea37ca48fc1e11aa612345c38b83123e0df41c283831a86351c4c98d5909820f942c08d551aae105471f835b00161434283887918d1264e6aa891f070a350c1be8b871706138c20a864f091226b41ad491f83c2354c24683e1098235641f1857f097e247c49f81311aaa193c4a8cb0f091d247e01581e11aa612341f084c11ab20f8c2bf86fb0eae35545c38b83144e140c1aa8d43082a143428388790f5922fe10989508fe713ec1bb41e18fe6350c0f08d4d0fef0e3c79541e1923e308c01588bf0fe6350c3fb8d57170e2e0c6aa899318de020c0f0876d0df234ec81589c5195d07863fb8d57117e247c611899318de355424683e107c63dac69a84bf0afe35640f08d3a932700ac6aa89810e0e383c69d84c90ed634d47768f6b03aa2d9c6ac491f8fe61c7245fc7f31a86247c3f147f38fe60df445f8ee71a9a35547ed8d348fe71fcc6a683cb09a634d47148d548fe735541a084751a76264c32d81310fe6101c71e4993891a34ec32d8a41091e1db439d491f86fa3cac6a683830f32351a45fc3cb07a21cd2459c13519e51e663cc80091c7d1fde6aa8d350b123a9c32d8d3a8fc70d7461145758ca23bfa246c575091a31bc1e28d53077635341d98f568aeb123463783c11a8e0eec1c48d4c891b12346a983c31aae0edc6a6857500b60ecc75783891e0e384a246c57500b612343f18d4d0772355c49b8d808fc715d43e3c3890f6a3b7c2558f308aeb351c1df8d57076a35342ba858f1a6915d66a383b51a9a0ef46a984d9076a35341d983f0891b0ecc2468d47077a0ed41df8d531a9a355c2c3889e891b12346a983b7078635346ab83891c2912361a38083091a1f1c6a6448d8aea33cc1cc87b5028a202c6578d3b09a611d432d848c8f8f0ee411c8d568aeb1f1c2ba8d4c8f8f0ecc3e38d471ea2354c1e18d570b0e3ad23e3c3b3077a0efc6a98d5709be1f0e2c383f08aeb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4145877f04b6138c19e425b8c06063c085845f20ae2dc45d88bc31dc62d0a038c0b3031e01c41808471055e1aec19e826704861f14157811308be0ffa038c09504b601c2133c09504b7096c01b417d9a22332c6d4817d1a2204e46654071812a0b5416980b308aa11c425a82c9055e090c3c980710226099a038c5bf0696171401c89ad115a01c23c9c879160911c604a80b3031e0abc08f835f84b200da059c78b012a0b4c16a82af0926032c059811f08860614195831905a60b542478475111e077e1af8de08167025416982d509263be401c80b303be1e4a059c09505a60b541648243156602cc0c2831912ea0cac0d2d0090ee902ce04a82d305aa124c77c8039019610340d283ad074e11c423c8475016601c44d68b7116ae38bc5ee41a5812a0b4c16a848e80e300e403881a48f17025416982d5059e420422a848e87ff1e2c13340e981d202cc1ff84648f1700e443e807a8eeb17fc302835f17c21e2c3ba47c9851e2c323c5c78b0f92048c506869714291f2651e869714711e2e50f869714451dd65098a3b02462882265c3a90aa10be630e849d05f2132a3a1c49d05f23eb2395c39f1f191c5e22f88a68b47282c2e98a128137013c04d42618b46098455a449b8d16126a326ca9715261a2c5474095812a357231fc5d30bb22b122d1c6970d0a2b1a25dcac514fa2a345588aeb1551126e30484f51f450e963278d9286bf1e2c1af8a2509322872040c0811b2d0d7e24d849d14b90c7e53a8bdc84cb061450b416385fa073480740c7830a058a04ac0c708be025470e8fb50eea124a130c681156d072e02f83d31de106860398db281d729fc34a86811585025613080c708be044408981a1121e0bfc0b1816107b21d0c04a8347068a0e5a04ac1a1121e098408882ff02c203140b183d9018e117c3a18083012a044c2268e1d055e072c075835e8343098404a8e1d063e1dd413280c706fa0e9425d844d08be068413080c501921dd418f82af0b460bf414787df1d81068670e831f0eea0994063837d04c202541d284bb089a117c303886515c206842d1cab316150e9611281ab0136253c4fe409584c2044c08880c9018e0df470e8017012a08ac0d581dd129e36241d2805b000d02561308111018e113422f8775063e168c0e68ab3161602540b145a39c3a0c7c3ba82650c0e193225dc86710ee12ec2e988911e76070444044bb90d6219c25d887684cb09843ba831f018e14c470e845f089a04442318ab5155e2a9c54e826515662b1c24c863f0b4617742ec8ab9158a06ac54587171e5e403c33f86c50c063e8c55f8abb0fae156c0e087a30a451c5e54e82fd03ee2a4a31fc775063e031c22f844d04ca2acc31f82ff161518fe18f85310eea031c2318a9d04ca2acc563845f156a113455784991c3a2a9c08880b51e5e19fc7d187d511263cda132c31f0a621dd40638463153a221c4428e1d154e1134557845f156a044405a828703423cbc570867f00b2058c53d80df1f7a126c3c387d91f462b1c3578ac50bb21c62130c775063e031c2988e1d055e090c13082650e2e16bc2da85cd0b6217a42898a5b08be047c18e81850666113408481f9037a1cac4348ac514f62abc55a8a9d0c3e3ef43e4863e90d33cec5468a870d2e365a395caa3154e2a1455486970e55219643a888510ca12ec4344a5b818e042c1be89fd800e36223bac18b1f611d0e2cb83f08397090c25e805b03960dea1b0c10b00e632021afc94f072d0c7e098848b031e04444fe41cb83960c7a063c2af018e0994088835f0452031c3a1822b1c3a0d84245864d9406282c5028a13097706fc16c82a70ba63ce21b0c6cb04e1031e2f9835f04560abc063826114b627f443e818f1c32047a063c5f31c3a17bc0638b071b250d7e70e835f0bde17cc25d82610192031c1b0864d0926063c24546679e6e1dd44498e470f72199c5658acd0d021822333c49f0ccd12ee1af85f304be387425d82af14b627f40c7848b0c99296e0c5811f03ca21f470c435f855e0994088835e8f17299452d849f143d0d7e1af8d928c9b283c6c4435f855e099406287431c9e3874121835e891704d4685435f86be2c1c74c864f09163cbc22484050f150d7e284864d1e5e0a2c43c835f13691936326864f09c61b3e2ff86010d9d29fe5608ac50d122b22445c6e714fe222c6cd435f88920d7a2d4c54f161e16a2585c4b714ea3642582c4050c6a172a581c3451603152428a4ab38c020c048074a9b854e37f40eb489185fa180c0e7900e874b0abc08f80c508be0e5c70083f1074a0f3c44841d195362a743458aa08397072c0e84aab800e32020e8c1d115c129fe3738c3a8e570b642e7872b0c1129de2a7851494eb29d453b8aab093e2ada53bc49d09362aca53aca7714ea126453f4aeb81be1cfe153873e95c711341bb843c81d72d840754ae181923f52481c0550232240a56fc47304b905ae015816a843715cc10d4add87061cca56cc6611b2d290e1e78eb4914738446ad43e788ea0f9a2abc5571eb1028629c809f0426228c41680a10af6380c2a5455f879e38a217bc55f0d120bdc30584f50cd128c63168674945f11d43278f47091e101c0988fe691e70714110485381060f6c715405d89a211d42198f4b11e63cfc02e8852945316c458043039fce1fbc46486f906061db45ce46ef8832) (q (ReplayFast.packedGroup 6 0x3dc21d6c38f01ad0e761d58cd31c2d0d7e26a8a2e867f162c425431f8b92058202fc05f0a520dda18dc055071a3862050c3cd0b2a157c1098eaf01410be6270855e80af38c402b823116fa07e2179c23b05d6387c169417382e61a1417c42b7856e094216dc30917e10b4e2ed824c857b17844a588fc856311f425942af81ba03fa142c5e9056103be0778efc81fb03741fa80bf0856241407e4267946220d42a741a9835207445d742658702001a123c537077e18f20e8c0b3172607442778be500c20fcc1be855f000d074612383cf079207445b6802f168234245e0424780c23f4a122c3cd1fa5077e0b3819283a31d140e4cb8301522e4a0d4c35d016606a413b8283050a0a048278061034a07241c783cb00c2225a0e4cb6d1682011c5ed8d5b0e0a1c6c7e48e4916a506a603081a8835f04d40a38a0083530e3c71141a589de0e3c1f94185892e1f8c573415583120272030cb93016609dc2db859704a20a042e1858f0cee16541418285048a090c5fa8b8901520554596822b1b26018416e82db073a12140a0811f16b203d462889fe82ab171c2db8247048606c40d980410a2903a61ec84d702aa20c2065c38905c1032641080c58d1a2062059c127179d026e1ca8120812b08147078f0c80e312c418680ed0cf2170421e40538b2a0d5c714404f809e03141d68071012a0b4c16482d5055e124c77c80cb035206bc08f84590886061418c832b01d2014c059848e80a7124c20a824300a6412c0648db71116026a063c69704c5026e51b8a1b02462822029c475111e069412189b503bd013e08c809505a60b54062804f08b2124a027c0710392013c0d781ab00f5013e15780950392096403881af0356026c18d80c505a60b541218053009e014455980c70c0a40240e8831e84030d141a5851a8137026c04a81c904b2031403882d30486080414589b52019080604a82d30392026c12c8071035e16fc06282d5048607462498459097627c204dc2af012a072412c8071035e16fc06283ad05a60b2416a824304ca110c22c809b00f6031c0298055156612dc53a81d1062e1dd44f841d1867a0bf46c28d6d197631dc67f81d10c9a00c4100896484cb0abc04a81c900e206bc2df80c5075a0b4c121826505fa188419e826706fa0e4c0d08a13141a1a84508426788ca18144f84265812a16fc03180c5075a0b4c16a82648137042c04d833c84cb28145018a150b46284c50681bf0d2e2a6a0e4c071055e044c603418f8c42210c2cd85a1079a15f2075c63510ad032630081a4818b03ac03880c51f3e032422f81ab08aa0cfa075c09505aa0b4c0c78455055e01c427180c50356058c073c22b057a0cf2062c45f055e025416a82d308aa138c23880eb01920d7c12c80710be6229c062851b031e210c2a1862109f62dcc2be84e10b3d031607580c908e201c41af818f08aa229c0e482af012a0b54271862104b202d406283ad0be6090c18b82650a36165480780e7089213ec27e826703a636dc4458a5714b2293452785cf0ccd072604a845501d6032412c80710be616ec1ff40eb88e20abc0c784e30c4203ac179845f039212ee09a8137168d12d62e78f3a88e3115404a82d305aa058c1afc35f202203aa1afc35f0129039e2c487eb01ce19da1ffc7170a350bce03884fb031e0abc6038449023e06bc22f89b1130a14bc2b68ee884cb0c5c4f841c989c6063c22a8071012a0b4c16a82af0486301c08f81af096a2dcc27089f106020c5c2be859e82c712d47ca40c5818a0eb404a82c9145607dc51d40c5875a025416a8a6d0392138c0c780eb018a09941d688171032058a132c13516ed072615784e3031e18841d68a6682c70abc271818f05fa0cf4038900f02c607245708264818b0eb434180c50c0229ba062c2af09c6063c17e833d0c421154038809505aa403c0b181c904ca096406285f30486112406c847115c109961578c07023e117c70c40eb81d6025416983ad142503ae1d6809505a60abc0c784e307fe188422a82c905aa18fc0758a8d15062a2434a87cf0b5103ae04a82d505a60eb40c784550c7e0abc27183ff0c420b2428e8a9f158209940758ac91f720bcc3db4265831e0bf419e844904ca26e424a84ba8a3b0a9c04a82d505a60eb40c784550c7e0abc27182fd067a1884164851d1566112413289b9037a125430f8695154a2ab43968a788c3f0a9c7dc87bf133a076228ec63f01d63ee428e87b90ece16a21ffc09505a61994540809505a60eb454982d5152a173c30f87bf133a0a9c27181d905aa0b4c54a81bd03822acc5488a970c061a041ff900e8ccb025416982c90cc918fe31f85cf155119960fb8a068c771edc30f462185fa08a419e461f854e183a132c4ad04c916fe03881131f3d0bce31082f30fa607dc3328a950ab6224455e45a98c3e18ec31f85cf154d147654f8aa115322a7430e863f0f9e18ea1d6c46107590cfe453833e875b025416a83ad01960b4c2494471868a0d2c2d4851c875b01c42318095055e301c1d6811f035e3e7c2ff824313e20c6c13843ad875a02521ffc3171b09026e17f82fd01350eb6195827084cf031c0b083d90f91096e1dd88ba82fb051c00040b3875a0e9c0134071812a11c4059818f08aa1dfc169878b061e03c403880c508be13440be9011141d01c60598449055e02cc0c7845508e2) (ReplayFast.packedGroup 6 0x55600c839f02a9176e1a583470ade245a2e3c1c1120d170e2e189fb0d26272a2e1c69f0d0e273a2d4c9f70d0e27ca2b2c30d1255156e6b4820718e50c4638583108a371a6440c40ff868a03fc6b244fb8ad614aa25ac34b068e274429288ca89631804312885685a70a5c16943c187520e7c25282b30c4215f218bc39708be01da188c34b068a00940088ec50bca146a07fc0ff068a3622129c46300ed075e38581b0834336c41038c8081ff0d145d880ff068a350a07fc3a90342018422185510b121654012801106223b140d88253068e0d2c2958019078203fc1be8e1881ff042c1a3834b0a5615fc01a834501fe27cc18b8db11b3632044ab8537009a081c346856481ff018c1a3834b0a5600d4258897713c223440e0831712a61a7c14f8687138e075c4fb8f1d088a117c39788b1135e216472980df02e203fa258c0350b9e1a6418b894d20c2230218bc061004a00641938621062e074c71c894287830d141a383971116230c4bb896f12f6070425a4311806a0d141a381e50e1608ac1cb888b127a25dc34c897a83430d145d784b08143205440c8695103900d61a28db31b0a074401a83a90696007c1cf8bf31bd6226c2a7403581420d1c01a905d062206846f580070b120b8c6f640a1814216546f540a181420d1c01a905d1c46001a050c347006a41741d4834b068a00641cf83971bd6001c2ca854f104e172405088151256245c27d4035862200d41cf809a806b365c0d08ddd07520d1401180351a2a02e46528137076a0c0c4648c6d0afe3e540554035804602e41a28db31bba0ea41bf83c10afe156c09c80350fde140c2a680ab1925156e2bf83a91f2a33aa1e0c37f00660ed40d08003074e0d2c1a48ec91192101c098813916be0f02299c025002200640118806842f0e9c1cf821689f712046f644f380561c0a0e3c1c70a651206408855b10410f06324849086070dfc1e083031d8d0c461a38dcc834312042d483111b0a13cc1a281a109f516a62798ddc862313cc1a28347062231246cf838318810c4600880190621151e1a2834711162c8a27dc345068e312459144f39b0a13bc1cf8e291bd512061a28db288ff037415486e90c150f7e2c883de8863044420c813d09f50f7e279843e87670edc1ef437580120034218840507420dd2110c2210c8a193c01e80390022002c00685090a22151c2a483b308ea3f6475183b107a2170c2d48f71077f1cf468743b38766196c01e80391b2231f4619883719850ece11080110016151c2a48e2307660ec423f80b3090214242f583bf10f211962ff8464876715241108e230c8a193c01e80390a1214441ed83d50b520ecc2e1873c87670f542a482211c46196c28880390052140c4458d8906aa1d5c3b783b30fde04c46c7873b11dd170e4458b2b17622f445f98b5717de2f0c51f8f6a844300f401c80110016003428485110a8e17ac2a481a90b8e08842ed83b108fe0efc43c8481052209fc25e839708d2290c08f42218a92151c288800b002200e40d486450c9e196c0d6800d0bf20e842f085c30c3e120c2728445080a3dc413f828b051e0ce411b82208c3f151c288800b002200e42fc83a10b8614242f0800d0a0606a41be86450c3e3dc439e89b5080a04c421284310c521fbc6cd4629840a1e14313caab18f1187e14587208bf315242f585470a22002c00880390352002428483b108fe0fc41df88790f660e5a2f0c65b0a9206b41188d5c8bb70f3c1ea83968b8f191428485eb0bfe115c7b88879089610122e1c3b111ee0f341cb45a9824e07445d443bf8c0a18a41df452f91461f6a27fc2b90b51060e17f818306691296159822b1085119e17e8225067909362ed824d0e723eda216c6c1056d0ff64f384a48663105424943299b6e0dea143c5e7056d09d62fe82750f0e10b2051c77b014503ee72980fa8203040402741cf8aee073c2bd402789fe14bc1a5802683b70ba40df829f03b50786327859316d2153c587850f13ea10343d64051823213bc1ca85c300fe078471b83f300c23fb4143805100f200e40cc822b1a6e04641ca807f09de078471b83f3033208ac2e180611fda0a1c0288079007207ac146883b0326203c2c88f8b08ce0cdc21e82d70b6a171428d897883c30e5408c807f09de07841f984670b22364c277839507e6046403f81e108ce0ff423641e1872a03b419485b503c10ca6277839507e616fc198832908821af43cd43fd8d96208a194c39509de03b408c8328866303b42778395023201fc1778329865211ba143c4ef0b7e0a1c140828b05120664198830108ce171c2da83fd1129171e21e8f450971119e233884f08d9170e3028ff48b7f0e841f645bb8a720f6c777885710f2214a02ecf4d00b916de2ca837d1f8516a60e282da82c7196c0b1439d88f2189c24841639f2a0e740b145a3882a4102275c4eb1f4d15b62b586d281c3038408485f88acf2e445df840d0c91157e043800686e7181430183728a87196c329859a8a3b29043b644fd95f62bf434c8ada89f7406c43c80af1392124225dc65b02c512de15582b3036d12c61d484430a9d11c6320864b10ad110e323865710ad10ae2628edc8803070c2b0875081cb0394571431585d20c521ffc66111ca159c1cd85210942109482b41258eae1dbc3ac86f50ea6383c09243c9879611ec1d843bf8802))) (q (ReplayFast.packedGroup 6 0x1cd400341bd903a01f40de8819037e151c2cb83ee837f004400c8252837b20740de807d0fd2181c2e782c90dae1b4427681bf0a8e018c48342c98fd20d2c1a3858d0b2e14ac2a3881100c6171a0dec07d059206f440c42c98022006436583ef0a8e094e129807a837b01f433f87e90b9e3ee43df899d0fd200940088347006e0b640da81bd038220b440841bf86960d1c0df81c10fda37e440842bd88b2113440088051f7a3cdc3f280b51b7d0ad62768e00833f11dc0cf4181875615c2091c18102450a7e1c08e9c84370c2c10d4295805e3cf2142c13f09d509d61a483c8848f0d0c12340e78d22039a137c03306a9093634287428423134410842298bc610b202fc3d300bd074e1809002837707445c6407d8c6e01f20dbc02b11ad067e2e0819e831f0d047464123808239ea075c3b51191039e2bf875e805b00b47f240e3877223ea06dc5991bb502a605488d881430d2c1a3852480fb00d4091807d004a004400c802310321a5c403407d81b6117c03e882100e2028407580db094a0fa41a2801100320d1c13740db81b6028601a81230141036e091807101d601f407f83a906960d1c03080e3056608ac252852508ce0cf44fb89e911f20bfc17d80db0bee173c0e188b71272039c11d85f5123a0a74178824c81cf08ac15980e70a1e063a071c12300e203ac0dd87e90ffa13ec180860100c203fc012801904520ad4224862103a60a4c07188190b9e11540db82751c8e18ea13ac907070220143f28713100108a627d88190b9e08a40df89250fb908a62e78275045220bc47881c1124909d642182ab04ea24a446d4275908609ec180821a849b1154430412381fe048c229823d862211740edc80d0ffa0d3c4004123824601c20dbc1bf038223c2075c07101d60e9c0db8453031b063424841bb80fa20820dbc0eb02470a1c1d3848880e301c43fc40eb80e21fe401a88190d2e01f401280110032008c40380350d2e06dc0c487e51042048c07587f4836f14cc0c687e081d70c044c5407d80fa207401a86811031036e1d483a705160bec075407d8cbe00d40db807d01b6114c0dd81db049a246407f8347088e117423089b312f621741a7829b13ae1c2c28f88d5047a27920edc4530486076a126c0350d0601f406d8453037603fc1a38913088e117423089ab12e62154325829b0e16147c46789dd047b01941b380fc8377265c341899081b7036c34186851385036e4f6868f139501f61d3823d062201f406d897a80fb0c4403081b70cbe00d434281bb1376114c0ed84610622243422e84530022008c06984531312213405f896b068e111c4d1807d096a0d9c66a407d802200640ea807d1cd506ee1d381bb047b117430f41bb806a1a140db81bb047a0a1c4c3423d80c206dc32f845303b600441888025037200da0ddc0350d0a03fc1a781bb12cd076e2ff83a9074e004401184610bd2215c31a82fb05923ac40678284837703fc1a785d708c209c4223883d1202258c05f81bb0efa3cda0ddc29b08163fca0dbc65f00e203fc01a864708a62504188845d12920d3c49e407181fe00d418780710cbe1a1c32385a908ba114c188897b132e0d3c4eb407180e2207206dc27113ae03fc0128011069e265c2f382ef036d01c601a869f0a3601c406d85c30c7e202c2d882ef0529036e038851b01fe114c18880db08ba176c11d8447061615cc4058f1d0cf616c430d8631092a118417781bb0cae0bac11e88c7131a21044c181db124d08f61a788cb13a221344d1892d03b70a7c0e080dd06ce08f413a41bb9186257c4b5883d12c6248c4b7829f0382176406e85fd07ea08f417381ba81b70c4401a869d01fe192c33240718a3603fc06d807108a609340ed845d062208ea0edc0350d3a03fc22384ad1e3a193430d846108ba0c442aa81db12e6230c4af896b12c6248c2b585d907ea08f43c4896e83b7192c2b582bd069e23b446589d1109a268c0ed892c857b238c463898d1082260c49381db8bf6019406e81da849b03fc385845d047619342d882ee847725fc4ec834f133501c601a869f01fe0d2c1a385c311d601c4174899f0bfa0a54385827105de14944dd89090bce26fc11d8297130e070c1a7896708c6212406e8f5281b7146c01a869f01b623ac452824d052b0a5418889ba83b708f40ed42958a0600940088271036f06dc01b424d85d200d434f80ff06960d1c385827105de14944dd89090bce26fc11d8297130e17ec0e1834f12ce118c15e884881b7146c18780ff06960d1c22e83110996114c12682710a4a11843338d9305ba036c1a78f431336136414a40db91be22644b78901107a17ec0e1829701b60bca333c98911da22a44e8890d109a0ba42fd81c304760a5c15eceab01b6387a126c51b0622132c22e830f01fe004400c834708c209c4229807d057a364c16e824d069e1b9c4cd8f2b0529093646188df12020a7c12642bd931222a4426890d02e2036c15e466588ba25ca32bc8a9069e2272326c30d1f99192e4e9834f1321146e28d80348c8f170c4ad89570d0a251a320c137198118fe31f89ed0d4e272a31fc69d0d3e270a31ec5ef096116a62d486990d1a27ea314c6010c4a018442b41d7804a00440eb81b88c3f115c24445f987520e7c2f0c2fd137903fe07f83451b5d12b6256829487df0e7c700845d07dd13ee1a5834709f5) (q (ReplayFast.packedGroup 6 0x89417e88f30cd201e404e407b80c600d4344879f103101de03181d3104208ac362891100f600d407f881903b61a2c40483e90b3d007e3f4806306960d1c00f80610a4a1b1448883c1006a206403e8077096101f6410872b0d160b140aa8808803f1fa400f85f900fa0acc03183a9069600641cf83470d5e3a9419e8e8b058a031a03ec3a906960e7c1a3822b044a031a03dc5490b3501de03185ef0bd616bc1158061004a00443768443037234da038c2810669018e0318011003201c403b81bd103a01f42a385911b0101e624a84990436201203bc81d00fa018c008801904a601c603b807b074e373a013c49d0fc9007e1d48011003e00641cf8023068e073c013857680c7207403c806305760ab4050406380e207140de806303d501e603881c5037a319c031c81d00fa19fc0318079037e06ac40c85d50fe102863fc88190f221fc203cc3a900c6152c0de8d8080e3018c1cf83a900e215ec03a881d10421fb440a88110d061da43eb87a30f763eec40681bf103239443f881ab0be60802038c063103a01f403886b500fa19fc3f688151032173c03c8075102215740e186090f6e1ee473487670a46169431c407987520d2c1cf8347018d01d61a58347038d01c640e807d00c606f41d48025002200641cf80230ff21fb440a807100ea01e405086b30af2204470088070aba35e42618d7e80f31fb417480791031031e292857880f30a8c2e7807d0cfe3a5203ac1bd068a06ec03e860106960d2403a407180e2207203ac66d0b96136c031807d074e218c36b407180fa06f41d38071050a3572038c063056a06f41a28cf9068e33ec03183a719fa0dfc3fe84e30c3e1b5a031c81d00fa018c2768063073e0fb41ca807100ea018c03e8591037a01f433f834b068e149440887f90fba0acc36586b903e2039440c8821038a0aa4305861d02f61fb2038c07500f2018c1cf83ed00fa06f41d380250022006401183950e9a01c4358844b0eee12cc14681c51c62059441087dd100e05cc3f2407180fa0c3c031859101ca0d2c1a38525037a07b406387f1035601c2063c07d0cfe0a5c16987150f7205d203ac07900c60e7c1f6807d0b2206f415c846300ea0394197828d023e02d4063845900fa19fc01280110032008c403880101b620641518f1e81b71edc3dc8e4711260af2063c07d0cfe206406387f1009e1fe2063c29d1e52394203cc063073e0fb41d38dcf037a018c1cf83ed00f20acc1d3807d0d72060c25c82170b160c8400c809d11e61644365834b068e1494030817901ca01f4159816907ba19fc06d80c6842f0d241a38216830706f403c82b300fa0cac1d38183091d086e1a4834701da10f20bdc4f502f5085e21e828d0f4905e64d389b7133e239c4508561093a378a072c34b068a17342e785d70a2a275206dc0db10c2126442440db81ca01f433f80db0f6e1f043e9879702f226fc4e788eb0c3a05ea0bcc07d0cfe133a072c9f70932271a063c819018e214443082271091031e06e80c701b70aa430540c78f6e1f043e98e470f2e10a426685a7137e273c0bd88ea80f305a403e80630b160f741a58061037a0d2400c819900f21b4c300830d018e1254745866d11e6172c2e6807d0cfe036c0bc88190c161f043cb84cd1011031e0de806300fa162c0b480790da606642c8834b068a19f42d8861b0a2a031c06d817901ca173c2eb89d482f30aa4150895281cb01f433f80e502eb182c40c40e580fa19fc21a40db9072216418a882e818f071410d407980c601f403081bd07520e9c1a583490bfe1ac403c86350c2501e60cc8305058e0aec1cf83ed074e0e5422581f109660a3400c839f0b72059c0e28e3080c701e406381750cbe01f41d380630c3e1b4a031c175018e1fe4176807905ba1f741a28347072e018c03e867f037a0ea4364844508a2206440288010b9e22ac23f87b7016a02fc3e987f11d5a3e7c2aa85510b3901e60ba834b068e1494030865f07520d140088019073e0d1c40887fd0a8e01e40bc80e509fe15f43f6856101b636c2072c8110cbe0d2400c839f068e1f9410b80e5100a0d9c24f8dc082f30d1c302880506ce2f0a063c1750c3a197c03e867f06960d1c2928061074e00940088019073e008c15986cb0d9a031c2a380791022206440385cf0c121edc3e9824d02f61f943f683eb09fe2014259849917b9031e03e86cd0d960acc0ba861d0cfe0d2c1a3852500c206f41a2802500220064011839705ba018c4088819100e1f7415480c70f6e1f043e98e53049a05ec3f287ed05fe0fac4028499055e3e8c0b481790fea0cd416587e0844f173c03e867f115e187403e867f049a20a40bd882f044e0fac2aa88450932198a0bdc5611d7d05d603e82c905b201f412788210d6e05ec3fc8169004a004400c8023100e05d447f87e485bb0d141a382dc82f700940088019004605ea16ec075072d093e16c882100fa1ac412788190ff20c543f642d9837a0e7c00c8e31038a086c410417b8ff2201c0bd87dc85931ae44104227838a1ea2038c0710cfe20744088819101a1fe42e782a309ee182c3b28504837f0ea41a583450bca29da0dec1bd103a01f40df822704a70ad42a34227837a207403e81bf056a042c0de8347103a01f40df83a9068a153c6d78f43000d06fe1a28019073e0d1c2c98597044e151c71881e51b5e) (ReplayFast.packedGroup 6 0x163419984f10daa22fc0f187d0830f16140c34217883a4012068c25902763bac0688021080e39b436e41bd8a7a06f2100c53b1da107de61a810b18fd07d6722893a83e306a474d41ed86fe0ed437b86fb0eb613243ab8f5920423c3c7b0826f03820a9427b85dd0e5103e667180c9198501a6015804b07060ed437b86fb0df21d6c264876d1eb23b2c034881307c63f2c1f080dd01f2070426381d90b061c9c0e98e4707f610a20f5c13f0acd07a66468e9b1bc1076e6ca8ce517de2dd20e9c34303a503261bf80c883af139452841d38db61d6c2ab41c79c3635720e2c35d1969038627280e08387227c3558f86837f095c73741bb87ae06ea0dec47d017d06ee23e8541017d04be017812e830f14e44cc41838e3639220bdc2e31b0105e629d80e482eb11d41ec80be82bb0a44145815d201105ce271864f0b262c3c2a786cf02e33a4c2444165898e130c6f341558caa105a092c5fb0bfa0da2069ce0f1c99000e0018d1680770e4c01d841d02261dfc03f881f0356034a008c0110739048e008896c81df004407740ff802208e2072c01113d5037e0088ea881b700442b440bf80220ec2001c0bf000503361c980d6806b12bc01a40c98cb6031e520876d0c222e742bf84bf03e9000e6888d0106fe01cc00140c586fe01ca060c64f1b0902fe1ae8003982600dc00180bf0afe2dc40918d28817f00dc0018d01017e340468b879d0ede13243b58e0f060e17ec1da838307ba2dac69582e31d9e31aa05fccb31a5102ee18086af1d49000e6888d290056340468b838307ba028401b800305c6001a001c57f00560e0c0018d2b12663e84281850f0a1219141aa85bb024a189a051ce07014502861da838316a23b2430883071efe13dc2ee876f0382132439482a5052901de237807708d9026602383bb0ed61dbc70784c91d9901f61718d1680f708fc12086d880ef17c443f40758d0e1a345364071892a053438e4063917a038a01ac011111e268433c40278ada1b5a012c3891e61008e3028464803f0ed45ce8e7906d9006613f828b066d004601280190046007c400801100c2018c2f684b100ea009406480348047114c03e401f880e009407f801f0032008c230802703b5008e00f80190046111c0388027080e01d401280ff006a203411d834f0d1a25da038c0250032018c1a483470c4a1b8a013c075004a00d4062801100c617ac0134023803e101c012801900fa11aa00fc0750032117422f801f05420a8c42c401f80c6008c00f85eb1019007e03a8011004a00d4031834b068a007c3468b0113a9007e008806100c612c400f89d880470064031802300e2030405f8485104901c6011801900c601c442c80bd090a221a038c075004a00d434680710022018403188330c7a2182038c01900c602f424287e0804700440308063004620640388077096101c6012803500ea1a3441040239032177430787b90e2a061a00fc01100c60d2c5814011804a00d400c801f00c60044011807b0ff220543f880710d46380c40c87e508a6178c230880109621f740698281017e05c475284dd168901ee03182430bde12c4038c025006a007c3fc88150d222082012c01900c619fc356807500e20a8c41082ed06261d3c3dd8075004a01c600c80630d7e2062012c2a30cfe098a00cc01f0ff2018c01280110032008c403807b00c601c435280da80f700d432983a480f317fc0f440778bde1fc203ac01f0ff101c600f87f900c61a9c3498815004f18a4410401f803e009c6ae401f803e018c01382d506561fc432d8d3703ae09cc40c401f80c6007c40085ed004e01c416687f500ea01dc03c833d05fa07dc3f6407985aa09fc1598443013234da03bc063003e20042f680270ca601c203ac063004e09dc1408653067901c61a583490676190c03a85cb04ee01c203ac27f05160cd2013c011003e018c1d483a7069600941a48019073e008c03b86c50d5e1b1c0d48801100e208440a85ed004e190c2e586031dde20ac03a407780c603fc0e880790bda12c441080c7073e01ec11580ff03a2018c03c85ed0962028401a801100ee0d2c012834900461a2c40c85ff08b6110476285cb05623ed406687dd004e1fc43f080bb1959031e050880880f7031c050803500f62022063c0ff03a2018c03c85ed09622082050c01f00c6120c400407b8d1e205203cc01f100101de031801f090e200200fc01f00c60d2c0128011069200640118077006a01e4300862503a6028440380c7102a01ec35085cb01b7178c40c40c78aaa018c312860106960d24030856b0b9620442f585e30bde203440c87f10f2a185475940a180c601e418080771d4a125400f84071c0612a43f2880501be01f439f881880f7074407f407980ee00d4031882100f62054344807880f7018c1a5834500f617ac580407b880e01dc03d880901fe007c0ea8345002200641a381db07d20c5a03ec23d01fd01ee01a80630d1601e6114881880ef007c03180250022006401186c50d5e1b1c36088151042201c40c82a70ba6009c17b849b0fda1fd417e82c280eb12045ef402780f2009a00fc40700c60d2c1a280250022006401187e9003e074c03a882100ee2054240807b0cfe1b1c36088071032174c30487b71cd21f4c03e880d0bd62fb45f784710a2901f603a881100c6074c4108019073e10043a887ed04da)))) (q (q (ReplayFast.packedGroup 6 0x2cc20181991aba066401b81a30a72386c32d850f00ea21e411e8c6883330f4c29c858912663bbc0cc41ab8bc206aa083c107006e14e470d82191266061c0d183d30a9a15440d980611136002c00e81b50e9a3a940f64219851608620efc21f18d105be0d18277055621e4634800b02dd041e08381df051600dc0d1850f050221e4634801d001609e40cc84310e9a27ba0efc1df04330f4c29c828f097a3bbc77d85890431077e08380b309ca100c01b850f034621e4634801b0026002c00e8081100d066601b850f03460f4c29c8fa10352191444d88791ee21cf400d89da820f00dc0d1865b007e041c18c832504d604fc27282632082159c22c829103bd041e01b803f027e196c28781a307a63c4c083828b057e21e47ff8f70820f139409f865b0492123c43c8291097a0dcc22c81670331013e083804f1eee25d211fcaf3047e2bd211ec24d1b09072e11e81cb0d3a1a8c53641cb948e1a5452441b384e2072c0d9426387a6017c1b9826284d712f41e9832504d5093606c89a5049909ce4448c510c661a94537423384e20bbc0d94215842a3772063c273018d085e5338a6b0d0229a2086c10d14aa1a9c10b823284e709b4535868514d109b6350868f14dd098e6db8e570525031e0638a6284c300dc12bc0391205094e385844e849b1c2c40b40758bfe180403a8bf284870034584423f8d022bda0dbc1b7047e1a8c3488a6e847f299c3468a6a83971ddc0e5844b00bd08f65348a670d32291211dcc2d1a0203d465e423781f2363a119c6a70d1e2b9a10bc6830d362b6a10acdb3070a316a0f6ce3b0b56361203aca7100ea19bc52341e988fa19c20eec2611429076627e839115f21a1c56b41d38c0a1eca0e7cda9098236ca0dbca45148e1a2452541ab839e08642bd41a198a229aa0c2c3211ff60c04739417b861a0c242bd416f803a06c207cc0f9186504ce3c18aff15e61a3456a412598b603546d940e7892e061424680e70d2a2b9207dc50f03561b9411b40f9870a3622075cdc10266335206ec05b05c211141bd40d38eda1be479940cd828e33da063ca5f0d2a298205ec425094102be18f809c815b015437540a1829a02b2048c4c70986371a02bc0570b1214e47ca801f1b1d01ee27289c105a2044420c864f144d01e6272841913820b44088886f00f21914327824308ee09c423781f5072d01a60038da280af35d400fc365006e007c1da80a1070601a403d893f0056015c1f0816f0006024464f80bc81230244050806900f6404449f4069824e007c01b8365018e02bc001813506ca00dc00f8127018e02bc00180a100d224fa057c13d0222010421080af0ff6139403c88ef0022144a063c09119c604dc06340c99bd216046f540c7818e049c04883650142338c469800301920e0c1da893f1b0237a437b81d3073627140f440c9814204dc3d740c78142007c01b88e919c604dc1b288d3000600ac1da8add1b02323473b85011bc102f66c98111042d02a64ef8704814302a462b8091803e23a401b407b8056012c1c183b506861bdc37c875b00f604940db40578056012c1c183b506861dac3b78e0f0eb601ec26481251d9d007e01b80c7003e015c1c183b50df21db41f083e30afe362425f81271b5e196c101854f161e12242848bb10a7a1cf202bc057003e362202bc057003e36ba02bc0c7127e04c41c183b50cb6015c264876f07c60f842bf84bf12a1015e063893f02620e0c01b8215026e332c00fc0c707060ed4066801f0de21d7414f90211e1e3b2c7ac82a5038203740ec81370121007e06380cd0056028402b8d93018e0e0c3aa826f0a063d842ee857f0056012c1da83431d3215348168535097e1d8442f801f07ee02f46f887790811024607d872e80af031c015836501a602842bf80570eb21d5437a829f20424154001405780ae031c0668131005600dc050857f01920244093838304de397c28186ff01d62e7425f80f9064e1ffc09b8723032e08cc0ee8b5b05b503e61ee8365000605ec4698ce880af024406383650426015c3ac87550dea0a7c810800303aa417a02bc09104260f6c06380cd026200ac01b80a10afe049c1c18f611cbe101c0758b9d097e3a5c777805681d7031c51f80f881a703246c040c7818e02a462b80a9019230ca066c1ed1d8d031e0548c3a818b26a43ed40a986ba02a2060c0d30ded02a605480cd047902a601b80a9193e08fc060837f1b11030605480c1047e00dc64f80731b1103066ae8037202e02a60548037018203144748137018d031601b80c1018a23a466540c78aaa0682060c0a9024e030465e8137006e035c1be89950a2217445cb857f0b02103c4cc8d848183030409b823b199503060548d6506fe03ac0638581018106860858241049a0c0c01880850dee383c0d0892e849b332c181824081530d7405440cd82160332054c23d021602a4066c0911b5d02a601b80cd049a02a40628db0815300dc0f285390b123e54054824f091502a601b85390b123e541b280a9026a000a126c24d04a6042c0628c8284a70c0c6d8424f88320bd2126c5390b123e5412083031b1102a60f280390152106c13f8c5c8483042c1b0837f190108f61ae823d1ac908fe80b8036847b360411dc0c91ab908e67e58de484570efc2e542278846385a112cf7902820964822416982d2122a10dc09f1172) (q (ReplayFast.packedGroup 6 0x6c2cf401d803a0f920a5ce551ae104ce1dd838a825f13c45d14119847632f468080a118f1043600f8d6e820f180c1bc4103897a2e9a07ec0f101df130c05040e7803e372206ec5b50a2d035e1c38eaf00862484170406989c6040a032c131012d015e02b86610982160433f801b00ca20d453540658b02006c52f801f000219fc0328a6b1dc2072a032c16f04e21184229845d00d2111c5688a7315de2bb43858af1159e019406b406988a611741ad405780ae006c6ca405780ae000433f801b04ce1304093865b1f2a080c0738b0f0a1a105410b85ff088e11744fa8405001a229a02bc0010036160402b8f951a560ebc6fb81da800300040348dd280eb00bc07740698002364400d800100d2348c06e8de30b020ee4263807480c700cc03140ef870a2d42073c65b047e17fc05e40dd975a36ac07e8135199200c403140bd8cb63e545878170800302f400080dd1b1e131407386611f2a039c1e18535068211cc0a583fc81cf006c5eb80fd1bee337206ec0011b4502f603480011a3d027651886750c5e02fa00ec7710ed61e3c3b18106800301a4000801d013a130400d80bd0ab20432063c3d500b619841db84c101dd02f601983b7023201d4686409d803a00041db84c1003602746b48661003e0f946af876b00b60f54073409d876e1304034867f0036042c063866105c604341f2876d0ed61be43b187db013a361c02d83d5017a03742b1409d85c6006c1338af7013a2e9c07e8cc4821b19841db84c10006016c1ea83e501df1dac073c0bd0ac61d8c06ec2050a421f34253837a818f344c5da8c3f0056039c04b401d800201a400d80c7003a16041db84c10cfe006c08580dd01de006c043800503ed03be085801b0406140c0978c5881bb28d41c28f2d0eda03bc520407580660f9404b876d02621d54086400180d2037400086610cfe006c03a40018982006c0008033076e130400d8d2b023304d404b410d84063ea425d40ef8cb63432000c3b71a26320c5da83e5029a0004073c1391b1603f466740dd818e1604034801b1a56160400d87cb191d031e2c080e680d301a402b8d9080d301a402b8d8e817b0f5402d858109820f0c33087710ed6158c3c787630a4223941bd839b017902762b1852101b901d61338a6a80d301a42c084c10cc219fc00d807480d3031c02b801b1b6235741db84c100d2042c00d8c59006619fc1c28f2d0eda1dbc69f875509922904133826f0caa140c119897d139a02740db40e7803636c2063c01b1bb501d6133815880d319fc0d4800f006d015e32d8162809f3c8c3868edc803b01a46ba40198f060682007c00f00ae23a400c80c7001e08844748019003601d4027801c80eb23a403a8019801e0064114801b106a059a027c31d03ca013c39082308033003c00d80190cb6006c41a84e5010204ca063c9f90039013e18e832d009d01d67b9801d824a377200cc79f167609a2007c00f0a22154a007c163003601d4770800f1b0a0064073801d050e031a073c3ab08f211dc7b8854a803b0634244400f803601d40b1832d063a039c08c801d00720794007824f13dd039e2a7853d00ea2c3c2a985090a060d5c18e832d1f2e006c073837d01de1394247848902621cf43f78bb881df006c03a85530a1e0adc77080c681cf0dcc6db80ef06ee14b411840c789ca031a03ac07502c6357203ac16300363dcc2a982670a22039c03a83971b2e139408640e78a9e14f42a9850f0a12006c1338b0f06ae3e5c0b1818501ce365a0c2c5ff04e20bbc07282430e7a276a08cc397023207944a18231039a088a027c1e5009e255200ec075003901a62c08d82803b007400f806882df19ec33a82790b6209420b1cb0f027e0b92077c1a703c624540fc81ad01de0ca204ec09d0312058a0b3c4e502c7058c1368a670d1629aa0b1ca6514c21a2452f4035874200d2097c385025d055e2ef829881fb07fc07e40b3850602ca06ec3d501b9022e23d808a824714241004117883240a2083c3c307fd04062fe85ac81fb05040b140d7853603f2059c28d0f9102c60918166811702c421d40578cb6357200dc01b00ae363432d805700363e846b7407586fa035c445401d800e366a00dc075039206641e9807500aa074c01b8039034614e404580b30caa193c322865b1136172c19d801b003a045c19b81850a9206e43728101027a041a059c08b033202cc20183d300ea01540e98037034614e419d8e1b0a1e05ba083c413019d022e04581991ab902ce1308074811706641e9807500aa074c01b8039034614e470d865b0aea143c129887918d2205c4d28d8480eb02cc0da807501fe041c1e9801303a60074005801b006e068c29c808b036614c40f4822b0a1e061c25b833b02ae0cda0d9c3d301fe004c0e985751dee06ca0dac07502aa06d403a80ff006e06a404583d30026074c00d81a30a7208ac0f482c1042106d603a80ff020e06a404585391c3615d411e408b87a601d407f801303a6006c01b81a30caa022a083c3d300ea03fc00981d3003600dc0d189331f4206a4287808b8c8a08aa03ac0370a72041c03a808b036a09dc14080611f2a0cd20dac403006e041c03a808b07a614e419d8f95036609fc3108efa836714e4045833b1c36143c32d81a302df21e40ef408b87a614e42c4808b12663bbc2f084030a1e0ce40f1816e80eb) (ReplayFast.packedGroup 6 0x1de1c283dd00361d24013801f00860f8c3b68a410cb620d452c8ad91b21010e2c08dcc8053083c75c400980ca0f7400d8009008634ac1ee801b00ca002402183851a5a3dac2c0876d018e00a4520404380b60e141ee815102a6010c3da827b065a046c27281450092066c0988ec70df21db403b81a101023cb203bc90b1d8d00261ee801b0b26002403683b9076e349a036c64f070a2e8c25f851d1e59002602d84bd003605440a980088087010c251406587ba006c041838508ea0f6405f835f09a205540cf882b13e9017e00d8057897a0622016c1a9000a00d40168057070a37847e5876d0df21f6c6c98ce3005e1d5472f8d5480af039c694805b02a2054c13d8d93009304fc1ea84bd01c1010e20c805b097a05440a9813d021e09ec0df402d803e3724021800500ae0e1409a87ef1d8e1bec264870f19c61e0407a80a7009201b40ab802c80af00d41ec81a9097a016c6c9814100be015c6f4405f8aaa1344027821100d2159408b40578426056c74f8529014609540829026808700d40d48e9b1a51010626388cc806b035400240298cb63642013c593025d008e2b28e3c801702647b5400984f609f427886170191001600480051ac90026002800b0012001406b810c8017007c6b786a907ba05ba004c005003e00240208e3f001500260048005003e34c40d48d811af623d40328d0109860462004c0050011002e4748d708013007c3cc8d6e800b001461d8005034600140d4800b1f0a008c5fd88f5070e38fc00488c5084a0eec6098c091466130c38f402387ba006c5fe83d307ba006c1dd838711ea38fc20a80430f32139402f874106e60024014837500461c444628377086e149c4a283711c5a046c0848ed9041a0c7401382350afe020404b400b800a002c06b8bfa801706a400283bb070e38fc20a80430e820024005802906ea041c61281cd0a1a141c72284bf01ca19145b98131012e15fc0998c32802b14dc82c400f826a05f2006c5eb14521972002c00f003e00140c68056800b0f740d4800f00ae00d400280030036003400a8003003e03aa00ac01f107e007c00a84c31b8100563f5837d16de0f82006c3db0106134423a860d108e20ac29f80770286020c0dd847507b61344415860d0a7e211c20a8e3d04261924329893105ae10bc045800d002a12cc1b1815b01be38b40fc822e80ef105471e893b083e38b2002c035070e3cc421b842504261f340a283db00b60ddc7e883dd0036058413c8415008623d43a0811f128a11bc25f8077026a24fc37e872502fe03d40028ce080ef349465183b70fcd00d61ee801b1f0a00d202bc00f00ae0f7400d8dae80af003c0d48057003e0f7400d8dc880af015c1c387990e8201dc6358005191101de1ee801b19ea04d40a38faa80af015c2728415003e0f7400d8bc71a923c5c6c9850b03d5015e27283dd00360f4c1c380431c7e017c3a08373145200241bb88c50a4e251421b8e2d00ee0cc408d8ed9031608341164035926e002404f841509ca0d8c41680350756150429f8e97091204fc71685eb0436197201acebb1172084c1ed808313c623842be858d0069003e0d48057001e007c6cd8db1003e040c03c8daf0312344401589591b5106261ea818880f3007c03c81510f6a0cb40a28e431b522b7c66541b3827e038203ccf5100f2361a0c4c08308ea06f405f853b09a210cc39e8f47030101e609f832709ae3a22007c057001e320400f8d111b3601e409a8faa80f305140a682111b51013e2688f88801f015c6d881a900ae36bc64084e507ba003c77b865b027e123c0528b0f036608546d481cf009d003e27283dd006e062449f8131014a01e40078237036715fc02383b900563d9c12d876b01e2383c6fa819280f31bbc320405780f2035c02b41a1873206820d6c475087212ac0728655091103262c9832280af015c03cc01f006e23a46e440578f32015c00f8c85003e011c0648079000614bc3b9837d0fd6335203cc01f1b92007c1ee8079106e3352064c01f1b8623a46a240578352015a032c4151c7e0e1c02184e506ea073202bc0650afe015c09984151c7e0e1c0218741001206b406441078c0a041a011c13f09ca008a0d6c65309c61e6c0e481e682673e5410183a30a1a04cc71f838706ea0dcc4fa405780ca105447a8e3f070e010c1ba81b30afe07342718056826706d420740658266074c03281b9082a23d471f8387008600240db84bf004604c40d640238046159c47787f2837304fc20a8e3f070e010c2d184e503710196099865b082a38fc1c38043001200a41ba850d0a0e07340e584bf00c9076e4c78fbf0ca20b7a0e9cd93082a23d471f8387008600241ba850d0a0e073427284e30286072c2a48056839b141c286841500463a8472241cb89222dcc0e98878839325141d08376836f00ac04b83e5026e1dac70781b68373008c47780090fe619620dbcce11e46318a0dac35906e506ce6f08ce3106e32320d6cd291bc2247c64641a781c616040634199870e06620c2c3bb030905ee0bd80b08347007c62241a184ba339202bc3dd1b2e015c6c841999e6202be1ea805b086e10cc057418d9f0a366a0c4c6f71c1e26046404187806e35d400f82571add06161dc8c7a82e31c14203835082670edc099416f803634da0b3c01b1b950076260801c82c71b0c7b741598b42))) (q (q (ReplayFast.packedGroup 6 0x21c003804f1e85026e1e6809a809f3d74063401387123d2c009906f009e11d406d40f99a061f2c6be40bb817606aa071c0e3033503d61a08e7080c701943e5806281df165410140eb80563422074cd9f00e319fc03840b384f602ca073c7c3003503962c3801a80e3155403840e381e205140158e8e81c3001c04540df8b22212a000c0011bbd035e0008dda81ab00046c740d380023482067c00119b103260008bd6818f00046ec40b18002313a056c0011a9d02ae0008dba814b00046ea40a38002336a050c0011aed02660008d60812f000468e40958002312a049c001187102460008da0811700046d140898002331a040c00119ad01e60008cdc80ef0004602407580023272036c001197101960008da680c700046eb405f800233f202dc0011ae901660008c4c80af00046e940558002347a024c0011b7101160008d6a808700045dd40398002304201ac001185100b60008d40803f00046a5401d800234ca00bc0011aa100560008c20801f00046784005800232aa001cc87000300141ee80590036000c64780010216360a002c3dd00020014007810b030e340400f8d6f1caa15646bd400f800a000c0168c790c4e0df4000800f206600da007c003000200b41208c851caa32242ac8c6a800b0004002810b0069001602b8003800a0f7402c801b1b060164001800f000200dc02a83dd071a36f408980f11caa0014093801b02e605946f180a119c9003e00f800500b5000e00280370002000c02a838d1c320f7402c801b001e0002001c01f000a0f7402c801b005a36746b980170005003e0c38d04800b001400e801f006e00046b78055009100160078059006e00040f2801d003e049c0b98005202e37bc0b480631b9900160078087000e0df402c8127006e05cc000801d003e001402a8e551b7a03c401c80630b02038c09c877119be1e3c00a403999ce03bc6f2400599aa00146e6400f80b2049c01681730b7a007400f8059024e05cc02f83bb001e0f9200ec0391a0200e40018037000201541c681071caa0eec02c812703c2348c6968207003900e60368059005a0f740008187006e0794032801f0072049c819890306fa106c0218ba71de6011446e876b012a08b2036c03300b20f740008187006e0794032801f00720eec819890306fa106c021893516a1005e01b8059000207941ee801b00720c6c20d887d0a1e140c00b81b120660df428c8123008a0eec09384e5049e414c4f786e501f609fc11687bd0a9221e41028145091205c404940658b263a1202fc02d0002130c2638d9f1caa36b202dc3dd02ce01666c0805b000202ac64680590002017c72a87cb1bc1017e02c800101563d04003405b80020164055805b000e00dc02f8d28803b00042c0801c80bf40d4000405b80020f740c38d0280b300b46d74057805a3202024ce55071a02b46bd8dbd01fa32f201ac02d1ac900be1448fa4805b0d74000400989ca04f472184190222128c01e8427019e064c01082ff0161001609c80628003000400f8c45005a00240008005035200bc62b803518262fec3e58c52806b0f7400d8c1302e6314c62c81a718b500be0168009000200140d48c5707ba017c017402d805a00040d1402d805a00240008005035200d40208c57027e0c9c1a6865b1dee02940ed8b1109ca04941388c5309820762020c3d500b63abc2e4820b009100d61ee801b18ad00b60168001000a00d40208c0d17f21f2c6c8404187ba00d4004800500821b9c0034041800a00240168035005f00bc0034035806a0f7400d8d92806b020c00f802d000200140d4804107b200d40a18057164238cc623405798ae12f40c48041981a30d42ac8d90806b007c00081a9006a216c623403580ae315a017c37d00b900b60168009000200146c9834d01f20f7400d8c351b220d0429b8e210ed61d4c137850307ba006c0f78d9716aa0eca016c009000a0d340d48e9b01f2001a013ce8b01d2022402c888c801330b4000c00100123602005c13d0222058a000c00907ba006c0058027000a0d34000864f070a01b42bf851d07c500066c28001070a15fc1f1876d0df201d4281802f1d92101c76381310a8a071a005c3dd0036007c0048005070a00b40058d051ae60d7c6c284c7006a061463d816b1e5900d61ee801b173206a40c4400b805a11d40048005070a06a401a807707a201e4005816d017e06f429d8065010201046c2408188ea13547a3882b0e79019662f835f0272019203bc01f070a000c03b8c7480f30f7400d802280ef0d7c0b580e31b09008e23a804f042205dc20c8022801700bc1c28b6316ca31941af800b1b0900d61dc8009005a007c0028385006a01dc0018cb706be04e439984c71b0901de1ee801b0352015a01ac3dd003606a401a800306be04d4032c0631b0900d623a83d9010602fc29d84bd0f6a016c5f58227035a0dea016c0091dee3572013c3b9076e35fa004c035000a0f740d4802d00360194004801f004e1d2403b8091010101de1ee801b0e92164c0364027801201941ee801b00ee01e40b280270103034c7964079870a01e40d380e31b222d2c3b64079805e0e1403c876d047101e637c87551d8e0d4c1aa8131080e140c8408d9680ef0f7400d859300da0ee4013c3b71bc5002603283dd00360e141a680090006007c013839700ee37446e284c103ad) (ReplayFast.packedGroup 6 0x3ccc64b4017800a1384008813f002e0674671865b049200fc825840d08f20b3c5ab8f70802f003c3358d36801f00446534005803e005401c800101aa00440028f230e121e3403480170856003c33580ac8073007c00a80470002004401c80a30a6e23a407a80888073106400f80150056011c79187070992035448d80f100ce0754112401f8022020400f804d0e0a1be40528c9f01223ccc01c8096809b00544c08000802b013400a80b1002201dc01cc66b01a9005602680b1002201dc04a8039002a327c3e58092809b014c6158053009a310c62a859520dd014e02987cb011e01347ae8c0e811f041402680111eba300a029c053009a3f247ae8c36809b315c0438053009a02a4047866b1ab902a6054804d0e0a1be40298ec70262021c20c84e10926057c32d81af181901360268c3a81533934000408f8b6e001a029c011181101360088fc9075a2ffa000c013011e0134000805309c236d46c580638cb6045a000c013011e013420c80a900c61394000824901a9018e03180d28153004c6f180e5002601341e284e10832021c0a789690262124c00487cb1a1a196c697408f802601347e480d6809b3394008c0a91eba004200cc0131a35004602680110032021c68b808f1a220994680408f813602a2026c0190022013460a8011009a02a4047859500322c6458b84e1017a3032047c01918150236134845b0911013602680110032004c0468d0506ba023c09b80c11d8d023e00c8cf8811b02a40088ae9003234a2026c011015200640268ad30b2a3462026c019002233ea017c3951ea9004604780a9002200bc026896106ba307a017c02f078e023204dc961006d023e01783c7008e0236046881b011d0236103802e806341cc7ec8595188d00be081808c802300c46848011013602ac0548d9d09c202d461b8207005d02d60088d9d072a41cc7aa80e91b31026e00980ab0272026c6c280b5018635a46b98d7f06ba013426289931861030e05484e1020601c46b640b582da11d405483cb017e134c415809b172602ac061819f0212359a04dc0a90156021c076809b0796030c2ad80c4813702a404d85910c9e0d5c7e9409b81da013405580a9016a026c27380c3082a0e3c4b083a106b612241f986bd01ba1ec2076c0ab0152357c4b08d30815702a41a6801103a203dc0b680ab01da0f2c7e9810d0b2235c2086c0a9079611d405f8b8f033e35c4084c15513e903b63ed86f71c1e03dc1a68011015635cc0768d6c815703dc3ed86f71c1e02aa07bc7db0dee383c084804d10f614bc054834d0022043483980f6821b39346f14109869a0044054808709c2001c1be810d1eaa0422086c087000e0df479580a8821337346e080711b95040e0188d0881ef393462c40ab869a004405540ed840e39d2055c86d125d02a600980d70152006402a40a98fb61bdc70783c7040e03da017c3c7103621ca00cc02f0026035c1038019005e019600980d680a70044032401980320f1c0548872805f00bc7958052811b004c6e5408587020f9a029c08500a635ea042c053005e041c7958de080a720dc00c402f871e00bc1c48d9b06fa00640188137010a20dc37b88031b5100be017837d010e001c6c0402f80a600641be83c7011a00bc0098087000e21b2046c38f003235947f788371b51014e1c7801306fa014c2af8db080a7004c6c1402f806221cc27987050df21d545938ec6803303b4028802f003203b40468d5d0b2a0692017c0ab1875006604680ed0156040c2778019074638a4613401981da02ac0818011011a021c00c8c270b2a3b5a00cc4ef043a00bc39b83270b2a3fbc02986e1137209a400c8c408207023407683ad006d023604680ed815601641ae808a811b0144055808d071e30ea006c4e90b7e3bd43a08415108e0d6c244813f0019023627480ab187a1d0420a835b185e3bd404685bf145223bc244813f116903960098c588157021c05580e50206001c05880ed1eba311a081c08701ca001c072837d0206041e2ca8fc2820702ac02c40e5985a02ae055803c80e70df403940ab80a2414c06a40a180020b8c055407d80fa034a009c0110026041c1e6808c8027004400987f701ca006c050403581d600d2072c0110026039402a80130022039400d835d0f3202c407580aa81cb0e3c2c78fd88027004400983cd01870e3c090401380aa015c0098087029a057c09a8a0102820352009c01300a902ee09a89688027015c009801b014605341e2813912d20162009c35d0023041c7ae8011017603946d74011817600440728dc8802302ec08380c30026021c072858f0021030e06180ba81db0e0462b40c381ca00cc6848d288177040c12280c68023008400880c30385004608880211236004201ec051030d008609e84190321004601e84ef079a044409e82d108322704803825f1d2e1864008865d0042162c05d817b0329030e09d84ef02220b4420c80c3113e01a4138847708d211bc07683890879041e00d80c6820b021c00440fd81fa006a081c245003503f626c80e68027004c00d84e101cd004e0098dae81c7038c0cb404f879a163c1f8401381fa031c027810300260f9c6e44103802603ea07ecce3009e20dc6f040fb87023722027c04f18ad036e2c78244813732d42978d62809f013c04d808a809f013c6c08087000e0df47e7404f80b6)) (q (ReplayFast.packedGroup 6 0xac0148013001206a400d803b0069000e009867f00123f4c0128137000600d200fc005002a0e04025801f18e1005600a809b0025001e07e80068007009c00140118196000a000c001002100f60008a18807706cc001403987be000a01bca43000500d60008d5c806700046c240318002402c001402f9dbe000a016ceaf000500ae75d80028053027c00140258002166a011c0011b0100860008d7a803b00040ac401b80022e5a00bc001197900560008d648027000402d400f800235ba004c3cf0005001668080018006001400083cf170a364c0018001000a0f3c5c28be90006000400283cf016600840d481b28003000c01280d50006001400081a9008100060638005000200dc02b80d50006004c007802f000a06a40044013819200140d4800901a9003e001810b001a012c1a1800500021d2401588e9072e01ec0678137014e11cc0fd812d048d00160078055001e004c00d800501ad004e00780c6800b004c00281990005001600781a9000a005c02b401380060054007c0131a521384027800f002637846f480178006042c006802b0a6e04d400e401385f2000a007c1a90fee0016002800f0116004c06380031e9a0df400b85030406035200bc00302160034015802d06a9004e001800f011600a4085800d00fa004c00b82e310f6216c03c40178092003e3158005800600a400b867309b21f1c2cb8dc9004637a4001800f021600341c083d908ea40b4002875d0f55008e00b86731b5d005e02a80370006042c24a808b004600b413780d507b2140c3988259002e092c0068f330df61c3c43880ce805b1d643808f3300a900a606d8003004b22cc063402180060f3c0144019800602bc012401585c60122009c0a10005001e001800f005a14ec1ec81bd08ea134c4158019000d003e0418003801e026c001400f8026000c0078014803f060c378400f8b2a41bc007401d8dbe25c2007c59515a600340108265003900360068c5680130024007400d80b2007c1e781fd1859001e006864f09c2001a013c65b079e037c041800109d2419409f809d0492115c0ee4001804e000c00080270026165c26f40018002009c00a400180623bdc013800109ae039a018c0310aaa3bdc1e584d71c5211d4415805102aa00346cb80d903e60bbc71d86f2801b055400c83cb08ea02fc00681788063000c013c1f1004e39dc04180ff1b01006603084e1087e0062008c13f0022166a017c4bd008500b6041817480470df437380031e9a015a000c00118fd00860008c84803f00045fd401d8002320200cc0011681005e09a813700e9000e0008002802b00046464013800231e2002c005017d004627382851da63c0c22c85be801f13940f5400d833e09d2004c5c50b66142408e40078e7a1222002c181096611f431680be8003004400480010dde001400a80111f92004c004800109b20f2c043815d08ea05dc441800703e636ca003c475082202fc5d78108800b00240008015000a0df47954005802601bc0088017008e003c1e38555010e001c5ca886d001a00142798d010eaa03c401b80d11ab900460048001002a0044795838f19960054043800900023cac1be8011000e32f200bc0090022302400b8015001200040438f2b06fa001c0048c2c802f00547e480091875005600a80170026003c2aa80090002008c3778045006a017a00ac0170026003c2aa80090002008c0438013002e002400084d10dde10640ae81a9082238f432281f511160382009c0c70012000400880870fee004c00a8c2f182a30f4003803306fa342402e8030802b021c00880090002004c2688019010a00547ad8d708033002400087f71b5d0056003837d00ba03ea009c6ef19c5003609a800c801f004c0078dcb0012019400084d9079600441c4843312ba0dcc7c985bf00c20824259830d20621d2c236811519c9003e00780eb0029003e007801580123162007c00f00ca004400a8db0801f003c004800100ca13647ad400f8012000403283cb010e13640078e2901f6001a007c011197e01940048001010a008400c4009803a002400f8073001e044c40f80b901a9007e00f800f06ba00b200fc01d02260024007835d010e079403f837d01c1007600780178022033a007c013001200441ca8051005e138400b8f2b19ca3284673807119bd003601980cc8013002400e800e8013016c004800d1a76007600e80111979007680b8d5c801300f46818009006603e4684814a802f3e0c1ca84e1083240541f985bf1222122200acfc919c90026004801100da026401d801c801300247e48d671aba00362708062801300440e240058056011c00886f10e0a01aa000c00d1aba00340028015008e007c79187050df21d5400083411d8e39c429a8d930b2a1534281826f06fa041c2454001802a007c0a78005002e3f240068001078e021c00480bb1a0d007e0068d90802f00340088cc2801b00540008e87000a005400083c70022021c00b84e1003e00e4193813f1eba1c8c071819702360df47888ef5020e16fc186800d011a09cc82d8cd08073007c00284e1002e004401c81a9168e32544b08c9b1d8e04c465189b501dd00e65298014803f00142708017002a00ac08b80b70cb63e3c6944017800a00042aa8011002e00e400f8961194d00e627084190282045c477854307e1007e0088ccb0022) (ReplayFast.packedGroup 3 0x1400084e109c60072000c0130002000a002c0070025000e0178395001900060008013005a000c00883890ade0fcc2778018800700040098389006100060018001002d000e0018013006e00f400589c08007003c00a80010702012c00281351e66063c7f387ef0dee1bec2ee8e0b0eb61324810829500060a940798719145a0dac1b783990bf607043ca87a10f4e224c3a3840902920fe4094400780123f4a001ce0b0bba0ef44e2812b06d613e43118100800300040098021000e008a000c00f000600cc009801f0072002401b833f000200d2001c003002a21ec00240038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25922 : (runProg 6 (evenMask 217) (s25922,get4 s25922 0) p25922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h13 h21 h22 h38 h52 h72 h77 h85 h102 h108 h110 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u6 Z1098 6) 21) 22)
  have u18 := (R u22 (R u21 (R u6 Z1101 6) 21) 22)
  have u30 := (R u22 (R u21 (R u6 Z1103 6) 21) 22)
  have u54 := (R u22 (R u21 (R u6 Z1105 6) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s25922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4016 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1053 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u121 Z2102 121),(R Z6753 u30 30),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z193 u72 72),Z4172,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1383 91),Z5074,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2361 110),(R (R Z7133 u52 52) u116 116),(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3265⟩,⟨⟨Z592,Z4432,Z592,Z592⟩,⟨(R u91 Z1586 91),Z5870,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R (R (R Z7430 u24 24) u52 52) u116 116),Z2537,Z2537⟩,Z3380⟩,⟨⟨(R Z801 u8 8),Z4590,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1822,(R (R (R Z6385 u18 18) u52 52) u116 116),Z1822,Z1822⟩,⟨Z2867,(R (R (R (R Z7682 u24 24) u52 52) u54 54) u116 116),Z2867,Z2867⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4048 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,(R (R Z4781 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u110 Z2161 110),(R Z6798 u18 18),(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z350 u72 72),Z4224,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1400 27),Z5137,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,(R (R Z7198 u52 52) u116 116),Z2403,Z2403⟩,Z3281⟩,⟨⟨(R u13 Z619 13),Z4474,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨Z1642,Z5996,Z1642,Z1642⟩,⟨Z2594,Z7466,Z2594,Z2594⟩,Z3469⟩,⟨⟨(R u65 Z859 65),Z4626,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1895 101),(R (R (R Z6519 u30 30) u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2911 u116 116),Z7743,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4849 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z6847,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3186⟩,⟨⟨Z478,Z4272,Z478,Z478⟩,⟨(R (R Z1494 u77 77) u85 85),Z5188,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2443,(R Z7238 u30 30),Z2443,Z2443⟩,Z3303⟩,⟨⟨(R u110 Z716 110),Z4520,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6154 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7523 u18 18),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3574⟩,⟨⟨(R u27 Z945 27),Z4658,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1971 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3863⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,⟨Z1354,(R (R Z4886 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u108 Z2268 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3219⟩,⟨⟨(R u91 Z541 91),Z4386,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1551 u86 86),Z5749,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z7284 u54 54),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3327⟩,⟨⟨(R Z773 u77 77),Z4558,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1762,(R Z6293 u18 18),Z1762,Z1762⟩,⟨Z2824,(R Z7644 u24 24),Z2824,Z2824⟩,Z3661⟩,⟨⟨Z1021,Z4700,Z1021,Z1021⟩,⟨(R (R Z2033 u8 8) u38 38),Z6688,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),(R (R (R Z7843 u52 52) u54 54) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4024 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z4758 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6760 u52 52) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z317,Z4182,Z317,Z317⟩,⟨(R u91 Z1388 91),Z5084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R (R Z7163 u52 52) u116 116),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3269⟩,⟨⟨(R u108 Z598 108),Z4444,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1596 91),Z5918,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R Z7439 u30 30),Z2574,Z2574⟩,Z3386⟩,⟨⟨Z813,Z4600,Z813,Z813⟩,⟨(R u108 Z1849 108),(R (R Z6390 u18 18) u54 54),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2889,(R (R (R Z7693 u30 30) u52 52) u116 116),Z2889,Z2889⟩,Z3750⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨Z1236,(R (R Z4816 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2193 u44 44),(R Z6821 u24 24),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4232,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u27 Z1404 27),Z5163,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,(R (R Z7204 u18 18) u30 30),Z2414,Z2414⟩,Z3291⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4482,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1647,(R (R Z6014 u52 52) u116 116),Z1647,Z1647⟩,⟨Z2639,(R (R (R Z7483 u52 52) u54 54) u116 116),Z2639,Z2639⟩,Z3509⟩,⟨⟨Z918,Z4634,Z918,Z918⟩,⟨(R u101 Z1899 101),Z6538,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2926 57),(R (R Z7759 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2256 108),Z6855,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u110 Z3194 110)⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨Z1527,Z5192,Z1527,Z1527⟩,⟨(R (R Z2457 u44 44) u46 46),Z7252,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,Z3307⟩,⟨⟨(R u13 Z727 13),Z4532,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6178 u18 18),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2790,(R (R Z7536 u18 18) u54 54),Z2790,Z2790⟩,Z3613⟩,⟨⟨(R u91 Z973 91),Z4666,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1985 101),Z6594,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2944 121),(R (R (R Z7791 u52 52) u54 54) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4134,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1358,(R (R Z4899 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u108 Z2272 108),Z7074,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3236⟩,⟨⟨(R u91 Z554 91),Z4394,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),Z5770,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u110 Z2476 110),(R Z7290 u54 54),(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3337⟩,⟨⟨Z777,Z4566,Z777,Z777⟩,⟨Z1786,(R Z6308 u30 30),Z1786,Z1786⟩,⟨Z2834,(R Z7650 u24 24),Z2834,Z2834⟩,Z3670⟩,⟨⟨Z1032,Z4708,Z1032,Z1032⟩,⟨Z2054,(R (R (R Z6692 u52 52) u54 54) u116 116),Z2054,Z2054⟩,⟨(R u121 Z2976 121),(R (R (R Z7849 u52 52) u54 54) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4032 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R (R Z4764 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2147 108),Z6785,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4202,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1392 91),Z5110,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R (R Z7169 u52 52) u116 116),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3273⟩,⟨⟨(R u108 Z604 108),Z4454,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5950,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2586,(R (R Z7449 u52 52) u116 116),Z2586,Z2586⟩,Z3432⟩,⟨⟨(R Z824 u72 72),Z4608,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1857,(R (R (R Z6477 u24 24) u52 52) u116 116),Z1857,Z1857⟩,⟨Z2899,(R (R (R Z7723 u30 30) u52 52) u116 116),Z2899,Z2899⟩,Z3757⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4070,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z4833 u8 8) u72 72),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u108 Z2198 108),(R Z6827 u24 24),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4244,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1424 91),Z5170,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R (R Z7212 u18 18) u54 54),Z2427,Z2427⟩,Z3295⟩,⟨⟨Z671,Z4498,Z671,Z671⟩,⟨Z1651,Z6026,Z1651,Z1651⟩,⟨(R Z2645 u116 116),(R (R Z7503 u18 18) u24 24),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3521⟩,⟨⟨(R Z930 u86 86),Z4642,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6556 u52 52) u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u121 Z2931 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1331 u18 18),(R (R Z4861 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2260 108),Z6862,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3199⟩,⟨⟨Z508,Z4304,Z508,Z508⟩,⟨Z1536,Z5649,Z1536,Z1536⟩,⟨(R u110 (R u108 Z2462 108) 110),Z7256,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3312⟩,⟨⟨Z755,Z4542,Z755,Z755⟩,⟨(R Z1733 u38 38),(R (R Z6217 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7545 u18 18),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3620⟩,⟨⟨(R u91 Z982 91),Z4676,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R (R Z6616 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2948 57),Z7796,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3880⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,⟨(R u27 Z1374 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2276,(R (R Z7107 u24 24) u30 30),Z2276,Z2276⟩,Z3251⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R u27 Z1565 27),Z5834,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2480 108),(R Z7403 u18 18),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3352⟩,⟨⟨Z783,Z4574,Z783,Z783⟩,⟨Z1799,(R (R Z6336 u52 52) u116 116),Z1799,Z1799⟩,⟨Z2840,(R (R Z7657 u24 24) u54 54),Z2840,Z2840⟩,Z3694⟩,⟨⟨(R Z1040 u116 116),Z4722,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2061 u72 72) u102 102),(R (R Z6697 u52 52) u116 116),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,(R u121 Z2980 121),(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),(R (R Z4772 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6792,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R Z3100 u116 116)⟩,⟨⟨Z346,Z4216,Z346,Z346⟩,⟨(R u27 Z1396 27),Z5129,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R Z7191 u30 30),Z2388,Z2388⟩,Z3277⟩,⟨⟨(R u108 Z609 108),Z4464,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1635,Z5972,Z1635,Z1635⟩,⟨(R Z2590 u116 116),(R Z7458 u54 54),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3441⟩,⟨⟨(R Z828 u72 72),Z4618,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1879 37),(R Z6488 u24 24),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2906 u116 116),Z7736,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z4842 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2207,Z6840,Z2207,Z2207⟩,(R (R Z3179 u46 46) u54 54)⟩,⟨⟨Z466,Z4258,Z466,Z466⟩,⟨(R u91 Z1428 91),Z5180,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2432,(R Z7230 u24 24),Z2432,Z2432⟩,Z3299⟩,⟨⟨(R u6 Z682 6),Z4512,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1655,Z6134,Z1655,Z1655⟩,⟨(R u101 Z2729 101),(R (R Z7514 u18 18) u30 30),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩,⟨⟨(R Z934 u86 86),Z4650,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1961 37),Z6568,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),(R (R Z7772 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,(R (R Z4867 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u108 Z2264 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u110 Z3203 110)⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨Z1545,Z5736,Z1545,Z1545⟩,⟨(R u108 Z2466 108),(R (R Z7268 u52 52) u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3317⟩,⟨⟨Z768,Z4550,Z768,Z768⟩,⟨Z1752,(R Z6222 u54 54),Z1752,Z1752⟩,⟨Z2808,(R (R (R Z7563 u18 18) u52 52) u116 116),Z2808,Z2808⟩,Z3641⟩,⟨⟨(R (R (R Z1011 u18 18) u24 24) u52 52),Z4692,(R (R (R Z1011 u18 18) u24 24) u52 52),(R (R (R Z1011 u18 18) u24 24) u52 52)⟩,⟨(R u101 Z1999 101),(R (R Z6673 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2952 57),(R (R (R Z7812 u52 52) u54 54) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3885⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4158,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1379 91),Z5069,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R (R Z7114 u24 24) u52 52) u116 116),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3260⟩,⟨⟨Z582,Z4420,Z582,Z582⟩,⟨(R u27 Z1572 27),Z5850,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),(R Z7424 u24 24),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩,⟨⟨Z790,Z4582,Z790,Z790⟩,⟨Z1815,(R (R Z6358 u18 18) u30 30),Z1815,Z1815⟩,⟨Z2855,(R Z7665 u24 24),Z2855,Z2855⟩,Z3712⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z4730,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u57 Z2074 57),(R Z6737 u30 30),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4018 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4752 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2106 121),Z6755,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4174,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1384 91),Z5076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2367 110),Z7135,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3266⟩,⟨⟨Z593,Z4434,Z593,Z593⟩,⟨(R u91 Z1590 91),Z5871,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R (R Z7431 u24 24) u54 54),Z2541,Z2541⟩,Z3382⟩,⟨⟨Z806,Z4592,Z806,Z806⟩,⟨Z1825,(R (R (R Z6386 u18 18) u52 52) u116 116),Z1825,Z1825⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z7683 u24 24) u52 52) u116 116),(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1200 u85 85),(R (R Z4782 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u110 Z2162 110),(R (R (R Z6802 u18 18) u52 52) u116 116),(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u57 Z3123 57)⟩,⟨⟨Z352,Z4226,Z352,Z352⟩,⟨(R u27 Z1401 27),Z5158,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,(R Z7199 u54 54),Z2404,Z2404⟩,Z3282⟩,⟨⟨(R u13 Z621 13),Z4476,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1643,Z5997,Z1643,Z1643⟩,⟨(R Z2616 u52 52),(R (R Z7479 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3470⟩,⟨⟨(R u65 Z866 65),Z4628,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1896 101),(R (R (R Z6520 u30 30) u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2916 57),(R (R Z7744 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3787⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4090,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z6851,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u110 Z3187 110)⟩,⟨⟨Z480,Z4276,Z480,Z480⟩,⟨(R Z1495 u85 85),Z5189,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2444,(R (R (R Z7244 u30 30) u52 52) u116 116),Z2444,Z2444⟩,Z3304⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z4522,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6156 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2780,(R (R (R Z7527 u18 18) u52 52) u116 116),Z2780,Z2780⟩,Z3577⟩,⟨⟨(R u27 Z954 27),Z4660,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),(R Z7788 u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,⟨Z1355,(R (R Z4887 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2269 108),(R Z7050 u54 54),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3232⟩,⟨⟨(R u91 Z544 91),Z4388,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1552 u86 86),Z5750,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u110 (R u108 Z2473 108) 110),(R (R (R Z7287 u52 52) u54 54) u116 116),(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3331⟩,⟨⟨(R Z774 u77 77),Z4560,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1763 u102 102),(R Z6301 u24 24),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2827,(R Z7647 u24 24),Z2827,Z2827⟩,Z3663⟩,⟨⟨Z1026,Z4702,Z1026,Z1026⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z6689 u52 52) u54 54) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4026 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1180,(R (R Z4759 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2141 u44 44),(R Z6781 u24 24),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4186,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7165,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3270⟩,⟨⟨(R u108 Z600 108),Z4446,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1597 91),Z5922,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2577,(R (R (R Z7440 u30 30) u52 52) u116 116),Z2577,Z2577⟩,Z3388⟩,⟨⟨Z815,Z4602,Z815,Z815⟩,⟨Z1851,(R (R Z6392 u18 18) u54 54),Z1851,Z1851⟩,⟨Z2893,(R Z7695 u30 30),Z2893,Z2893⟩,Z3752⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4058,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1245,(R (R Z4823 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2194 u44 44),(R Z6824 u24 24),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4234,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u91 Z1421 91),Z5165,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R Z7207 u18 18),Z2415,Z2415⟩,Z3292⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4486,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1648,(R (R Z6016 u52 52) u116 116),Z1648,Z1648⟩,⟨(R Z2641 u116 116),(R (R Z7484 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3510⟩,⟨⟨Z924,Z4636,Z924,Z924⟩,⟨(R u101 Z1901 101),Z6550,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2927 57),Z7761,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z4858 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2257 108),Z6858,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3195⟩,⟨⟨Z501,Z4292,Z501,Z501⟩,⟨Z1529,Z5274,Z1529,Z1529⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z7253 u52 52) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3308⟩,⟨⟨(R u13 Z728 13),Z4534,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6192 u30 30),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2800 u102 102),(R Z7541 u18 18),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3614⟩,⟨⟨(R u91 Z977 91),Z4668,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1986 101),Z6598,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2945 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4136,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1369 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2273 108),(R (R Z7078 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3237⟩,⟨⟨(R u91 Z555 91),Z4396,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1559 27),Z5772,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2477 110),(R Z7291 u54 54),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3339⟩,⟨⟨Z778,Z4568,Z778,Z778⟩,⟨Z1787,(R (R Z6333 u52 52) u116 116),Z1787,Z1787⟩,⟨Z2837,(R Z7652 u24 24),Z2837,Z2837⟩,Z3689⟩,⟨⟨(R Z1037 u116 116),Z4710,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2058 u102 102),(R (R Z6693 u52 52) u116 116),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2977 121),(R (R (R Z7850 u52 52) u54 54) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R (R Z4765 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u110 Z2150 110),(R (R Z6789 u52 52) u116 116),(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z326 u5 5),Z4206,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1393 91),Z5112,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z7171 u54 54),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,Z3274⟩,⟨⟨(R u108 Z606 108),Z4456,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5958,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2587,Z7451,Z2587,Z2587⟩,Z3433⟩,⟨⟨(R Z825 u72 72),Z4610,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u108 Z1859 108),(R (R (R Z6478 u24 24) u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2900,(R (R (R (R Z7727 u30 30) u52 52) u54 54) u116 116),Z2900,Z2900⟩,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4072,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z4837 u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2201 108),(R (R (R Z6835 u30 30) u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z455 u77 77),Z4246,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1425 91),Z5171,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,(R (R Z7227 u24 24) u30 30),Z2429,Z2429⟩,Z3296⟩,⟨⟨(R u13 Z672 13),Z4502,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1652,Z6102,Z1652,Z1652⟩,⟨Z2646,(R (R Z7504 u18 18) u24 24),Z2646,Z2646⟩,Z3524⟩,⟨⟨(R Z931 u86 86),Z4644,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1958,Z6562,Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R (R Z7765 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,(R (R Z4863 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2261 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z509,Z4306,Z509,Z509⟩,⟨Z1538,Z5710,Z1538,Z1538⟩,⟨(R u110 Z2463 110),Z7257,(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3313⟩,⟨⟨Z758,Z4544,Z758,Z758⟩,⟨(R Z1734 u38 38),(R (R Z6218 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z7557 u18 18) u52 52) u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3632⟩,⟨⟨Z985,Z4680,Z985,Z985⟩,⟨(R u101 Z1996 101),(R Z6618 u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),(R (R Z7808 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3881⟩⟩,⟨⟨⟨Z183,Z4150,Z183,Z183⟩,⟨(R u27 Z1376 27),Z5053,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z7108 u24 24),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3257⟩,⟨⟨Z570,Z4406,Z570,Z570⟩,⟨(R u27 Z1566 27),Z5847,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2481,(R (R (R Z7407 u18 18) u52 52) u116 116),Z2481,Z2481⟩,Z3353⟩,⟨⟨Z784,Z4576,Z784,Z784⟩,⟨Z1812,(R Z6338 u54 54),Z1812,Z1812⟩,⟨Z2841,(R Z7658 u24 24),Z2841,Z2841⟩,Z3696⟩,⟨⟨(R Z1041 u116 116),Z4724,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6700 u52 52) u116 116),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u121 Z2981 121),(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),(R (R Z4774 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z6795 u18 18) u30 30),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3105⟩,⟨⟨(R Z347 u72 72),Z4218,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1397 27),Z5131,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,Z7192,Z2389,Z2389⟩,Z3278⟩,⟨⟨(R u108 Z610 108),Z4466,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1636,(R Z5986 u30 30),Z1636,Z1636⟩,⟨(R Z2591 u116 116),Z7459,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3443⟩,⟨⟨(R Z829 u72 72),Z4620,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1885 37),(R Z6513 u30 30),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2907 u116 116),(R (R Z7737 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,(R (R Z6844 u52 52) u116 116),Z2209,Z2209⟩,(R (R Z3180 u30 30) u54 54)⟩,⟨⟨Z471,Z4262,Z471,Z471⟩,⟨(R u91 Z1429 91),Z5184,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2433,(R Z7233 u24 24),Z2433,Z2433⟩,Z3300⟩,⟨⟨Z709,Z4514,Z709,Z709⟩,⟨Z1656,Z6136,Z1656,Z1656⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7518 u18 18) u30 30) u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3569⟩,⟨⟨(R Z935 u86 86),Z4652,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1962 37),Z6572,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),(R Z7773 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1351,(R (R Z4876 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2265 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1547 u86 86),Z5737,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u108 Z2467 108),(R Z7269 u54 54),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3319⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R Z1759 u102 102),(R Z6224 u54 54),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2811,(R (R Z7638 u24 24) u30 30),Z2811,Z2811⟩,Z3642⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4694,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z2000 101),(R (R Z6674 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2953 57),(R (R Z7813 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4162,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1380 91),Z5070,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R Z7116 u24 24),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3262⟩,⟨⟨(R Z588 u44 44),Z4422,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1580 91),Z5851,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),(R Z7425 u24 24),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨Z796,Z4584,Z796,Z796⟩,⟨Z1817,(R Z6362 u18 18),Z1817,Z1817⟩,⟨Z2856,(R (R (R Z7678 u24 24) u52 52) u116 116),Z2856,Z2856⟩,Z3713⟩,⟨⟨(R u22 (R u21 Z1047 21) 22),Z4732,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u57 Z2076 57),(R (R Z6744 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4010 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4020 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R (R Z4754 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2112,Z6756,Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4178,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),Z5079,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2371 110),(R (R Z7141 u52 52) u116 116),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3267⟩,⟨⟨(R u108 Z595 108),Z4438,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1591 91),Z5872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),(R Z7432 u24 24),(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩,Z3384⟩,⟨⟨Z809,Z4594,Z809,Z809⟩,⟨Z1831,(R (R (R Z6387 u18 18) u52 52) u116 116),Z1831,Z1831⟩,⟨Z2887,(R (R (R Z7684 u24 24) u52 52) u116 116),Z2887,Z2887⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1232,(R (R Z4783 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2170,(R (R Z6803 u18 18) u54 54),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨(R u27 Z1402 27),Z5161,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2406,Z7201,Z2406,Z2406⟩,Z3283⟩,⟨⟨(R u13 Z622 13),Z4478,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1644,Z6010,Z1644,Z1644⟩,⟨(R Z2619 u52 52),(R Z7480 u54 54),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3472⟩,⟨⟨Z911,Z4630,Z911,Z911⟩,⟨(R u101 Z1897 101),Z6534,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2923 57),(R Z7745 u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3789⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4855 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u110 Z3192 110)⟩,⟨⟨Z488,Z4278,Z488,Z488⟩,⟨(R (R Z1498 u77 77) u85 85),Z5190,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2445,Z7248,Z2445,Z2445⟩,Z3305⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6174,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2781,(R Z7534 u18 18),Z2781,Z2781⟩,Z3578⟩,⟨⟨(R u91 Z967 91),Z4662,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),(R Z6590 u54 54),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z7789,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3866⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,⟨Z1356,(R (R Z4888 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2270 108),(R Z7070 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3233⟩,⟨⟨(R u91 Z548 91),Z4390,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1553,Z5751,Z1553,Z1553⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z7288 u52 52) u116 116),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3333⟩,⟨⟨Z775,Z4562,Z775,Z775⟩,⟨Z1765,(R Z6303 u24 24),Z1765,Z1765⟩,⟨Z2830,(R (R (R Z7648 u24 24) u52 52) u116 116),Z2830,Z2830⟩,Z3666⟩,⟨⟨Z1027,Z4704,Z1027,Z1027⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R Z6690 u52 52) u54 54) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7845 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4028 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R (R Z4761 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6782 u30 30),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4190,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2378 110),(R (R (R Z7167 u52 52) u54 54) u116 116),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3271⟩,⟨⟨Z602,Z4448,Z602,Z602⟩,⟨(R u91 Z1598 91),(R (R Z5938 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R Z7442 u30 30),Z2584,Z2584⟩,Z3390⟩,⟨⟨Z819,Z4604,Z819,Z819⟩,⟨(R u108 Z1853 108),(R Z6454 u24 24),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2894,(R (R (R Z7701 u30 30) u52 52) u116 116),Z2894,Z2894⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4826 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2195 u44 44),(R (R (R Z6825 u24 24) u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z434 65),Z4238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1422 91),Z5168,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z7210 u18 18),Z2418,Z2418⟩,Z3293⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4492,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1649,(R Z6018 u54 54),Z1649,Z1649⟩,⟨(R Z2642 u116 116),(R (R Z7485 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3512⟩,⟨⟨Z925,Z4638,Z925,Z925⟩,⟨(R u101 Z1902 101),Z6552,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2929 57),Z7762,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1329 u18 18) u30 30),(R (R Z4859 u8 8) u72 72),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2258 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3196 110)⟩,⟨⟨Z506,Z4294,Z506,Z506⟩,⟨Z1530,Z5275,Z1530,Z1530⟩,⟨(R Z2460 u44 44),(R Z7254 u54 54),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3310⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z7542 u18 18) u52 52) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3615⟩,⟨⟨(R u91 Z979 91),Z4670,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1987 101),(R (R Z6613 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2946,(R (R Z7793 u52 52) u116 116),Z2946,Z2946⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4138,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1371 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2274 108),Z7081,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3240⟩,⟨⟨(R u91 Z557 91),Z4400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),Z5785,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2478 108),(R (R Z7399 u18 18) u24 24),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3341⟩,⟨⟨Z780,Z4570,Z780,Z780⟩,⟨Z1788,(R (R Z6334 u52 52) u116 116),Z1788,Z1788⟩,⟨Z2838,(R Z7655 u24 24),Z2838,Z2838⟩,Z3690⟩,⟨⟨(R Z1038 u116 116),Z4716,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6694 u52 52) u116 116),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u121 Z2978 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R Z4766 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6790 u54 54),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u108 Z3094 108)⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨Z1394,Z5113,Z1394,Z1394⟩,⟨Z2382,(R Z7188 u18 18),Z2382,Z2382⟩,Z3275⟩,⟨⟨(R u108 Z607 108),Z4458,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1629 u30 30),Z5962,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2588 u116 116),Z7452,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3434⟩,⟨⟨Z826,Z4614,Z826,Z826⟩,⟨(R u108 Z1862 108),(R (R (R Z6479 u24 24) u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2901,(R (R (R Z7728 u30 30) u52 52) u116 116),Z2901,Z2901⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1252 u72 72),(R (R Z4838 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2203 108),(R Z6837 u30 30),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R u91 Z1426 91),Z5175,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,(R Z7228 u24 24),Z2430,Z2430⟩,Z3297⟩,⟨⟨(R u13 (R u6 Z673 6) 13),Z4506,(R u13 (R u6 Z673 6) 13),(R u13 (R u6 Z673 6) 13)⟩,⟨Z1653,(R Z6114 u18 18),Z1653,Z1653⟩,⟨Z2700,(R (R (R (R Z7508 u18 18) u24 24) u52 52) u116 116),Z2700,Z2700⟩,Z3563⟩,⟨⟨(R Z932 u86 86),Z4646,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1959 37),Z6564,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),(R Z7766 u54 54),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1345,(R (R Z4864 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2262 108),(R Z6875 u54 54),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z510,Z4308,Z510,Z510⟩,⟨Z1539,Z5734,Z1539,Z1539⟩,⟨(R u110 Z2464 110),(R (R Z7261 u52 52) u116 116),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3315⟩,⟨⟨Z759,Z4546,Z759,Z759⟩,⟨(R Z1735 u38 38),(R (R Z6219 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R (R (R (R Z7561 u18 18) u52 52) u54 54) u116 116),Z2806,Z2806⟩,Z3633⟩,⟨⟨Z989,Z4684,Z989,Z989⟩,⟨(R u101 Z1997 101),(R Z6620 u54 54),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2950 57),(R Z7809 u54 54),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3882⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,⟨(R u27 Z1377 27),Z5065,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z7109 u24 24),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3258⟩,⟨⟨Z576,Z4414,Z576,Z576⟩,⟨(R u27 Z1570 27),Z5848,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,(R (R Z7408 u18 18) u54 54),Z2488,Z2488⟩,Z3359⟩,⟨⟨Z787,Z4578,Z787,Z787⟩,⟨Z1813,(R Z6340 u54 54),Z1813,Z1813⟩,⟨Z2850,(R (R (R Z7663 u24 24) u52 52) u116 116),Z2850,Z2850⟩,Z3707⟩,⟨⟨(R u22 (R u21 Z1043 21) 22),Z4726,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u57 Z2067 57),(R Z6706 u54 54),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2982 121),(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2158 108),(R Z6796 u18 18),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z348 u72 72),Z4220,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1398 27),Z5135,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z7194,Z2392,Z2392⟩,Z3279⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1640,Z5990,Z1640,Z1640⟩,⟨Z2592,Z7463,Z2592,Z2592⟩,Z3446⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4622,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6517 u30 30) u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2908 u116 116),Z7739,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,(R Z6845 u54 54),Z2222,Z2222⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨Z472,Z4266,Z472,Z472⟩,⟨(R u91 Z1430 91),Z5185,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2434,(R (R (R Z7234 u24 24) u52 52) u116 116),Z2434,Z2434⟩,Z3301⟩,⟨⟨(R u110 Z710 110),Z4516,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1657,Z6150,Z1657,Z1657⟩,⟨(R u101 Z2734 101),(R (R (R Z7519 u18 18) u30 30) u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3570⟩,⟨⟨Z936,Z4654,Z936,Z936⟩,⟨(R u37 Z1969 37),Z6582,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),Z7774,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1352,(R (R Z4882 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u108 Z2266 108),Z7038,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3206⟩,⟨⟨(R u27 Z522 27),Z4374,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1548 u86 86),Z5747,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u108 Z2468 108),Z7270,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3321⟩,⟨⟨(R Z771 u77 77),Z4554,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1760 u102 102),Z6230,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2813,(R (R (R (R Z7639 u24 24) u30 30) u52 52) u116 116),Z2813,Z2813⟩,Z3644⟩,⟨⟨Z1016,Z4696,Z1016,Z1016⟩,⟨Z2011,(R (R Z6676 u52 52) u116 116),Z2011,Z2011⟩,⟨(R u57 Z2954 57),(R (R Z7814 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4166,Z191,Z191⟩,⟨(R u91 Z1381 91),Z5071,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z7124 u30 30) u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3263⟩,⟨⟨(R Z589 u44 44),Z4426,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1584 91),Z5852,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R Z7426 u24 24),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3376⟩,⟨⟨(R Z798 u8 8),Z4586,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1818,(R Z6369 u18 18),Z1818,Z1818⟩,⟨Z2858,(R (R Z7679 u24 24) u54 54),Z2858,Z2858⟩,Z3715⟩,⟨⟨(R u22 (R u21 Z1049 21) 22),(R (R Z4741 u8 8) u72 72),(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u121 Z2093 121),(R Z6745 u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4012 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4022 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1164 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,Z6759,Z2117,Z2117⟩,Z3052⟩,⟨⟨Z300,Z4180,Z300,Z300⟩,⟨(R u91 Z1387 91),Z5081,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2374 110),(R (R Z7148 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3268⟩,⟨⟨Z596,Z4442,Z596,Z596⟩,⟨(R u91 Z1592 91),Z5874,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,(R Z7434 u30 30),Z2573,Z2573⟩,Z3385⟩,⟨⟨Z810,Z4596,Z810,Z810⟩,⟨(R u108 Z1846 108),(R (R (R Z6388 u18 18) u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2888,(R Z7688 u30 30),Z2888,Z2888⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1234,(R (R Z4813 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2191 u44 44),(R Z6819 u24 24),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4230,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1403 27),Z5162,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R (R Z7203 u18 18) u24 24),Z2407,Z2407⟩,Z3284⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4480,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1646,(R (R Z6013 u52 52) u116 116),Z1646,Z1646⟩,⟨Z2632,Z7481,Z2632,Z2632⟩,Z3508⟩,⟨⟨Z913,Z4632,Z913,Z913⟩,⟨(R u101 Z1898 101),Z6536,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2924 57),Z7746,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2255 108),(R Z6853 u54 54),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3193⟩,⟨⟨Z497,Z4280,Z497,Z497⟩,⟨(R (R Z1499 u77 77) u85 85),Z5191,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2455,Z7249,Z2455,Z2455⟩,Z3306⟩,⟨⟨(R u13 Z726 13),Z4528,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6176,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2784,(R (R (R Z7535 u18 18) u52 52) u116 116),Z2784,Z2784⟩,Z3579⟩,⟨⟨(R u91 Z971 91),Z4664,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),(R Z6592 u54 54),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z7790,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3868⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4128,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1357,(R (R Z4898 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2271 108),Z7072,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3234⟩,⟨⟨(R u91 Z550 91),Z4392,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),Z5752,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u110 Z2475 110),(R (R Z7289 u52 52) u116 116),(R u110 Z2475 110),(R u110 Z2475 110)⟩,Z3335⟩,⟨⟨(R Z776 u77 77),Z4564,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1773,(R Z6305 u30 30),Z1773,Z1773⟩,⟨Z2831,(R (R Z7649 u24 24) u54 54),Z2831,Z2831⟩,Z3668⟩,⟨⟨Z1029,Z4706,Z1029,Z1029⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z6691 u52 52) u54 54) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z7848,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z4762 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2145 108),Z6784,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4198,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),Z5108,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R (R Z7168 u52 52) u116 116),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3272⟩,⟨⟨Z603,Z4450,Z603,Z603⟩,⟨Z1606,Z5946,Z1606,Z1606⟩,⟨Z2585,Z7448,Z2585,Z2585⟩,Z3415⟩,⟨⟨Z822,Z4606,Z822,Z822⟩,⟨(R u108 Z1855 108),(R Z6460 u24 24),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2895,(R (R (R Z7708 u30 30) u52 52) u116 116),Z2895,Z2895⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1249 u86 86),(R (R Z4831 u8 8) u72 72),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2197 108),(R (R Z6826 u24 24) u54 54),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z4242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1423 91),Z5169,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R (R (R Z7211 u18 18) u52 52) u116 116),Z2424,Z2424⟩,Z3294⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4494,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1650,Z6022,Z1650,Z1650⟩,⟨(R Z2644 u116 116),(R Z7486 u54 54),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3514⟩,⟨⟨Z929,Z4640,Z929,Z929⟩,⟨(R u101 Z1903 101),(R (R Z6554 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7763 u52 52) u54 54) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4102,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1330 u30 30),(R (R Z4860 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2259 108),(R Z6860 u54 54),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u110 Z3198 110)⟩,⟨⟨Z507,Z4300,Z507,Z507⟩,⟨Z1533,Z5414,Z1533,Z1533⟩,⟨(R (R Z2461 u44 44) u46 46),Z7255,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3311⟩,⟨⟨(R u13 Z739 13),Z4538,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1726,Z6214,Z1726,Z1726⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7543 u18 18) u54 54),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3616⟩,⟨⟨(R u91 Z980 91),Z4672,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1988 101),(R (R Z6614 u52 52) u116 116),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2947 57),(R Z7794 u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3876⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4142,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1372 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),(R (R (R Z7091 u18 18) u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3245⟩,⟨⟨(R u91 Z558 91),Z4402,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1564 27),Z5813,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2479 108),(R (R Z7400 u18 18) u30 30),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3351⟩,⟨⟨Z781,Z4572,Z781,Z781⟩,⟨Z1789,(R (R Z6335 u52 52) u116 116),Z1789,Z1789⟩,⟨Z2839,(R (R (R Z7656 u24 24) u52 52) u116 116),Z2839,Z2839⟩,Z3691⟩,⟨⟨(R Z1039 u116 116),Z4718,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2060 u72 72) u102 102),(R (R Z6696 u52 52) u116 116),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,(R u121 Z2979 121),(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4038 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,(R (R Z4767 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6791,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u108 Z3097 108)⟩,⟨⟨Z345,Z4214,Z345,Z345⟩,⟨(R u27 Z1395 27),Z5114,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2383,(R Z7190 u24 24),Z2383,Z2383⟩,Z3276⟩,⟨⟨Z608,Z4462,Z608,Z608⟩,⟨Z1634,Z5970,Z1634,Z1634⟩,⟨(R Z2589 u116 116),(R (R Z7457 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3437⟩,⟨⟨(R Z827 u72 72),Z4616,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1867 u116 116),(R (R (R Z6480 u24 24) u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2905,(R (R (R Z7729 u30 30) u52 52) u116 116),Z2905,Z2905⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4839 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2205 108),Z6839,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158⟩,⟨⟨Z463,Z4252,Z463,Z463⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,(R Z7229 u24 24),Z2431,Z2431⟩,Z3298⟩,⟨⟨(R u13 (R u6 Z676 6) 13),Z4510,(R u13 (R u6 Z676 6) 13),(R u13 (R u6 Z676 6) 13)⟩,⟨Z1654,Z6130,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7509 u18 18) u24 24) u54 54),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3564⟩,⟨⟨Z933,Z4648,Z933,Z933⟩,⟨(R u37 Z1960 37),Z6566,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),Z7771,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R (R Z4866 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2263 108),(R (R (R Z6878 u52 52) u54 54) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3202⟩,⟨⟨Z511,Z4310,Z511,Z511⟩,⟨Z1542,Z5735,Z1542,Z1542⟩,⟨(R u110 Z2465 110),Z7267,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3316⟩,⟨⟨Z760,Z4548,Z760,Z760⟩,⟨(R Z1737 u38 38),(R (R Z6220 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2807,(R (R (R Z7562 u18 18) u52 52) u116 116),Z2807,Z2807⟩,Z3635⟩,⟨⟨(R (R Z1010 u18 18) u24 24),Z4688,(R (R Z1010 u18 18) u24 24),(R (R Z1010 u18 18) u24 24)⟩,⟨(R u101 Z1998 101),Z6624,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2951 57),Z7810,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3883⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4156,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1378 91),Z5066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7113 u24 24),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3259⟩,⟨⟨Z579,Z4418,Z579,Z579⟩,⟨(R u27 Z1571 27),Z5849,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),(R (R Z7423 u24 24) u30 30),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨Z789,Z4580,Z789,Z789⟩,⟨Z1814,Z6348,Z1814,Z1814⟩,⟨Z2853,(R (R Z7664 u24 24) u54 54),Z2853,Z2853⟩,Z3708⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z4728,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u57 Z2070 57),Z6731,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4046 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u110 Z2160 110),(R Z6797 u18 18),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z349 u72 72),Z4222,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1399 27),Z5136,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,Z7197,Z2401,Z2401⟩,Z3280⟩,⟨⟨Z612,Z4470,Z612,Z612⟩,⟨Z1641,Z5994,Z1641,Z1641⟩,⟨(R Z2593 u116 116),(R (R Z7464 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3449⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4624,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1894 101),(R (R (R Z6518 u30 30) u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2910 u116 116),Z7740,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4848 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),Z6846,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R (R Z3183 u30 30) u46 46) u54 54)⟩,⟨⟨Z475,Z4270,Z475,Z475⟩,⟨Z1477,Z5187,Z1477,Z1477⟩,⟨Z2435,(R Z7236 u24 24),Z2435,Z2435⟩,Z3302⟩,⟨⟨(R u110 Z713 110),Z4518,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1658,(R (R Z6153 u52 52) u116 116),Z1658,Z1658⟩,⟨(R u101 Z2738 101),(R (R Z7520 u18 18) u30 30),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩,⟨⟨(R u27 Z941 27),Z4656,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),(R (R Z6585 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7775,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R (R Z4885 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u108 Z2267 108),(R Z7041 u24 24),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3211⟩,⟨⟨(R u27 Z531 27),Z4384,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1550 u86 86),Z5748,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2470,(R (R Z7283 u52 52) u116 116),Z2470,Z2470⟩,Z3326⟩,⟨⟨(R Z772 u77 77),Z4556,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1761 u102 102),Z6232,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2815,(R Z7643 u24 24),Z2815,Z2815⟩,Z3645⟩,⟨⟨Z1018,Z4698,Z1018,Z1018⟩,⟨(R Z2032 u38 38),Z6684,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2955 57),(R Z7815 u54 54),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4170,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1382 91),Z5072,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2358 110),(R Z7126 u30 30),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3264⟩,⟨⟨(R Z590 u44 44),Z4430,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1585 91),Z5869,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R Z7429 u24 24),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3378⟩,⟨⟨(R Z799 u8 8),Z4588,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1819,(R Z6370 u18 18),Z1819,Z1819⟩,⟨Z2859,(R Z7680 u24 24),Z2859,Z2859⟩,Z3716⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),(R (R Z4750 u8 8) u72 72),(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u121 Z2100 121),(R Z6750 u18 18),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4014 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25922 ok25922)
