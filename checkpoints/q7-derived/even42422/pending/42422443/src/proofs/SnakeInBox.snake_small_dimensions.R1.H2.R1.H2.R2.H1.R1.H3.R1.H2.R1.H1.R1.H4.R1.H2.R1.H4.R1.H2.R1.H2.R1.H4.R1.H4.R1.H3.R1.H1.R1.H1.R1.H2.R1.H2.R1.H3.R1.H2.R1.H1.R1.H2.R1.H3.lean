import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 811043) (lf 1026938372113596502) (lf 811043) (lf 811043)) (node (lf 565315) (lf 135799216537614) (lf 565315) (lf 565315)) (node (lf 16175128745) (lf 7231817309306648477710) (lf 16175128745) (lf 16175128745))) (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1116987276057837596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679499) (lf 999897535378866224) (lf 1679499) (lf 1679499)) (node (lf 974931) (lf 891794098670321684) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 878300894658461736) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1144019870012129344) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 7305550239107557474312) (lf 14295916741) (lf 14295916741)) (node (lf 16980599021) (lf 1062939680603734052) (lf 16980599021) (lf 16980599021))) (node (node (lf 102815008792731) (lf 1116991672963498036) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 806234502379896840) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 7674512144379207122956) (lf 53332690001951) (lf 53332690001951)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 138547794247776) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 9933086740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080990369708572840) (lf 7231970431693979353102) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1171595) (lf 83572212629528) (lf 1171595) (lf 1171595)) (node (lf 4228243471) (lf 1144000075715575836) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 891820490371940420) (lf 13758931085) (lf 13758931085)) (node (lf 8121131109) (lf 8707655920994969059354) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 1144006673658003496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 7084360467899201519662) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 7305604282303086018568) (lf 14430134471) (lf 14430134471)) (node (lf 70927023841393) (lf 108863462883376) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 86322065875085) (lf 1144016569262653498) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138589) (lf 16577003528) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585337444088922192) (lf 7674584201973245181964) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 1117024658312331376) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 10335182874) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 8707863079980758712334) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593105864873598982) (lf 878307490923020316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783085) (lf 9150368779262130241576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 16577511494) (lf 14966972559) (lf 14966972559)) (node (lf 16443547829) (lf 891797397205205018) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 125355869429860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 9150449850652492824628) (lf 3825639449) (lf 3825639449)) (node (lf 136353804878024) (lf 7305757404690416893960) (lf 136353804878024) (lf 136353804878024)) (node (lf 70926621089857) (lf 7674737355146901635140) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 999876091076919308) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426148) (lf 7674728317161321299980) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 11879653541) (lf 7084333434206809341976) (lf 11879653541) (lf 11879653541)) (node (lf 114912455598217) (lf 936847139790258212) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368015970476) (lf 6936768486617095995412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1450125) (lf 878307491057238046) (lf 1450125) (lf 1450125)) (node (lf 1466419) (lf 900815594529030190) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 15839158380) (lf 5839151123) (lf 5839151123)) (node (lf 8389615675) (lf 7231970443788607258660) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 107214061436974) (lf 10268876937) (lf 10268876937)) (node (lf 4228341787) (lf 9372062987713613070400) (lf 4228341787) (lf 4228341787)) (node (lf 16846151899) (lf 8707863076682223829000) (lf 16846151899) (lf 16846151899)) (node (lf 3358983) (lf 936857582734803014) (lf 3358983) (lf 3358983))) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 846775145766289422) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 999876091680899084) (lf 134706081079461) (lf 134706081079461)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 1117010368419266646) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630403) (lf 806241100255068180) (lf 1630403) (lf 1630403)) (node (lf 16712081637) (lf 84671925010446) (lf 16712081637) (lf 16712081637))) (node (node (lf 9740061028098481635332) (lf 3473789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 7379508363183486566428) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695883) (lf 11812134960) (lf 1695883) (lf 1695883)) (node (lf 2056437) (lf 936830094944108564) (lf 2056437) (lf 2056437))) (node (node (lf 46730922074131) (lf 900827139132686376) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759972) (lf 1144031964640034902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1745045) (lf 639585922467348488) (lf 1745045) (lf 1745045)) (node (lf 139104664527037) (lf 8191201142220318539824) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 1144021519816441908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658630518499585720348) (lf 882803942382665736) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825364451359) (lf 6051225687487578062860) (lf 69825364451359) (lf 69825364451359)) (lf 3227925))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1035953267949748324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 738675004706947098) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 7305793436785970806798) (lf 1925227) (lf 1925227))) (node (node (lf 17985282052) (lf 1116976279800709144) (lf 17985282052) (lf 17985282052)) (node (lf 104465417232526) (lf 9298275991627431346204) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 1062957276212330564) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 8191201130125690634266) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957683957892) (lf 98967590363188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 9150422825756193669166) (lf 2023609) (lf 2023609)) (node (lf 122609976631495) (lf 84671522357256) (lf 122609976631495) (lf 122609976631495)) (node (lf 70927023808609) (lf 129754184122416) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10537312397) (lf 954868683447631936) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472861) (lf 738667308125552652) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 738667313292935180) (lf 15504023779) (lf 15504023779)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1144046256076603504) (lf 26940786663433) (lf 26940786663433)) (node (lf 1477224663142154248) (lf 84670985691162) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1639378441399517284) (lf 9530507278) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171597) (lf 107212853477404) (lf 1171597) (lf 1171597)) (node (lf 132504104607919) (lf 7084360464600666636328) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771784) (lf 1062963873282097232) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974951) (lf 936833393478991898) (lf 974951) (lf 974951))) (node (node (lf 10330428896601853558792) (lf 136350985707640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120705081) (lf 9150449853951027707962) (lf 8120705081) (lf 8120705081)) (node (lf 136353670561944) (lf 8191237149027105013768) (lf 136353670561944) (lf 136353670561944)) (node (lf 3162371) (lf 8707800059272789360708) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399830) (lf 1144019867797536832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341791) (lf 16577036300) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 882782501369053196) (lf 15906676963) (lf 15906676963)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3441009) (lf 4764852231) (lf 4764852231)) (node (lf 12416589993) (lf 9298239960631389061144) (lf 12416589993) (lf 12416589993)) (node (lf 1712329) (lf 12013830180) (lf 1712329) (lf 1712329)) (node (lf 70926084186193) (lf 8707655917696434176020) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1712265) (lf 86870747512862) (lf 1712265) (lf 1712265)) (node (lf 417811) (lf 98967590010932) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 1048695) (lf 14430134419) (lf 14430134419)) (node (lf 16980599019) (lf 7674728330355460833316) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1116988374428614702) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 1117024657037197408) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980336797) (lf 9127854088) (lf 16980336797) (lf 16980336797)) (node (lf 3211529) (lf 1062958372301406278) (lf 3211529) (lf 3211529))) (node (node (lf 1302681) (lf 116557561462868) (lf 1302681) (lf 1302681)) (node (lf 70922862583857) (lf 891811142040076302) (lf 70922862583857) (lf 70922862583857)) (node (lf 1892455) (lf 5682263785514463297550) (lf 1892455) (lf 1892455)) (lf 3391803)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348927599102173218) (lf 125353654517856) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 55531042054213) (lf 891811142442729492) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983273) (lf 7305649321597894688782) (lf 16711983273) (lf 16711983273))) (node (node (lf 9740205152083657170948) (lf 878294296514854936) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965025420) (lf 7822284264148849655836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794187) (lf 882808893070671932) (lf 1794187) (lf 1794187)) (node (lf 2056439) (lf 9933160468) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 1026927928699289640) (lf 46732801187861) (lf 46732801187861)) (node (lf 466995) (lf 139649520484448) (lf 466995) (lf 466995)) (node (lf 16443416773) (lf 7231790284410349322248) (lf 16443416773) (lf 16443416773)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 102263910301754) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696718364) (lf 936847137911209992) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1144036915530088654) (lf 7674539165976971395084) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782947) (lf 1144039662764933220) (lf 2751782947) (lf 2751782947)) (node (lf 127008023109831) (lf 792718204798894106) (lf 127008023109831) (lf 127008023109831)) (node (lf 876643) (lf 882783600880680974) (lf 876643) (lf 876643))) (node (node (lf 11611119757) (lf 1143997877564981272) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622121) (lf 864785697058848798) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 16577495108) (lf 6375989319) (lf 6375989319)) (node (lf 16980582645) (lf 8191237158922709663770) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910023) (lf 105564660129856) (lf 1677910023) (lf 1677910023)) (node (lf 1564839) (lf 9298023799943902789678) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 90169080578056) (lf 14430150809) (lf 14430150809)) (node (lf 70927023611969) (lf 7674737350748855124028) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1548445) (lf 105562445185088) (lf 1548445) (lf 1548445)) (node (lf 139100905906333) (lf 846753703746043916) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 8191147079233580695564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 1144050654123114616) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399367) (lf 846766893926080548) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091621) (lf 84672327663636) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879440521) (lf 1116978478823964700) (lf 11879440521) (lf 11879440521)) (node (lf 132503030833321) (lf 864783493874843688) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271053890756680) (lf 16577593424) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023655) (lf 1062934183045595162) (lf 2023655) (lf 2023655))) (node (node (lf 1261038683667202056) (lf 139649520590974) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622761) (lf 1116998268757999680) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 8191246156226359771144) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 122058944790596) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 109964249792584) (lf 12819095707) (lf 12819095707)) (node (lf 12953575599) (lf 693632411363393550) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 108861046964236) (lf 130307497681061) (lf 130307497681061)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3473779) (lf 11208302727) (lf 11208302727)) (node (lf 163831125229602) (lf 7379454319987958022172) (lf 163831125229602) (lf 163831125229602)) (node (lf 876623) (lf 90168544387108) (lf 876623) (lf 876623)) (node (lf 1657395039200706608) (lf 8191201126827155750932) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1812111379) (lf 1080971123556745246) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 102266124894266) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 76974940848136) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816731) (lf 108862657576996) (lf 17114816731) (lf 17114816731))) (node (node (lf 50029859659795) (lf 1144021519413788718) (lf 50029859659795) (lf 50029859659795)) (node (lf 1126003273486450842) (lf 135799215906830) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138553096568988) (lf 7305550241306580729868) (lf 138553096568988) (lf 138553096568988)) (node (lf 3195149) (lf 129756331606096) (lf 3195149) (lf 3195149))) (node (node (lf 12953297049) (lf 1080980468130512980) (lf 12953297049) (lf 12953297049)) (node (lf 11806492703664705601592) (lf 999877188910473230) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15504007335) (lf 7231790287708884205582) (lf 15504007335) (lf 15504007335)) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 131950724382816) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 1062930883168067604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16174882985) (lf 7305703364793423233038) (lf 16174882985) (lf 16174882985))) (node (node (lf 11342651529) (lf 878297595049787416) (lf 11342651529) (lf 11342651529)) (node (lf 3288719375) (lf 9371909845535072895004) (lf 3288719375) (lf 3288719375)) (node (lf 1712333) (lf 891816092325429308) (lf 1712333) (lf 1712333)) (node (lf 1859763) (lf 7231916395095520575514) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 1116985075893731368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417815) (lf 1135043457082949752) (lf 417815) (lf 417815)) (node (lf 47834326425623) (lf 81372987424776) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204511772862) (lf 107763951239216) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10537361557) (lf 1116994971498381370) (lf 10537361557) (lf 10537361557)) (node (lf 103916399665325) (lf 1062924286836965384) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915261587614) (lf 6493992581253686394892) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 3154436103) (lf 1117019164512288870) (lf 3154436103) (lf 3154436103)) (node (lf 8486466154191170060422) (lf 891811142845382682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 137454793089250) (lf 108861181181966) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 1215997190170861574) (lf 107213927710748) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474381430824) (lf 1144008873956327454) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966989007) (lf 1112503470458011718) (lf 14966989007) (lf 14966989007)) (node (lf 16980549861) (lf 7674737332057157451802) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 116561320181844) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1080959575597514798) (lf 2023591) (lf 2023591)) (node (lf 16711852233) (lf 8191147077034557440008) (lf 16711852233) (lf 16711852233)) (node (lf 70926889525345) (lf 114361826410556) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 12684861581) (lf 1035933476740448320) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 891789700019830796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918533) (lf 7305757406889440149516) (lf 64328745918533) (lf 64328745918533)) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 774706007527112728) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 882795694904606756) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027202703) (lf 878294296917508126) (lf 14027202703) (lf 14027202703)) (node (lf 12953460905) (lf 1080956277062631464) (lf 12953460905) (lf 12953460905)) (node (lf 5839167571) (lf 14899634270) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583224) (lf 7305703376888051138596) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268876937) (lf 864786795295408174) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 9150666030031676768320) (lf 16711688377) (lf 16711688377)) (node (lf 1794259) (lf 8191291192222633558024) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 13154385988) (lf 3449251) (lf 3449251))) (node (node (lf 12819095695) (lf 1080973874818842696) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 792711603165724686) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 114358605185036) (lf 15906676901) (lf 15906676901)) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 900814493943660572) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695949) (lf 1112492473865175088) (lf 1695949) (lf 1695949)) (node (lf 132506990543024) (lf 107762072190996) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10134659219) (lf 94569275416616) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 105564659777600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531287650685190164) (lf 6051171642093026263048) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2072701) (lf 936838891037130788) (lf 2072701) (lf 2072701))) (node (node (lf 10404368998033204142098) (lf 98965375418420) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 1112467182413004808) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 14899216478) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 12013649934) (lf 12953559225) (lf 12953559225)) (node (lf 16711999717) (lf 81373390077966) (lf 16711999717) (lf 16711999717)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1035945571368353878) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 806229005626982420) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 7305604285601620901902) (lf 16711999689) (lf 16711999689))) (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460010125) (lf 1135001674567352348) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695939) (lf 999895882286219312) (lf 1695939) (lf 1695939)) (node (lf 811091) (lf 8191291198819703324692) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 109962706288712) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 8190993954647226564616) (lf 14295916693) (lf 14295916693)) (node (lf 139105067180221) (lf 11006902308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6862900449933387776138) (lf 1116999922052169780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221977629) (lf 792708304630841352) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689936415) (lf 8191020978444014092300) (lf 53332689936415) (lf 53332689936415)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 138551552344160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 81372450807828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117019166727536808) (lf 7305757407988951777294) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1269899) (lf 107212585041944) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 9150666010240467468316) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1941709) (lf 1112497972765573188) (lf 1941709) (lf 1941709)) (node (lf 8121131093) (lf 96767358402586) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 1144021519011135528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 9150395804158429397038) (lf 1564857) (lf 1564857)) (node (lf 14967038151) (lf 7674539163777948139528) (lf 14967038151) (lf 14967038151)) (node (lf 70927023841377) (lf 114361021104176) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10537361557) (lf 1144021520219095098) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 98415418540040) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 8191093036038052151308) (lf 1859683) (lf 1859683)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1117024662070427760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 12013748250) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314408036) (lf 122055320911886) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745353871) (lf 900805696709787676) (lf 11745353871) (lf 11745353871)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 108863664685126) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443416757) (lf 8191291202118238208026) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 125357413204068) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9371810779537410097204) (lf 8120639541) (lf 8120639541)) (node (lf 117661972889752) (lf 7674692286165279014920) (lf 117661972889752) (lf 117661972889752)) (node (lf 70926620958785) (lf 8707755023276515573828) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882882575) (lf 1116999922857476160) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 9395658764) (lf 4362592287) (lf 4362592287)) (node (lf 13134568224772871192612) (lf 8191237151226128269324) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 783709904489005080) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 999897534573559844) (lf 1646789) (lf 1646789)) (node (lf 9298226494919463764140) (lf 7231916391796985692180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1712269) (lf 900827138461597726) (lf 1712269) (lf 1712269)) (node (lf 434227) (lf 837768498280611892) (lf 434227) (lf 434227)) (node (lf 6107586579) (lf 16577822828) (lf 6107586579) (lf 6107586579)) (node (lf 8523833403) (lf 7305757420083579682852) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393365) (lf 1026927929101942830) (lf 12416393365) (lf 12416393365)) (node (lf 8254873627) (lf 9372081002112122585152) (lf 8254873627) (lf 8254873627)) (node (lf 14967070875) (lf 122054918258696) (lf 14967070875) (lf 14967070875)) (node (lf 3383707) (lf 8707863110767084290118) (lf 3383707) (lf 3383707))) (node (node (lf 10671595673) (lf 1144024265844047944) (lf 10671595673) (lf 10671595673)) (node (lf 9371810785588751483038) (lf 882803942785318926) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 129751768203276) (lf 130307497435301) (lf 130307497435301)) (lf 3473719)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 1135024766928781398) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 846758097833058324) (lf 1728707) (lf 1728707)) (node (lf 16175112393) (lf 693632416530776078) (lf 16175112393) (lf 16175112393))) (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846773498580074636) (lf 810733701276532764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 16577331248) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 8707863083279293595668) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 963877533915988008) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 131952938975328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 5682263782215928414216) (lf 16443416773) (lf 16443416773)) (node (lf 16980549821) (lf 8707709976285125509168) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043618172539877081226) (lf 864793392365174842) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11658900736126696767540) (lf 1112496869227397128) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 69825364418591) (lf 6493947545257412608012) (lf 69825364418591) (lf 69825364418591)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1080989267981631588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 806234503587856410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742819) (lf 8191237152325639897102) (lf 7315742819) (lf 7315742819))) (node (node (lf 17985404941) (lf 1116999920173121560) (lf 17985404941) (lf 17985404941)) (node (lf 855780697969049742) (lf 9372062967922403770396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465223) (lf 13153894451) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 103364428267546) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957885309060) (lf 107214464712756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 9297996778346138517550) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 693629117995892744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023808577) (lf 11812208688) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12684861589) (lf 954870336271843392) (lf 12684861589) (lf 12684861589)) (node (lf 103915996946589) (lf 806234502648332300) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 6936768482219049484300) (lf 15772459235) (lf 15772459235)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 1144046259834699888) (lf 31339370061861) (lf 31339370061861)) (node (lf 1477224663142137864) (lf 98416626499610) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1639378441600868452) (lf 7231817312605183361044) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11879440525) (lf 1026927927893983260) (lf 11879440525) (lf 11879440525)) (node (lf 16174686383) (lf 9297969753449839362088) (lf 16174686383) (lf 16174686383)) (node (lf 1513262256791076936) (lf 13959299123) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974935) (lf 8707863086577828479002) (lf 974935) (lf 974935))) (node (node (lf 1261021641035644936) (lf 136352529481848) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825541145) (lf 9371810782835944980538) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 8707745983091911983112) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 114362363281476) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777367054) (lf 1144021520621748288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341883) (lf 135799082319884) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 7674737324360576057356) (lf 15369789637) (lf 15369789637)) (lf 3211569))) (node (node (node (lf 79187223900077411688054791) (lf 3482023) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11879653513) (lf 7895918118056491204636) (lf 11879653513) (lf 11879653513)) (node (lf 1646729) (lf 11006828580) (lf 1646729) (lf 1646729)) (node (lf 70926084186161) (lf 96766955749396) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1712305) (lf 107212987695134) (lf 1712305) (lf 1712305)) (node (lf 1482931) (lf 1080962878159061044) (lf 1482931) (lf 1482931)) (node (lf 8043744303020015894674) (lf 6051162634893771505672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 8707745998485074772004) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 1116999921649516590) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1144046255204073568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980287645) (lf 6051171644292049518604) (lf 16980287645) (lf 16980287645)) (node (lf 3227913) (lf 13288603718) (lf 3227913) (lf 3227913))) (node (node (lf 12953313433) (lf 116561319559252) (lf 12953313433) (lf 12953313433)) (node (lf 35738222010417) (lf 1112497969141694478) (lf 35738222010417) (lf 35738222010417)) (node (lf 1612353544697692198) (lf 6051198666989325418510) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 125357412614240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55530236715013) (lf 936830091722645524) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369576617) (lf 8707601871202370748430) (lf 15369576617) (lf 15369576617))) (node (node (lf 11342520455) (lf 94568201674776) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763625100) (lf 8412580074508629049372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925259) (lf 882808889044140092) (lf 1925259) (lf 1925259)) (node (lf 2056419) (lf 7231862351899992031258) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 1035935127954047016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466967) (lf 1117024660526923888) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 7305577260705321746440) (lf 14295802005) (lf 14295802005)) (node (lf 70927023595583) (lf 7674728336952530599984) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 33537051025421) (lf 107214866743354) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 999897532694511624) (lf 106115557187765) (lf 106115557187765)) (node (lf 1004422578034032798) (lf 8707556834106585333772) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473689))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 1080990363735162982) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 1112485875318915098) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 7674737325460087685134) (lf 1007723) (lf 1007723))) (node (node (lf 13758734477) (lf 1144021517937393688) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688745) (lf 963864888861179934) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302181903) (lf 107764153057348) (lf 5302181903) (lf 5302181903)) (node (lf 16712114405) (lf 8707745992987516633114) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 107215270019136) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 900815589428756526) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 738665114269679624) (lf 16711868617) (lf 16711868617)) (node (lf 70926889590897) (lf 8191246184813662093372) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 103914386137229) (lf 107215269396544) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 882803942651101196) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 1144050657881211000) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399367) (lf 846775147242684452) (lf 14027399367) (lf 14027399367)) (node (lf 132507057823917) (lf 693635715065659412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026924169) (lf 1116999920441557020) (lf 14026924169) (lf 14026924169)) (node (lf 12953460909) (lf 9150449844055423057960) (lf 12953460909) (lf 12953460909)) (node (lf 16174948557) (lf 114361222824016) (lf 16174948557) (lf 16174948557)) (node (lf 2023639) (lf 10335813658) (lf 2023639) (lf 2023639))) (node (node (lf 84122774184073) (lf 139651064365182) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1135012667535917120) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 8707754990291166740488) (lf 6107586587) (lf 6107586587)) (node (lf 3318163) (lf 999906878006476868) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1026930675532202056) (lf 14966579355) (lf 14966579355)) (node (lf 12953575583) (lf 806229005224329230) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 891789700623810572) (lf 125909316706469) (lf 125909316706469)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3506547) (lf 13355786375) (lf 13355786375)) (node (lf 163834346455074) (lf 810742501396086812) (lf 163834346455074) (lf 163834346455074)) (node (lf 876611) (lf 846773490995847216) (lf 876611) (lf 876611)) (node (lf 16175177937) (lf 7305793440084505690132) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812127763) (lf 1116979578335592478) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1080966176693944378) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 630578723212591112) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114816699) (lf 891802894763343908) (lf 17114816699) (lf 17114816699))) (node (node (lf 50031738740763) (lf 878304193998700596) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 806221308240166920) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553096503452) (lf 7674485122781442850828) (lf 138553096503452) (lf 138553096503452)) (node (lf 3244301) (lf 1062963869859545168) (lf 3244301) (lf 3244301))) (node (node (lf 1581213) (lf 1080980471888609364) (lf 1581213) (lf 1581213)) (node (lf 11806492703664705568816) (lf 999897533097164814) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15503777959) (lf 7305577264003856629774) (lf 15503777959) (lf 15503777959)) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 131954482479200) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 1062930883906732052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711753897) (lf 8191147080333092323342) (lf 16711753897) (lf 16711753897))) (node (node (lf 13490266249) (lf 864774700667502616) (lf 13490266249) (lf 13490266249)) (node (lf 26941189316623) (lf 1080949679992864796) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 12616958003) (lf 15906513101) (lf 15906513101)) (node (lf 9224480056518695862450) (lf 7305703371390492999706) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339658901) (lf 1116999921246863400) (lf 99516339658901) (lf 99516339658901)) (node (lf 319511) (lf 1144050656337707128) (lf 319511) (lf 319511)) (node (lf 12618104422856248672326) (lf 6493947543058389352456) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1148555360443547838) (lf 7674737344151785357360) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10537361549) (lf 1116999922454822970) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021045) (lf 1112518859460280328) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 6936714439023520940044) (lf 70925010329681) (lf 70925010329681)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 1112497969947000858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 891790800135438350) (lf 1941613) (lf 1941613))) (node (node (lf 1216014782356905990) (lf 878297595318222876) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369155862660497448) (lf 6641611585233067819048) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027448463) (lf 999907980940656710) (lf 14027448463) (lf 14027448463)) (node (lf 16980549845) (lf 8191246166121964421146) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 117659288035414) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9150620984139798331438) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295834777) (lf 8707655911099364409352) (lf 14295834777) (lf 14295834777)) (node (lf 70926889525313) (lf 122058407919676) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 936847138179645452) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 8191201122429109239820) (lf 59930162274341) (lf 59930162274341)) (lf 3506473))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 864785696656195608) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 1112496871106445348) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167116) (lf 8191093040436098662420) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155209) (lf 94568604327966) (lf 1155209) (lf 1155209)) (node (lf 132504104607913) (lf 1144006672785342504) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107603027) (lf 14899142750) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 8191147092427720228900) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 878307492130979886) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405299277976) (lf 9298239982621621616704) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 2056411) (lf 8707800026287440527368) (lf 2056411) (lf 2056411)) (node (lf 3482023) (lf 8191291226307494019142) (lf 3482023) (lf 3482023))) (node (node (lf 14966579343) (lf 1117002668079775816) (lf 14966579343) (lf 14966579343)) (node (lf 17114325179) (lf 806241099852414990) (lf 17114325179) (lf 17114325179)) (node (lf 16443547845) (lf 936825696897597452) (lf 16443547845) (lf 16443547845)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 954857689472204828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679555) (lf 882803945067020336) (lf 1679555) (lf 1679555)) (node (lf 958563) (lf 882786899415564308) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 107213927809064) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1080969475228827712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745107) (lf 6493893499862860808200) (lf 1745107) (lf 1745107)) (node (lf 68727732019261) (lf 8707863092075386617892) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10404369013426501156891) (lf 107214464090164) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 806225706286743560) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 15838740588) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1144030866671910996) (lf 2617548835) (lf 2617548835)) (node (lf 12953559217) (lf 16577052686) (lf 12953559217) (lf 12953559217)) (node (lf 15504023721) (lf 666610818766503950) (lf 15504023721) (lf 15504023721)) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1080981567642140758) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 806234503185203220) (lf 680003) (lf 680003)) (node (lf 16711999657) (lf 7674539167076483022862) (lf 16711999657) (lf 16711999657))) (node (node (lf 40133852209159) (lf 3219847) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304812884133) (lf 1144008873822109724) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794255) (lf 11811577904) (lf 1794255) (lf 1794255)) (node (lf 679987) (lf 8707800032884510294036) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 864783496760524840) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1080980470345105492) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745093) (lf 8707502788712033533960) (lf 1745093) (lf 1745093)) (node (lf 16980598973) (lf 7231970450385677025328) (lf 16980598973) (lf 16980598973))) (node (node (lf 8043492070650799079562) (lf 1135014320561684532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311925) (lf 792708309194244104) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 81373255860236) (lf 69825498701855) (lf 69825498701855)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 139647305891936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 98416223846420) (lf 1630279) (lf 1630279)) (node (lf 1117024664419893416) (lf 8707709957593427836942) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1155085) (lf 1080947482781679640) (lf 1155085) (lf 1155085)) (node (lf 104465417232550) (lf 9298239962830412316700) (lf 104465417232550) (lf 104465417232550)) (node (lf 1679501) (lf 936856486645727300) (lf 1679501) (lf 1679501)) (node (lf 8121131061) (lf 792718205402873882) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 95669055479854) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 9297969756748374245422) (lf 1515687) (lf 1515687)) (node (lf 14967038103) (lf 8191047997842755108872) (lf 14967038103) (lf 14967038103)) (node (lf 70927023841345) (lf 8707863098672456384560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10537361549) (lf 900825487919087680) (lf 10537361549) (lf 10537361549)) (node (lf 106115557073053) (lf 135798813884424) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 8707601870102859120652) (lf 6913040483) (lf 6913040483)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1135039056821846128) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 10335739930) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639371844329750628) (lf 129751902421006) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892837519) (lf 900827138327379996) (lf 13892837519) (lf 13892837519)) (node (lf 132503030849709) (lf 9371729708147047514152) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 135802974634054) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 8707800036183045177370) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 131952939196528) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 1080962874132398132) (lf 4362543145) (lf 4362543145)) (node (lf 136353804877976) (lf 8707709954294892953608) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926084087873) (lf 108864805060676) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 52231030431759) (lf 1135012668542779456) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523358271) (lf 12013633548) (lf 8523358271) (lf 8523358271)) (node (lf 13134604253569890156580) (lf 8707745985290935238668) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309867))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 12416524453) (lf 9371729699350954491928) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 1112511164757819428) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007367613317292) (lf 7305703368091958116372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14027202701) (lf 954870333990141982) (lf 14027202701) (lf 14027202701)) (node (lf 483379) (lf 864790096044884020) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 1048627) (lf 14430150867) (lf 14430150867)) (node (lf 8255266875) (lf 103365099356196) (lf 8255266875) (lf 8255266875))) (node (node (lf 1253513) (lf 1080959577409585198) (lf 1253513) (lf 1253513)) (node (lf 94905178124558541550665754) (lf 1080973869248675912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980336853) (lf 129751499767816) (lf 16980336853) (lf 16980336853)) (node (lf 3424519) (lf 122059079008326) (lf 3424519) (lf 3424519))) (node (node (lf 1302685) (lf 1144024269602144328) (lf 1302685) (lf 1302685)) (node (lf 1581121) (lf 1112496869630050318) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 1062926486464200716) (lf 134705543946405) (lf 134705543946405)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1144031962425442390) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 846758101792555028) (lf 1859779) (lf 1859779)) (node (lf 16175112361) (lf 6493992582353198022670) (lf 16175112361) (lf 16175112361))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877965025444) (lf 8855247889082935050268) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925315) (lf 98418102894640) (lf 1925315) (lf 1925315)) (node (lf 2007251) (lf 122055723565076) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 92368305651752) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 136350985551968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 6051198663690790535176) (lf 14295802005) (lf 14295802005)) (node (lf 16980484285) (lf 103365904662576) (lf 16980484285) (lf 16980484285))) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696767516) (lf 891787497708085256) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 69825364353055) (lf 6936669403027247153164) (lf 69825364353055) (lf 69825364353055)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1117018065000661092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 792718200235491354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255283307) (lf 8707745986390446866446) (lf 8255283307) (lf 8255283307))) (node (node (lf 147336437276676) (lf 1134990678310223896) (lf 147336437276676) (lf 147336437276676)) (node (lf 104465350049934) (lf 9372080982320913285148) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376005711) (lf 13154803780) (lf 6376005711) (lf 6376005711)) (node (lf 7852564533) (lf 7305793443383040573466) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910035) (lf 102266125246522) (lf 1677910035) (lf 1677910035)) (node (lf 1466535) (lf 7379562416274619760686) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 7231862342004387381256) (lf 14430150857) (lf 14430150857)) (node (lf 70927023743073) (lf 7305793462074738245692) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1286293) (lf 963875882702389312) (lf 1286293) (lf 1286293)) (node (lf 139100905971885) (lf 738667312688955404) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 7231916387398939181068) (lf 15772475619) (lf 15772475619)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1135043454868357240) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 135800021843994) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 7674539170375017906196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026924173) (lf 1080949681804935196) (lf 14026924173) (lf 14026924173)) (node (lf 106114751766697) (lf 7084387486198430908456) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271052884099144) (lf 13960110160) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2040055) (lf 122056126218266) (lf 2040055) (lf 2040055))) (node (node (lf 1261038683667218452) (lf 138550008963196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639529) (lf 8412670166292385923136) (lf 8120639529) (lf 8120639529)) (node (lf 6376087635) (lf 107761266884616) (lf 6376087635) (lf 6376087635)) (node (lf 3227907) (lf 936856483223175236) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 963880280748900424) (lf 10671579287) (lf 10671579287)) (node (lf 4228243487) (lf 666610813599121422) (lf 4228243487) (lf 4228243487)) (node (lf 15369789605) (lf 8191246158425383026700) (lf 15369789605) (lf 15369789605)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3359091) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 711654509474201628) (lf 12416524425) (lf 12416524425)) (node (lf 647235) (lf 90168543830052) (lf 647235) (lf 647235)) (node (lf 62129722499121) (lf 7231970434992514236436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936845489046913160) (lf 1026927928028200990) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1532083) (lf 1135006073687605300) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 107763145932836) (lf 16980598971) (lf 16980598971))) (node (node (lf 50029859676187) (lf 1135002772938129454) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261234) (lf 1144050653250650208) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553096569036) (lf 6493893502061884063756) (lf 138553096569036) (lf 138553096569036)) (node (lf 3326217) (lf 8707863116264642429008) (lf 3326217) (lf 3326217))) (node (node (lf 1581215) (lf 1026937272601968724) (lf 1581215) (lf 1581215)) (node (lf 70922862567473) (lf 936826793187762190) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400238163494748198) (lf 6493920524759159963662) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 126453166162016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 936847138716516372) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712081609) (lf 90169483231246) (lf 16712081609) (lf 16712081609))) (node (node (lf 13490004103) (lf 107213927677976) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488437388) (lf 8855301932278463594524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226382986) (lf 1112496872717058108) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403))) (node (node (lf 83418980732527781374738436) (lf 1080956278874701864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516147) (lf 1135039059036438640) (lf 516147) (lf 516147)) (node (lf 16443416725) (lf 8191020976244990836744) (lf 16443416725) (lf 16443416725)) (node (lf 115457138711704186634616894) (lf 8191237171017337569328) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537050976269) (lf 1080966174479351866) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 1062924286098300936) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915530088606) (lf 84671790792716) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3490073))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 1080990367493259366) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 882803943590625306) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726115) (lf 8191246159524894654478) (lf 15906726115) (lf 15906726115))) (node (node (lf 7527046286980775231620) (lf 878294296783290396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 94568603975710) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989263) (lf 135802840416324) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 107762474844186) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080563219) (lf 109962706640968) (lf 2080563219) (lf 2080563219)) (node (lf 2023615) (lf 8855337970971087274030) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 7231916385199915925512) (lf 14430052505) (lf 14430052505)) (node (lf 70926889590881) (lf 8707755018878469062716) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10537312397) (lf 1026926277485690944) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697948) (lf 891789696731340812) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 96766418878476) (lf 59930162520133) (lf 59930162520133)) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 1144052856904466556) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614601) (lf 882795691481915428) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 6936714443421567451156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1450127) (lf 1144000076588236828) (lf 1450127) (lf 1450127)) (node (lf 132504104607917) (lf 9298023796645367906344) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 135803645722704) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 6936768495413189017636) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 878300895061114926) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 1144019866924875840) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 108860778528776) (lf 8255135771) (lf 8255135771)) (node (lf 3326211) (lf 129755526299716) (lf 3326211) (lf 3326211))) (node (node (lf 10671546511) (lf 1026930679290298440) (lf 10671546511) (lf 10671546511)) (node (lf 17114341567) (lf 738668407637180430) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 8191291194421656813580) (lf 16443613413) (lf 16443613413)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3539315) (lf 10134610055) (lf 10134610055)) (node (lf 163834346553390) (lf 837764099160358940) (lf 163834346553390) (lf 163834346553390)) (node (lf 876635) (lf 846775148047990832) (lf 876635) (lf 876635)) (node (lf 16175177905) (lf 7674728321559367811092) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570256915) (lf 1116999920575774750) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 1135009372222488634) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531270608053633044) (lf 5460875831733246869512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16846250171) (lf 8707800041680603316260) (lf 16846250171) (lf 16846250171))) (node (node (lf 50031738707987) (lf 878307492533633076) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 639585917299965960) (lf 1548349) (lf 1548349)) (node (lf 1135026967093543068) (lf 78074720927756) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3260685) (lf 13959692368) (lf 3260685) (lf 3260685))) (node (node (lf 1581209) (lf 1117009265149542484) (lf 1581209) (lf 1581209)) (node (lf 12953575613) (lf 1112518859862933518) (lf 12953575613) (lf 12953575613)) (node (lf 1108012517094375590) (lf 7674512145478718750734) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 136348770959456) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9932529684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664420122824) (lf 8707655914397899292686) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1116978477548699676) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679557) (lf 12617932860) (lf 1679557) (lf 1679557)) (node (lf 2007157) (lf 7674638252865355120666) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1134999474403246120) (lf 117110136316053) (lf 117110136316053)) (node (lf 974871) (lf 1144052855360962684) (lf 974871) (lf 974871)) (node (lf 12618104422856248672278) (lf 6936669400828223897608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204243140798) (lf 8191246178216592326704) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12684861595) (lf 1135009370007896122) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 9127223304) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818512) (lf 7231862344203410636812) (lf 193520556818512) (lf 193520556818512)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1144040758518464614) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 936847139119169562) (lf 1646665) (lf 1646665)) (node (lf 62129722712165) (lf 114358739402766) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1216014783430647814) (lf 878300893853155356) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1369155863667154990) (lf 7084333443002902364200) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14966972615) (lf 13288128563) (lf 14966972615) (lf 14966972615)) (node (lf 16980549813) (lf 8707755000186771390490) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 11543863392) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 9298194936729743179822) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 96766150443016) (lf 16711852185) (lf 16711852185)) (node (lf 70926889394241) (lf 129754989428796) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 17044242358287) (lf 1080969473014235200) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 1112503466565697548) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 103363488743436) (lf 64328208785445) (lf 64328208785445)) (lf 3522857))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653543) (lf 900814493675225112) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 891811143516471332) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167084) (lf 8707601874500905631764) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11879424137) (lf 878297595452440606) (lf 11879424137) (lf 11879424137)) (node (lf 16174817457) (lf 810743601981456430) (lf 16174817457) (lf 16174817457)) (node (lf 5704933395) (lf 16577708126) (lf 5704933395) (lf 5704933395)) (node (lf 2039993) (lf 8707655926492527198244) (lf 2039993) (lf 2039993))) (node (node (lf 1253525) (lf 900815592314437678) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 9372026958916594040896) (lf 1531963) (lf 1531963)) (node (lf 1794203) (lf 114358336749576) (lf 1794203) (lf 1794203)) (node (lf 3514795) (lf 8707800060372300988486) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1117002671837872200) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 1112485874513608718) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 8707863078881247084556) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 94568469757980) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 1112496871911751728) (lf 1794253) (lf 1794253)) (node (lf 958547) (lf 7674737328758622568468) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 783718703467708456) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 1116998272247857216) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916741) (lf 6936615357632695353352) (lf 14295916741) (lf 14295916741)) (node (lf 70926889492541) (lf 122056797306916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404369013426366930962) (lf 1080962875944468532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504349) (lf 806229004821676040) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 6936642381429482881036) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 303139) (lf 117657073090646) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 78073915924494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712081639) (lf 6051225688587089690638) (lf 16712081639) (lf 16712081639)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1117010364661170262) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 792714901700608020) (lf 1614019) (lf 1614019)) (node (lf 15503794345) (lf 8707556835206096961550) (lf 15503794345) (lf 15503794345))) (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 7379481341585722294300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925327) (lf 12013928496) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 114359142055956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 6936804533563976614036) (lf 117659287683158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2007253) (lf 78074452492296) (lf 2007253) (lf 2007253)) (node (lf 16980549869) (lf 7305757426680649449520) (lf 16980549869) (lf 16980549869))) (node (node (lf 8043618172539944263818) (lf 1144013270727770164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 846775145363636232) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938719) (lf 666609719254876172) (lf 52232909938719) (lf 52232909938719)) (lf 3358995))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 139651063988320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 135799619190804) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664285675688) (lf 103363622961166) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 147336437276676) (lf 1080971123154092056) (lf 147336437276676) (lf 147336437276676)) (node (lf 96768768655502) (lf 9372026939125384740892) (lf 96768768655502) (lf 96768768655502)) (node (lf 15906480269) (lf 999906881429028932) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 7231970438291049119770) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 107214062059566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 7084387489496965791790) (lf 1515671) (lf 1515671)) (node (lf 14430036119) (lf 8707556831907562078216) (lf 14430036119) (lf 14430036119)) (node (lf 70927023808625) (lf 122057602613296) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12684861595) (lf 900827140743299136) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 1112467182681440268) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181475939) (lf 90169349013516) (lf 7181475939) (lf 7181475939)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1135039060579942512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477220814650114056) (lf 16577151002) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1639378441600868458) (lf 1062927585975828494) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7600842271574514024582) (lf 85771235885084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460911) (lf 6862999535715749363752) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 999913478498795600) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040503) (lf 114359544709146) (lf 1040503) (lf 1040503))) (node (node (lf 31337759285257) (lf 131954482970736) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 9298239976024551850036) (lf 4362543129) (lf 4362543129)) (node (lf 136353804779672) (lf 103363220307976) (lf 136353804779672) (lf 136353804779672)) (node (lf 116061638510497148122693696) (lf 8191291225207982391364) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 10551816850382935736334) (lf 1135014321366990912) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341807) (lf 9396215820) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382180388) (lf 107761535320076) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 11342749833) (lf 7379508360984463310872) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 11006271524) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 8191147083631627206676) (lf 1974385) (lf 1974385))) (node (node (lf 1450121) (lf 963877533244899358) (lf 1450121) (lf 1450121)) (node (lf 417827) (lf 900818893063913524) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 1466496) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 7305793448880598712356) (lf 17114833147) (lf 17114833147))) (node (node (lf 1515673) (lf 1080971124630487086) (lf 1515673) (lf 1515673)) (node (lf 105016045559963) (lf 1144024264971386952) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698586269) (lf 1062924287440945160) (lf 14698586269) (lf 14698586269)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761))) (node (node (lf 12953313437) (lf 963886877818667092) (lf 12953313437) (lf 12953313437)) (node (lf 35738356260913) (lf 891790796242968590) (lf 35738356260913) (lf 35738356260913)) (node (lf 9003074083391570215076) (lf 9396289548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (node (lf 10773132748219717271556) (lf 1144031966183538774) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 882803943187972116) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 7231862345302922264590) (lf 16711983305) (lf 16711983305))) (node (node (lf 9740205152083657170950) (lf 3309953) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062946280693858444) (lf 7379562406379015110684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925339) (lf 882808885621522483) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 129752305074196) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 107213658783784) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 138550008840288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 6936642379230459625480) (lf 16443416725) (lf 16443416725)) (node (lf 1139548161054703804) (lf 846773495559323696) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15944730714125) (lf 900827140340645946) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734477227950108) (lf 891811141637423112) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202699579551) (lf 7231817308207136849932) (lf 140202699579551) (lf 140202699579551)) (lf 3408153))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 806241100657721370) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 107761669537806) (lf 893035) (lf 893035))) (node (node (lf 11610988677) (lf 1135014318682636312) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 810742501530304542) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 13154312260) (lf 5436465167) (lf 5436465167)) (node (lf 7852433461) (lf 7674728324857902694426) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 107214867365946) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 8486367060699206123566) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 8707601867903835865096) (lf 16711868629) (lf 16711868629)) (node (lf 70927023743041) (lf 107764756545596) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1286285) (lf 963877535526600768) (lf 1286285) (lf 1286285)) (node (lf 139100905971869) (lf 846753699786547212) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 7305703363693911605260) (lf 15772442787) (lf 15772442787)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 1135043458626453624) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 806241101328810020) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 8707556838504631844884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171593) (lf 1080971123422527516) (lf 1171593) (lf 1171593)) (node (lf 11879686313) (lf 9297996775047603634216) (lf 11879686313) (lf 11879686313)) (node (lf 1513271053890756686) (lf 13959618640) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2089207) (lf 129752707727386) (lf 2089207) (lf 2089207))) (node (node (lf 1261038683667218440) (lf 138551552737404) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 1080969471202164800) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 7674737322161552801800) (lf 8255168603) (lf 8255168603)) (node (lf 3252619) (lf 8707863109667572662340) (lf 3252619) (lf 3252619))) (node (node (lf 10671579279) (lf 109960491696200) (lf 10671579279) (lf 10671579279)) (node (lf 12953575611) (lf 806225706689396750) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 8707754992490189996044) (lf 130307497681093) (lf 130307497681093)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3391859) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 9371657643955939688476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 98417297588260) (lf 745551) (lf 745551)) (node (lf 70926083956785) (lf 7305757411287486660628) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1204243) (lf 1080950781316562974) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 864793394579767354) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 8190984947447971807240) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114816747) (lf 8707755005684329529380) (lf 17114816747) (lf 17114816747))) (node (node (lf 50031738724379) (lf 1135014320159031342) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 9372063014101892137072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119860996178076) (lf 6936615359831718608908) (lf 119860996178076) (lf 119860996178076)) (node (lf 3178765) (lf 122059750096976) (lf 3178765) (lf 3178765))) (node (node (lf 1286297) (lf 1035944471856726100) (lf 1286297) (lf 1286297)) (node (lf 11806208975238779568176) (lf 936847138313863182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504007367) (lf 6936642382528994508814) (lf 15504007367) (lf 15504007367)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 126456924258400) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940559313576148996) (lf 999897533499818004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081577) (lf 7231916388498450808846) (lf 16712081577) (lf 16712081577))) (node (node (lf 13490004101) (lf 783709907374686232) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 963856088607408156) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 891816085010481203) (lf 14027432133) (lf 14027432133)) (node (lf 2056371) (lf 6936768489915630878746) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840614172431630340) (lf 1080971124227833896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417831) (lf 1144046258291196016) (lf 417831) (lf 417831)) (node (lf 1761367) (lf 8707529810309797806088) (lf 1761367) (lf 1761367)) (node (lf 140204511772894) (lf 8707746005082144538672) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1279055281468424212) (lf 1080971125435793466) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 139101174472891) (lf 1062947927477813256) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915530023070) (lf 693631317019148300) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 3154436131) (lf 1117019160754192486) (lf 3154436131) (lf 3154436131)) (node (lf 8486430125394151096454) (lf 1112496870435356698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 8707754993589701623822) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 94568470110236) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 1080958479173025822) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 936857586157355078) (lf 14027448519) (lf 14027448519)) (node (lf 16712114357) (lf 882790197950447642) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 109964250415176) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 9371846805035894243374) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 7674638242969750470664) (lf 16711868569) (lf 16711868569)) (node (lf 70926889590849) (lf 108864268189756) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12684861589) (lf 1026927930309902400) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401632412) (lf 891811141905858572) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520101) (lf 7231970430594467725324) (lf 59930162520101) (lf 59930162520101)) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218145800) (lf 7379400274593406222360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646791) (lf 882803944261713956) (lf 1646791) (lf 1646791)) (node (lf 132507057627309) (lf 7231862348601457147924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1712271) (lf 1144021518205829148) (lf 1712271) (lf 1712271)) (node (lf 16174686381) (lf 9371810772940340330536) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823360118984) (lf 14898937907) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13872528070710259515448) (lf 7231916400593078714404) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253527) (lf 878304193596047406) (lf 1253527) (lf 1253527)) (node (lf 12953526441) (lf 9371981922920320254016) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 891787501600555016) (lf 1827035) (lf 1827035)) (node (lf 3416479) (lf 1062957272789778500) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 1080973871060746312) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 806234502782550030) (lf 12819325103) (lf 12819325103)) (node (lf 15906676933) (lf 8707800028486463782924) (lf 15906676933) (lf 15906676933)) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 163834346553378) (lf 864785696924631068) (lf 163834346553378) (lf 163834346553378)) (node (lf 1486246157188972610) (lf 846773494955343920) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16174948529) (lf 8707745989688981749780) (lf 16174948529) (lf 16174948529))) (node (node (lf 82814444134824463330082835) (lf 1144021518340046878) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 954868685662224448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531287650685304852) (lf 5682236760618164142088) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372081034554964132026) (lf 114360215797796) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404224882845128286226) (lf 900827139937992756) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 806222407751811080) (lf 35738222026805) (lf 35738222026805)) (node (lf 138552693850268) (lf 639588121490604044) (lf 138552693850268) (lf 138552693850268)) (node (lf 3293453) (lf 129757271130206) (lf 3293453) (lf 3293453))) (node (node (lf 105563720745112) (lf 1117009268907638868) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575601) (lf 9529876494) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 8707529813608332689422) (lf 16175128805) (lf 16175128805)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 136352529055840) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 12013699092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664420122792) (lf 96766553096206) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1155211) (lf 900803497686532120) (lf 1155211) (lf 1155211)) (node (lf 3154436111) (lf 1134992876326617116) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 16577429564) (lf 15906480325) (lf 15906480325)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 1135014319756378152) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 6862999539014284247086) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 7231817306008113594376) (lf 14967038163) (lf 14967038163)) (node (lf 70927023841401) (lf 8707755012281399296048) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1286299) (lf 1135014320964337722) (lf 1286299) (lf 1286299)) (node (lf 106115557138605) (lf 12013600776) (lf 106115557138605) (lf 106115557138605)) (node (lf 193522637217886) (lf 7305649320498383061004) (lf 193522637217886) (lf 193522637217886)) (lf 3277083))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 1144040762276560998) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 1112503467505221658) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 936826796409225230) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1216014783430770703) (lf 864776899690758172) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369155863667154984) (lf 783718700582027304) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 13893165199) (lf 13289021510) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 108861986488346) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 13087637600) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 9298276001523035996206) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 7231970428395444469768) (lf 16711753881) (lf 16711753881)) (node (lf 70926621089889) (lf 12617515068) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 34636696870927) (lf 1080971125838446656) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592315) (lf 999876089398845452) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426180) (lf 846753704350023692) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 1080958478770372632) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 936838887815667748) (lf 14027399365) (lf 14027399365)) (node (lf 8855504637150434525356) (lf 90169885884436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026907785) (lf 864777999202385950) (lf 14026907785) (lf 14026907785)) (node (lf 8855301943827497320616) (lf 837765199745728558) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107619411) (lf 15838576691) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 96768029491236) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 95666840535086) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 9298276011418640646208) (lf 4094124059) (lf 4094124059)) (node (lf 14967070931) (lf 936823497874341896) (lf 14967070931) (lf 14967070931)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 1135017066589290568) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 846754799298174990) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 122055186694156) (lf 134706081079493) (lf 134706081079493)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 1080958479038808092) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 891811144321777712) (lf 1925325) (lf 1925325)) (node (lf 958515) (lf 108861583835156) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 878297596123529256) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1135012670757371968) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916693) (lf 7231763262812585050120) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675347516) (lf 129753378816036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426501148690) (lf 1080971125033140276) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570860085) (lf 738665109102297096) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 7231790286609372577804) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 319523) (lf 117660831187030) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 98415821193230) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 6493947546356924235790) (lf 16175128777) (lf 16175128777)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p29522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350a4edc3d512c9274e012801d0a4a075c0a049cf803a00547f549cd8d9e1c724e0c1f50a3526e639c84c713bd26964fe8a15084e273a47ec491091207ac2c948a98d820c3228dc51b003a005444dc46b1fd1146e16588a90dce1e54367875b0e2e22a42488489090200a400a88fd13720f840fb85930ad614cc291841d11361d14450851b139d226e44d89a50a37021c28d49b9915226d637389658d9e1c6249ac43f171d23f6248848903d214dc2c948ef8142027c07648a991521d1439c89c4915326c439d8a208f2b27043a28a1c8eb70b2c33384498912120417bc46909ad0b2e244848105ee0b2c234867709ad0b2e17b82cb08921d6a3aec75d0f291d6e4b282d71249112617b84490eb6290244fc58f03c120ce282841c902b0bb436786f30d351d6e16b894888930bdc454844905ae23e228dcd5d1a9a10fc6aa4449803a122417b88a90c2a17f421b8481002a00a4304841f055e08cc4778449013a35746a68d55087e227c1a582570f721d6c3c9851b0a5e053c09989cc8a3723bc00a801d0c2a112404e8d5d090200a4304841f1a9a12242fe84371aaa10fc36d8543139e23f42cd851f1ac511264778233003a122430a85fd086e120400a80290c12107c36d82af0922009429b853d09d623f416e8935068a095c3d987b50f761d8c3ab875d106621444168815089226d451489ed1402284436484d9084e166c28d49b5935227bc50186ab0822136427949a98d923df249ac9b9136a26b449a89a891fb00a424980270bfa18242d886150d9a276a477c61511de274c47e49db939e276c16e89a493b71cf439889df13c61b9c4ebc71912830cac34d4935884e10447a249159282083449448fd85ae224a477c08705ae24d2184c2eb061122a61578915046622a447785390a7a275c04388a491df124424089f111de275c04388fd114923be36d86dd0d9a180c29f8533143228cc4528a050d9204cc4ed876310663e1c2bc85810afe23bc52483e10e39276e1a5878d0f6605341298105021e081c4be830d85d60c32454c2af1152274e29e896d8922120447ec1ef0add22a648a8233114a0d2c12b87b90eb61e4c0a788a9026627c42978a049153053c0a8812f021a23bc0f288cc8897095c3dc875b0f26053a17bc2cb1fca124424484811fce11a417b844b1232276c04388a9143a07d40f481ef13823f0439e86cf149a1b9c38b85930a6215ba225c67308d218242fe86db089627d451b895d11fa25b44af80870e7a274a51bc4910902027c0138015146e08a41138291075615ca51bc09f051e281c12688f893eb027c4f3828f11f20934503892493cf027c01380150452089c1d6829093a725640fa88968897112c00e8489086e120400a8029083e274c79084411e31274e24080150052107c051809f004e274c4e789e7118636d47948ea31e3216ec0c781931dbe39ac78683030451279e0f989a50e62278c37381b10e1d112e22581ef03e6279c4fa808713be273c39e89a493eb2474482873d1219279e45088ad0e7a226a17bcfe70ce611a404f8027002a0bdc36e86090db627d4148828f04520eb41d5844b892212042b944498892112c4f38427145210444f749e7940210444f349f5924a23e400a8027044e120424889f5056224c44a08a07041a24a4175830907460e842b94a0781420a6470a49f5802a009c11384810052107c4a08edf041a24a4175830d13ea34d42dd8d3a93eb007400a896982c2027217bcfef1fce19cc23484c5123228dc4ed862312d208cc4a4809f05220a3c1ba820704422604171833f04aa1ed43dd87570eba1f4c40a82f905ee112435486af084e29344fa8a07076214c4468810b11513fbe7f386730bfa17dc4a48a1d013e009c00a8291051e08a41cf83ad13821cf45264fed851e0e7c1144fe78142027c00e80151fce03b47f5c46b01393f9e050809f02ca03b27f2c01d002a3f947f38fe982ca02727f3c4890902028404f84d701d93f96050809f08d63f827f1c851111a1e327f0c46901d93f7e428888d0f653f7639889bc9fb318bc32342cb81420a9c1658a410d9a0b1c4de8fd914313f6e44688329fb31cf43988a4514920f7c154c6e70e310a9e153833105513f5e10182428f17219c3c54fd58aba06127e9c1d1039a0624176836d0d220cea183c2eb060d3f4617686ed06e12dae5aa8b6b0e822db27e7c1ad0a2615ba7e6c4a91c7238f42048fcb095a390a7e5c52308693f264308fc790ee200a7e2c33107f93e0e02a8f829f8721f43f04437881210da7e0ca51143a1cc44e04fbf807e02a47dec2bb1f771dc444287ca9f73220c3df474f81521dcc3a78803082d3ede20085bb082d1f1620085bb008e105a3a9c7530f893ed60ac81209f6708547d8c8070f5f20f43d747c1910a1f027d7c0bd1f1f3e3c3e04f8b807e3e2c0544fad8ce6197a7d5c047049a11047d4c063011920d628e8687106a3e9e443886e9017220c4054fa58c5e19127d1c31f0fa23e8644687dc9f3f1efc441876e9f3b01a405e4f9b817a3e6623882729f2f1dbc7cac8830ef53e4e44187989f231e6c7c7c8850ef93e36431883d0eed3e2e1098f898ee61eb643b87ac9f0f136428e423f8da208fc19d4f8587b61bcc1b74f838942107a7c0c6cf1eff09042fa41398a5604e42a442698b4a170212ec26904ba0cea7bec5a50bd5) (q (ReplayFast.packedGroup 6 0xa42498027045e183430085b10c2e0b14248848105d60e8c1d788a10dce1a6c27d856e859b1b9c24884891466245438c42c5845e0b1417583510d7a0c2c24884810a120b1e0d6856e858b08bc2498491091212040148027004a0b143fc86b10c36185c30884d7059a1b5450c887b058e251236ac4890902135c45282c710f62702166c6b10dce1b54275851f14650b1e04f82cd058e0a2a452c4810926197c387893d0dce1cb44a847f9845e22943ca8357118e22fc50e872d0ff2294245fc22f114a1e541ab88be918f08bc452879506ae290445fc7d307aa0ff416688c68f2b1e5450c8a410e8626f23cac795117e1cfc4d848c7914a252449e873f128922fe3a08743143122c635c89f4914b0b1424884810ade08bc16281ef0c321522450c9291f810b162b582c48fa71f4c39f872914910fbe43d89b107de289243dc9b91fba2922163c0a1013e099c13080ec858b1aec0518fd1045e124c0148027058a0b1c373870f09f61b5443d8655129121ee520879506ae1fe61ea82d907f91b5636786050c2216c44eb42c7845e12442448025002a0b1c7e085390a7a14bc09085910c2e18143fc86d513620fbe3978a18858f08bc24884890052007416383ef0a7214f429784350b22185c30287f90daa26444bc88c7114226941be810b1cdd1fe6244801d005210d44d0898711aa28344f188b1147a0df408584271cdd1b5639688a5140a25f44668995021615fc1be8e7087df0d5c2488489014628744cc898111a229441be872d14820b6c1fe83d311e6165c2c2816b1d510b1e012801512410b1611786bb058e027c16286e70e020fbc512872714320b6c148893c87df027c39f872914920b6c1488950858b1aec163822f0e1e276c162873f0e52292416d8a02858b289439382c4858f24a4373870f138a26c43a082c59432195449e422f939e1b5416386c502ce05745088929117e24344d8834d0e82286411782c507de19fc34e86a30d4a27a44bc81e90a620c3447489fd040e0f0c09b875984a60c7c7d087b287df0b141a686c501461b6443d875903de07a43fc88c711d20f0c1f7837506f23f444c842c58562257c162893c845f02841178233142a257a45fc2c70e86284436a89cf125222fc298896c917f24141a686e70d9e1b142488489135a07bc0f488bf11be164c2c081370e360ef41ed83df13162564172816b046607244e4c31f1f861e92494c929139128460fa86d4939f0b1c4e786d509221204416c1f10ae51f6e1ed8a108ebf1d7c3ed42fb85c60bea3abc757105928ce3678a32905b20b427b4a37910e20b2519c6e70e2d28a617583a3069e1af41854a2185ae0a3a50ac3df05591ee643587b8858b028416282a69423028c4f8c2ed0de60dca4f3c34f07f927264e48743144924561f0851f0b25211605082c9054d1f4e50c872714491b5616386d5090212442b6856f0fa607cc04f8845142224f2422c09f004e00543a189c512621af435c870704520a4a3e9c3a9076227c2187c2eb061d1b5616385090a0e24540d888450e1a1f4c0fb86d512531ca439589b08dab0b1c36a809f125224f44d88a250e82227c50c854705ae0a3c30589e692530b1c36a809f0e7e1d0c49889bd13920b5c44f828f13ce182c2a347d386ea0b1c36283a3074e22dc494889302160b8c1a186a50fa52476176891c94031b9c3874915813e245449e8a01139e28464d8874114320b5c5084a01813e009c00a8a0105a60a2c1488229142a194c5108733143125363dc886b10fd245624884810e7e1cd439489c5140225340c68573122a0b4c16e8944922b028c7e88027002a280c373870f142a23e4449892d128a24a4111810b06fa194448a8e54942b027c0138015051619641144a03813e29245088950929b280c4a64a0185d60d3c18549c5940227124a6c09f129a15ac46688b714231954148494d813e009c00a894d148a0a2c14886530451280e501856b129a0b545224a03919a0b5445b4a018e7e1ca43a189c9126226f437386550e1d27d6328870e8fa70bec3e9875710f21b624f8c9310e8624f2422c491090215cc4e783a5108927be4778878939f271451087371361271639a87431389211649e873512991e5e3cb859d0ebe2112490c5090251227e1f0889e85970b2c0a7479190fa1e4248ec3cf06d5227e05180a1027a227a41cc83910af21ac42b491991fa0532436c78d02991d8e3b1886d0d0d23f63c788ef910e1f4a428c6f30e351f763b187dd063d1ede3fc887d0f6d1d6e44688508e3b053428dc31f1f421e32165c79110fa1fe2163c2cb0a3624643ad82c70d9a14dc48687450e72241448e83d50dce23f438d42c78cce1d6c22486db0dba124c24080a1013e273c076890d0e8a1ce4482891d07aa0b1c16983fb0dce1c7438785f90cbd1d6e490872d1219146e165875b0a3623ba4f6ca510e5a2872477c8ef13722706512872f136126e63a2872d139123be0fa89cf11de0b4c456c9510e5a24f228dc75b0142027c4e089cf01da22b428d89b905a625224dcc5331371274e24884810add1c763678027003a090c38e871913a6277e34b833a93730f543678491091207b42c9871c88970d2c225499d8f7221ac3c948ad9382273c28d875b059622b447782d3127922b64e780a30e72276c37986e7115a277c4dc899d010e23bc691835f07f6) (ReplayFast.packedGroup 6 0x12cc4334f8585da3e12528c9b313961ca44e14867831a35d40c981951c1237e405181d314a11e261f3800309663cc43c447998aae15ba3c4c78901c635d23c4ce4508de03a40558d070ede1dcc52480350932155c44188770df215b43cc8789135a13b40d6819f1bf2219c7044fc3839e2942798c0d707cd2726378871a90c73eec15e436f85da0f641b7485591f624cc158892690070d7c69443e7800612ac1f38f388f9f177411443e7800612cc2558e3d01920f9a1f5c87d10a90f9e00180a1096212ac6ec8f6f03b60f9c0c68193032a3cc21f3c47109563dc46ec84a909623dbc0ed80cf1aba00d40548777107a218c32285b30ee621dc3c48771110a1da43b788830f321f3c52480a1055e0f9c15e82bf052e091412680c710063bda1f3c4b10956018c6658ccf096611bc1f283eb06f60f9c1c28fc3139205f412480f101123a1c0a181ad03ed3f0e763819f1faa07dc79880ef0286044a437c86f0d0d3f060be800d04ed3e8602881a101f604a279ac021044d1e9e42187a69e633b1c5288e869ce3101c23389b090bf217c4428822812313b42ba400380063cda047c0910002023a001cf6700061bf47b54e6f8232350643b87889a0303c40be4a41908220de43e8836940708f4152436d85da0db24d6c5570ae5219e078817d06fe0462430c4ed01de0462401c01300420a4411347bf880e013c232841e8ef73d7c0cdc4ad1ec9000e001819b1e6a3cc43bd80e31b711dee50c8a490066010401e8d411e5a39bc2038461092e26b20cdc80301c611c40018f5d0c8e217444187bf0ef6219c719880301b6353c0308e33096a3d6c04f84711ce2280c13a80b91d720d740dd819b0ac6061a401c00310ce200c0748a41110a1f2c43082bd05323402430c003100603a44304d019c6e35c45248d0090073d746e588031432064c0ca80411d7239f47a0855d1efb12747e74f338dda0db275dc40d0d3539c614c8e32959f0a6415e4acb959e0ddc5654e5585e6085a6f9c35707f9280e2388e5493db3ee442e48678192219a479c46f11e5219e00180d7019e3d746e58a491a9d21861f68e711aad200e2388f5d13da372a3f8c8670fe11de61af838c80db1fdc3bc400388e212bc03680031c6e388c3238863107a1ddc4308877100621744418799095e12b471a846d03a6380c7548d71140606340c88df30aae12947e7856f01b638a42768d01088a00ec20a4a03895e12b471a81d31c0606ec2378a029d53064c0554a458a0a15ba001c06d037612b423781db039e3ccc5228ebb019237340c980029ce33da45248dd280db01b47b54e5586be09d26a1c5570b2d01b6257806d1c71293635d870e80db0324238806d0c8e218c41e8777095e29346b88e23143202ac0c9803d031a380c6f98d1381462942526c47100da191c431883d0eee028452680cf19da350450c80ab032600f40c68d211a26294607d8fd4949b01b46e88a49806a2862036c4af1c6e3cd41f680c901423cd415784a91b9e292444287cb057a0afc14b8245018e007c009802100da354c01a824d01523bbc3bb883d0fe629340c681931faa3af2526c39105e60a441114a49819e2902522c4710c8e3d8a520c77110be11c43238d531b9e28f601a80a8944b134415f8a1d938a209a50cc47113f9285623e847914231b4c3678590941b0bcc1144a05806a02323cfc8670f3d280e1af817a939305ec0be81351392072a001c85d10c6220c41e87990eee000a4fec9e3015127d6286812293db191c7c680aa93d30bc4177803093c73e3432349d7848a0afa4e7c6f90c8d271641e87ce9383076c2c948bf808222fa4dec025002e129c05a49b982be097c19d415f84da057c04e49b180b212744d6c513083926960ea81d90675268611a8f7c933300f405689959f1a19124c8c83d10c5166625080b48843016c21045958b3212142ca498b890e123c2c948518d9e0f6c428471b8d9e1c6a4c3c2eb02360d4c185436b85da0daa4c0c15d03ed25f60fe8f8a92f31dec441876692db0c9c19181e0903f207c23b495f9002208a4acc041129302a426589458ef21fdc414436b87b20daa4a0c1f30ae524a61ac83d507f91dae43b876a92331df448ac88510bd0d96172816b06c9243617283649117223444549058aa207040bc48f381e205e2474c8ad0151000e053800302f1237e3be8801910a200246ac70d0ae523463b780a6919b05e47c9876e917f22fc05348c78a1215ba45fc415115b1de43fb8808914b203c43b877e91431e0c05f487b898a03b23fcc0a1054d1f5643e87d48fcf22343f3439b87363f423cac025002a057409146d58b921a6a1f7c9ef05f50b3648c82fa858b0b3416283ef045e0b3416287950d9a1ac430280290926009c30886d485531b3c1ea82a8858b0b141d382cd128a0b141d387f912921cfc49e47f9858a0e9c36683f5055222b238cc66f0cd63dc2248c9ed148112262918592890305940fb433789f61a6a166c2c50e1600a42498027045e183430085b10c2e0cdc1948357059a228219bc22f0c32185c19b86cf0da622840fa8546866f0074244822f0c32180421b860d0c2e0b142488027002a120438c88a105b60e9c11587f904de0cdc0fa81ed0a92151c2cb84e50a551fe616d80e90e1a19e238cc0290926009c117860d0c021b562d882cd8dce1c6416689408903))) (q (q (ReplayFast.packedGroup 6 0x42be0e0886aa0f3127c83c50ada0363e72855c4b5038202fa10cc0a301f6048410c8030a15304843618122a14f0f441fe50a58152428e4568416a14318dc84fc6350d354276078818f1209426e0dd8fd4910b22140544e5589da104472a8124825704ac10750999fe21a6c31b84948bc7127c2f1507b896a41ea84bc2050bde16c284ac02b044d178e2f18866a10309348408ff2a01f403c185412b85e6049609580170249424e51e8fe51409421e25185e10ba2421a848c1cf018d423e251865b211b1c1c7e7c7011fe23f3c34d508b839e40e2844c4a30baa1724843cff10ae615bc3808336a10b0f5c3bd50839f5642067f28a3ca0ff1df483ecfdd147941ee0e080ba910b22143b7501580b64052443c7770ede1d4c7ca8886a0f3175c8125001910640043be50778e92234283ac3510d860c2a301c5450c06150a839c05b0bc6108a838c31f108541be0f280c68dab175436a5065882e199c832506d87be2592835c4570ff91f8e2e0883d0fc541a67cc902690af11e4243865e863f215c18f50678f5a1dcc0565015893e178c80a50658b66197a831c40100c611043aa88090829408681084148a1718dc31a84fd89fa142c34d50618a4e050282fc5d9044d417633a85d90cbd1196027850d08c9416e3aa8808a0b33e5405d47818f3e1e0405d505783a206243bd8572a0ab1be432450538bba414602a84a52029413e0fe8272a09b113c7c1446588ca1072825c073006141262918432a08f0a64822877d017941163e0862f05321f840078272a08718bc0fe8755103d410631787e09f5f408420b4f8785323ebc7c3503f8882105281ed03d04e527b60fe85bb04e627b4322503d8f8e207a81dc81d10a540e60cc9032a06f080c0184fff83323ffa2f2c5d30bca1a6a81ac1c30fc9056e02b815aa06703ec0c25031806a029a817c49d00b2144c211502d8c5e1e1a815c55110d540a603080baa04f018405e500b897e01e40634fff81f6048a7fcc5590ab6174c34d4fd38bfa151a7e5c0a9000202f27e1c1bb053202fa7c3c62f053209d2799c267013926e637983db06d926860e08905001202ea466c457086d030600580c0911f01843b78f95017922363178299110f02f40058272910b3e54441c2991f3908c611b8231057521f67ca887780c221d614c80bc90e700d47ff4871809626e2437c0a31fa51d3e020874e82731b4c09c486b807a2332425c4ab1ff12126200900a82bf012c0af48438d9226823fec4bd1f9517b636485ec8bd71b242f544158802105220cc4010831105e20084168a3b1b2c28e46d78d963e1a362c6c50dad1b6636286d88e2b1b1c38a4429880610a2216c40308590be617182f885fb0b8c17e442b880610aa3fbc1991f851dee1768f3283371dec255819a8fdf1ff43f747bd8ffa1ef23b2c87d0ec91d2e43e874a8eab1fdc3aa47f58fee1fd23e3c7f70f8d1ec63fb87b08f0b1fdc3c247e1910a1f82008c88500211eae44287aa9077210c41d4831908620c241ec86b10952076443886e9037221c42447e9910e1fa207bc88d01ed01ae446806a8f4722343d14819907a223a3f9c83d0fe51d3643b874c901f21dc407478791061e1a3a4c8830e911a1e43a8686902f21cc34347e390e21a1a23bc81b08ed1f8640c84768fbf207423b4787902e11da18fc7e3063d1d963f0831e8ec31f7c18f40f78f0e03da035c76100d51d2e3b2806a80231d2c00847558eaa00423a8c75100211d363a680108e931d240084f9d89663e72812c04f083d166604f85988843101c2104fd581463f520c3c0a3030d060e05181828313028c0c4418b8146062a21dc409087510ce2048432818f028406347178d9e1c5a1b9c2ed06e50dc61768370830b028c0c244eb881613aa05ac09f01691076203841c82070bc4081430b85d60c2a7bfc6d11efd17d636885f48873102421c4435881210d22d8c40d0b61106e203841a8847101c211441f880e107a295c6d30a55407e203901e9363101c4d84f83880e3e0a811c4ed0add23360c780f1119a02b20adc33b02b60c04090502190021da2808c4012022105280fc05b093a14442f284229fe3156c7f8501d881211344d8501b8ee21df2522c49d1489122625e84889f8702847e1501988f212142b750178b96176c34d5015880e141421150138982155c4e042098412044a4ccc62f13311dc64428770a02304340455009910a4022807c057044d403603484030ed21df4406808b011a02ec05e842b02660f341198ffea01701042dd874ea01301043b8c771015140160379004a00f14142a1500580e20cea801c4cd10464006442877101553ffe502808b0eb30d2c3ac4fdf9fbe094a7e4cfc90c893fee21f80411ff613323b6c7f70ed93ff628b81430a853fee4118fdd014d3fe622184cc9fef1ae43874ff5880e1274282805b08393fce0318a049f4f0c7c3438fa70fbd08b6132833a844b08b400c82249fe3156434d4fef801a05f23bdc77b09623dba136c26d06751f9618f87fd0fc91e6e442879a9fd71c647ba4fe78d621c3a798c04d04ce08b2001c0030e323cc42558f749067101c24e8467009e20ca798cf670cda3d7a3c4c407092e1072001c00309661e247988e269fcb1da47eec8850ee13f3e205849490cf101c02d841e8f13000c7988789096212cc721478987ce038c3c48f310006) (ReplayFast.packedGroup 6 0x184046515380f610da3a7c4010e9d237e46f8f9c920b3e44482510580ae049409182eb22094546802809c885f14ac2178548a29f19b4267514d8376164a8a5c52f086945263b98fc7082a13b42b8457780d210b22b8c57108fa15da1b7c6ed06dd278e4f180aca28f067c7ea514580d210aa8a1c56303a6164a8a0c945099d415e82b8184a27f08cc439513d8eee1e0c0548001017544ee3178276a26f018c215513392be1052892c041014d0fce1a283f2a22f116404e85370869444e11a82548ccb1824113465d8cba11fc33247b78ac6061a1f9c2570f6e0fca867c12f029d1bae37486eb0929409621f84caa023101c24e84949fc712940d7856e9fbf1a9436c43f187be26d21e2c3c507e13ede1e183f09e1f125c8124f0b821e05321b7c18106dd3c2631f87869e0f11c441284cc9dab19b44254e97895e133488f80bc9cc31b9c38d4dbf896e114c20d841d0bee004c21b4dbb8ce635f624d84d6903f07042a8881f017531e63b98fdd1f8e3edc6be841698ef3fc4380856c948300fc0544869a22e212a07acf39224a03d46a3483784f602d207bc6f90ad903d607b911301ea3cda338c67110d20fae1f588370bd61a0c28e45a3890e167e4c5859107c2259207ac0630076100421e80e118ea31e40d780f50ffe20247e3880b0eda2094216842b01160234265884b0bd204cc12286670b3e3c2c844861f1e1e14e42cd856f0aae3c2207acc7718f231d463980630076100420b84150d5613b42b785770a9615742ab8e971e1229047858707216a3fc476a8f0f0b4607f42cd84cb1046208441287e10022202c3b5863301ea10b4046881d046a214c2f54a418076105c200862f1f6e1f846be459f8c5e19a43c384df0af6167c520851c9b5707f46c6c20103fe13826bec0630ed22034045808d085a0d2c8674bb1a076210a5d7c75b10851ed63dc87d689c3094c3da85c081ef444c2708f071b5610f45d7806301ee3984808884b226e199c785806318f231d401d843d0ed220347f9808b085a09140a385e9176206340c7908922663a5a270d11309c23cda606d01b0175138621e84e10a120414031803b01ee06b406a856f1ade15742ab8d8d1b76070405d877d0efe20043b5880f082e022c046842d085604cc1a58c0b829a3f8c42140f7820a00ec3b88063007610043b4880d01160234216842b02660d2c0a686c90f1e03dc51b82e70cfe0ba434284f720c52ebe031803b01521dbc3b9880b0ed610b4045808d06963f7a270c03b080210f45d78c0d1afa302c3b880f686c3123c32f40f780c61da4406808b011a10b421581330696053411a878d0f261ee412981fd01521dbc1b0874909c203da5d7cbaf1b7e44dc6de5139833e15742b751379fba44426dfc06300761da4406808b011a10b40a38dbd1762043420a880900da44425d8c2350802029c45f877309e204247e39077082e094c13487b590361ed25d7c063007610043178dbf10462084412901110021f84405876b175e2ec47db8417082a152c216808b011a16d42dc84ed09de051c11a856f04a6067c3d98d8d0aaa1d8a6dfc03b109619a489b8fdd015236fa89bc06300761da4406808b011a10b40a38dbf1fbf08d420088491fbe1d3a89ac48f0add44ce30f855d0a7215ba808c03b104620947ee88010ed640440535131834240ca897d11d0995055e0b381570675416682c876682df1f047ee862f0fc202ac054816f000a09da896c19903a640ca1b0c03500c61ddc3b787730ea6202c3b5842b085a3fcc1b0808aa2571b3430f509f8cca197c374909ea25317748174361826608d41a5814d0f1a1e4c3ad87dd0f720d8412981fd04ee18c42f5507783fa41da893c74d0ee544962318f2ea247016c2ee8422a2434164410511f8f0a20a23d8d1190f62219288ec76d1051446e0778010a23307f41095117901e20927c6cf8d015144564a280a8a22712ac79b5111807a02a2887cf950f91443600590eea217007c04e510984420492883c4b31f0d207e3c2881ea20b03e419d5103882e201c40487af0eda084c880c00b01193ebe220803b1f5d3ec67d882129f5f3eac2dd8faea1ff014425090caa1fb158424a50fb808e16ec20c50f980d212cc05d50f78a4e10d287ac557036a231a83cc46720f1432e23190caa1e7118c4d850f1853209c2877c62f04e543b60c490bb030943ae1338228a1d301cc20484590ff9439e1a186c4a1cb07f400850e38ae615bc35d86e90d35438603c906b881241aa1edc6f307b6259286fc5cf0bbe1a6a86ec505089a1072136c05509421414231841c84bf097c13650db8c5e192286cc3530615435e20889b6a1ab140c85050d3834603ec0c447ef89821252343c41d083e172c27e44218bba1082104c90d0fde1a1a03bc2090e9101d603a80770675205e4188816a1a320f441750cf846a3f7e7ef884288cb127c23250cd8d6e1b7418450cb8a1a10720b1c7dd0f66095a0aac16302aa0cea864c1bb017525a60258968a18f01f419d48f391e602ea862c0f10229430e07d804b218314240b08122a17f147c275451589461c1c28a8574a17b15d40c490bb87b21dea85cc0610115428e85180a6a16f010405450558b6641527cdc29903fa3e6a7d3c36106c63e9a083c1fd041e041c3a650b5894e0a1c02980b4a16717cc21c486f90de3f52858c0411109)) (q (ReplayFast.packedGroup 6 0x492623680e719093c3e3a9920488c3118478747d380d2100c17482e70fa511b687887530eee11b4000924901522f0a924c46d00c2036c5ce446da1e21d4c3c187c305d20b9c43a924908da1d32924d0f10ea61e0c43a84af1996038c5e18041007e32ac4338c66a1e30b9417390f0a48f018c8b852458956110c74752438aae15b2920c55d034e15d291fc19d06ce07440c151ad897246b2860c161218148f688a84cea47744548b05239887e1f12446c8211f2a208c3e0888ca46f443443a5235a082208a919cf9722f148c67f2808e90e70f34119812f10e548be251856ea45b00ec852513188d246b285ec4951d77102c75d4a67894a06d407d855d217a44c2088c11114cd48ae1438662a36b46d44255229896e46b2913c05b21b9489603c91a2a447004c86e486788be1774433512d8ac644b2910c55d033e291290fc5d7235d487622f8dba883f127c22f85d7083d486e24f844d0bae106a839c49f20e5437624e90dca4331ffc4048fc71f2a1db441280bd011a0acc2664fb19f62105a905c24d00c200e49055217849a47028a2c4412289468602a8505234148562918542a42711744d85211896a02ea907c051016948361268061241702347cdc7671f2a1da43e08f9aa4130a647cc8874a1cf06345225085873a42124f7d1ff13de439a81bc40900fa40da292c5250b2505462c081508d8b0d3436252078a120c2a7dbc3971fa10b2e097834705963eda902c7770151480e29e812084af021c12b520186e60f5c16f42fb8d520bea8ffc6a505f147f61a791278d7a0c227f7cfb91f2609d413884751fdd3e2602080a9115a43ea4facf8904291f4e89380a88e2b005401289f48dc71b8c38a44918fa6124210fc3510d82087c18651fb852e199c16f51f3a3e605e23b2c06500ce1d92834c76f1f2a1ddc3a99068a3f313b4078811882630d5418540f3826203ca8fbc3ad0ae947d60c9835f015a0e3c3f8c7f10ee903ce09780f323e711bc05d485f90be191a8f8c76b011147be3868660a3db0a6443a80bf001605ac13851eb857a3eec05651e98a12150a860c04b221643028f3c2bb068a0af28f2c1b9239d3f5e12d85f31fad478e385869aa3c3155c25c8596a3bf093415f40f381e604bc0bc51dd80f200c28edc2ff04ca088a8eccf9510e9475e43a916b9f2a45aa8bcc4b522f1475614c91d390ea443c15d51cf80a6473a8e8c2990575473e14180b4a37f018c22191bf109547361a98306a09312f48244df38a4637ca8e5c35f04ed465e813823300c202ec01a808b025e0f348cb51c9891a00c24c3c6b7130d416682c808aa38f3d3c2cd8f56a38b06ec0a181f6a3870f5426089cc8ffb004c3fe4f3580263cd222ac4b708aa01cc21b51c1895e018426691bfa23a023207fc0ff039a06128dec5e10ba21a6a8ddc4ad1ea10d8623e8360a37308d42f6c5a50bd94536259914ca36f126c38681b10cc615cc2f085d11fe1219e24b886688ef18bc1af84770fbe1e7c3a9817d001a44ea8dac85f0c8946ce01d8445082946c60208414a35f118c2828a768c5b1694316903b135145364058f9500d2451405d8517229946b624c84d69fa7128c247864d0ae93a3e031842c8c871be4321467d9fa619f4743845d08a239e47478e7e9fa719f474384990952135c06b8df9096a12cc7468e7f0aae148c2c9843303d23f4a8d5cff10ad946a60c6902281231be40484e8f8cfa3a1c234867d1d0e12cc6fc80d31a3211040668d85093212a426b8e8f234f13b48ad4e8f8cce12c474685570cfa3a1c24c856d0df229243398e8ea34b176432e41018ac614a408084eaa347102422687fc9e1710243fe467d895639fc2578df900f212b48358e8c89f3113c43344f589f219f427a431386823c2a0a8c1370dad052e0a88313029542ce03e90b2a18f01ec86351a1894210728cfc03d014e25148ac519d93421dba8cdc4b7097214aa6f9c557097a164216cc2d91be546662228061095e1dbc3b98f950ed602f405d808d22e204bc1e68233232f0d2c38e519583262682897d12f011504e609c8540a327018c220808a929b094c4a686d8a323136427b518f8f6a0bf28c6c4ad1eed2a4e33784d092f30184257902912f245c2548c079097e10d2547ca8f15221044549518b84520a328c4c9c5159d461e36c881b10f14616226841aa30711142655181893a108a8bfc057024e00ac114517d896645128bdc4af099545e60e0902895cb06540564a77893a106a53ac1b7024929ce25281b9016917962f2805b08450de653a837914e60ddc53b437994ea0de41be8ae4a2cf018482c808c95eb0bac178892095db03c401e916702f92a0e1758af515062bb41c08a7295df01e44664a7594ea2b8c1c18aee95072bd41bf837d150545de60482f5189d2bd617682eb15ea2b8c1c38a74a2eb06c41db5165a2ca2bfc576837715e945968b28aef06fe2b928b2c37b070a2b8a08ec11d22c945ce0d6851300b204a28b8c4450076022a8b7c4af017945b601d803918ad45ae41084cc93433e4c7ca84b5134133b6030806919d9428e02090a2a2d304ec01851678f3e1dd405651658d860c3205cc06101710fce1e082b104660fca057c0af052a01340765163895e02fa8b0c4af0999457e0228414a2bb13340229132a1cf1a94873515b808223a420a5159895613328abc03922ab) (ReplayFast.packedGroup 6 0x1ac3d0878d029e2dfc02080a922920a5c20082e705d21dbc3a4805f0ee635047c982e505c607342088117032e05fc2b981bb090a031a048c091038e05b424d914517b2069c5ef8b7105c2010478780a90eee1dcc3f98fc7062a198c2d981cd08322f5427685e10ba246aa18ac2e505c61be41c583ed17f902468a2816d038e2f640d38bdf05d20b940208bed1e1e02a43bb876f0fe63e4c251809117a2257c0c986630cc205f40bb85b30cce152c2a881bb10e22fc42448be68123010405487731a821ddc3f980a5033e15740488bcd0fbe03b2048c2e905ca0b8c0ca8090834f05b40e38b7105c20b9c171804109461c340d881a717da15cc2b8848f09da46dc3318bd50b660c520d3c1c702da1c340d88041034e2dd422291490151069e0e3816d0e1a128c0d889ad17e2069c5e88551095a0ba417282e7008210040548aed0ede45245e687490f0e10f40ac804b00be18a404e8cbd0c1a198a210c0ad0fe20e220e3c0d7038d069e0d3855d0ae50c567d98418838f10842d988290eea10842d9816d0d0a0c6418882e9062e0c5433f82e705c6010420081cd0e9e111421f8c0701521dbc3b987491a823f1c3a5806b08321e943c6882b029e071c3cf8193022613da0e3c169039e071c5578a590d82057486c4b7f819e2dfa609c48f0ae5301e2ec8c508eeb10842d98775105307342ec8c5e8eeb16cc0b6868506320ba418b867f05ca0b9c0208401039a1dd485b876f0ee63e4c3a48fc70832105c222843f00d61e7c41584f7031e05f423a88d48f3f176461447758b661c34251804121ea4902210d1450082479425187fd0f3e3ce405487770ea61fcc41487f718261dd40ca84208f3f45148f287fd094601043cf8c9b01521ddc3a987f31053257c414866292bf0b9417186f9071e0e2c0c983ed18911e7e25182e505c601040cf855d0fee257c05487770fe630740ca879f0841257e2ae81cf033e061401691e5094640dc0508041216e1dcc7e385730ade19342768495082a12fc21f8c968ffb128c17482e5008231cc4af8c2d0326029c3bb876f0ea63e4c0be84750ff9257e0b4819f0aba301c0ca90230841134620a895f09a14796251870d1e1e198a46ac2e505ce010446a508b88fa123c3314c07985a422c603503785ca0b9c02084a30cbe18a446a4f0f808218a478787fc82b7074481b815aa28b03545fb512b8cea33921cdc6bd0736344c1855117803600bc11151078da244aa87ac4ed21e323a420c50cb89461c340d889ac90e3010421f887122b1430e18182249f63011c7d85077807e41da40fc4b5103d1a1e2318686a0c700ec8314fcb895e3f2a85fc073222d42be2a890ae95db063c576506780d2441a101c27d04054176259914493df0d0c4f7504d808a2b926dfc4971b7d40ce13e905ca01f0d0c8ff4577896615da371c3cb0dc5016602c90ca9fbf0d0c7ef4fc98abe42fa7cfc4a521e939c67e4841683bf13040ef83df018d39be25291e486a70e8c8fe411d86a604725fbc16d17ed3396386865c99bf09fc65e4cd790e2133265ec4a323dd319e3a4876701192e76807822491ab02a47cf827690e3257c20b4203894609ac33a804d20ba17641138203040a121c23580210c42189c88b85f4839b01040e648298c521ff617282e704ed1f7e0d190c288cb067425184648fa715740cf85728f3f13b41c787818df215d23bac19f0a1b157481144658aba2352210c04105d20b8c737912486131e7c3ba912481230e3c0488118847f0f4415542198e1a49020e6c0a90eee1ebc878415f80e611644b4840902c2012c07d819921520864090815f061248fc11f8527039a050211fc07302be21c411f86d3087105b68268bc3084232ac020840102da332c17482e701521dbc3a4806101d22e72210c42110662e72210c16d199610849098c1c884301848268bc305d20b94210854b0aba155c6208cd7031e05f425a81c10f0110868268bc3006a05b46658a45031a141422e8ff514ee319c2d9906721e105b68268bc302da3f7488880a9147a30740208b9d1ce232aa13dc6f90c9505b64148c8504f605b4655844501ce2e720b6c27b087a41345e1816d197a1f4c01e803f183a319c286842082db101c13d843d104605b466f84af19ca19a4267859b19ae1ff486e427b904605b466f84af099a19a4672416da09a2f0c25782e505ce09ec314848f04ee1d4c3bb913d222202a405581bb183a001c0c690330fbe05b4620427ba49620a4642904d178609ec23284a32491492e4148675190949263bb87af0cbe16cc878905d18cd43c617382e3007e0852414c8290eee1d4c87848299052337c232d04d1786444460e904d178602a451e8041173a11946554e6f9cde1dca902d1b12352449245fc401117d20a68268bc3095e0b948788f870ea600049024755895e100417482e700c2111401d84cd0eaa20a2826c27b209a3074028846d209a06d460e504da09a00dc0228b9d106632aa826c1af04f641340308b9d009211b2826c0e3199609ec2cc8cab080212bc0708c8505d20b9c3a6877f10e9166602a859888e701440da846d894a02d213dc2e905ca0b9c171846d190a49245ce806108e62f0c13d828118ce337c01c913b0f861eb43a682150802100c2d98cab209a32f2239c2e905ca0b9c01a80a90eee1dbc3a9874908e609da689c1a31a25)))) (q (q (q (ReplayFast.packedGroup 6 0x2c00681ff1fd6191432382bd23ce16342dc86e106f60514486808b0fd610443ea82f9022d163632382bd23ce1b841bd87e88b073dbc02080a90ede3b1c0c7855120562bb47638401054a235431783df1e720c542c6858303622a820e7c1bb039e40ac7634fa7833e2f525d8c5090ae105f61e783970ef5000e5ef8f5f24be0f5c02090f501521dcc3b58bdf08823ebc031808b028605f40018ef689b313640998757829a1d5c3c7417da1ea0f5c92f84410e9e16d42dc804101521dcc3b58ff3049209447d7876f17be3bdc1eb844122b613b4020806301163fcc4058f9317be02942008e871e6613bc0848145021a07e46658ccf0b66091492c801723ee3b1c7d38bb102f949860d68570a4bf2f7c92ec0cf1ab945fe4248ef6981705740d6857103ee0d4c09247fd833e15743fe40f981f214aa181c6dd06b5000e1eb804101521dcc3b5876f1016015c08280a5080211040318ff30e9e456c045824504a216cc276917f18a20c0c0fc80030e9210b40968c0a94cf05742848a669fe711047f951ff836247fc924525b874e07da799cf3301154966113822905220eb4924525790ca01b45205255881a0814018525385d6049a87acbdf1ee142662ae818a97bf43d42228bdf206f033c69e4bdf97be19b484c4fb38d72179a5efc3d721ea111402080cf17be02a47ee8823206e133c7d992518b3635a25efd0f5087e033c5ef524f82c244628c6c1610a12152287ad18d1e523c3c87a43118a920c4431350f587ae463487a85e0a31b0f5c8c6866d008202a47ee882322b6133450c86f9095a12a42378777138a13b4927807921c215c492481ad033e41bc79d867d1d9a0a5c576837b0579493e0019249836215c28acd159128a29028c6c3d72492426402080a91fba208c870918ca49b4024411518da31a1332924cf6707ae4264924524b8dba151a924c041222b44548ac41a982ba06a409043d781920f5a920c4c103b6031a1ebc3d71bb147fe51481f69e1f19a47954c23860204921ebc0c907ae11148f743d787ae36d2533c1ad02451b5e0ae8c228c5b018c36b43d7a3de378c1eb80790c5a12ac6e8462d80be19b4266801f23ee01e45338dd11042202c89b86cb080236545e1862d0629299e6e8866d099a20943b5803b1046200420b91b31042202c36bc03b0dae02321ebcf0f07ae12ac2568ddf21c237421ebc66d099a47fc924803b1046200420b85b3236613b45e48bc5248236540e7819f0aba03fc3fe91470ae20f5c8428a66a483208c2009240a49347fc33684cd104620048d984ed249210049208d94a493073c0cf9019018d49062a89040a3ff19b42668821101647fc6ef48cd897e23328ffd0130a2e148c89b8dd08daf44dc216924702661b5a8fed235099947de0e79146a3df033c67851e58d9a151a8dbd127024946ae1e882a4941b07e45064bb188de15545d8842ca3231be42b847f587221fd440451458cd63f62880c03b0f8a16ec12688091f621db48804fa187aa273227fc4ff1f4144662848c22a1eb12ac7908079095a41ac7934781894a06942ae87810c8d2fc63178bf0a1df44748c14fa181fa3f2236bc6d71072210a4e7c9cf1f41436610285b0a1a71be47ec462d80c618b284cc66f1ef54256276917e8fc718c431987e2a077092413444df89be40ea21dc0790a4610ea40bc4d9102e464281bc079095a41ac6b14fb3a1c2358a7d0c4a5036a15d2799c1090e9118b6255803b10462084412880110161dac8d984171d1e44dc04686ab046a13643164f0f9b4e30a63368c2895df12fc57745878b0e1f82783c245044d39c6355826984d226a43ad884688ef3b1c7b7855108ed342e1d5822899cb01342358f32993721740028c979f7243ba639c38513dd317e17582ef04512b9e314864684c70bd457341538096054c07c812284b3098c12c833a92d311ac4b44c51844e08a41818290989316cc7d24c418fba1ecc12a4c2d8c5e413a614c7c5008e16ec7e38f071ce1308e1818a74983b12b46ef4829897e20a2603c5bb0f631ec47d24bfd8b762fb64c8862f17da3e925f8c6fd0c8d2fb63a987af22320acc8274a67845a29620d0cfa1034212942ae847323ee299a4f6c62f13d92f9e17a8390845b096c1164bdf888a35525ecc55d0ae91fa648687e90ec12f562ae8186979b438c24a4b7fa0d6377a5bacb710ade1c2c7f84b718ae615c42838ff0955f15748694a59802e42524afc2eb05de08aa46ac35f1d8d22b618181ab10e30fec1dd482b88fa123c33048298da21b4c03c843a8ffb073c0c347f1894619747e986628f43064c0ca8d0a8f3f3b342cd8ed28eeb02b445684148e9712ac6aa468587f63cfa33fc27f19c91786020838fa22a13321c5c4a321310c66251865b091e15b218bc4ad062b15443c343118286091404742e18cea46920e6c2eb05da0ee20e3c2f105da0622035c06b17ed069e21f84cc812316cc847406b81ae01ac048804101521ddc3f981a719361be417282e312be0e3c1c5819507da1fdc61141a7808202a43b78f9309460ba417288d508ea326c3e98c41032605f20cbc43f22b1024603580d50ff901ae0d8870d01220a141ba84a302da0ba417282e7008202a43bb876f0ea63e4c46a827108ea1194665806b02fa3102035c04108020b9c17480a90ede1d2418c8311062e4524222843f0e96) (ReplayFast.packedGroup 6 0x9d469385c18df2169e17991f489ef051415780411fde456c2008a3d0ede018410387730ed645547e3841706961aac6c6874909ba1ddc3a9810509ee0d2c6c6882f107a1ee42e082530b4e08cc1394d2f828a059c130804101521dcc7e384170b663ebc712804101521dcc7e3915b09da015c0d6815d176209d47ff86f905e647d47034a5d947a01048cc416781d6059a38ec12f079a1c720b3d0c1028a3bd46ad82af028a059c8ad84ed008202a43b78f950eee1ebc69781ad02ba302c09281bb05e6440487c800b00ce01946a9820f0896115c52b4167a2b613b402080a90ede3e543bb87af2476199c697840f031a45240ae8c0b024a06ec179910106a643e4005806700ca354c107844b08ae09140b38a5d075a44ca77ac14500823fbc51e80610ee6456c3b591550ee63f1c20b86ab069613b43b78143020a10040d6812522023bd4105874909ba04b43ab51018ede3e5488048cd895e233405d5101895e452405d8353119943060a28e44833306640904adb88d6430256cc70d0946198a568cad915b61cbc56850db8e1a1fc241cc46b0c4105462bb917d21f23e7411d89a9107205424b4c07312d142ee1789252a1371b443668624a0b30bac1778222a057344c55790bb07ad3fae33b91309c0b11a49144ccb88a6135a63cc35d03fa44ea4f7c71f13dd31b63348d0894b329647b084411abd296621f84451aad051606a8144941b202c89b499588a210da4a6ccb708822e4246ac34d129922b625685e08993166c264414581d60512439c1d3091118f6665864a88ef310c623833a86b709e416f41678dba059c31388d10d820d6a0a2c145132a31e47ba8e3d01ce35742208061147a3d7c3bb876f0ee626447ca8fc7115a436c0208c79028a10f44ca80e71aba38f47ba806108823d7c51e876f1f2a1dcc7e388ad1fd6199c3bb875304c2334466684010b6618f431386dd14b23ce446a887308ee12d47b7855720d612240ee90c688ef3e543c380bb0376152c79c84891ede11dc2c4857d1f4e067c4dc8aa091ab015c85288d51d8e44ec50691f494b309841fd827905be3cd414b906b204e12d47b748ad84c2334466680410df21bf479c8279115a06c49248c6d1d0e13b47b78419096a42bc2d980bb1d8e296484d4c79828a010421f844501ce341c6aa8d69015212bc334876f1fba3e5441184cf0b36358c2ab84bd20d6148c02f90c90b2526560a289950c5e44fc77b85bb008231e46658a3d0c921dcc37c8fc7083213b49244995828a01042228ce90b76039c6b4862f015219a44ca4ce981ce34c263cc0410802111479c8f751dee38f437e85bb1996018451e86490eee1dbc3b984710f5e3e546a08fc7017643ec0dd84ed18163ce4743887305ea085c10a8087001a01da636d06b097a148c2ab802118da31c60ee859298db004c8ed90c68e171c143858ff10d3613ec290901917ef13ac00f84348fd313b43f44bd9893215ca50cc6fd0c9521ce79c81951d0d17ce030905886d338140c78df4862319a46b44145828a456c276804106223924334838f14321be437e92491c4d0c460a280eb1c79051602080eb062245340a24311808202a43b78f9501ce03ac130831107f609e41b485f31eea12bc91d91fb204d17ce13080a90ede3e543bb87531abe12bc91d866705be0a5c5ec436984c21d3c2d98279044a3ebc8ad84ed06d217cc3338feb0fd31be492445f380823fbc0a183fb01521dbc7ca915b09da0b7c14b80b9037647fa1b4c04118d90c4602080eb01ce212405487730ed61dbc7ca82af18e201847f78a0506223dd4257902701762fdc67488728623010407580e701521ddc4c887e918e23fbc0a1806104c21d3c2d991070ee61dac3b78f9522b613b4157840122023ce437e8feb0c7a31e46668f5f08ae150c18886210a4e148429186dd0db617cc2f7833b0d363dbc25a881f01763b1c0dd83691f4d31c60208d6918db44046ae47e98cce48ec7ba8bf11e710516157804101ce40ac05484af0ede1dcc4248f950ed634cc6388c6d00c23fbc0469027233202ec0a287e8a29b44048bf513f81ce3572899c15d035a14248db8bb098f3010463c510d8aae4532880c669247543d637e819513c5429607d8a66a12b19a4325502b90923be263cc4b318f13fbe51e8fe52171056e2ae80ff02b53fae51e877713223f627d7c2792185056e0d680570146157481c80fb02b53e362d990a4999701047c64887910e02a2628c0a90eee1dbc3a98f9517b12ff62768bdfa26613325ecd10d0179234631386250b52179a466c1bb03ed1fa61e6913e8fab0d7c0c98fef11a11dd67ee8801240916362b683378a0e0cda2c1c0410ada15cc276818d0ee90f5e0d18bd88603063c05342758082105c8d885b3212904ae005812a83f309349188a40822f0d7c7f7400397be3c8c08b83d7008243d405487770ea627144c8800300f2033c5ef80a51aba23342f98e8704ea0a5c7f582bb03f2093477b41f98c5e0a5c15d8645048a16cc02b8c5103f209ca13ac15d199a010405487731f8e1ddc3d784bf00f2402c837830104ea3bda180d10121f6093472a427582ba20a44d28301039f14240924117a1ea0f5c02080a90ee62f7c06780031aba35043b5877700f2233487085f31ede073c805858302d20a5c6658ccf0ea627144c88bfd054a18bc1398275077a)) (q (ReplayFast.packedGroup 6 0x152c7f14a5d95c62f1452e8b9f088a30be91d8bf895c72974196832b00f20a949208ae3181311145cf4ae3978a02a47ee8823099a12b466c4ae1895e01848eb4a5d807601145bd495d971e427c8e08be88d2313c413442cb926a0104054838f247644543bb876f095a2fa43a98f931976076c7ff86910595225e05082ef05e210248ee4095812a004c01980cf112e27a40548fdd10462fe425784cf12ba10fc65f8fc10b36339a4f4d13f190d2576257838f12ba12bc4ac913f1902166c646495d92ba43a427b8c7e92bb19bc27b90e91985225e06d8bc4812b02540678bf88597326461c819314b9025604a815905e20bac0d68120812b453406d8095178a2b8c19680b706560a8c1ba84af01b6010405487770ede27147ca895d087a10fc6438299017a02fc02f81bb03062b840b28081013a09147df82b90cde0b2c44b889913d12b8661590ab20ed257619680b706560a8c643829918d22b8422d895d1f5d2b8e1758f30812b453404a82ef05d617648754ae1808e2b845db917f24752b860238f9d0efa1dfc400880f082a45f4276851715bf0594131c46b0a85025605b80db065a0cac175828b05462b7c0518faf15c610fc5708c4f18ea30248bb826312560252570c43f15c12b8e19680b706560a8c14582eb18fe317464c91ff18212b7e19680b706560a8c06d828b15c6314c570843f05320bb41758add15be24948db8faf19312b8e14582ed05d631d4617917706be2b8a570c299124e249404a8ae098a7314c6028c2b17560a6402287d4a3ff0a6417a8adca3f7034400151e385da0bac1fd82790765476e0d784a50f31472e0cf8e2483070bb41788182a13f427c63f51b785ea0d7c6014009801600220c1c19d0305466690f914ca2ff19bc661514d865a0cac190832f10053f2e41188211fba3e547e5513f8cde339a895c041214602a40c69148a21f443c15c511985322fe281dd03b24893cc614285d91e61443621f8c2893db0a644f651019f1e30b2860c66d237d42ee5cf824d18d1427e5c7824d18b9012604f8048a13319a45ff507798ba3c2c631504b887e020a812d22323453ffe17682f1213101260248fae839b06dc0e6405580aa43723e7c2ef05d61f3a7e4c4450105328649a8b890886328249ac4451269073638681cc9f8341ac66c4faf85de0bc4204904a82c311144ac40978a12012c0b090ba812b025404b89e89deb24547ec4e258aba071a32ec4a3213e1c1c32e4d5b8baa0e2a360c6c10d35354e21e91a09a8b10f47fa4d1d890e147c2cf4d0f8a9e147207bcff101ed338e2ee91ae983716cc18c46438b66190a60cc0f120ed2f9e00b8fc8973716cc8d74b97807e02b2543c92b041a250a53cc6950e1d29c60fe89f5832a0bd44fa80ac93bf19a46f3480399c2338c19d47f18a8a156429547a18da61512382c4a30f311a4625185570e1a160a2d3c70523c50fce34889de81fb140c07e8122871b1e8468e818f1a1d05ee0d5870d176105de0bb817b001a09de23a827682b706b40ad436789321c743b787ff24090c762ab8488859f07441b38fa68587057488c41e3893215744634167882e10542d984ed0fe1040625590248107039c07581011aba020c080804101521dcc7e3841722b6059c0a28401055e0b0c743410183c601ac0b38145055e0b3c04184f7063a01040548fdd104645ec91d87731f8e105c2d987770fe6456c276867506321be468c810104fa351c0ca8d691a621d145f3410186321c1c37c84a3008202a43bb87f306c215bc0c68d471ad22e845cf8d550b361d1484f8d63071a0404401431d808202a43b98fc7082e456c20082c30639020e68382cf03c6169c0f1915b008202a43b9876b059e0fcc538827d1a821ddc3d7876f0802389c70a81fd05ea3ccc004c20f0012020c0894a71832a389a2d3ce270cea128c02080a90ee63f1c20b85b30cbe18a432e86f906c2456c3bb875309da15bc0cf8e251c1209842d3822487e7059c6fc42cf808202a43b98fc7082e16cc0f1827f22550b0e35580a90ee61dac161876e855b0c9415641e381ce03ac0b390c1028a010420082af0152456c3b787730ed63f1c20b86ab03c6356c74282c39fde01848aa834b1835078e02080a90ee63f1c20b85b31fba208c8ad84ed028a0abc91d84f722f6306468b8d5308ae2e5c161819f1a4e42bc6b085570912078c90a42c394f20b4c16182cf151e2a1c538874507e52e5e22b8b97173606340ca85711a8a1c2c6b385ef0b3641246b04c19808202a48ad87731f8e105c355876b0ede10047f7806122aa0d2c60c8c1b9b563cca60ccc1918364662665c4b7199529761af846e8e3b12e488642ad86460ab2340c34b00c2409c05d82330e390f6622b9214863b456c02080a90ee63f1c20b86ab0ed63fbc8aa8a5d06960c74340875682cf01047c681670cea0f640d68ef50946456c27682c70ade123c819913312da302a77ac4a30cea09fc0db870d1056469c2ba446f88de11c47e04e259c2a38240fe91ca9b1b166c4ac42c78aae0b1a697c469097236ea1ecc4a3155e344c1ec867f06da1dec31b865a905f123c2ba416781ce059a27bc04101521dcc7e384171fba208c3b7880b1f2a456c0a8917a84eb3e54405815082cf059c69784f704c2051402080a90ee6456c7e384170b663ebc6a284ed00ae01040ae8fff24c2) (ReplayFast.packedGroup 6 0x2e6e5cd8fa49deb3bd44114c2d853230b2880c2992202220a8c8c77721e2264427691910c95163e2c783e1027a1c6c34a852aa3bb0f3409787dca2c3018425780a922c2424a0bac7c103fa41040088175227547662228dbea1e301048784e9f9d3e063c73351c988f615ca8dbc6f71d7546664178cbca32f0d3436c487f895e11142f944f390fe21e441e8a370b8a1a0c2794dbf895e36fa462c0031e2d124e24991c8918708ec13441038276040c2738540911711ec24686628bc311142f0436587920d92018c8c3118a00c2371c88b0dc545fe1a6823304a92aae39a8723155545de79c8d3f08863cb26bbc00b20792ab625a8bd6953f3cfc79d859b1e712a763948aac95332a7454f871f15412a5e71880831aed29be23d848b0add235611988d4905f11fc4174a6d8bb2189a1b6c3cf06d929ae5358a6d152e162c5504a6d8b0a160454c4a6b94da29ac2bf8a6ea2c31dcc3b5876f1f2a465a8a5c557035e2912048c66701213c2e2918f0b229612228abc4a322710bde24d867305ed1c76220871ca29707748a543678aae0d9a8a6c55d18e12236257888d229d2cb65968b330e622cda8a5d0b3218e44d60ab924aa25f050c2a35127895e1ffc7e38f951016209487c917d0b02132a890c21b1611443e37787168b3f155c2cf421788fe44d2108c217000a08427d4cee106be3a4a638c409096e1252287c1b31f5113fe198832304dd0f6629184bd02ba13fc22b906b07b241242a3850f0bde1b7434d90c70ac231c285ec8bf21463f7488790bca23f43e488f8100a17b208c0804f918e02193438390bc858f142416342638a1206820a9c509035a054c07e852b04c521ce84e8f9122f1158e2b188729903018c6404a578972135a2cfc4090a46125431b859e906b04cc41a411194ae04340884a5794ae043c54451158bde278a887c2750edd43f62839242a1d711f420390fd0d0d438e10b808702253ea62538289241d2c261a89126960f0d549034ab98436433255acab3160e2ad42c58b1095672c24559857f15712c262c085851611319e20385cf0715302e20180630886319a5b9c039049a3ea25a9c49d16e52b863958b52860300f418041998a12302a0afc19902bd032e06680ca8d5f1abc5704bb1835a2ec2170c27d05c1332604a8cc8a01b12cc8064077808601da72ac0471ca9430624790e2a13f3f74520509980c241de12691d49fff093401a8a411f161dcc00591f09ffb14147fe4fb5895e018489091829f5f160479d4a0da3b22082258c44309621544180886b0ede16045064f998002001490444f7887e13da799c041087e44526adc039049a02322e4c5c91ab53cc60d790b48197032c0014de9849a455a6dfc4cd223a42e2685c445198712bc336888d0999323612690c0990312ac221912e98ff0a1c32f4c75890e196a4ebc3e513ad31ce8ec876e98df14146df4c638882456a629c499081212dc22986eb1b761c3a628c6ed06e52296452917c989f342c1134b538e3e1ca45a94c2f95f62c543928b1698130f3c16c4c038532443c43a4681811a1a0485c4be18aba068c2b74bdb806e3cca2d4c5a9086d2f5e14c8c5097a7000c0764bab851229ca285c50b20212dce28982c696db074c8a34b5582ba48525a8c73718e51ed617c87b504a92b861a0810f05f92a8e0c981951bd12a0e5538aa30e522a6a4f4c9e915062d443978b6c95071cb43a28b6093d31d0439f872716a9278e31a85b092bb14e48a548e9832602b209dc4e90276040a41bc053106d2336030921090d321a492248ad879e1bda3e3c7cf012a051465646858d0a02540a287c7119a02540a288ac919b02543348c6f0f9e32ca456c095095e45844118fdd02de22b23e3c095028a0bac1788be30c5e2ffc5eb8669119a2f8437e87c7032a45cc5e747c7812a3f64432806d0f8e278c8188005007a2ddc89d8bcf06be06645e948cd8362478a3e7c05b04c21f3a456d1cb05d60bc461a91732222300a0b7cfdd0152001c0b74685812a22b4333866911d2025410380a50c761a5c34788cd07f61a14149870f03e62a0a466c095007e02a43bb87530ede3e5461682970c76029410380e717463fbc03087730ed645541228143119a0b7c0d8829291d3025484c88ad807e30ba44bc079097e10da0e7c1ad02ba073a0bcc79b02f1066602582eb05e205640cc4095a332025465647cb895e409a165c04b1f69025604a82cb044a11c606a808285df034404142cb888a039c5cf422581c22f120d4c27d04c21764112409593d20252092c70d2491025604a914d05d60b2c17785b30f9611c45c0804703522dcc054815d0ee63f1c20c84ed035a0492238c7cb05de16cc222803b0352105c23888e917551f2e2ec82ef85de0bac4ae80570f9a08ac1228287173e111401d91bf2382225c5f48bb718fe22b484987cb1976017c14b9240912f470444b8bdb22321f2a4aec95d1702111401d81a91756445491d88ad18ba2f5c8708c6292bb011c0d48c0908e32f141c79115247602a423884ad0eee1d4c827829715c2257465d909f171e490402f909295c32fe466c8a5d83b6402a0d4c2eb05e201440d447cd85de0bac02b82288f970aec3e587cd138a1f043b58827011a13340058f988597025452e893515c202548a68a5d01920b2c5e24a5d94ba03246048ae1973e2fe45708c8695c7))) (q (q (ReplayFast.packedGroup 6 0x131404080a501da13140018eb49507063c01e818d07f62a0c55d80d50106380255dc0a90ede3e5425780611fde471405d4a83888a3ad2532cbfd249119fe4b681f6843f21c48ba867504fe337c33f8637043e4802531c49b1f5929865308aff0e3e2bf2530c72b0e4a2c62526cb1d16021cdc58d49ef8e1a46620d9c1b3239d27268768fd091fb123424586f713963aec38f86b7138501b614390cd137201b44e147098e061c2475d488f8076440a401c4450d5e41948e047ed8d7a0c2a3e7c1b921b51f263758a4c8f4f01043868f8d0cb5046e08d91cc87930f2448681c90f4e1fb23e3c49708351f0e27691da82eb010c0ba471b80e6116c04e46c588864202357c061095e00ec222921886cb1b841b244d38972134c24a40c381860a9a34fc90522f105e68bc81c10aa203c40bc877c8bc711742f14515891e145486a469984d24912347c66d1e6511de2338ff485c70b8c1e18fa308ed1a161ea89c888ef1aa41c282f888c30d5435b8b9d21990c4e35788fd06250ed62b08590829f04cc0a74149810e0522098c6b7026106060c0836a869b1adc1aa830c827f04fc8b442558d5a08348c78254860312bc6ba41e183c20364175846101b20784643830101c22eca180c1e1076a03645c4847717c601841a68ca5095e472c61a8c870d0a0c044398ca10ede329c7ca90c9063911de06a8c8688c3073c60742258b6643c2072c4411d1d036606c82251f31036664380d908c2321c14184b708ee03945e244778106110465f4461876a2e7a112cc87028a08921dac0e7190d078641981e1069b03ac64341e1990e03540f0432fa35e415492141e1a3960782178cf9711990786643822505d60bc434787c70d0a07848b9832f069a110c61c818f18210cbe196832b06420cbc17582f122e60d3423b818f179e30148128a412466305a1a6cb7d031e2dea0f0cc87044a1f1c23082eb05e2029c3b781e122e60d345bb8b7d134240945c9434da1ba004c60f8fc1188621cc5fc41e1990e08943e3868508c2029c3b781e10ee635047ca87770f5e0bac1789173069a2ddc5be8b81170e2e3c5bd840300d243e407882f50e9206f408981fb235e112c2d98210869b110c64c8c5d187230448d780f105ea16cc87141e1844a1f1c23080a70eee26443b78685069a110c0f08be91872141424e81b1134215bc2ab8cba869b0fec04a82ed05d606c45d183b50cd2434a0f0c2250f8e1184053876f07f60254024869706560cbc81281e1069a2fcc0d8869917fd0d361fd809500921a5c195834d134206c462586998e3607dc53586690a6e2a0a347cbef187a1f3c6308b91044a00d417582f122e630540c7887301e2331c2ab80a70ee6350490f868f03622912347c2eb05e245cc60a849d0d2e1a3c79c82f5023213b4387856c88c300d401f8b8082eb03c40b9c1fd208605d43a6877d0f8602ec0b9913a88ab01848f842bb88be175c3104283809244c20edc4c103b6350a05cc88f147901260248283173d012605c8ccd012a012433382bb178a051451e8cad1fba208c4258cbf01aa2fe425784cf19ce166c1a6d02519b10aee07080488507039c02440b98cee012602480d7240d01b638f89ca80a700d47f280a88093321c1418bf9240e0cb434c85f50ce617dc02980b90092317c2308ce1178a31a465685bb00d902e65cf832b0d2e481c4b2805305762f1451e876f1f2a257c813845501710aee1958673065e0cb419088030bee17fc33391ff1f0642ec634916d180e32b2141d20708d22fe488c8283173e0d340a18283240e199c030869f057642ec4338cad0076038c5e28a3d1fde1dbc2208f95197e02f482484b519b10d361418bf9240e0cac029832d0556257c5cf869f0cce0af41f2832b0d2e25941a68ce68d3f0184195869712ca1f247ca80b9017a11560dd84b523c233621a6cb2d069a021c5328a610e62298a1a6cac5157a1cc455f42838506481c339845524290a0e0408053009a317c82c86530506081c196832b05561a5c347832105da0bac30483fd0e1e0d3434f8abd16422c9c5978b31067e1aa44f7469f85da0bac34f83450d8a2c945958b3f167a0ddc35288808d8b0d1417682eb0d8a2cec5948b23046a0dec35487b48d8b0bb4175873716a23cfc1bd8b1e8d3f2aec5608b5115850d361a682b1158e32721a6c32b0d2e259417682eb0d8a2d845a18b6316962d5c56b834d0d3e27be1bf8881846a1ed2362c9ef0d8a2d7c5708ce68d8b08cc17682eb0d8a2d045a4833f0d520dfc3da46c58d3e45fc38f87bd11021b124f7c2ed05d62b245668ad315aa0dfc4f7428380a6317c02690590ca616cc1418bf9178a01b6333806d19c1257e88c8c8680a7180412292070cce1a5c347832d06560c84197860d0c2e19cc4b2922304ce200c6438ce7173e014c1fe870f193a0fb437e8b6315c22d7a029cc8700a63ef45e2405380a60a0c4af4fbda2323ef451e5215865a0cac1909214a4470cb4190826f08aa0cac90ac32f190e200c6348bf9220232fa7f2cfe51fe5484632a871f138d483e22291c098bf013462f4acb87da0af2165c2eb05e20b2a563c2ed05d62b2c17682eb06f60e1456352078cf218ec7ccc095199921967d2891910e901b67d2885d10ca3e547dc806d1f3202a2902c7c1209d47fe0298c5ea3e33e548b751d3895e474a8f1c4af17ad) (ReplayFast.packedGroup 6 0x2af6245847b0ee9047608e80e31bcd0476276811d038f101c7ac411d805a006c533811d1e7e071c0748abd1ad1071e0c681c6823b122c0d88bd9158a03a4206840b081204742d38cc518c62e9208ec48b03622f6456280e91c4a2e8c612811d15792b162068407081632cc65a85a6957b102445f84411ed52ab60208c0c838f00b4245819503262ab40c481c708f6006c5ec86ed0ade1aec75d8a67184d2ab600d802d14ce394a1c0c8c1131a0e044e34a798cd23ca2530c195172d293624e850523091a363468a788f6f288c4bd837f132506760ce81d30f6d276e25187010ae525163be88010831230e2b6811f0ae513ae25a8876899312b426444358026005c29084eb090a10d218dc1951ce908e611c831b16221c9c58647d99e32189614c8e2e8a831b342a0431b8e5a1cfc58d423996262c5c3948b0a813302643124237847208dc3a642fd8dce3f9a12ac96f0e6e25aa0a4c3410d5a083417e82550fb20c6c3ae8148878704bc1e187dc859b0d0408586a9070e0b32422c6ad11851a161d6912088fb0d1410686ad05f22ebc3e840b38a0a15c203ac0b300ea1a141d283a708fa26b232bc78d219d01d603a884509a501d616e80b3074a0e9c0f6894507f2195c03a8bd901d901d61ea86cf0092470c03a49458512232e07186788caf036c05982dd03ea0f541d383f90d9e012480283a519ca15cc32b828e918f05ac1e4407580ea031a440c20d010e220245ec75d02990bee1a082fa89a702cc1d283a7239241b437784d2916b22d445e820d11951fbe356820d0f69134e16e8fa109a619e432b87ef054d1a9633c84d50c4502ce4ed86e70de20b740f985730166195c148467b86fa0fbe352810b07de3f7a1e0c3c104660d140b141e38346078a2e3c499118d09ce14c8bd70c5e001400082731f1e21d22e1c5c30cf6171a371c6e3107d21c65308a4c8fd31b4c8f247bf8b76495c32545d3a05e3df480f8ff8871b1c341c645158ab61bac2ba438d997a14548cc41a7807e013e257923c80430634082818f007a008408e804f071a348c0d38d1b01523f7441187bf1a4e478c2e98cf70006347a3dfd0cb1a4a34ac256879f8b3619bc26745d381521ddc4c8842f8cda2e6a0d3c1a70df21c346958d270cd209e631789fc834f069c69381451a3e087e2829248834f0fec13f821e809f04740c78ec701ce04740c78279009e10bc001803d034e02a47ee88230cda3ccc2e991e31c0519fe2dd90fb0fd2192a2e9c46b0cda01cc874879f099e12bc7e641a7807a3b44703866f095e02a47ee8823034e133c75e859b21d23b2a217c18f085d119e8a08a40886f12b42cd8369815225148a7404f831e09e4750804f0cd23a92027c18f007a07840c681951e1a013c74c80a91fba208c752818f020a047413c83691bfe12bc0d384cf1d36166c8748e9e809f30cc24e804f08ce1efc20e85cb0bb614047f885a70ae50da68fd836884f306340ca818f04f210be4198eb486d320cc74c422589da089213cc2791d55044608284ed022204c42a442798c7602542358abd087e3afc251870d0ae612142938ac0823b00840c780e91a5100860c78021023a035c704411d804210bc0c78195020a063461e8369187e3ce408e870d249213b42828eaf18c63ae48ad843d1581047606a8c3f187a000c21b4021885e063c01e8195020a06340108f39023a3a7413c8ec501521ddc4c885d324921be48a28ec88ba702a43b98fc7187e30f427685051d5e105421e84411d722b0c5568ec284f301848658ec3096a31cc51e411d987e30f405b83fb04f2174c76284a30e1a09fc8658abb249221c4345830d023a19fa2e9cc3f187a051421bc4371d5d09e661f8c3d04f22b1476281451d5e127402d85051576174c8c04ac589461c348438abfa11615ca010c18f032a3aac0c6818f093200846238c4315772dc45ba84fb0b4d00860c780211576219c562818f157617344338eb5031a063c55d8021007a2afc86c85e90ee220342bb8ebe957f469c10b4021831a063c24c8469096e149c665804915921a2c55d803d15862afc2e685ef0042454c219856f0a5e14c4311822d07ea07dc0dd901b20512b263858b70957f12d47664abb831e3a540c7803d157648345634abb95762afc563c0eb1d452b1675a84411d7d2afe14c90ad1d7d2aee24c80eb1d4610f425b84d70cce0934541c2991f7d29267f88bcc8a4f1b4c368843288a719cc25b84531af910be0c78195085e3aaa21bca450ab2156c288442f831e00f40c68a83085e291428285570ab2156c92484370a4e44fc0f045278e1a149c7658ed1095a166c4a445278cd23134288d017235d10de0c78a830a0a492438686f9031a29142ab842f007a0e3c2568a491d9510be541843d088610ba20dc49d0ab2156c80b841b0a220082217c18f031a291424285570ab2141453b818d0ae2172c2178c391876169a217c50514ee172c2d9849d083a004c7fa818d086a10dc36985270bf22dd421781e11856050c7ff4a83831e00f40c68a83157610f42228443186a30dc74c8ead15823acc0548fdd10462b0c55f8eb09587155c7854abf895a2afc8a74021890a123c7f885ef004216c2560c4a30e1a42245b885730bde12144f18021804210da55dc18f007a2aec8658abd1d6212b44a48abf8b363ada55ec70d234e492255dca83031e)) (q (ReplayFast.packedGroup 6 0x18943ec860d0cce196c308811c8c1b371c5418e2e838f123423d86610c1a222a04cc28106ae03740488407038e0ff41d483a3074e02642fdc04919621c2204cc61b091a11ec203801b0cbe176430985fb12261c241968af5181e09bc04c81f892271b3c580461b891a11ec30b86110cbd071e06e8091081a008c241840906620f441ea83d3018e244c2fa8acd0cb22bf40e382671636186c6dd80ec96373f8430e4afd86560cd4384809101ba0d5c19883d507a2008c1e98483018e244c566826f01b60a2a566c48d08f6197c3088b009227101c32a88898fb2249a140c2810dfe22244918091122e1cb44874911812a3292444c889050203741ea83fd074e23ea444c28101220d6448d86ff122e1cfc48746ff8caa23ea140c091123e0a0448d8735121d0a0604880dd159a247c31d848d08f6101c2fe860906b2244c33189110b4a1a9c2df883d11121bfc1fe82811e311bfe1ba839512061b8437f4acd923e245c39c890e8ee31cdc39e8a1e8c4b008c24183ff83da031a1c4c96f12e21c7c4b5432587be280a140c4070046120c1e883d311fe031c312426b864a3f1212ac6cf04471b9c75d421583e60ee20b1c25512b504d63088222823b259c4b5873312dd03d64d389dd0e6e278206ec48d0cea337c2038cb1080e0abc56681e10cea123423d840d0052120c07a80dd1b820a0408e40dd81ea024406e8281080e371a06ec2af03c2123423d86750cc2197c20384091b8e3d1406e8d4d1636110c307893681eb2b34048826b091a11ec15781e1081a00a4241908d080e1024246847b20663b8433a82af0cb616cc09a917701ea2bf209ac1fd007e101c2048f2d1926323c15783ff01020344710806901523e2c3bb876f0f5e3e543a482151f3a43e409a833f053e0a840b1426b855e2b340f08675091a11ec819838915fe198432d8407055e3ba462c8c5508123b9c0488b1d1c1e1dc41358d2c8ee300d42218770963b101c2048ee701a20b4c696897308864334307897713c20e144d34aff891a11ec57f4b1b891a11ec205865f16021b9c36a4a71891611ec538426b8122122c23d801b004609ac16989730c1e0274538c53d0ad925ce56a8a4714861cdc4df47b7963a287c511873314350e261578acd03c219d4246847b206602442058b1b0cb6175436a838901ce16cc01f8407003600b43db81fd13ea299c68847b78b661edc203847b081a006c0168a6716e2067c5388eaf1cea0d7c17a830f12e529c601f84070812110c5388e728f6f276c0d6830f15fa183c3db8b1d963a291c39f8a4e963b1ce439a8a4295fb27444f0873913b1276e24591c887130e240c689da87130e243f98777172d0e26048867513722bf41ae840707120bd45d88e789637120c23d82af03c21034246802921192c665708a4b0e56290a586c97b0e622622580c953128e1c9c4a54aff881a00a4241908c95c32b84397874114a52bf657e872f0e76295257eca4b0e4a291a570c9cb0e4e270a56bc087115d2b5656a89c70e66270a56ac7410e76293a569c741143d2b3633a8ac4959312cc139417786be05da562c48322612a5e336900293931af4114411d8cbe047433048118162200e4c688c107020df489089748f0b122c01688c1070e27244e3462d8d860c3a134d0d71355092649983771255071e246847b0bb231fa08ec5d51f9d0246204811d038e02441348249152e0324724426994b2036c6ed843f1ba509260488de7038e2b245628f2b01b62b341248d6900761abc20b85b31e0600ec246847b005e006c1438f071005092606d8ac9158a3cac1248cc31acd09265698acd038e2b245628f2b007609248e0866d1ef5092601d86af082a105c3558069095e092414e8269248a20443c28874853b0924128803b0d5e105420b8069095e19b476a875510d23a5c41088250d92210c14e8f9510161dac316885b206a40a2566c1c7008e036c5628f2b241a35a2562c0e1152f02446f34699a3ba1ecc1294091838e04742048091016e1a640738a5901051a660488f2b15a61a640c6900091730034107469981222b4c7959001023a1a646698cd508f6103445c8abb1e7122e634c811d003600b40ca8ac48d332b4c04881c7091611ec34791a9087e456a347c43f217a44920fcc8951172042c4954091838e010408e801b005a10243478a971e5602447798e3b1482033c3bb877314b2355c3d7876b22b609340fc8d5b09da050c005820f05e6043c0938e8081232a5c795868f038e04742048091019e000c52c863b159a3be434c8d32959b102408e81c70122033c52c8a9700063cac34780a5091a11ec8418d5f174a2e8c3a78f330b66199c32f865b0e120a2a048ca97038e010408e848d081a00a424184091c7e2ffc0484a97814a071c08e840708122a5a347c1c7014a047420384090d1e2a5e07380d514b22a5a347c1c700820474246840d0052120c2048ac9159a2ffc71d8091980212ac21f838f0d1e02443a74acd959a2b4e2048f6a959b04740e380030c7610240678a591e56081c6b48699a16e1d3c8ad80530ede1aac124880b0d312b2608e8f748d1f3cac0018e3b0d1e391a3b8c77120190c0e0ab8302958b299c74449db8916276a55ec1fd049a302a08ec0e31bce11a4074811d038e035c02084091ad23dac0318441157a1da4406808b0286150c28b917d1c91) (ReplayFast.packedGroup 6 0xd5a15ac3810546030c04c863b0122103420486590caa26dc4df82b3064a256c10385c3108e1d6c42189bb1f020ad21c0c099048a071c03680dd051501b615180c301320a1c03689bf0566256c058832512ea09942458407005a196484290ed136e26341068fa8864b0244246840d0052120c17590cd12e62b8432c86cf211d01b60618099012201b4192897480db194c4db8655050e101c106806d1dc10c960618655050e43341ab42a381ba101c78c4265938e024412dc9bf0e7226ca07ac0f512e6183c4ec40f58c16182407a40c3880e03740618f18818f2b5c4f040c3818e0244061823d847a29543988a22847b1cf43928a268187026415b80c70122030c523873d1435030e04c809107da0ac406383e5048a037420384090ce6047430a85fd0c12222c11e873d12de278451d8a2f20da11f4344898506aa09948bb82850756030c4c0830c847b031c5118099018e047430485fd01220fa4158834501ba18ec4b08a17142641b436482350d4e169436f86f30b7e264c42382e50eb61f743b191b90a3227fc061853711d604bc451411d86d60242063c09901ba024420380c7023a0bac35e823d04b63aec37383e50c0d096e63e83ed192908f617583e5048a101c1d68709066a0ce463e82a510a9047604c824501ba071c08e8223048a0992111c40704b61c2463e8b8b049a316a08ec099048a071c06e8091080e08f408e822304cb006c011889a823b0374048848d08f61034203802909060fb442240c78d9a123423d840d0052120c06382eb2119031e35886cd0132091406e863b0122101c00d802d018e071c08e853f08d611a409389110e123aec11186e707da2c3473182f51dad096e63d8b89049a315a111cf051a7e093477041c7805e006c2ec8228823b18ec20384830445031e31d84070906099204cc0dd0122031c0e3825b023a0262132c539044736ec4888380823b1b3436e8407023a186c1118f2f080e099211ecc7b07da3242111c23d0c76101c38482850656244413780d381a60a8a08ec90f0e620fc44914099838e031c1f8822304b6071c06380990c760244245847b081a00a4241840915c204740248f7f064a246c51c861913ba3e4420384090da6328c2138a08864b0d243958a31147e1a842d291870b7d0476246847b0cbe0474521422384b6071c04c80910ca22c640e380c70c76101c20586cf07be1b9c73082230da9096e04c89330132071c0488655137e096c15ac9cb0e5a26ca12dc099038e241c34289750cb226dc35680c70c76103420384090d9e3e041ef86e7137639842d285bf103621e47ef89c30d623aec111cd2f1221071e04c80910446096c0e38280830306044e341c781220264111825b15aa071c15a811d14a61c9452742b581ba031c19282238132024415a8906818f026404880c7120e088c15ac91f0e7a243a111c09101ba026406389070ef61b3447f84070d621bfc48b872f056a248c63d82228dff031c37f477b920e1dc648d8743121d0e063668afe82c7270c57089cb242226fa08ec7370e56295432a8a4a818f0264048811d018e256c1c0825b02c50e06048838112e21b3c38485fb865626d21c0c72f0e56259c30b896a818f047404c8091080e0e0406385fb0d9a18366568708818f0374203802309061b3c1cd8709018e31ec14c8be28bf7101c57086070bf626fa303cae10c0e1cac52186551295181e525865512a50e6e1f089b487030264048825b06ae0dae1b5836f949e1d0c511436b8ee202421abc0910503271c0c5c9c303031cd44d9411d813203740488407023a06040c5825b02c603243ec425b891a11ec30b86110cb501b64e380b107021e1403689748317024406e8099023a06040c5860d0ef5062e08e809101ba02640c0847b0036062c12d81e50169096e06e8091091a11ec20684070052120c32a825b1226204212dc091080e3c1412d89bf12b619bc14c8f39019a388212dc40704b6259c14c80c91c41096e0488745056a25820c5cb090916101c0118483005a062c063825b05023c147108ea70532255c46e816b016222ea140c0230906031c016848b0316101c40883ed1d320d7c3ec895684b7101c493892f04923c1414c8e2083030a2c30d893312961d0c49f411d8132037431d8091091a11ec20684070812081c2ec825b023a06043398a630cb644842fa88031e5e09961f68f1883031764132828104b6099c2458023090600b407680c7030221bc1b54281891a11ec017801b050e02d4915822b06de0e6a08ec2650bb2026406e8091005e006c08e8281050e08ac35e847306150a0608e826504b6099c2ec82070c76123423d84830502197c8908357134a200c3038dba934b123423d840d080e00a42418f2f12270fb463d884598fa4232401c97512b626dc42289ba86af101c0118483122203b406389a520de31f464a83ed10050a06132825b04ce012433980ed080e008c24180c71962269208ec26504b6099c2ec848d08f6101c204922b0cb6012433986190c2e03d48bb80ed0046120c063840720de26941c083ed18f9026606e848d091611ec205828106ae02640e3811d07fa429c19a832b07aa0f3c31286f70daa196c339891304ce48ac07649138516183606d84fe823b0a0404c81c7080e0a1477680dd080e3c64140809901ba02441fa81c70512123423d84071406))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b40488407137e09944e389730c823bac12d8907041a25d41c9893284b7030c12d809084cb26cc396873f1396270c17e83b11265087610a802f0036087413283a307a20ebc1d8822a8747085410e826506ea030c4db833f12ea1ab41d183a513850cfe1d5893284cb030c0488265138e0cfc0c543a3936e081c017801b12ea08a480786010fae26ec41e85a50b890cfe13283d1043a122c23d802f003615b435a8b070745099610e8215018601b4048856b136626ac13289bf0e5a1cfc4e582fd13850ad62798fde84cb030c4db86ab040e01b4048826513861ca44e584f30dce3f7c38786bd12e909964db86ab040e00bc00d86170bfa08a44dd81310b4a04142e290d109e90876061806d0122087413286b90e1e26cc37389cb0e5a1ca44df86091385099606182650186271c048860903150876103821501860dd41e483b1075608744e38975120e1aa419f82f911de21e41e883a505690f4606182648793030c499425b8c2e096a1d2c02f0036182430b8c4e8747185c11443998122030c4b9806d072b02c4510439387564332111c40d080e088a10dc091043618241c0ca470e8a288a10dc02f0036086c1148325944602443a28617148d086e10380910756086c0988987123e0414457834514461d1452386150bfa031c51d814b133a444a111c6b30bcd085606188c10122085446987431191085606188c113b601b4048840d08161b3446487450e62233c46b81238092169c17e40c383e6030a090c52f0ad9030e19280c3042a01b4048848b080e006c01681ed03ea40e4091812121520bac48e82231436233c4cb88f102d63acc61b8ea71d761bf452386e7160e292c1abc7291485088e0618325003600b40fa8121069e42a4091806d0122101c1ab822307aa0ff407582a28447030c58380c3042a01b40488407054603ac111435780da024420380e305450c96061821500da0244245847b080e120c4ed8a290ade1aec38786df0dce1bb489881ed03ea0a8c189ca1b119e25fc525899711e2229c1be816b025e16141e44223852208e2061c0c303e6088c00d802d1242088c1898091091611ec206840708160c942b781630a7a1b340fc8c0f0b4d0c961928312844708541d183a105d6024423d840d04461b345b843258122253c39c893e86270854061894685ab00bc00d86b913910a8e7aa86691e9508fe23d801b05a602d2111c94f12961ccc4a34221881a102c2d34215842a088416a806d11950856110806d042a0b54148802f0c12006c30b8fec8443085430b86090c2a1b34017801b0cca088423082230cee039c47d8937150e0c92111c2150d9a08841ac840705450886024847b081a07cc55d4215809208541108091081a102c4a5893f0e521cd44a9894f0d9e169a110c2150122088431283d11296088c49f422185ba0882111c7290e6a254c4da894e844309ac11f8215080e222210ac06d05aa030c10a80e30521085616a806d0cf10376097831281870e9424583a72391026654388fa80db037403682a700da088411180dd0122101c1ab406d81320884111806d0122103420580c3072a222c2ea88150711030e1c080990442088c061806d012208541c4c3890726289c38f8a2287271ca439a8a548713293c5298723143d0856312848b0052134c10a43818132088411180c3009201b406e8091091a122c23d840b073e0e4c1d0888b07020e2431282a506721b5437b89ad1f410e2620382a706af1f644b7896b0e6a258204cc221044601b406e8091080e02641a783fd214e0f5431287d90711026603682210186012404c835707031234245840b066a0f541e786f70da90d5e1ab80c30132194c06e806d04d6101c155888886af0374036826b06ad0c9620384091dce3ba42218d2c8133026412281c701ba01b4135832506af46ac3124325880e0a9c3ec896312aa08347764221818601240368099048a122c23d84070052120c32a865104420d4c5438c5b1f21088e061804900da037420386cd06b2088c32a87090547429c31288888447030c366804904461b6c75d4223818601b4304848d08f6198c06e848b05460e5403a86f6818718ec246847b080e120c061865b0446183c1928dbb12210c96246847b0186196c2ea822300da1b3433080dd081a3aec15183a516e10a8e1ac848d091624a445683fc8447030c069c7b70121030e06180d30303251c048816392961cfc49f40d38186251c03683590d9a0a8c04c80dd080e0acc4938cad0e12429a061c06d01ba024420383a701860d6449490a70c4a1f644b389710e5a2582061c0dd00da0e9c1358099048a196420684090bea187a036c0c30122101c036832501a6058c36781810c1a25ca0c0c0c301a6270c04883250caa0602069c06d064a0a141ba80c3013218ec04884090d9a034c02486550ca619cc30a85fd138e26dc4d389bb046a169411186a70b7e25d44238399075623f43ad87e7131a23048dc8365084e23842c789ae8447101c204833f0d5208347738ee908861ed2069c6cd00da0c9414282a30186026406e863b080e26fc159895b06ae1c24111832b065a034c488435781860992192c0c3126501b6061806d12650886017801b20bd01b606e806d04420a2a15ad19713850886103863b01860e0411089b70b86213441882b50d6e04c4583810509ea26aa15ac2b50186) (ReplayFast.packedGroup 6 0x27444f5853d0a5e228c30b89ff0b2217f4487809d0266285c043834b084e08d48dc8b8d1aa2216c38987e4823b0244391806d08222742061c09107ca047438880c2823b02441b58091023a182410a411d8122085408e8a550bfa28ec517806d081a102c30b8615123e278420889f90d6a20544cf82350d920efc172853d115e0d1c043852f141604cc28d814e823f1ad408f411d81221034204873d04b6047410e88c9047a08547c0906d0c12285c34486f31426185c4c9890f06f60d1411a861513a204a429e88a3010e1fbc4bd811f86aa047c18583a50619087608e8257043909964f28a31082227ea12bc0910e7a102411e821512c2163c4ff861701220854487834504660ac42fe86090c2a285c50989d10252109c29e85ed1146216c3de8256843b0474048873d042a25844758617121e0ac40488215047a103420585fd0c2a285c4e886c9025214f435a88a3102a04bc043899305ca0f0210dc943082224e20c5c8ed08222392094c06d012208544f5860901eb104450940df945610444f9406d81be063403689da818708f44e589c70e4626ca036c12904ca087407a86cd01be0634061806d0122122c23d840d080e00bc00d840b005a1ac40c5821b1d76169c3768189050202d415186170c120b5c8c542a3826a272c39689be8437012409a821a85030a040108db70322363a140ce6d1c96064c6bf418b8252099410e80f50d9a037c0c680c30122122c23d840d080e102c2b789b312f614f409a838311460124085818a8253099407a80df031a006c016812884cb099407a86b705d61b3406f818d091611ec206840b0b4e2c1c2b74129a40604a210ec26501ea037c0c6806d0122122c23d840700361ac412a82eb009232a457a81e1181e15bc335853d0439099606f825b831a276a10ec97f0216229a10ac25b0701048e1328a5081eb030c04880f5050202441b580f582460854048806d0186037c10d80f513961ca44d9421b880e012465489bf0cd6078207ac6e70d9e0634245847b01e90856048840d0e861d0410a826514361b3c3738049066d085606f818d14dd048e06f80c30122048c4e1418b8b4e39b2091c18d091611ec1328a1f0d9e1b9c168804901eb3aec35d856e81bf01b4048848b081a00bc00d840b042a037c09180f503160dac2b582650d9e1b9c10e8a1f05a201242d38ebb11620b54115826104350876048821501be048c07a836b04ca1b9c367856b040e103420583490e861d0450d89eb00921a8c2d388b1044613cc36c421b9fc60a420c5c06d012203d410a80df043a0daa07ac02f0246062c00d80f5056a085430482a3045103d615a80df00da024407a82fd026b0be43a2872f144d03d60c58123040e037c10a80c3012200bc00d833f026a08a410d85f90e7629c451a897f114e245c07a8235067a0e1435480870f690cfe15a848b08f6230c098418b856a08540c582a3835a04c20c5c0910c2e037c1518123042a04d412d821a826b00bc00d81350455048e10a8123031643340db834c8317048c06f821500da02440c5873706de087604883af067d062e09180df042a01b4048821d03160cfe35e8a0104c908761d5894a8317024403680c312e6087410a41238316048c048836b01bd048e0c580df0122048c192c2d115a6286a168c7450e86290a091c09101be062c10a82650d9e15ac091806d081a102c02485a7064a1d0c4c1833f041a1dc44a582d1035e0a5219fc26508f6101c7708377133644e47c243258092024413286cf0dce3aec34e83f112f6287c4b08325121e083415888d4864b01b419283f112c2101c01189b51466077c33b87d8864b24fc168867884cb0994513872b143d09963a1873114a5062e06f806d0122062c13282b505fa0a8c30b890f0e62248a151c06d056a0bf406f8091080e120c17c913105450be6525873114350ad60d8821484cb062c3588215024616cc06f806d0122101c132869718ae1c3c1d88a8684cb1ac4366840d080e102c2d38ebb05fa1bb4586820d1dc20ddc4c987311345062e09180df0122062c4c2833d0d5a099448f820d070217f451d82350b4a1714427875f0f7a0be41f6825284cb0c9406f418b81be02440c5825b012201b42038f550dfa048c10a8265072a24aa132c407041a06c4770425b8e7a1cec50d418b81be024439e873b1436037c048873d0c2e243a091c0df00da02440c5840d080e048c7d9822394261d0c5164123881a102c366822314261d143988a2b024628c20c5c0df0122062c517873d1425062e10a80c300da02441118973031608761ca894a8317024403680df0446085439b8399129d037e036848b08f61034203821d01be179c35c86bf0ad9037e10e80c300da0244206840b136e096c024818b138e26cc13289070c2e270c39489cb0d9e169c49982d1136a19e414a80df09fd099606189b70316271c203825b0092087410a840d081609941d8833f0b4e2a1c62d4265818608540c589c70ad626ac35589b3043a09944ba820d07260ad44e14393880e0874061818b138e08544d9826512ea0834770806d0d621c3c376898d049202c41494265818601b404886bd219a1c3c4e186e70e52272a0c5c0c30122062c061806d080e096c7aa80910dfa087410a82650c2e241a132c265080e3b84866820d12e9099649981b91441096e10e82150186)) (q (ReplayFast.packedGroup 6 0x14bc0f681350c12031a011c0750036008c0b2809d0c2e123407380db0d621b340698ebb0dda1b7c23d80df0c22099c048813503da0d4c18982ab0cbe1c0c14542ab8e32097479140d38062102406c80d301be033c1658165055e0124196832b05d60aac88c889912ce22ec4aa913f02163052134c07501861ac42fd825481bf01d406186b10062006c011840903e607bc04880df0c22182404e813501a6095206fc09103ca07bc0f9807501861ac4018848b0036008c241840901be027406982550b2e0b5408e852f018f03d4063826881bf024403a86b10062122c2418617026a09541958e610b2614bc06f40c38186122c0f991c881bf03d4134874501bd0b5616a843f088a354216ac2db1eb5031e398826480eb01d416081f50fd2151c063807501220b24169c34514a60b5452542c98916103420584830812012416e85a703da165c295832706660ff2160c1230121047608e8a27058223da08ec11d11d615fc473411d8b0a162c4ff40c780ea031a069c935129901d603a811d01a50a8e12f86268307200487d411d85a6060c08e421b881a102c1b7411d823a01d4246847b0906290c1c089c305f20f5419080d901220abc33583fd09ae0e9c32f8cc88307047403a803103060be406f80910e7e03d20c1c0d9055e0cac190811d00ea123423d848301220a8c1fe83a70cbe135c664866b128d047603a86cf023a1b9c10682c906420cac06c82af0436060c4bf834305a626fc1fe81f507520dd445383ef119d0b4e03a83e504470a8c0484183823a083403a81828437047410680751486060e04880d90cd611ec24184d7199219640b1411d81a601d60c1821b0092083403a811d129d086e0c1811d00ea253c0c18075009200c417c821a830701240c1820d0185060e1118031009226dc20881831355088e024803101220dac12a82f90d72088c20889eb0e8627da106c6b904a9060e17c80c282d70124169403182d601240188183041a0b4e19f80c2841b00c44d389d1069a27720c1c9a713a22794398809082d700c44d389d106ae2762018c9d108f600bc00d8023090600b41c282d3041a0f540fa809105f6135c4ec838705da0c8406c898f07fa19bc0f681f3030630f4471816b00610bee02482550d761ac42a4420d870a2744206801b081600b44f282fb0092024439489dd0d9a185c30486b10d361bb41068a67145108364c789d5121200bc00d8977045208341c483a7126d0e26017801b004600b40f9803106fa3b9217dc9e513a20bec4ec438784aa0244358873f13b90e1608e89e085a70b4c49b438193ee27742088a2c86ff109c6a7436f85d61af434d43658d9a1e821abc74501210d363a18090864b26dc3988a3085470c944d989c30e7e26fa09ac2a3026a26ca1a4c9af0afe272a168c2d112450d161a2872d0e4e287a1a2c35714350cfe358825485f71cb404842f98d76095216dc4411ab10b56393873f144d0b46168858511b10b462bc857f027a242a166c0031c3d0b26206840b05d61b0209ec40b081204f429540c3818604744e340c7823a031c52a42c18b02283a0adc55902b50aee02189f4856b123c2d142818076464a12ec66f14f1096e14487ce84af19cc15d423f8d862c1a11ec041082d08762e69096842b177427c41f1896e26520f5c4990f31079e03e8fd6823b1be408e4107806a4032004c7ad020d0006000800882b71a5468e4149807a43d2094c47f218104862558ffa823f472c0ad40f581ea27aa08ec48b08f615cc061811d025202444d98739137e18244db806d0242047c0a44121818604740908974829326ac2088615134d050604381488243030c08e8129012226cc39c89bf0c1226dc35380c7139617f44dd848b08f615b40d8819f0a7a14e47c2889d0c2e269c4c68341120e0dfc440411d8252031c245840b09061024090833306560f541e983cf023a0fd451389a311ee165c35b852b1312283c1bf8fae82430484094835907fa122c23d81b10ae5048609081af047d048604880c7024207ac03682af01b20fec1fb812906b21b344b289cd0d1207c412e83f3028208541ac848b08f600bc00d802305820a4c12185f903ce08a210ac48d08f600bc01186610cb60b042fc824283e3122c24181d783ae14920f5ca4b0e72289a0f3c8c30615050609480c70916120c4a989db03ce050429785931f410506245847b0ad9048603682af01b20fdc09483590d9a122c23d802f004600b416482db03d6276c0f385fd04860cec0908140825302440948735018626cc04881290e6a0e243db8075127d04a606380c31386294c1ea8129069e07c41fe83a113b507c606189c301220b743db41299306030c4e18129070e0852094c0c31386260c09481f111560bec085821583e6234a0f8c0c3138607ae245847b105904a606189c3018e294c1ea848b005a1f443f38129115607ac0f888f5030a234c1b289f1133504a60638a53081204a4097813311ea163c50441298186270c4c181f3059a234a063c0910e22031c1c4411d891a122c19a83cf236d031e04880c7023a1c843918a1a823b291c3968a22818f1854304811d145e1c44036848b0036008c241840913c210444fc85fd0c2e14f42978a231476247c04e80c7141616442bf84271aa1047630480910e46284c30a80910e461c44363848b0036008c2418409023a) (ReplayFast.packedGroup 6 0xa148614135807604d20bcc1791e550d4614e803b23810d363378f568693220c6da40f58076110c25591bf046a03d219fc33f1b490d161a08de2868736546898d8485af2d9416b8b028683487c6e343358aae28442518334867f487c6ce433584aa0bee25182fd05f50b9e1738882864f154491a432585322b2a190c03919190c4e1368eb285930b246ad430d9a0e20cc71742fd8e0e43f217dc15b21410be63868289175606e4019816685df19b46da42ed869e0c1a174c6691c610b9e14c92050ef90b963378e4685bb384c8fd8eea85b71b24365842885ab39a487f8f1685a746cc20b805304ea1d9a168c01722150b2688e8a92858319bc7ac42ab8cde379a13dc99104f615b200dc01b0a290a8600d8a48853f006c3e4413f803604fa141c01b0b9109a600d838a84cb006c375425580361252124c777132219b45f842478cda0e3a11fc1310c3d088e38682219e66456c895866709da306a10dc2852349083621f82ee83f3241483d41c79e1e10fc31780690956100c0cb8e971046208414f89152082202c32286470aee45f42da85b913521bec26f417f8b362b2c50e84ce801b0d7c2a881c121561df43cd87c1001a05fa08dc30f219a046c2838548834712ac8b58882831712ac21f80471f62335c20b82b311bd003600682708303118c80341798cd21bf442f884a82d7202c3b591370116118c7fe41638072208c410882510021dac20b8415011a082c5ed414f832205e20a0c581226d04f6434823b088646fc6df834b0d3104d625584430806212c4348cd717be46fc4118821104a16942dc88432082202c3b5885310b2136c89b8281103a20ec0998d0e824f12ac2218cd717be065c43491bf0b4a1aac41282350ed613841a58280823b11cc28981b5221240ba07dc5430c2a151207accd71ce22f7a06fc061095e00e48e08dbf099a3a5c123824f1046208448a87c11f2a02ec09783cd0ec207f4317913b0c8e191437086a70b6e2074202801109c6410206cc061095e20844128f950ed602f405d915521720a8414f812f0eb1034e17382e90e91031e1ba837106f1030e36183510619016625080590966018c201803701e205cc8298eda80b3016473340b59e2a000c70d40b1875a29d204cc1a30aba03ec87684a50ae50246251902b0e1a0f5a03ac55d245d01b61a383c310d9014e2218b7280630084056402f8da6150200dc01b00d900b601d91d8805300ec5ef4023895e389a00dc0c30046006c2348074803700a4011848b081a00bc00d840b09061b34358803106b2014c048804905ba185c30485a7059207cc1fe802d0b22171c1e980e303ea0a44114811d03f202d472d4091958a008a029c48305060952018c023090600c40b591308063024409a80310d9a031a018c0290122014c17e80b100461be409a84690cce185c304803101a60c94209802d01c60a4404c813d04f23cf2016c01b005a299c0984099805e006c1148291013204f46cd40d3804600a417e809108d200c409a86090c2e243c07a8a130a7a08fc2b588a312f62324085814080a7008c2418fea8053008c24182f68047008c029802901be0242058c2ed0dda02c2014c1f3005102d6103812706a60262014c023005211ec00d80b501c2014c537853901220b4c30c860b01b100a653780d30051048e194833507f900a60298023091a122c23d840d005e006c0148483005a299c29c852d0b22048c0f68a29023a024416980490c32182c16e822917a61954846809918c9048e02982c081bf04d430a812281b319542ff86a481631b343588eba80a702c402980230036058c06f86b104aa036453982af08d62f4a06fc0910162037c0a741638162037c02982fd0301053e0b18946824f10342038fb281bf02c436786e70436008c245847b0cce012430c860b05f2445c04c80df137215bc0f98127027b09244974127831a10247718f39024206bc6cd40b180a61b3c373821b004600bc00d80b10c32182c16b8229051a037e36780c780920882058c053004602c417e83b10a7229ba058c2a90445014e367848d08f61034014848300a60abc06c908c80a7008c246847b0162026c30986190cbe014c3678afe80a7091431d840906420cb404a8cb7172209bc1438053177502c601180df08d6008c29d863b05f202542048cb70d9e1b9c10d81c7018e0364206840b0d7620545c881270a72420c12680991776240c4808891123602c41a0867b1169037e011848b0906037c29a8a330736164a093c63b041a196406c80951722093447d40df8c761b3c373821b003600b409380df041a196404a8c15127224ac087889481bf1b3c31d848d08f61034014848301be025484640df8d9e1b9c10d80df01321954016801b024e123420680290906423c38683210656036460a80911e720ff417a83ed12e9037e36786e70436071c31d848d08f610340148483018e4232069c46b0045031e04a8c60804709a403a86b10d9a034c75d86ed081200c401180df14b2031c16a813d026a07b408e852f14dd04f6018840905aa296406f80750c2e18242fe813d03da0474297818b04ca161407a413d827a07dc29b811c827b07a409e82ab114627fc4c98a17121e289c043834b0d9604cc0a782e5079608d428d42ab8812166c16883490e6222cc5078a3f010e0dfa063c0750062122c24183b50b2e))) (q (q (ReplayFast.packedGroup 6 0x100c41188211f2a202c05d858722f904d62cd8f1480b3036c0938051006e069485a800d034619bc7488d691e0601647ac4053a3121e0a028c0db016e00dc0d2855d02d21294093805300a204d40bc812700a601446b28207074a3d5209ac00d1a2e04d4734405180a639bc0938cc31e1a01445c28b83038e34d2029c127006e06942ae8169094a00340a8805302ce05e678b856f09da457c3ff91270219059e6b28037034a1574252856f09da0e04357915e80a712ac72e8e771a2e39a402982d321dd05460b38f0f02a1059e3368151806e06942ae84ab00d213344108f95017606ec0c2801708da061c2528573073a0a32093c037034a1574522411d8c764434131410d9f2a202c09b405980d2100c1c440519cde05e201bc0e100a23a8c070826d006e0434028863b098a0b3478c4037821a014401b811d024e452c02c412780d241ec7ca88211e1e212a01bc0511e3207e408e803701e204340288173190a3224787813c823b036c0288d3c821b09b408e81af01b60144252800d040e20dc85a80c91a7639a478b8e1d006e04340938f2523b613b48af825d02a10476028811d01c23c340d9816700a2032470f416781e2036c02881671a763b7478b81fd021a418c3e18f2482cf01a407881af01b60144201870d1756432c144803304a23c5476d81fd20b6059a128c06901e2100c83d877d1f2a2084128810d03fe3b5a0d9c05101c200340d98313019237b2189c051001a39a478690cb05f2449c733411d823a07e214ec8c51c39094669a83850201047606d805101c20dd469e811d1dbd07e6006805101c239aa0d9c0e11cc504d6103800d0365014613684ab00a219b426688250ed60abc00681f90626018c0648251006e023409a83871c0104d633688690d920a745e8813484a30944725431383f2014431d80db055e131468f8003198633da0fcc0510cda00340fc827704a203240d18df083f312ac02881af01b6129400684030cda13344118801122a208431783271fb20c5c2a586f90aea26b468a84ed22be3522028c05103f2103c18981af072607e602880db03f2349c75980f50cde3b420fcc0c9075206bc85a805103f200dc1d68dfd049a46fc3378e0a875b482c1d28e928713058c1c443a980a2036c69443938b32414432c80b281970644065405184da06bc1d490b51eaa0e4c0d783a9216a032407880511c890ea606483a8875719bc78143a9872603c406d83a91c2a010c55e8d0687530e4c078840300d2220c028877d03fe3bb21d0c66f01e90e4e0d780db001a0e4c10390b50192345c0d9c1b31ced0e4e06481f981b60034255839303f21dac6fd88250cde13321c9c0db001a0e4c72b83a51a190e4e9058d1884ef00dc031862f0956100c76a866d064e208c410882510d246d42a885550aa6245440580d30ed61b242d28fd9226e022c3538834823b00dc03180f1080607f455e87511e1a1d4c1af827702390c9e33691fc84c733fc1908e2c83ff010c87241f99bd6014c67a41c9856645520b9c0690956100c0b94137a1f23e742bb917d079a08ec09b81c907d61e920dac4ab080648e481687fe83670e946fb41518ffe202c922803b00c620243b6808d046a45c4255913702661abc338411d832203c40fe835f0e9a1e74680410d81e200ec0659127038246cc086887e81f31df44068150819701a40fc4051808a01a420188830efa1dfc4008011101e457c20b81fd03fe1a442bb400d884a003421e81b5094a0144163850902ba299c2a180fd01f10036131800d01c2047406584a5064e06cc0bccf0d0c5e05e2193c0c905ab11cc252818b839e2ec41d68398823b032c00683a1020a038475082d500a2032400683a101c2387403184ab080600ec7cf8f25038245e489385f322ce1df48d984170696299c3558dab2235032e06d80e11a7a0036131800d019619b476a8823122a062a065c095023a003406583a1019238b45fa902f0b66174c04082af1c260de412687690f56084413ac2f3039d047666180cb074209d47aa815d023909d600680cb0742482c4418eeb1f2a2d4c4108efb07263c020c5c4ab080618bc820854b0a12273a006c40309560e84065800d01b6032467b8d0519fe19b45a984cd064e340a006ccc301960a641d0847301b6352c6938b531ac2003479e81cf075a2ec2065c10504ea0e84128818b019639141d2c03b0d5e220c8d984170efe1aac3b5880f20764552128c03b00c612ac3368ed5237e2f7c66b8821104a0944355880b0ed644dc26c917084eb036c25281b50742032c255840304ea34143368197104624548208fd90a960e8e37c857284eb0e846618d6483170e840658047221a062c7d5824d111e46fc3b487670ed619bc40088252366040413a8e468317036c88683a1019604145ca8b99031634121d0c1b500a242d45d58099094a03241ccc2c7072b06644b69132872719bc264438b8cde35a21c4c2d302010e1e6618e9885cf308c88242d380761abc169418b91060b9c0fe80470efa1dfc31886330316200440785bd082a205c8be43858b363caa1c0d20b1dd50b9617280f486ff19bc71843799c3a34140298e1286e333ec0018d3486df33fc8868cf886d7158412a413d8076018c22184ab099a3a5c66b8bdf027a208413a911e81eb00ec43491bf049a03d21acc4431a990cd6260833486af) (ReplayFast.packedGroup 6 0x99c1a4877f1f2a203c410842d032e17a43338838826f18ec2078344825b0e9467840f9801a03e406a8db50c7600341a083a11bcd043631b836a821318d486c40f9819e07e2046c8a521f101de6b28f29041a3d5202cc4a30a122f841cc4011801a01dc6d3801100b201dc128812d011a04240e384a3058e432c2bc803900c6110c00684031b7a361417a81630202065c39c8745021a13b43829139031a365407880f90fea105a07cc40303fe03e2086c44323661ffc402810d0f1603c40c88118811b0034084808d1bc504b603b812d001a0d02096c1b304a201dc221800d17862f1c6f189df01bd042600680d51ae9004603b82510366098c008800d1bbd0236008803908861f143ff8f95101643e409b81b502e205ca008c03900c6110c2558403224e105c0088f951016034c0a08f9d21f23a3c08081c503861b2411d88250ed602344d4824f063d00462218039224e105c8d986ab00c6100c3b38821248e0234080824f041603e4008812d021213743ab426380ee00341318dc304f6487c6ee427b801a01dc5e08bbf0366094422180df0cd23782131c077001a0d0403b81b304a200e4031844300b20abc0f0800d0956098c13d828d0b3619a42658dc5104248847ca907b1b250a366e48bcb21e646bc9108d870bb6172c6cb8ff101e2439c34f427b8072018c221800d0956100c434884b0d922084069814101be2d942318dc482833e54405814121f109de38b910f0ab609520d9c05901aa01dc0d942638886003425586671096379c6e38ddf1042166c4058c81226e050c282851701f5032e07880ca84a301dc13b81f882d308848d740f5887e12ac3b7877310161dac7e38e8f1fe6491c8d8823d046a0d2c2d286ab09c101de03b843f08e20162068d2511ac501de03b80f500b20abc0f080d102d108862e5818f83622aea068c443006a034207aceed00ef094490f822100b201dc0c780f48443094490f822100b101d60cf80750c5a2a2a128c07700b2098c13d8059031e118c128427b80b201dc13182771a9a063e034803f0956100c05489490ede3e5440580d321f215dc8be86c90b02458409b818f183109de073805884c710f4221822104a3127415781e1007e46bc28285db0b9600bc7f88a450ada0634053877713221be42d980e71aca0c443254221888603d60738d4c80ef016403b80d501e905ae2cd8f5082a339ec7a984b11d6d03d690f8e2e80ef01dc06a805880ef01dc02c82af03c200fc073915901ea03441748e2c81a3018c25591af0a0a118c2ed85cb005e3fc4522818d20621dbc0b5877280ef0164221807702a2034490f8d4c82a3039c90f8cfe80ef110c02c807702a2016406884431ad219a46b2415181ce03d66368d0480ef110c02c80d5055e07840738cff1a0a2de424e91af0a0a29042d985db0b961ddc7f8827a80b301dc0a880771dbe016427b805900ee03d421f822104a23cac64382c51c3e0cd47934223887e088a128c43f0956363479540f580b210fc4248077081e131427b829c80ef01dc07a800d1b4d03d607a80770cde071e0068de681eb016421f8c2900ee03d40e381f9801a33c20e3c059032e20847ca888300ee033c0d9c00d1ae9068e85b87730ed61dbc405843f22b61d3c35584ab0082091c81d8ff280ef01dc0d1805880ef01dc2558059087e0104362838b071d01de02c807703470eac79940778956016421f8041048e29043bb876f071e13dc3a787af1016199c337807700b213dc255843f04421c3479f915b008205942d984ed08d6061c2a18517085610a400585e90c42091410782f5019e37ea03bc4c50006391a02cc05900ee05460068db480ef016403b921f02a23ca20c2c57b0f0d01de78c805983460b040d18059030a1b145208fdd104612ac26781a51ea235342358a410ee635043b78f950eee27142018165019e0c3403480bd21f20a6c0dd81991cf201dc15f81b31eb101de6558caf1a9a091412582d116da3ad401080f100ed06ce1f283ed03ee06c479741a58b363d620d1c059030a29043bb89910d8a20cc0d1921f1ac9068e5d08b9f093a19b428291af0b66176c2e580f70c9506160c28eec830f1f7c251817b019e0e620c2c059030a487c77f4185824e05a64198d3080b301640068dc680b305a402c41798ab215b20b4c00d068a0c844198cf080b300346ce90f310660cfc910805882cf16cc1514151990e118c24e8505083a00cc8d785cb0bb616cc0178ff1148a15b40c686f9014e1ddc4c88f0f0c95049e2558443006a091a03bc07723ba195a08ec4a30e1a06c4844865a80b300346758d791b12110c13b40518b36013a01bc4ab04e5003607080db006e003421f8358806f354c006402992323f62006c0c9001a014470f400d81b6129401b81a5001a42d4028855d095603242b986f900523912006c037001a1574252809f098a10940648167098609540d2855d094a11942b9864f137a43b2006c12701920032014c66d1dea1332006c051006e06942ae84a5001a0164811811d0cda00a208ece2d06f201148104029895604741b780291c1d01666fb8cf5064237aa028c03700a2016479581511e4e059e0d2855d094a26b48ed90cb03a61c040c383db06da165429881f682a3049c02c80b7006e1574252809f098a10942bc859b09860954314815102023c620a8c0690956)) (q (ReplayFast.packedGroup 6 0x6a416f82ad0fda06b4281856e843746941708287043641e4076421ba34a0a1c170821b1e560bec17085d9234a0a1c17482ff01d9086e2ec84a30cb6443c24791a505c20a1c174821b01da0bfc181830d062625041f68310862719bc177431196b62d743918b4e861b3c840028f2285f70bec7b542ef9ebe0bbc7a543039e72001479b42ff88b6013413390bf14d90bf6251848f0ab615648de865a85f700146ed8e3f21623d32177cdd9216238f2174c47918e9073628f82e8836f07340db42e98982270209fc017027d05ce255817285cb128c17e41098ba20422171c45715810b6e251908c85a7128c3d3404380923e42004c043001106de0db838c859b115c56142c5867a0b8a15bc44f08350a8e0b98f5b096a38ca146c165066e152213dc2050451098e0268f351fd10566098835502b24542128cf1b0b363c72127cb1115f21c94587413f89d204fa11fcead03263cb211ecdcd0b36372a09fc13f0a5508ee49888f90562249211ac07308b23fa2112cd970042394a111d0c721ee0cea10cca8515021ca453e420d95e22ba41bb8af884172a645558a9d155104d609a8f2a80f701ec830420393d22dac5b4872b169d07fe0ff837303fe0c8c1e788a9077507fe1dc83b7069e22a20fcc3e11cc1071e0fe829920d107162d9897c8387467447441b580f242420d9ca3d21260e3c3b782b308a9068e1f6859b1449065e7ff810f0421064643e876e830b3b048578e8082a30bd40ca815082e712b42578e3482e31c3410f416b80422a8c6f74141833e05020a8c8b9023105062ae905681171544045412d89460c3c36187070ae9049e0dd835d1f4d041e1448cbc80c700e403140f98042064c72640f5807a2b92069c4a30e1a04b4112865a81170d7c5764063849a21d47cd80630efd01de27784f11039018e004808880a7014c43a40118762496a006c1ad02ba016c24e851301fa1c541b2901900361792002c01119c6003407c8077000a049c01a80630886004410384ab08061dbc3b98fdd10161dac41191371d1e281404584cb069608d409982530f661d6c7ed85eb0d0618ac0c2851c800b03e403b8005147a03e401a80630886004410384ab08061dbc3b98fdd1f2a202c069876b10463e7416d8a05099a0acc0834005800a01dc22184ab001a3f7441184cd01ea38b406a84c5069a0a7207ac01101f201dc0028035001a110c2558fdd1046132c3b7880b226e145c2668e8f00c61dcc3b58a050116199c07a8133069608d412285e9040e050415782530f761d740a681050bb208fc0d44141802203e403b8005006a003422184ab1fba208c265876f101644dc28b84cd1d1e018c3b9876b140a022c33380f502660d2c11a82450bd20b6c20180d3040e05440a08105029a1e343c9878f0bb21f7441e87b9146e188430f83bd0b86094c27a85390dba0ff415b8b4c82a30dfc70b414180ee110c255876f101644dc28b9013094603e47ee8823099613343338e8f00c61dcc3b58a05048a17a401a8005002205ac2ec86210c3e14e489c815081eb03d47169013238d03d6386821a801b01dc51e80f8800b03e4002814500ee049c2558443001a208c78784cc801b41f407c400580ee110c07c80f5016e020c07a80b7000a003443d40f580ee110c07c8471028201dc07c9009088603e4008820709561da44068ff3248e44dc7478133069608d40b88f0d01ea094c82688bd0f7505c607c8011040e068a0a0c14101f20354825414181f2088c03b84c500060b9414e4077800a353407c84f700ed04de02b90a480ef03e421f80050956050403b81451ac901de02084c5026e01da0a0c43f000a03e400884ab0946050413e90b71e6625643b986671f8e08f42d9865f0c7602545d08d690b360bec6b14141800a34f407c800507163cca09bc24706e101de0018d04800b039c0088267000a06b456d403784ce05940ad82d1247d001600284770021001607c801100ee05c40028c871cc631f409b40058282001401b80f882e3050427b80f88283050403b80f90022033c5f28df117c600840ca81711c41050603b80050c7603e400884ab098a10fc0208003048e321c6f68bdd026f00840ca81711e1901de07c80770d1e04dc78c413d82ca04840ad4137827a01da090c1b107ea07da03bc077087e05ca03bc00501f212ac54b80771cc63c3c8cf4077895603e40028a971e1e0482002c005026e03e41578081106601da002c83302823d540a08f1902e601a405b80110bb2099c07c84ab0fb2400443a877d1fba1f040549111000a39e4138835706ba3cbc55781931d6905ce0678e2e82e30b3c0adc267009a11ac0b28ce522a201c41fc82ff0605050607c84f70282033c70f414181f23ccc33780cf1c9104f680080f8826f080c008412d89460862080d1bd050a2b62046c57d0af6023207cc01102020abc07c800d1bc62f1c5e1820719c6039c6e38cf101aa35d44ef813c820303e40068de305de36d400884ab098a338c6e3843f0006065c6ba882100d2202c215851702022b7c1a88cf0820313b4284915d1b0903e60088207001a18ec04a80f917862f245e38d750bb2128c09682af04fa19d410190330cba33c46f38443026e371c01d80d90202166c0ad8dde826f1404839412d802218ec103800d1b6a04dc6e3843f025a003400881371b8e10fc2ec80690956) (ReplayFast.packedGroup 6 0xa36419827f051a0a8c6798da9049a00e40028dd30cda29342d987b0854709fc0028f6b051a09fc33682a31a6629043bb899118922932151c44d0cda28f43bb8991093a1414526802f0b66192c67386f9056e15b2146c27f051a00149138dd2851b09fc7bc8005095a489c6ab80351a8a091a143c291161509ee13d8d8084ff09b413f412b828604aa13fcce3106646bc2d98d5f1bb63be413ec24d12f909ee0fd8df484eb44046d04229854609ca0fdc4b504e504fe015813e836f0c9c2768ae283530134133823482c718bc7ec8299193627f2098c2b7243612fc28541199de23cdc17a8e7e81df487c03a40d38076111466b40939052330203ac0931ede128c049807501de03243fb80d5023236c460e8dc31b0619bc069913909da457208cc07501de1fdc3fe846501aa024c79d855d033e3c9c33783ed09463a340ca8a9502fa2502077c09300ea03bc0648dde81df024c03a80ef1e76046433783ed000a3d4485b8777138a0af414b8ecd1eca064c03c84bf07fe41bc54a411981aa3c9a077c09300ea3d4402081b101521dcc7e380ef019e358a077c70d088a08a48d940d3819211140678cee812701d404980d31e9603bc08c8ef7026203246ec41319e720fb46688ccd0142033c6ae824d210628f47af877700f212fc4e282b9052e115c577906f152217bc84485210252423a08cc09301a603bc79c83ed1e9601d409881191d0d04c67a580c91bb2010479c87f71d8e064c1af82750841046692e80c91bb23ce40ca83ed0192376402080ad0eee1fcc2518f390bb2046445f84ed063244e437c87791d8d04662518cd1199a028421e84411ebe12fc5778a910bde148484782690cba123c32785070ad903be0698cd1199a0472069c09300ea034c33784ad0b3603bc098866f095a166c0648dbd07da47bc0649183000a209c6e889c500f212fc15e829707fe2d3a077c66f0192371c26788231fba28f40678d4c81a7024c33784ad0b3601d406480d308ce09ea069c0750192024c33784ad0b3618ec04a80ef09461c340d881311b4e2f2406940ef819232c47768dc7050a133c4118fdd036e444473c409380ea024c06a8f22812701d4256859b012604640778161206d049e18b8d948233035403a40ef819236d2069c2fd0ae5024e06a8f1880eb01d47b780d300ea03bc6668f231c7a024c25a8ef701b6041c6ae8f3900c209341f68c0280ef01dc08c410394823eec56540d380ea03bc6668f4b1e4638f46ec8093008212d477b8a410ede3e540698f3914821dbc7ca87770ea607f414c87d504e202fc0938ec681a712d40208299110e42ac31480d31d8d01d6077863b012a024c03a810301b63d447938efd1c86358c3378047088a485a083c1af094e1c3414481a8820712b42cd80750c76025404980ef01b6058c33781031c5e38546838047088a09342688cd709da16cc12d81a31c4d040e06d8163035e07ec13e81070cde166c02c81031a32351c17a83ed168a0bb45a741078c760254144850f020e27bc08186370c6a2e8419b427d8cde036c25690991a9907ee256859b1dda34c42228061141a2a4a0b1c59b1e32387c76f8d3d1f6a06ec0e081031a263a8a03ac63b012a024c077807502c507d643190b681e70bd40ca8a410ee635043b78f931f2a1ddc3d7804701e2044c08c80f30822084415d81fb0895058e31d80951e4e3bf46ef8cdd1c8619bc5208777138a04741928f3a80eb18ec04a809301de01d208ec1b10e1a128c609811c80eb12b42cd81f502c612b42cd80750cde069c13d8dbd053205fa13dc0051ba22f241354075895a166c78c8db502c234f413d8f0d216e1dbc0c38f931cd642740ca82f500ea3a8a13dc0051e42322c135c63b012a0812114c2d309da20ba102c1b105c507d676f8da71dda38543378041009d058e70f8d750cde119a081c4ad0b361004222806123060b240b18e6a81df03840778dd901de040c6e38ddf0b3630746ba81f501ce33c20fac401088a3ed48c18061037607040b18342820703bc60e82af03c2024c6ce8da30b36039c5d48bad1ad60abc675803b088a03648c140ef855e078404980ef02063bdc0738f6f1c7a07d415781e10126081210dc2f11479081679c80410946357451e80590ede1dcc7438f951a820bd40ca8873119a3b1c0dd913910c2451a081cf4b01df03bc7e4810301ce358a081c1f5055e0784049859b1f9233a40738d071a8e016468c82f5032a42bc03a8d2881df3d440fa82af03c2024c07384a31a9a38bc7768f2f007229043b787731f2a350446681030376016489c91471cf213b407782f5032a04620fac4a30e1a06c413f81a9905615ca098d24d099d040e7a88e2f1a9a45e475a40939e6207d4049804d04ce3dd400282351ed5026e53f8aeb06fa2bca049c1f504ce024c0d68adb03e9024e10d870d0e0207d40d48a330262081404d8093040605f40f981ed02460b645ea849106660134146810324a90816098821b0e1a07d402681a914661764536861f08b6080c1358a2904f617d2101c9e9040608143a1873116dd081610189e916ba1ca45ac413184361c340fa813104ce1b340fa804d0436176413e82290c9e009c102908f046a130a13ec26708d6098a0fac0ed035309f410d85d904c206a4883865d050e28a40d6805703ea03f2143c27d0bb21c34251826106c2)))) (q (q (q (ReplayFast.packedGroup 6 0x33c6728a9f1c42069c770402982ca00440028023023a19bc04083ed0dfa00a4103804d19ca0b2400f83e7006e299c05590031ce61ddc223814913221fcc409862b0c960e4440d86ad0b8900de11f813705b100a608e86fd07da004400280230cde0a540258afb03e600a43ef82d914fd008e0088023006e04748fd8d6f0dfa0fb433780051ae206a4014804a806f059408e866f000a00dc6dc807321d2339454f8295161500de0b2811d0cde0fb437e803700e600a4672804a806f047437e83ed095e11ac0b2866f006e032c0258ce500be014a025c295162a2bec1a98fb703e6026a01bc11d000a19bc11e8286804747ec08e866f000a42dc7ee882305da00dc71190e9153e008c2674037849242da008cf2301b60042015c5bb05c5004600880cf1c7900a622c81650fd2472c067804a8023047401490e90022375c7a48f6d00563a1438c80371d8a0084184909c806f43a47b684b508b2059488887770ede27147ca8fc305a100ae6eb804121d23db40af82e0802300a408e802b0162376433590e902ca06c4034801103f23a0c73a8e4d096a100485b82e30aa23c243b740118cd6004401b406988b205943f481b121d201cc2ae91cb059e03fc0b186f924921f4c23c895d00d207ec7a3406982ce0b8a025c55d033e03fc22c82ad03a207b457d80af04fe0a5201bc185061900ae014803703560b2c0b28969009611645338bb10a12463407e87e90056169c10b86110c0a16c201bc15f009643a405b816505920e52014c311012e042c01b80b11b96047401486f9249213b46e58dc1177a2eec03481bb03ba43e40ad877d03063682034c46b2492141c0d889ad08f2155c0b281210a4a164c09e825f0a5e2342014c1b11b0219ac0b2806903ee06ec01490f8821702c404b811d0cd600dc0d881630df226b49248479021607e4743410b82ca074c0ce9143222214b43bb89c505a102c60588dd88197074c15640b1823a19ac79c86fd02c5025e08e866b006e15e40b28081020a025c0588a5f16161e5c0a54097809604743358f3907da025c1638bb1039e11e450a86bd0e1e1b9c1da8d4303ba279c1018afb157214cc0ac403782a600dc6eb8e85007a22147ae406980d20e9c5148a5f14fe042c575406994d22c54552810b073e2d1a01bc15302ca047401b80cb0df21bf479c81b1249213b40be81f91b2237046ea8dcb080201140e08069103e43e431f894483f319ac88880210eee2a6c4e2873d159d05f67418d811cea39f4726840121e201a431f881e8197032c0d8827b002236446ea81c10aa212d414640118cd6008454d8aa514fe0e9c0088a9503f21cc455340cb9e7205f41148d911baa032c6e542298cd6058a0bece831b020b4c7264037823a054c335817d0df21bf479c80371b822b247a04037a39609ec01b819f0ae213b405b81652222456c3bb876f087a27147ca82d1037643e4114417d823a19ac0be91cb02c600de5de8dcb08d600dc13a427b816e09ec741417d823a054c0be8f3906260c6c6e043139e7204741f6866b07ce054c0be8313032a372c03480528627360473e8069155a06ec23582ac82fb067c3358a9b02fa2a9439e8723152a2a9c0f6885117a905f60cf866b02fa3ce41678e61154e1cc454a81ed072e2f520bec19f0cd60fb454a81ed02fa2f520a9c04b02ca054a188cdd71e9242c47ae430d9b0239d43df8e5885ff0a3c1d9411d9eea047487482fe86070fe41fa833a857712bc139419d833a44b41ae82ba823b036c08e4187800a3742096c4af1c8504760b2830300e611646728de702ca1fa417e81870c763dd404a811d019e3cfc7248f791e063a4485782f5032a3b4c2ae819f025a2a3454484c715150c1e7178f511cf242bc75a43039eea0bfe0028f6a85fb027479542fb800a36ba178c6d108710b8e8c890b685b33cb40ca8e7284fb09cc714409d813a09f47ac42d3a32a1dbc75442598076483a112c2b1169d02767bd8f751ef2027411282590cda12b400184011a1200ec222862f064e13345ef8551104613b470589150f0109661128f751a1635a2112c0db013b02740018e48830b0134164409d9eea02741768d0b19e502761128f751ef202740268005095a059492782590082091c21e82d305920612169c1650fd2472c01b409d844a3dd47bc809d02ca096479f804d000a0104054876f232a0b24760409d844a3dd47bc84ad01390b460cf914703ee275c168409d82ca027412cc04d000a0b246e9409d82ca067c2ae80ff239601340208247087a1fa415681bb03a22ab412c805f01390ab60b2819f228e3e9c2408c0905a108967ba8f7900062f4c16982f103620dd4040866d095a0594171828f14fe297c55b81ed15f60ab416c8224855b0d1c0828bb1029607e43ae82ad162d02c65d8850901610bc614a8f3f0cda0b8c55b896d03ca07b4899830714fe2bec1c18aea85c7070476942d38cda12b417182d31b520bb602091e285c70a3c0dd8fa710a22c5c2c28b0a85c33b140e084b5015244f43b787531f2a47b44d042d98aa20a32169c0470b760a645f688a08593099c38d42bba0ce39f215cc86510ba002c64b428da08a0a643be80be84ff096411a427d84fa0a3413f80051ed109f602a8833051a37941469227235e16cc6b3827d1e010ab63fd83c4851b09b414642a386d2208c003c0072081) (ReplayFast.packedGroup 6 0x10d490f8f3d1bc601cc3b787731f2a1dac72280610f96020405d8297098e06ec01790b922aa405c15b8143048a15b40c0854900f6099421886dd04860a4c1f983f705bd020679e807da03a437402d8a4d0bb60c3c2268505086a12740179017056e29142b686ed052607cc1064073a06229040ca8e5c80bf019c02f4071805e2aec80c85a880cf06c428290dd089a2934033821e80bf487c24e8de3089e085480e8293147a1dbc7ca8505149a00bc2ed82b7061e2914910805f03de15243048b0515d6043c52f406b8b9e177c282849f005e31dc86f4067805e406400985a90e15017e7278e8b22f237da027c4c50cce19a417e404d800a3552025c6d12091007622784bd2346148c293807d003a077489a8222803b12f48d185230912004c00e898b21d5011e22b8526805301d47ac40239066004606780db0052008c0238f1100223c4c70b86671b5a01cc0b290e919ca04d40d38ed6808f00a401180051e2500a606d8023005202bc03580111e560124333816508d6012c86587e9000a081470c8ed904a236bc023804e809711ac142804a8053008c00880af009a01ac014830102ca019c2358d6d0946199c6cc8059008e35ec0b28bdf09da044489c818d00be362a014c06b009a008c00880410cce00a2026c0231b6a01ac01180af087e0594038804d05923c82038c0111e56199c02c807121d2387c020804f0b363c9a038c041087e10f47958f0d0022199c0408ed91c32399402780f304a2032c74d406b80463c8a033c04d00e1017e00284cd1b5e208487489a11b6100a691d8e1e804700a4011805f000a06a47a2405f9e9600a606780290046017c0d4810a80bf008c0268267046a00a406d8d730046372c25980af0136376a014c0cf00460134014805f04ce08d40028e3880cb12b4096405f8052008c008866704ce013414c8041247602a421e876f1f2a45bc02f8fe88053008c02680110cce047416481ef015e128c01485d91eea025c79c82850e1a2afa025c2670bb2098a011c0230096036c6e3404b819e008c71780230022012c3ec8667095e02bc7e58eed1eb2133c081859b1e5e432c7a8404b9e96008e05f80cf0046036c0678d750022033c06d8dd90cce012414c80af01b6379c87480db17920c046ef817f040a36f2011c0230022199c04080af00d6012c70a804101521dbc7ca8777138a12bc14c91d110ea0af48f38c6b1e06019c03283e91881012e0088023017e199c08d90e90095046e0118a410eee1d4c0fe876f1f2a271400880bf08b60a9c3338a83034e0a641229163057a09c44b481bb21d20f9406d84810362046c1458a9f06ee2b72011c0cf015e3dd477b80110cce07f403580411c7a333c01180a90532092c3bb876f020627143a98f951e720af482782712412432c1f486330eca3dbc3f590ab121902fe05f80b11e9602fe05f810b017e036c6ec40bf819e036c0088667017e0bbc00280af21963bc40b9800508ce3dac2cd8f64817f004408e80bf0cf1047606d82ee823316ec50c410b81b6061a025ce430096392207ec59b232a3b4a05fc041000a11ac71c805909460044333804f01521dcc6a087770fe6001479b8f6b023239fc1f6859b032a0e447b286f90196490c8fc8ebe816300147a240af8cf2004204dc0110bb2099c333816508d6098c672828500be014c1f68f3880530a6471e4023804642da008c02920f20042014c029002204748748074812f0fb40fa406f90c602aa014c02900d200a4791403f807a06548f54029802241e4008811d00ea00a406780051c72001433780db2196374479b8f4507da0a640fa402981b6033c177401190660042011c0290eed004606d8011004600fc78b829d000a3c7c6d98041023a43a4792859b04ba013a01fc02300de00fa038c2c905f501be0088165009a0b24034c0051e4100fe0118f19004636d48fd8011023a008c70f80410cd2013c00286690b363c9c8748ed90b7618f417186fd03623c32014c9c523a1008e0118029009a059400882c9000a3d9a014c0230022047433780291b8a3bac0028f4321d2012c7a740298046378c01191fb002204743378041005243a401f82dd1c82012e256859b08cd00fe87480410cde013c2cd8f76805311ac002866f1c6e3bbc2578a41034e1ddc3b7859b0ea63e547b1802906ea06c4777828f03fa0a6443a827114fe221c05f80650dca231a014cf3d052a032c1f68ebd15f6064c0f98a7e8047008c0148dc6806f2c4c3a1873504722bec1548b14805300440028023023a05940148037009a0b247a24037806e43a4067803e806f00140678e288053059405b84af006e01341648028806f19bc01b90e91ea23bb42cd81a6807f383c715803f086d00de25780b70053001413e40238052008c008811d02ca00dc0398ce521d2369c60e866f1bbe166c2678823122a200433f403788d60594014802300220474337803719ca099c038806f213600145db830302b604f40ee83dd07c208f459c822515a100de0148011023a47ec33780051ae227b46cf4029823a00440208437216e1dcc7e387771322008c3378165005201cc8748ce50cfe3bf2014c11d0022010421b90b70ee63f1c3bb8991000a47ec011866f005238d45f48beb0cfe384409e81dd02b500a615d80108047008c6e38011000a008c08e866f02ca00a4796807321d2)) (q (ReplayFast.packedGroup 6 0x20c00d803b088a06bc85a8081012613345ef8823104e208441287ab138a3e543b5809b1bd2002a040c083035e42d4007801b0076111404984cd17be208c410882509da1eac7ca876b0102026e43b8e14812711143378e4924163c0a047c0830c76025402fc4a3013e12f42ab82550c6a04340d782b51422017a041c00f003601e6157887a801f0324007807900de006c60e870d007611141558a6480f303240378079001e307203cc06f1b7a006c25f80790106081c5e18bc70076111431d840101a62f7c26686ab104e20844e2808f1b0a13bc0078ddf1bce0fb415e82970fc606d4093408f888a006c04184cd104e271401d8bdf09da01bc6de80791052379c1f682bd052e402c0f381e503b207a4173408380de0aac00d407980de36f403c801b088a369c12682ab1bce068c5bf400b849a356c15f808f0016083c0878def07da37ea040c24d1ab604ac047406f8036001403780811c7212bc041408180de001401d8445147a020479b870d03624522040c01b00de001426280810336020e2f0866f1ed50206222801b22b613b400280930946028403784c10aae1e647b5858304aa07cc33783ed0086193c57d406f803601bc222803b147a1dbc7ca87730ed6020c040806501361782040cbfb0c760254166406f8036003c222915b09da28f43b7922d0b6601e425f84a3024a44e405885e1095a3cec766819301020fb4037829708ae41bc1ff8a8e816318ec04a8829001e12fc05084010cce19bc7bc80811da62bbc18a85ef0c52423a04dc66f1c91020e91d81c90f95013e02780e10106013c00d800d19e213140a2809b1ac902be0c98d288137103c33a80751ad1020e00d81e100fa0132027c01b1a7900b605781da80370034207801b010602c404d8f2b098a000c01d8445016a02ec02780d317be13342dd84ed1046208448a8f95017e01843aa8259005a40a474b82330696094c3d991dd190618bc8bc8781186102fe7068e6f17e23c3205dc1af094a00ec222840f098a0a74792859b22f63ed441181c110023a842868414810702d405d801b001a02c4222803b098a020c2078f2b00ea199c5ef84ed01a616cc12d8f0d013e128c00281e1035e42d47e980bf01961c043838655061e11b400c9139018e033c88a8f20819f048c80c82da819706bc2b840bf835e42d4222803b0106199c5ef84ed094611cc0d0818a8177032405ac01b01623c9c6da8083001a3cac2cd81608163006c00281e119160b3479040af898229741ef82a5048210ea023c4bd008e0f6204dc4c5095e12b405a4083895a3c9a040c4ad1ef101ce05083348037035400d4069897a38e200dc0e1001a11140418d750102003403484c5081e19d400d4069800a0204006803b088a026c0398bb9176a37346e9866900d2132204dc00d088a115c6f18ddf1bce19a42cd82d681030034222808303c20204002800d03c22f246e88df3063a41ac291845707c206ec86389790dba44ba040c0051ae22e9c166407d8aae12f450882cc80d3037c06c401b80ea379a006c00d003634f202fc5290251006e0068f1904da0034034922700be003400d807d000a487c78f407d9052006c05081e102623ca200dc0051e4218ec912804f105212fc24e80a103c2113c44b8a910a0a293429085f71e5609dc288801b04ca0a3c0f98c2e80bf09b40068e1f00be003403e921f1e5101f60028f210102078403e4081800a07846d7806b1b61017e006805e80e306c43cc405f800a4094790400d80be00346a6405f801a013402a81e1001a02040388d07014212fc414805e80e333c468384bf089a43740098071149a16cc2828435002a407424e8511003606346b28d191ad219a44cc4081801a40746788d19010248846944081a15e40946b1405184da02c2006c0e1001900a6282849d0d0e2f9c288400d81aa0032007c4a3097e02842cf400d898a07840068dc7000a32c47a282cd001e19d4014400f996200147a282cd1ea238bc25780351eaa02047768261001e3cbc1fd862f110e0a5c1ad866700a23d62007ccb1000a3d141668f5100c212bc1698a3d1d6a1ddc3b7811f033e1d4c7ca8e79017606540dd862f17aa0d74428913b001e1e1c2be8589154102067aa8cb1000a3d141668e2f00c212bc0408a3d0eee1dbc18387531f2a067c05d81bb18f22f52025c04b059902060308207033206ec83f80ba80e700146e7400d81aa003202fd0dd089a293428284350bbe319a006c00d00be0014039921f1ecd01ce24e862f030e00d4054877713221414197405fa04a003202dc1d31f4d003602d8187000a38e40028f65000a07849108ebf22f221cc3be8e7f1fba00345208ef080b7078402d81e100e601f452685b321ba004c2268ff5203a141401a849d2442017c0b590310eee1dcc7ee87af1a82208c7218df91c2a382471380f105ea392410881130cd2021c264407d889a43740098071149a16cc282849d0c7628f43bb876f13220adc2b6807d1ef21be484a407d9f2a293424e90dd00261414226805f244245e475580fd00f901ee24e8513205e190c2ba407383c235d46ef806ba1ba004c526844d203a141424e922100be36f46c2814f1b29019e28290dd089a293421a806a80b7019c02d40718da60bc202fc1b100e1016e02f866700ca1274282901d21ba1134526801700260054019801900b6) (ReplayFast.packedGroup 6 0x7dc1f184fd0be2055a00cc5e308ba047412b841f0bae487433980190c3a278c17486dd0e0609bc19684fc823b1b44194833904de095a04bc09701cf002c033883300d5025e0758097001603a46a6845d007a34f405487770ea63fd46168d30812f03a46b2403f81ce046a005c00b012e039c074803e812f002c03380eb1a79002e157802301d22e8408e82992162355470284b70cce35a400580971a52351c85790cb1ac50476157802301d235945cf8ba1023a0b340fd8d62823b0abc01180e921623552011c02300cd02268fa80ba80db022403682be823703a401141179f1221241268e54812b1b8c04a4113835a14240f540c18aa218bc14c9045207a1df406040bd9aa226846904077888212d401d8061100e1ffc40488191f2a202c3b688cd017a41748aa85810b160acc158874680a700ec054877300c21004078874d0ede3e547c991f3038e01da025c4b5080203f47c3904700a6012c2a7854d07da0fa42dc85b5041101de0548777138a08c40de81bf01e21dcc6a0876f1f261d4c14c827308de09e410091e7057a0d8c16280770ec104460dd821a821f3e747a2410d9e6e18bc0a48f6a82170a6408b40fd8c5e0a6407e403f804600fa083c4ed0b661f1a081c0a30aba095207ec4b50aa235dc40f40f98146453204ec6670e320272067c4b9019d002e251800a80db04bc03640f3832605da04ec2af01390266287809881db157c0e64025804a04fa06fc03d02a1036e51987170de215b206cc22720ea08aa069c6d514c5034622f85d70f8d033e0f5829f1359001e0038592800b001407c40cb800a1672063c005199d02fe0028f708177001479c40b5800a3762058c00519a502ae0028ccc813f00146ed409b800a334204ac0050b41024e0028f72811f00147914083800a3d02040c0051e8d01ee0028f4c80f3001473a406f800a3a1a035c0051e9501a60028f6e80cf00146ae4065800a3dd202fc0051d5d01560028ec6809f00147af404d800a32e2021c0051ec100fe0028d36806f001477b4011800a38f2006c57314662d9a005c0a30aba010c3e9400787361642002c005000e13140738010800f20cc002c00b000a3534002804d000e00145cf801d01a1001e0028007001a12b43a592251ac50036005800d006e00fc002866d06d2453c02a803d104611d42a58fdd122a02ac0c6805e800f002c0068037007e0014336804f10463f7448a91110156019468384af000d01960c684750a96017e03d8d18800f002c006803f000a19b402788231fba001c05440558016003401f80370546453a025c29905723e9201bc00504da33c200dc6f915cd001602f8055030e017c00d8055009600146ef8d75178a01aa002c05500be00146e8805f0036489c02f801b089e225c025803f0016003433682af0c76131414791af0bee17e4585803705f9017e02f826d0192019c03080c900960194136800b001a00fc33682af0fb202f43be8783122a271473782bd1e5e3e1c1bd8fd880bf0324136806900c2017a034c0c904da019e0058e2e80a30e8c7ec404b80a2002c0338457195a012a033d02500a1017e005800d007e19b4717805f1dd9014602a80051ba2002c028405f895e41da02ac0a5006a02a400d8777132200fc005842f0019006e005800500363d1201fc00500aa00fc6aa40558016001401f80551e8609b402f80550016001401f8ce31e85017e02a800b001a001401f8dcf1dde09347a181c5235d01560058005007e487c7a2404f899e12bc683403f807e02546b280670016353201fc03f00aa013c00580790019013e01f8055009e12fc41480a1007e0254005800d055e113c44b85ef093a26c47fa82b704aa0a3c31c86f50d121ba44a091751e7a0c3c8b2404f807e20a40508095026100fe005803f00363cc47aa401b8016003400d82af0fb238bc6e3806120fe45ba00dc04f0016371c01a80a91fba208c00d91bb1ea20694267401b816e002c00d404f80160b04006403f8016003401f804f00be3bac7168299049a01841a691d280bf002c776800b001a093401c82af0fb2129c71784af00c245bc0fe8c0323aa1df433387ab0f82084c107904f04e216cc31483770cbe0a24797404f9dda38bc6e381c7148100fe064800b012a3d5425f88290142002c00682af09462bbc22b85ef15221484102828304d20a2c3838507005b422c2b6401ba1c238ba005c00b003600fc6b1802d009e4944446403f803600146aa8ba1173e0b32005c01b00163592016c01b0016131402782af0006341a00dc01b007e0184257800b088a017c01691d680bf006c01f800b088a330c35791b309da476c034800500be373a034c061095e00ec22281b280bf1314664807c807f111401d801b001613141578003007e017c336840100ca091c5ef81b71ae9017e26282af000600140348557142238e45fc82cc807f002c262801b055e000c722402d855e1314333866f0139002e005804d001600b45d0826a805b002c01f8d07095e00b431d8095009e351c14c805f1ac60e2c0bf8d68807f0324016c4c5009e0abc076804f055e002c67890b71fba208c0168d63095a1e7c6b4400f87da00fa005c01b00de002c0c381af216a0014778824d1ed619bc12c80c91c71002e22284a3001e020c00581b905f21c340838fc7135a199c41280650999002e007808f00ca))) (q (q (ReplayFast.packedGroup 6 0x9c01e80350a12014403484b50056023c0e78bb1028a0bcc37c80bf01220494044805480a3009c01e850903c60144766805301d63c9a029c035053202a40e387d51dfa1b5c79d4051804e00f40f184b501d628f410d876f03823e5443b8ea2807b001c037803d01d639aa01ec007005f19f4015c299017100a601390f30052001c0378e8d22f2219c3be909f1cbd00a6003922100aa484c728402780ce001c68c81e300ce001c68c92131a9a01046b180271aca34a40bd8d47015e070a013c0071ac6346403392131a9a10040138d29028a03f469e4027800e34640f18066803b125c22e8a56802b12e42ab8a1108ba0052007c2e52141002e231849d235e14142d985cb0bb600bc07b8648800f001c0058061007a05b406380ab003a02fc007876f0ee63e547c9880b0ed6009c010805510e603c48f981bd00d206fc014806b080201f402784b31f3a0a042208ff301ca08dc0a39071214500a6003801d243e02fa013c007003a02fc90f8007003a02fc01384ed22ad009e003806b003a02fc00787731f8e1dbc7ca800b007a1054220804f0ac601a425a8877011e19d403a8064803b00f40548007003a009c035800b0966100c030802908c63fd40ba8036804f001c0a28ac9011d007600380ab009e0074035802700fa01a2013c007028a07ec047401d800e007401b9227009d007600387770f5e002c013806b003a21cc014d22100a9009e0a285bb1f12023c1268196803b013c03480ab0039003e003800f01764134530806b202a00da007d0cb000e002c23281710042449402f88730101003651e87731a821ddc3d7824d05ea02f2003c469001602dc0758007001e003425c85571422005451e876f1f2a1f64087401b85520e6c0fb4015a35a012424c84b90a0a1e24921801504ca00a2006c0eb001a1264234800b00364884282886714ee008401785b31e4e336477e824d20621ddc3d7821105ea088479d401b800e00347a8400f800e003424c8ccb003e31bc7a84007801e006c0138453000d009e00d84991996007c00780eb001a114c792401f809201f200dc00f01d60034005801b003e3c7c6978f1c803f007c793401b801e003401e8007110a34bc7b2400f893211a4005803d001e006c8d68667003e04340d889ad0df209e200fc44106cd006e075800d1e4e003c0068026801f18ec075800d093211a425b8ccb0a4e199c02482cd001e44447bc87771322007c0d8819f03de3cec029801b029204642a485ef0c523bf430490d8803f126400680eb08d212dc2938ccb0cce012400791110eee2644166863b00563bf400f818f16e21a3400d81290205007e10e848f00a1003e1668f26801b003403b9221001e03ac78c400d801a003e03b91cb001d003624c8077033e15742bc84690016007c22087750efa2034466905d0b161604006401f80ee002c234801f01d63c8200fc499227213ec283855d033e03fc3e991cb014615e425b80f90a4e0a8413285ad0866007c0888fd480ef002c4398097188601da04bc00b10e62b1a03bc469096a025c2428dbb04e6001a007c5790932002c01e855d0fa6067c89c92210df203fc276850709f607ec00384650e021c5c03b8195001e1dbc7ca88cd0376451c00f8a6a80ef126464f8f2f1e7e428407c8f3700ee40fa00fc01f09f61264369919b004a0cdc08185ad03e1025e0058873096a126404b856f03623aac0c8800e812f008400584ed0a0a014c75a88bf0882114c75f405389da008424c8469007a44443b98d41012e014c0c787e9188e050c8624053812e002c00391110ee635043b78f931f2a1414276802102da018401e8105016e1a4c068887301e223cc08a81bb028604844b291e1060e336c06c866b00a503460038505093205b4005806101a1025e00580070a0a12640b68061012e03466228eb515923afc665807d0cce3b3402580d8812f44443b78f931f2a0084030887311e606ec04b8f3b1592155c2448f36812f0084888810b0edd009e5648f648037025c2838ff109f61264003801b096e008415780a5016e0a9c14880d103ca15ac0f9850509da12646658667096e002c00391110ee63f1c01e8105016e01f41838f89083216cc0138c7104ee18a44fe80d90dfa21c41278f3b0a5e2aca06ccf7910e63b4a013c015004e249406c8a0681a322dc15040978932002c23480070036332c33384b7004244443b9876b055e00f408280a5016e025c153829101a21a6c288807d0db60c1c2a4814303de42e453d841105c503462ad856f0ada07cc0f782650a92185c11d40978a4215645fb401b804244443b78ac91d7e042c79b4019893212e48d6855724860954333801a800f002c0038f3d032a003c3b7801902163b3a00cc4990031001e24c800b003212640d8800b00423b3c4398f770972155c4d680070a4640047b3401999c244e491084ed1eaa28f48ad876f08823e547b3807d09d63dda007c1952061002e07380e9012e039c24d80190016351c0ca80eb01a22e7c69e8d550532332c00e8d690cce003a068d0011a7902f606f81070421003e005803d032a003c69c81c32442346a005c00b1a9900660058d4d012e039c068809701ce03ac00c80b70bc60474153803d083e175c90e8d2f0ce6114c00b848505d2215c3818a33073a0e9c1d88189004202b43b78f95017a43e47ce81bb12be) (ReplayFast.packedGroup 6 0x114335801d0032003c0c786930e2e017c0d880530cd6003c025806d0042154443581bb14d6006c8699248803714c429781f704160e9c10c4015801a001c01a8015003600f403a401b80a603d43b98fc706ea003c02580350036022c036401b804e007400c81412272139c2768507214240fc07c8076802b05ec0f181cf176201d42e0806c801b001c909805308ba007400c8867003e00340b48074800f019c06b80068027028425d8254801f003c009805901c601c2009c01500e213542248012802b01c407480eb013201cc2ab84b90932029426b866700520a440d88bd90df2005400d8278805301c400984b90aae00a40f481ef0b2614c44e94029927a03ac2bc88930196210441f87910f4600a43ed87f9125a24941e3803311b607b40158347126100ce097807c8057028c44f81e5127622dc0998021029900a605185570af247840ee81e503da2f64628893d12a224b449887310129004e03884990972155c508846909ae012416680128037010401a8d4c802701c425c849908d2135c02485570056095400d86930052004c04b401b80e2126425c8557005601cc0eb8015022611a426b804901d203ac12a8a11014a18e42d685ab0036478400981d303ba07b40f580cf06e614bc311822d01860bfa00dc0730c7216bc2d5868b00e202942ab800f07b6259402d833106460f5409d807f092600cc02e803917b207ac298801a807302940c681b1014e0a44387830b0ee62e748b2876b048a00ec01c8ff300c5025e2ab84b91422025a04cc00f00e6008a04bc1eb09ca04a2039cd2f00e3003c008401383ca4782007c0d703b61b3c26080a100e6155c80886ef12ca077c009849d0aae13040509011012e03b42829243001e108c0388ff680e701cc06a808e80e70abc039800300d501ce039809786561a5c4b281da81230324046c0e3002102260ae81cf035a044c284926100ae47a4182879518a6009453340818a0a448a026c8290099001e0038d0680fb001c0e54077800e38e203ac0071c4d01b60038e0880c7001c67e4059800e35d2029c0071bf1012e0038e42808f001c70f4045800e392201dc0071c4500e60038e20804f001c7174023800e391200fc0071c2900760038bfa8033001c5fc40118022001e0138007003a0114011804b0072011c00f8cf11ba200ec220871d10ba1d9c3ff846922aa10546f3824509da08bc00c401f8096011c00f8e04808f0074023403980a600e2025c04b000e00746ef4045803a012c0038ddf003a001c00a80b48047016400ec01d01c6018200ec0e3003a00e41578022803b018c7cf802700de011404d80ab00720b3402784b30882476c276801d0829018e02580e300d100ae0158254809701b40718039055e012c2bc80270c7602745d886f900c501b602380390096078c013806d080212d40038d9503820302036c04b000e02d49098dc6807300e4036800701d602d201cc03900db038c070808e80a70abc08d404b8096038c029406184da01aa029c05300da023a029c0270c7615e404e82af00ea012c029802300aa01848bc877d0efe053c48a88010ed602ec73780371ab619fc21e91a100d501d6025806d011e12943e986f9004e18ec2bc809d00c501b6070804a80c7009c25a80231fb2246443b404b800e02d402580eb00a6046c0038ced016e009c15384b51b6a37446788299080618bc43b80630efa369c43384691b8e11043f0808d1665012e0758e050cce009c003811b18de01646f3816d19e236d45e380610095017e86987d280b3001c6e3405380de038c0038d8480a3123c31a86370c9a1632017cb710e02193c16d83372031009e01780e3000e378c01780eb005e126c013803d83621c342b9848505ed009e01780e9004e081c05b8059007a34bc0038dbd19e236146ca814f1bbd00f6017849b227213ec01382070fa61c048e580070ce644c42438bc90516034a01cc0071b6900be00380b5004e02fc0d784a7040e00bc05d870d0a1e0a2423285730ab607fc845402f81c2081c05b808f004600f40308039049a07f403782f5041e1ea47ca8fb92411009e013802f017e3cc4023c0070169009e013802e805b0cdc0bc8337237a00b2013c0e3000e378c003802701d233c2013c5e3000e02dc6e380eb1b6a11a4697867308a6009c5198dd11bce0a9c14c8441166a2ccc3968b36805f00bc01b403d81320b52017c0e3000e369a015c2b50b2200a62b086ef04a9009e23486730bb20ba46dd401d8532201c3ff87531f2a48da003c03f004e00a4003801d0226346200ec02f006a01840b68029007e009c00380eb005639ac73c867d184228f400e88670eee1dbc3b986671cbe02e44e28f950ed6093414d806d205100ae014803f004e34bc07592131eaa3c646568047005500be01480eb007a001c028802f1cd501460148453007e009c01484512092148c0ae85470bf22d5427680470c0a33843e68f8918d100f601480eb006a001c01e8e6b110a39fa01ec029007e044c0134029807e019c063816d007a01ac028804f0966110483e802880a300fc013800700de142404d80ab0a4637cc18e83e108ae42cc0aa8542807b00fc013800716a601ba015cac91e8900a601a8061000e1da43be8680804f009c014803d00563d4403584b503c63ad48bc81c10efa1e6c3e0816f01e63d540bd8f2e8057)) (q (ReplayFast.packedGroup 5 0x8c03d40038046000a000c001003219cc04d4001803219cc90f806b0002004408485e90122009c00380130aba002405d800520621dbc405800d0ab2121400c804900a201cc251821d0bfe17f4025819b027203942b2820b00850046000800d0026156c24280190092014400e80110059000690f8091004e001c00480bb000201aa004c02f001a1c342b884ed0166001c00c80490026156c0288559020201ac2ae8091004e008401a8401224a22fc3b98d410012045407880548013021c0428009006d003600985690ace49240488027002600342ae80bb003601bc0458054800300bc01e8001006d004e003801900920144251801300760094018850500d600640488027009201442518013007600a4012803109da00ac2b9818d20621dcc7e38035207e013a015c01900e619545198019009201442518013007600940158ab5003500c60148091004e0064251856f031a001c90f80fb00d6050c89287730ed60a040274025894600640248051007612a40148013007a024401386670a2e00942b7856d031a1be43868655243e02ec0358041015a1ddc3b789c50fe6202c003802b03e607bc01883ed0086110489b403194b62bdc8ef839101ba2ac2012c00700e6128c00c804900a200ec014850509da009428b84a90026011c018803f088201aa01fc4a3002600ec014804e806300c401f8082806302440138035094644dc4068fdd0eea00c4022403f8122456c013c0190ce602d200cc02700320192000c19520621dcc6a0876b0eee1ebc17a824d0002084406f84111ab500660558018802b00540018060800f00fc003402d894600b2008c4a30021014623f8050800b0034002404d8e3200f2022c00d00f100be006806e804f009c17b400d805e013c80e800d0067000c035400d835a00a4017800d008a073c5d885090bde085c175801c805f00bc894806b035a00bc02b800f084a000c284815d1762299c57a821720320d9400e80250c060422017c42521e601ac00184a3035a003c284815d039e06640bd856f006643343f8400d809a0032009c01300190046008802e8097004413b401d80220b6a001c00d003a000a023d1f700190116577800c807b0074047403b8022095201cc01d0cf100ce0ea800c805703140064029897e0032013c4bb0019008e06b800c803f0a3c00ec0d50019006e007806880330044006833501dd0056066800c80230284006c01101d200340468058801b004400680eb008d00360088499008a001c0068027002a008c51e866b0eee26443d7801902ba006c03a81ab022e0b0c00f401b88d20dd408c8089003d006602280230cd600645f880748033) (ReplayFast.packedGroup 2 0x118001093a000a000c0010065000e01180050002000c01c804d002a003c282808108c600bc00f841d002e011c01080db161629fc58b81f30e622bea002c001002a02d2001c0070002000c0118091013e024c0588a3d0eee2644317800a800700140008002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29522 : (runProg 6 (evenMask 217) (s29522,get4 s29522 0) p29522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h55 h72 h80 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4626,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6168 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2680 116),Z7058,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1137,(R Z5099 u22 22),Z1137,Z1137⟩,⟨(R u101 Z1893 101),Z6474,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2921 57),(R Z7264 u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4264,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1347,(R Z5463 u22 22),Z1347,Z1347⟩,⟨(R u110 Z2148 110),Z6739,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u110 Z3192 110),(R Z7565 u128 128),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z647,Z4458,Z647,Z647⟩,⟨Z1510,Z5974,Z1510,Z1510⟩,⟨Z2389,Z6909,Z2389,Z2389⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z4666 u112 112),Z927,Z927⟩,⟨Z1762,(R (R Z6227 u55 55) u119 119),Z1762,Z1762⟩,⟨(R u116 Z2696 116),Z7118,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4094 u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1162 21),(R Z5177 u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1938 101),Z6534,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2948 57),Z7340,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4310,Z506,Z506⟩,⟨(R u91 Z1378 91),Z5510,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z6770,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3266,(R (R Z7658 u55 55) u119 119),Z3266,Z3266⟩⟩,⟨⟨Z702,Z4510,Z702,Z702⟩,⟨Z1538,(R (R Z6024 u55 55) u119 119),Z1538,Z1538⟩,⟨(R (R Z2460 u16 16) u44 44),Z6951,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4710,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R (R Z6285 u55 55) u119 119),Z1822,Z1822⟩,⟨Z2764,Z7164,Z2764,Z2764⟩⟩,⟨⟨(R Z326 u5 5),Z4148,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1229,Z5337,Z1229,Z1229⟩,⟨(R u101 Z1999 101),(R (R Z6596 u55 55) u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2981 121),(R Z7369 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,(R Z4346 u22 22),Z560,Z560⟩,⟨(R u27 Z1397 27),Z5605,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 Z2270 108) u112 112),Z6830,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3282,Z7733,Z3282,Z3282⟩⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R u27 Z1558 27),Z6083,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u52 52),Z6993,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1028 116),Z4968,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1857,Z6370,Z1857,Z1857⟩,⟨Z2803,Z7227,Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4212,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1254,(R Z5421 u22 22),Z1254,Z1254⟩,⟨(R u57 Z2080 57),(R (R Z6702 u55 55) u119 119),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z3112 57),Z7512,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4396 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1461 21),Z5751,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2316 101),Z6875,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3340,(R Z7775 u128 128),Z3340,Z3340⟩⟩,⟨⟨Z776,Z4584,Z776,Z776⟩,⟨(R u91 Z1598 91),Z6126,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,(R Z7030 u128 128),Z2585,Z2585⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,Z4640,Z885,Z885⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6186,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2684 116),(R (R Z7066 u55 55) u119 119),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3877,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,Z5117,Z1141,Z1141⟩,⟨(R u101 Z1897 101),(R (R Z6487 u55 55) u119 119),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2931 121),(R Z7271 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z463,Z4276,Z463,Z463⟩,⟨Z1355,(R Z5487 u22 22),Z1355,Z1355⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6747 u128 128),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨Z3202,Z7638,Z3202,Z3202⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨(R Z1521 u22 22),Z5990,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2398,Z6918,Z2398,Z2398⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,Z4674,Z933,Z933⟩,⟨Z1786,Z6237,Z1786,Z1786⟩,⟨Z2700,Z7128,Z2700,Z2700⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4110,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5190,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1958,Z6558,Z1958,Z1958⟩,⟨(R u57 Z2953 57),Z7348,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z510,(R Z4318 u22 22),Z510,Z510⟩,⟨(R u91 Z1382 91),Z5529,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2207,(R (R Z6777 u55 55) u119 119),Z2207,Z2207⟩,⟨Z3270,(R (R Z7685 u55 55) u119 119),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z708 80),Z4518,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1542,Z6045,Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R Z6958 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z4718,Z995,Z995⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6289 u128 128),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7172 u55 55) u119 119) u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4164 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1236,Z5341,Z1236,Z1236⟩,⟨(R Z2032 u38 38),Z6618,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7376 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4358 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1401 27),Z5660,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6843,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3317,Z7745,Z3317,Z3317⟩⟩,⟨⟨(R Z747 u16 16),Z4550,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1565 27),(R (R Z6096 u55 55) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2568 116),(R Z7000 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1033 116),Z5052,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6394 u55 55) u119 119),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2873,Z7235,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4226 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5436 u22 22) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),(R (R (R Z6711 u55 55) u119 119) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3136 121),Z7523,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,Z4410,Z618,Z618⟩,⟨Z1489,(R Z5847 u112 112),Z1489,Z1489⟩,⟨(R u110 Z2365 110),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3352,(R Z7795 u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4594 u112 112),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1615,Z6134,Z1615,Z1615⟩,⟨Z2594,Z7037,Z2594,Z2594⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z905 u22 22),(R Z4650 u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1726,Z6198,Z1726,Z1726⟩,⟨(R u116 Z2688 116),Z7086,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z167 u8 8),Z4060,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1145 u85 85),Z5139,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1902 101),Z6494,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7292 u55 55) u119 119) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z478,Z4292,Z478,Z478⟩,⟨(R u27 Z1362 27),(R (R Z5493 u22 22) u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u110 Z2160 110),Z6754,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨Z677,(R Z4486 u112 112),Z677,Z677⟩,⟨(R Z1526 u22 22),Z5998,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2429 u112 112),Z6924,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z938 27),Z4692,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1808,Z6247,Z1808,Z1808⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7136 u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 Z287 72),Z4118,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1206,(R Z5211 u22 22),Z1206,Z1206⟩,⟨(R u37 Z1969 37),(R (R Z6564 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2973 121),Z7357,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4326 u22 22),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1387 91),Z5540,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),(R (R Z6804 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3274,Z7697,Z3274,Z3274⟩⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R Z4526 u112 112),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨Z1546,Z6059,Z1546,Z1546⟩,⟨Z2537,Z6977,Z2537,Z2537⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z4726,Z1006,Z1006⟩,⟨(R u108 Z1849 108),Z6357,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2790,(R (R Z7186 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z385 72),Z4178,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1240,(R Z5366 u112 112),Z1240,Z1240⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6624 u55 55) u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7396 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4366 u22 22),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R Z5735 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z6851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3325,(R (R Z7761 u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z753 80),(R Z4564 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1584 91),Z6105,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R (R Z7007 u55 55) u119 119),Z2574,Z2574⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3839,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5078,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1880 37),(R Z6399 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2881 u52 52) u55 55),Z7243,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R u1 Z411 1),Z4240,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5447 u22 22) u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,(R (R Z6729 u55 55) u119 119),Z2137,Z2137⟩,⟨(R u121 Z3143 121),(R (R Z7537 u55 55) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z631,Z4420,Z631,Z631⟩,⟨(R Z1498 u85 85),Z5882,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u110 Z2378 110) u112 112),Z6892,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3373,(R (R Z7815 u55 55) u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z815 80),Z4606,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1629 u16 16),Z6149,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2624 116),Z7043,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R Z4658 u112 112),Z911,Z911⟩,⟨(R Z1737 u38 38),Z6221,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2692 116),Z7109,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z184 72),Z4068,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1151 21),Z5171,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6498,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2943 121),Z7333,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z484,Z4302,Z484,Z484⟩,⟨(R u27 Z1369 27),(R Z5506 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2185,(R (R Z6762 u55 55) u119 119),Z2185,Z2185⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7650 u55 55) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z698 80),Z4502,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1531,Z6019,Z1531,Z1531⟩,⟨(R Z2433 u112 112),Z6947,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z953 27),Z4700,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1815,Z6258,Z1815,Z1815⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7143 u55 55) u119 119),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4132 u22 22),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5221 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1986 101),Z6572,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2977 121),Z7362,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4336 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z5568 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2263 108),Z6824,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3278,(R (R Z7710 u55 55) u119 119),Z3278,Z3278⟩⟩,⟨⟨(R u110 Z717 110),Z4534,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1551,Z6067,Z1551,Z1551⟩,⟨Z2558,Z6983,Z2558,Z2558⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R Z4922 u22 22),Z1018,Z1018⟩,⟨(R u108 Z1853 108),Z6363,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,Z7207,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z389 72),Z4192,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1244 72),(R Z5399 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2067 57),(R (R Z6682 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7503,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z602 80),Z4378,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1427 91),Z5747,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6858,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3333,(R (R (R Z7768 u55 55) u119 119) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z758 80),Z4576,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1591 91),Z6121,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2580 116),(R (R Z7014 u55 55) u119 119),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R Z5092 u22 22),Z1132,Z1132⟩,⟨(R u101 Z1889 101),Z6452,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2909 u119 119) u128 128),(R (R Z7255 u55 55) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5457 u22 22) u112 112),Z1329,Z1329⟩,⟨(R (R Z2143 u44 44) u46 46),Z6734,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3158,(R Z7545 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z640 u5 5),(R Z4442 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z5960,Z1503,Z1503⟩,⟨Z2382,Z6903,Z2382,Z2382⟩,⟨Z3380,(R (R (R Z7848 u55 55) u119 119) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨(R u80 Z1644 80),(R (R Z6162 u55 55) u119 119),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2675 116),(R (R Z7051 u55 55) u119 119),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4630,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6170,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2681 116),Z7059,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z149,Z3866,Z149,Z149⟩,⟨Z1138,(R Z5100 u22 22),Z1138,Z1138⟩,⟨(R u101 Z1894 101),Z6475,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2926 57),Z7267,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z455,Z4268,Z455,Z455⟩,⟨Z1350,(R (R Z5466 u22 22) u112 112),Z1350,Z1350⟩,⟨(R u110 Z2150 110),Z6743,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z3193,(R (R (R Z7566 u55 55) u119 119) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z665,Z4460,Z665,Z665⟩,⟨Z1512,Z5981,Z1512,Z1512⟩,⟨Z2391,Z6912,Z2391,Z2391⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z4668 u112 112),Z930,Z930⟩,⟨Z1763,(R Z6229 u128 128),Z1763,Z1763⟩,⟨(R u116 Z2697 116),Z7119,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4096 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),Z5187,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6536,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2949 57),(R (R Z7341 u55 55) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,Z4312,Z507,Z507⟩,⟨(R u91 Z1379 91),Z5518,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2201 108),Z6771,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3267,(R (R Z7665 u55 55) u119 119),Z3267,Z3267⟩⟩,⟨⟨(R u110 Z704 110),Z4512,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1539,(R Z6026 u128 128),Z1539,Z1539⟩,⟨Z2488,Z6954,Z2488,Z2488⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4712,Z985,Z985⟩,⟨Z1825,(R (R Z6286 u55 55) u119 119),Z1825,Z1825⟩,⟨(R Z2774 u38 38),(R (R Z7165 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z4150,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1230 72),Z5338,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2009 u119 119),(R Z6598 u128 128),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z2982 121),Z7372,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,(R Z4348 u22 22),Z565,Z565⟩,⟨(R u27 Z1398 27),Z5607,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6831,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3283,Z7738,Z3283,Z3283⟩⟩,⟨⟨Z742,Z4544,Z742,Z742⟩,⟨(R u27 Z1559 27),(R (R Z6093 u55 55) u119 119),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2564 u52 52),Z6996,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,(R Z4972 u112 112),Z1029,Z1029⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6382,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2804,Z7228,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4216,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5431 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2083 57),(R (R Z6704 u55 55) u119 119),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z3118 57),Z7513,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4400,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 Z1467 21),Z5752,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2317 101),(R (R Z6876 u55 55) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3341,Z7788,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z804 80),Z4586,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1603,Z6130,Z1603,Z1603⟩,⟨Z2586,(R (R Z7034 u55 55) u119 119),Z2586,Z2586⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,Z4644,Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6189,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2685 116),(R Z7067 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1142 u85 85),(R Z5120 u112 112),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6488 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),Z7284,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z471,Z4284,Z471,Z471⟩,⟨Z1356,(R (R Z5490 u22 22) u112 112),Z1356,Z1356⟩,⟨(R u108 Z2157 108),Z6748,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u110 Z3203 110),Z7640,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z670,Z4470,Z670,Z670⟩,⟨(R Z1522 u22 22),Z5992,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z4680,Z934,Z934⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,⟨(R u37 Z2706 37),Z7132,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4112,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1199 u119 119),Z5191,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1959 37),(R (R Z6561 u55 55) u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2954 57),(R (R Z7351 u55 55) u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z511,(R Z4320 u22 22),Z511,Z511⟩,⟨(R u91 Z1383 91),Z5530,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,(R Z6778 u128 128),Z2222,Z2222⟩,⟨Z3271,(R (R (R Z7687 u55 55) u119 119) u128 128),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z709 80),Z4520,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1543,Z6046,Z1543,Z1543⟩,⟨(R u121 Z2519 121),Z6971,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z4720,Z1000,Z1000⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6290 u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7178,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z382 72),Z4168,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1237 72),Z5350,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6621 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7389,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4360 u22 22),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z5662,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6845,Z2276,Z2276⟩,⟨Z3319,(R (R Z7746 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R Z749 u16 16),Z4552,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1566 27),(R Z6100 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2570 116),Z7001,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3546⟩⟩,⟨⟨⟨Z113,Z3830,Z113,Z113⟩,⟨(R u116 Z1034 116),Z5065,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6395 u55 55) u119 119),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2874,(R (R Z7236 u55 55) u119 119),Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4228 u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5439 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2112,Z6717,Z2112,Z2112⟩,⟨(R u121 Z3137 121),Z7528,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,Z4412,Z621,Z621⟩,⟨(R Z1494 u85 85),(R Z5849 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2374 110),Z6887,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3353,(R (R (R Z7796 u55 55) u119 119) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z809 80),(R Z4596 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1617,Z6136,Z1617,Z1617⟩,⟨(R (R Z2616 u52 52) u55 55),Z7039,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u22 22),(R Z4652 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1728,Z6201,Z1728,Z1728⟩,⟨(R u116 Z2689 116),Z7092,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4062 u22 22),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1146 u85 85),Z5142,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1903 101),Z6495,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2939 121),Z7310,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z480,Z4296,Z480,Z480⟩,⟨(R u27 Z1365 27),(R Z5503 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2161 110),Z6755,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3221,Z7644,Z3221,Z3221⟩⟩,⟨⟨Z679,(R Z4488 u112 112),Z679,Z679⟩,⟨Z1527,Z6010,Z1527,Z1527⟩,⟨(R Z2430 u112 112),Z6929,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3436⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u27 Z941 27),Z4694,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z6248,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7137,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z289 72),Z4120,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1208,(R Z5214 u22 22),Z1208,Z1208⟩,⟨(R u37 Z1971 37),(R Z6566 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2974 121),Z7359,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4328 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z5544 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),(R Z6805 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3275,Z7700,Z3275,Z3275⟩⟩,⟨⟨Z714,(R Z4528 u112 112),Z714,Z714⟩,⟨Z1547,Z6062,Z1547,Z1547⟩,⟨Z2541,Z6979,Z2541,Z2541⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u52 52),Z4728,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1850 116),Z6358,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2792,(R Z7187 u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z386 72),Z4180,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1241 72),Z5370,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u72 Z2053 72),(R Z6626 u128 128),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7397 u55 55) u119 119) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z593,(R Z4368 u22 22),Z593,Z593⟩,⟨(R u91 Z1423 91),(R Z5736 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2294 37),Z6853,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3326,(R Z7762 u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z754 80),Z4566,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1585 91),Z6106,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,(R Z7008 u128 128),Z2577,Z2577⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3840,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5089 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1883 37),Z6449,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2897 116),Z7248,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u1 Z417 1),Z4242,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1307,(R Z5450 u22 22),Z1307,Z1307⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6730 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z3144 121),(R Z7538 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z634,Z4424,Z634,Z634⟩,⟨(R Z1499 u85 85),Z5954,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u110 Z2379 110) u112 112),Z6893,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3375,(R Z7816 u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4608,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1631 u16 16),Z6150,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u116 Z2630 116),Z7044,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,(R Z4660 u112 112),Z920,Z920⟩,⟨Z1759,Z6223,Z1759,Z1759⟩,⟨(R u116 Z2693 116),Z7113,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u72 Z186 72),Z4078,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1154,(R Z5174 u112 112),Z1154,Z1154⟩,⟨(R u101 Z1934 101),(R (R Z6525 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2945 121),Z7334,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z497,Z4304,Z497,Z497⟩,⟨(R u27 Z1374 27),(R Z5507 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2191 u44 44),Z6767,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z3260 u128 128),Z7652,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z699 80),Z4504,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨Z2443,Z6948,Z2443,Z2443⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z6260,Z1817,Z1817⟩,⟨Z2753,(R Z7144 u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4136,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5327,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1988 101),Z6582,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2978 121),Z7365,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4338 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5578,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2264 108),Z6826,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3279,(R (R Z7725 u55 55) u119 119),Z3279,Z3279⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨Z1552,Z6070,Z1552,Z1552⟩,⟨Z2560,Z6987,Z2560,Z2560⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1019 116),(R Z4955 u22 22),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1854 116),Z6364,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2800,Z7210,Z2800,Z2800⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4194 u22 22),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1245,(R Z5402 u112 112),Z1245,Z1245⟩,⟨(R u57 Z2070 57),(R (R Z6683 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7507,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z603 80),Z4380,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1446,Z5748,Z1446,Z1446⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6860,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z759 80),Z4578,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1592 91),Z6122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2581 116),(R Z7015 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R Z5093 u22 22),Z1133,Z1133⟩,⟨(R u101 Z1890 101),Z6454,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2916 57),(R Z7256 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4256 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R Z5460 u22 22),Z1330,Z1330⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6736,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨Z3167,Z7558,Z3167,Z3167⟩⟩,⟨⟨(R Z642 u5 5),(R Z4444 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,Z5962,Z1504,Z1504⟩,⟨Z2383,Z6905,Z2383,Z2383⟩,⟨Z3382,(R (R (R Z7852 u55 55) u119 119) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z833 1),Z4620,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1646 80),(R (R Z6164 u55 55) u119 119),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2677 116),(R Z7052 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4634,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6178,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2682 116),Z7060,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z150,Z3868,Z150,Z150⟩,⟨Z1139,(R Z5101 u22 22),Z1139,Z1139⟩,⟨(R u101 Z1895 101),(R (R Z6485 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2928 57),Z7269,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1353,(R Z5477 u22 22),Z1353,Z1353⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6745,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u110 Z3194 110),Z7633,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z666,Z4464,Z666,Z666⟩,⟨Z1513,Z5983,Z1513,Z1513⟩,⟨Z2392,(R (R Z6915 u55 55) u119 119),Z2392,Z2392⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R Z4670 u112 112),Z931,Z931⟩,⟨Z1765,(R Z6230 u128 128),Z1765,Z1765⟩,⟨(R u116 Z2698 116),Z7125,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z247,Z4106,Z247,Z247⟩,⟨(R (R Z1196 u85 85) u119 119),Z5188,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6538,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2950 57),(R Z7342 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,(R Z4314 u22 22),Z508,Z508⟩,⟨(R u91 Z1380 91),Z5519,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2203 108),Z6774,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3268,Z7679,Z3268,Z3268⟩⟩,⟨⟨(R u110 Z706 110),Z4514,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1540,(R Z6028 u128 128),Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z6956,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z4714,Z989,Z989⟩,⟨Z1831,(R (R Z6287 u55 55) u119 119),Z1831,Z1831⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7170 u55 55) u119 119),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z335 72),Z4152,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1231,Z5339,Z1231,Z1231⟩,⟨Z2011,(R Z6600 u128 128),Z2011,Z2011⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7374,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z567,(R Z4354 u22 22),Z567,Z567⟩,⟨(R u27 Z1399 27),(R Z5634 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6836,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3284,(R (R Z7739 u55 55) u119 119),Z3284,Z3284⟩⟩,⟨⟨Z744,Z4546,Z744,Z744⟩,⟨(R u27 Z1560 27),(R (R Z6094 u55 55) u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u52 52),Z6998,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1030 116),Z4978,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1859 108),Z6384,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2805,Z7229,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z395 72),Z4220,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5432 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),(R (R (R Z6709 u55 55) u119 119) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3123 57),(R (R Z7520 u55 55) u119 119),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4406,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1470,(R Z5770 u112 112),Z1470,Z1470⟩,⟨(R u110 Z2361 110),(R (R Z6881 u55 55) u119 119),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3343,(R (R Z7789 u55 55) u119 119),Z3343,Z3343⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4588,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨Z2587,(R Z7035 u128 128),Z2587,Z2587⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4646,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6191,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2686 116),Z7083,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1143 u85 85),Z5123,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1899 101),(R Z6490 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2933 121),(R (R Z7285 u55 55) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z472,(R Z4286 u112 112),Z472,Z472⟩,⟨Z1357,(R (R Z5491 u22 22) u112 112),Z1357,Z1357⟩,⟨(R u108 Z2158 108),Z6750,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u110 Z3204 110),(R (R Z7641 u55 55) u119 119),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨(R Z1524 u22 22),Z5993,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2402,Z6921,Z2402,Z2402⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨Z1788,Z6245,Z1788,Z1788⟩,⟨(R u37 Z2708 37),Z7134,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4114,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5192,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1960 37),(R (R Z6562 u55 55) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2955 57),Z7353,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4322 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1384 91),Z5532,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),Z6796,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3272,Z7688,Z3272,Z3272⟩⟩,⟨⟨(R u110 (R u80 Z710 80) 110),Z4522,(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨Z1544,Z6047,Z1544,Z1544⟩,⟨(R u121 Z2525 121),Z6972,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z4722,Z1001,Z1001⟩,⟨(R u108 Z1846 108),(R Z6292 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2781,Z7180,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z383 72),Z4174,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1238,Z5352,Z1238,Z1238⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6622 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7390 u55 55) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4362 u22 22),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z5719,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2287 37),(R (R Z6846 u55 55) u119 119),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3321,(R Z7747 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z751 80),Z4558,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1570 27),Z6101,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2571 116),Z7004,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3833,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),(R Z5066 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1878 37),(R Z6397 u128 128),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2875,Z7238,Z2875,Z2875⟩⟩,⟨⟨(R u72 Z402 72),Z4232,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5441 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2117,Z6722,Z2117,Z2117⟩,⟨(R u121 Z3138 121),(R (R Z7529 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z622,Z4414,Z622,Z622⟩,⟨(R Z1495 u85 85),(R Z5851 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u110 Z2376 110) u112 112),Z6889,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3359,Z7809,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4598,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1621,Z6137,Z1621,Z1621⟩,⟨(R Z2618 u52 52),Z7041,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),(R Z4654 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1734 u38 38),Z6202,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2690 116),(R (R Z7093 u55 55) u119 119),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4064 u22 22),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1147,Z5144,Z1147,Z1147⟩,⟨(R u101 Z1904 101),Z6496,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2940 121),(R (R Z7318 u55 55) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z481,Z4298,Z481,Z481⟩,⟨(R u27 Z1367 27),(R Z5504 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u110 Z2162 110),Z6759,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3234,Z7647,Z3234,Z3234⟩⟩,⟨⟨Z688,Z4498,Z688,Z688⟩,⟨Z1528,Z6017,Z1528,Z1528⟩,⟨(R Z2431 u112 112),(R (R Z6930 u55 55) u119 119),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),Z4696,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z6254,Z1813,Z1813⟩,⟨(R u101 Z2732 101),Z7140,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z298,Z4128,Z298,Z298⟩,⟨Z1210,(R (R Z5215 u22 22) u112 112),Z1210,Z1210⟩,⟨(R u37 Z1973 37),(R Z6568 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),(R (R Z7360 u55 55) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4330 u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),Z5547,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z6819,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3276,Z7702,Z3276,Z3276⟩⟩,⟨⟨(R u110 Z715 110),Z4530,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1549,Z6065,Z1549,Z1549⟩,⟨Z2547,(R (R Z6980 u55 55) u119 119),Z2547,Z2547⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1013 u52 52),Z4732,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1851,Z6361,Z1851,Z1851⟩,⟨Z2794,Z7204,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4186,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1242,Z5371,Z1242,Z1242⟩,⟨(R u72 Z2056 72),(R Z6628 u128 128),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z595 108),Z4372,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1424 91),(R Z5737 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),(R (R Z6854 u55 55) u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3327,(R (R Z7766 u55 55) u119 119),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z755 80),Z4568,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1586 91),Z6113,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2578 116),Z7011,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3841,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5090 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1885 37),Z6450,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2898 116),Z7249,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4244,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,(R Z5452 u22 22),Z1324,Z1324⟩,⟨(R (R Z2139 u44 44) u46 46),Z6731,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z3149 121),Z7543,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z637,Z4428,Z637,Z637⟩,⟨Z1500,Z5957,Z1500,Z1500⟩,⟨(R u110 Z2380 110),(R (R Z6899 u55 55) u119 119),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3376,(R (R (R Z7817 u55 55) u119 119) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4610,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1635 80),Z6160,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2646 u119 119),Z7045,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z4662 u112 112),Z922,Z922⟩,⟨Z1760,(R (R Z6225 u55 55) u119 119),Z1760,Z1760⟩,⟨(R u116 Z2694 116),Z7115,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,⟨Z1156,(R Z5175 u112 112),Z1156,Z1156⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6526 u55 55) u119 119),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2946,Z7335,Z2946,Z2946⟩⟩,⟨⟨Z501,Z4306,Z501,Z501⟩,⟨(R u27 Z1376 27),(R Z5508 u22 22),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2193 u44 44),Z6768,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7655,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z700 80),Z4506,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1535,(R (R Z6021 u55 55) u119 119),Z1535,Z1535⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6949,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4706,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,Z6262,Z1818,Z1818⟩,⟨Z2754,(R (R Z7150 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4140,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5329,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1995 101),(R (R Z6593 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2979 121),Z7367,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4342 u22 22) u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5579,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),(R (R Z6827 u55 55) u119 119),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3280,(R (R Z7730 u55 55) u119 119),Z3280,Z3280⟩⟩,⟨⟨Z735,Z4538,Z735,Z735⟩,⟨Z1553,Z6072,Z1553,Z1553⟩,⟨Z2561,(R (R Z6990 u55 55) u119 119),Z2561,Z2561⟩,Z3515⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R u116 Z1022 116),(R Z4956 u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1855 108),Z6366,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2801,Z7212,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z391 72),Z4200,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1247 72),(R Z5418 u22 22),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2074 57),(R (R Z6684 u55 55) u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7509,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4382,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6861 u55 55) u119 119),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3337,Z7773,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z760 80),Z4580,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1596 91),Z6124,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2583 116),Z7028,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z5095 u22 22) u112 112),Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z6456,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2917 57),Z7257,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,(R Z5461 u22 22),Z1331,Z1331⟩,⟨(R u108 Z2145 108),Z6737,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3173,(R (R Z7559 u55 55) u119 119),Z3173,Z3173⟩⟩,⟨⟨(R Z643 u5 5),Z4454,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1506,Z5966,Z1506,Z1506⟩,⟨Z2386,Z6906,Z2386,Z2386⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4622 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1654 u128 128),(R Z6165 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2678 116),Z7054,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,Z4638,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6185,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2683 116),Z7065,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z161,Z3875,Z161,Z161⟩,⟨Z1140,Z5105,Z1140,Z1140⟩,⟨(R u101 Z1896 101),(R (R Z6486 u55 55) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),(R (R Z7270 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z462,Z4272,Z462,Z462⟩,⟨Z1354,(R (R Z5481 u22 22) u112 112),Z1354,Z1354⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z6746 u55 55) u119 119),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u110 Z3201 110),Z7634,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z668,Z4466,Z668,Z668⟩,⟨Z1519,Z5986,Z1519,Z1519⟩,⟨Z2395,(R Z6916 u128 128),Z2395,Z2395⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z4672 u112 112),Z932,Z932⟩,⟨Z1773,(R Z6232 u128 128),Z1773,Z1773⟩,⟨(R u116 Z2699 116),(R (R Z7126 u55 55) u119 119),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4108,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5189,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1941 101),Z6550,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),Z7343,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,(R Z4316 u22 22),Z509,Z509⟩,⟨(R u91 Z1381 91),Z5521,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2205 108),Z6776,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3269,(R (R Z7680 u55 55) u119 119),Z3269,Z3269⟩⟩,⟨⟨(R u110 Z707 110),Z4516,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1541,Z6032,Z1541,Z1541⟩,⟨(R u57 Z2493 57),(R (R Z6957 u55 55) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4716,Z992,Z992⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6288 u55 55) u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7171 u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z352,(R Z4162 u112 112),Z352,Z352⟩,⟨(R u72 Z1235 72),Z5340,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2028,Z6610,Z2028,Z2028⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7375 u55 55) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z579,(R Z4356 u22 22),Z579,Z579⟩,⟨(R u27 Z1400 27),Z5648,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6837 u55 55) u119 119),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3288,Z7743,Z3288,Z3288⟩⟩,⟨⟨(R Z745 u16 16),Z4548,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1564 27),(R (R Z6095 u55 55) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2567 u52 52),(R (R Z6999 u55 55) u119 119),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1031 116),Z4981,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),(R (R Z6393 u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2859,Z7233,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4224,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5433 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),(R (R (R Z6710 u55 55) u119 119) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),Z7522,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4408,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1476,(R Z5773 u112 112),Z1476,Z1476⟩,⟨(R u110 Z2362 110),(R Z6882 u128 128),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3351,(R (R Z7794 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z806 80),Z4590,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1608,Z6133,Z1608,Z1608⟩,⟨Z2592,(R (R (R Z7036 u55 55) u119 119) u128 128),Z2592,Z2592⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z904 u22 22),Z4648,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R u116 Z2687 116),Z7085,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3891,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1144 u85 85),Z5138,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1901 101),Z6493,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),(R (R Z7290 u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z475,(R Z4288 u112 112),Z475,Z475⟩,⟨Z1358,(R (R Z5492 u22 22) u112 112),Z1358,Z1358⟩,⟨(R u108 Z2159 108),Z6753,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3206 u128 128),(R Z7642 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z676,Z4476,Z676,Z676⟩,⟨(R Z1525 u22 22),Z5994,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2427,Z6922,Z2427,Z2427⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z936,Z4688,Z936,Z936⟩,⟨Z1799,Z6246,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7135 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z285 72),Z4116,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1201,(R Z5209 u22 22),Z1201,Z1201⟩,⟨(R u37 Z1962 37),(R (R Z6563 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2956 57),Z7354,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4324 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5537,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),Z6803,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3273,(R (R Z7695 u55 55) u119 119),Z3273,Z3273⟩⟩,⟨⟨(R u110 (R u80 Z712 80) 110),Z4524,(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨Z1545,Z6057,Z1545,Z1545⟩,⟨(R u121 Z2532 121),Z6973,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4724,Z1003,Z1003⟩,⟨(R u116 Z1847 116),Z6354,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2788,Z7185,Z2788,Z2788⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4176,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u72 Z1239 72),Z5361,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6623 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7395 u55 55) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4364 u22 22),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),(R Z5734 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),Z6848,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3322,Z7760,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z752 80),(R Z4562 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1580 91),Z6102,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z7006,Z2573,Z2573⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,Z5072,Z1036,Z1036⟩,⟨(R u37 Z1879 37),(R Z6398 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2879,Z7239,Z2879,Z2879⟩⟩,⟨⟨Z406,Z4238,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5443 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2126,Z6726,Z2126,Z2126⟩,⟨(R u121 Z3142 121),Z7536,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z628,Z4416,Z628,Z628⟩,⟨Z1496,Z5870,Z1496,Z1496⟩,⟨(R (R u110 Z2377 110) u112 112),Z6890,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3372,(R (R Z7810 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4602,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1627 u16 16),Z6138,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2623 116),Z7042,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z909 u22 22),(R Z4656 u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1735 u38 38),Z6214,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2691 116),Z7108,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u72 Z180 72),Z4066,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1148,(R Z5165 u112 112),Z1148,Z1148⟩,⟨(R u101 Z1932 101),Z6497,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2941 121),Z7332,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z483,Z4300,Z483,Z483⟩,⟨(R u27 Z1368 27),(R Z5505 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2170,Z6761,Z2170,Z2170⟩,⟨(R (R Z3258 u119 119) u128 128),Z7649,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4500,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1530,Z6018,Z1530,Z1530⟩,⟨(R Z2432 u112 112),(R Z6931 u128 128),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z947 27),Z4698,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1814,Z6256,Z1814,Z1814⟩,⟨(R u101 Z2734 101),Z7142,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,(R Z4130 u22 22),Z300,Z300⟩,⟨Z1219,(R Z5218 u22 22),Z1219,Z1219⟩,⟨(R u101 Z1985 101),Z6570,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2976 121),(R Z7361 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4332 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5550,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),Z6821,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3277,(R (R Z7703 u55 55) u119 119),Z3277,Z3277⟩⟩,⟨⟨(R u110 Z716 110),Z4532,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1550,Z6066,Z1550,Z1550⟩,⟨Z2548,Z6982,Z2548,Z2548⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1014 u52 52),Z4911,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6362,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2795,Z7205,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4188,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1243 72),Z5372,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2058 u112 112),(R (R Z6681 u55 55) u119 119),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R Z3074 u52 52),Z7502,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4376,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1425 91),Z5746,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6855 u128 128),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3331,(R Z7767 u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z757 80),Z4574,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1590 91),Z6114,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2579 116),Z7013,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5091 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6451,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2904 116),Z7254,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z429,Z4252,Z429,Z429⟩,⟨Z1328,(R Z5455 u22 22),Z1328,Z1328⟩,⟨(R (R Z2140 u44 44) u46 46),Z6732,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z3155,(R (R Z7544 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R Z639 u5 5),Z4432,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,Z5958,Z1501,Z1501⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6900 u128 128),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3378,(R (R Z7846 u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4612,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u80 Z1640 80),(R (R Z6161 u55 55) u119 119),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2674 116),Z7050,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z4664 u112 112),Z924,Z924⟩,⟨Z1761,(R (R Z6226 u55 55) u119 119),Z1761,Z1761⟩,⟨(R u116 Z2695 116),(R (R Z7116 u55 55) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4082,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1160 21),(R Z5176 u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1937 101),(R (R Z6528 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,Z4308,Z504,Z504⟩,⟨(R u27 Z1377 27),Z5509,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),Z6769,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3265,Z7657,Z3265,Z3265⟩⟩,⟨⟨(R u110 (R u80 Z701 80) 110),Z4508,(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1537,(R (R Z6022 u55 55) u119 119),Z1537,Z1537⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6950,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4708,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,Z6264,Z1819,Z1819⟩,⟨Z2758,(R Z7151 u128 128),Z2758,Z2758⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4146,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5333 u112 112),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1997 101),(R (R Z6594 u55 55) u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),(R (R Z7368 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4344 u22 22) u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5584,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),Z6829,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3281,(R (R (R Z7732 u55 55) u119 119) u128 128),Z3281,Z3281⟩⟩,⟨⟨Z738,Z4540,Z738,Z738⟩,⟨(R u27 Z1554 27),Z6081,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u52 52),(R Z6991 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u116 Z1025 116),(R Z4962 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1856 116),Z6369,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2802,(R (R Z7213 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z392 72),Z4210,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1249,(R Z5419 u22 22),Z1249,Z1249⟩,⟨(R u57 Z2076 57),(R (R Z6701 u55 55) u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3105,(R (R Z7510 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z605,(R Z4394 u112 112),Z605,Z605⟩,⟨(R u21 Z1455 21),Z5750,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2313 101),(R Z6862 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3339,(R (R Z7774 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z770,Z4582,Z770,Z770⟩,⟨(R u91 Z1597 91),Z6125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R (R Z7029 u55 55) u119 119),Z2584,Z2584⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨Z1136,(R Z5098 u22 22),Z1136,Z1136⟩,⟨(R u101 Z1892 101),Z6458,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2918 57),(R (R Z7263 u55 55) u119 119),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4260,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,(R Z5462 u22 22),Z1344,Z1344⟩,⟨(R u108 Z2147 108),Z6738,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3183 u46 46),(R (R Z7564 u55 55) u119 119),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z644 u5 5),Z4456,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1507,Z5973,Z1507,Z1507⟩,⟨Z2388,Z6907,Z2388,Z2388⟩,Z3385⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4624 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,(R Z6166 u128 128),Z1659,Z1659⟩,⟨(R u116 Z2679 116),Z7056,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29522 ok29522)
