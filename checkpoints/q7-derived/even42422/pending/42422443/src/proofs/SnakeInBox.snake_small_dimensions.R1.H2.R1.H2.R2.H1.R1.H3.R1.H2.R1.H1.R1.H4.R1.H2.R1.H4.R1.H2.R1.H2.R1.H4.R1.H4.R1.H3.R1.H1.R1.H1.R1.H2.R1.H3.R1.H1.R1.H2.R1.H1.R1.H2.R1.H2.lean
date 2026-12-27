import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s15549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 639585917903945736) (lf 57349) (lf 57349)) (node (lf 132503030849705) (lf 1048646) (lf 132503030849705) (lf 132503030849705)) (lf 13503516619794991923246) (lf 138551888470140)) (node (node (lf 1269899) (lf 738667313292935180) (lf 1269899) (lf 1269899)) (lf 104466155454618) (lf 70926889558109) (lf 16107995236)) (node (node (lf 6862900449933387776138) (lf 78073916260366) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1925325) (lf 3408175) (lf 1144052859924365436)) (node (node (lf 31338833158153) (lf 84668704145434) (lf 31338833158153) (lf 31338833158153)) (lf 15772442787) (lf 3473779) (lf 1466428))) (node (node (node (lf 1597579) (lf 9127460872) (lf 1597579) (lf 1597579)) (node (lf 417811) (lf 1062946276331012144) (lf 417811) (lf 417811)) (lf 1007667) (lf 98967321215016)) (node (node (lf 86871016292486) (lf 1062926485121712140) (lf 86871016292486) (lf 86871016292486)) (lf 68723839311925) (lf 140204511772910) (lf 131954818482216)) (node (node (lf 10537361549) (lf 8781388850795878055956) (lf 10537361549) (lf 10537361549)) (lf 7449862223) (lf 3375425) (lf 9396215820)) (node (node (lf 1417261) (lf 11006509092) (lf 1417261) (lf 1417261)) (lf 134156258156708) (lf 10470121500) (lf 15973376110))) (node (node (node (lf 9463472261) (lf 1071931486695702536) (lf 9463472261) (lf 9463472261)) (node (lf 516147) (lf 129749620588614) (lf 516147) (lf 516147)) (lf 8389566565) (lf 138550008840236)) (node (node (lf 6641530511650192507012) (lf 6493920524759159963662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953575611) (lf 3416479) (lf 1080969475362652206)) (node (node (lf 1581213) (lf 81370035126292) (lf 1581213) (lf 1581213)) (lf 12544308438262509879316) (lf 3244363) (lf 12013699092)) (node (node (lf 96768634421388) (lf 90166262366244) (lf 96768634421388) (lf 96768634421388)) (lf 1925227) (lf 14228217940) (lf 5369282611))) (node (node (node (lf 11208351879) (lf 6051225687487578062860) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361316282518) (lf 130850474541148) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2040055) (lf 138550948364346)) (node (node (lf 1253527) (lf 9530032142) (lf 1253527) (lf 1253527)) (lf 1728707) (lf 3326223) (lf 131956697792612)) (node (node (lf 8412490009117514285188) (lf 8781388854094412939290) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8255168603) (lf 3162463) (lf 12013830180)) (node (node (lf 855780697969049742) (lf 11811930160) (lf 855780697969049742) (lf 855780697969049742)) (lf 132507057823917) (lf 109961632899100) (lf 16576938064)))) (node (node (node (node (lf 9518673074317735018500) (lf 666607517949919240) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 132504104607917) (lf 15972810832) (lf 132504104607917) (lf 132504104607917)) (lf 140203907735727) (lf 1135032463510175844)) (node (node (lf 1206988891270258698) (lf 9395896332) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 35738222026805) (lf 68726792364093) (lf 16644964472)) (node (node (lf 1286173) (lf 84672327663636) (lf 1286173) (lf 1286173)) (lf 1925339) (lf 3309873) (lf 9127223304)) (node (node (lf 97318121824421) (lf 84668704227354) (lf 97318121824421) (lf 97318121824421)) (lf 893029) (lf 3424633) (lf 655411))) (node (node (node (lf 7158066364012550996100) (lf 130851011411976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466515) (lf 1071953475720151088) (lf 1466515) (lf 1466515)) (lf 2007219) (lf 126455112319016)) (node (node (lf 1204243) (lf 76972122832908) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 70927023841401) (lf 1117024660258488360)) (node (node (lf 52228882915343) (lf 9932767252) (lf 52228882915343) (lf 52228882915343)) (lf 22549241934) (lf 3178821) (lf 98415686500364)) (node (node (lf 33538393350157) (lf 130852890460196) (lf 33538393350157) (lf 33538393350157)) (lf 135255904018658) (lf 11275427880) (lf 96762392371248))) (node (node (node (lf 11074117765) (lf 639588119208902668) (lf 11074117765) (lf 11074117765)) (node (lf 1515699) (lf 130849266450502) (lf 1515699) (lf 1515699)) (lf 16980582645) (lf 105565196386356)) (node (node (lf 7822230220957885309060) (lf 666610818766503950) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325103) (lf 3211529) (lf 9298023803242437673012)) (node (node (lf 1017911383462019235) (lf 81372451045396) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 52232641372183) (lf 3211601) (lf 98416223453204)) (node (node (lf 1433647) (lf 1062939679261425700) (lf 1433647) (lf 1433647)) (lf 7449960547) (lf 15436636262) (lf 16576659526))) (node (node (node (lf 110512261243017) (lf 693631313797922828) (lf 110512261243017) (lf 110512261243017)) (lf 8120705081) (lf 136905708437688) (lf 136352327729216)) (node (node (lf 101715094446217) (lf 129751902421006) (lf 101715094446217) (lf 101715094446217)) (lf 21744091140) (lf 3375385) (lf 131956832010342)) (node (node (lf 3154452519) (lf 10335420442) (lf 3154452519) (lf 3154452519)) (lf 51133398294557) (lf 3178857) (lf 98417297113124)) (node (node (lf 1071961176664227982) (lf 573500) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139104127590605) (lf 1035920282600914984) (lf 135805524770924)))) (node (node (node (node (lf 1335429) (lf 738665109706276872) (lf 1335429) (lf 1335429)) (node (lf 1080961229026328744) (lf 15972810844) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1144046262788341934) (lf 16107372568)) (node (node (lf 918828891447050372) (lf 130851279847436) (lf 918828891447050372) (lf 918828891447050372)) (lf 33539064504365) (lf 139105000128748) (lf 139654620758136)) (node (node (lf 33537051025421) (lf 693635712649740308) (lf 33537051025421) (lf 33537051025421)) (lf 15906480269) (lf 3359031) (lf 98415418146824)) (node (node (lf 97318121808009) (lf 1071941381092245530) (lf 97318121808009) (lf 97318121808009)) (lf 7315693605) (lf 3391869) (lf 753715))) (node (node (node (lf 2483101701) (lf 8707655911099364409352) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337364) (lf 129749620588604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2056371) (lf 139649252048936)) (node (node (lf 10403111059) (lf 1062926485121892364) (lf 10403111059) (lf 10403111059)) (lf 95507501207548606221221916) (lf 1729453183866994808) (lf 7084387488397454164012)) (node (node (lf 10551960982613777367054) (lf 130851816718356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5839167571) (lf 3293509) (lf 1062947927746248716)) (node (node (lf 59927477723173) (lf 792723700545093668) (lf 59927477723173) (lf 59927477723173)) (lf 1108016365720846502) (lf 13087653934) (lf 1062947930162167856))) (node (node (node (lf 4764803079) (lf 6051198665889813790732) (lf 4764803079) (lf 4764803079)) (node (lf 2023609) (lf 6308986960) (lf 2023609) (lf 2023609)) (lf 16980549861) (lf 16107601972)) (node (node (lf 10671546515) (lf 90169483231246) (lf 10671546515) (lf 10671546515)) (lf 17114325167) (lf 3195149) (lf 1080989267377553466)) (node (node (lf 88255274378863047984037892) (lf 1071938082557378580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1745097) (lf 3490133) (lf 10335182874)) (node (node (lf 91277957943850287122137102) (lf 1071946878650400804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 68726792478821) (lf 16644137080) (lf 135805524607046))) (node (node (node (lf 7379454317793297612932) (lf 693631317019148300) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416622761) (lf 16980599019) (lf 15436677222)) (node (node (lf 1515673) (lf 792711606051405838) (lf 1515673) (lf 1515673)) (lf 1468229558850871302) (lf 3162395) (lf 139654084493438)) (node (node (lf 15503515811) (lf 792718200839471130) (lf 15503515811) (lf 15503515811)) (lf 1567320846287716380) (lf 3244397) (lf 98417297309732)) (node (node (lf 35737416622121) (lf 15838576700) (lf 35737416622121) (lf 35737416622121)) (lf 9298240007368016167116) (lf 109964250480692) (lf 6051162634893771505672)))) (node (node (node (node (lf 1335431) (lf 8781388844198808289288) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 1048670) (lf 1466419) (lf 1466419)) (lf 132507124990128) (lf 136349911810076)) (node (node (lf 9961593097067773902854) (lf 76971988451340) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 68723570860077) (lf 16980541676) (lf 7084324435803647606824)) (node (node (lf 51129237020685) (lf 738671707447132180) (lf 51129237020685) (lf 51129237020685)) (lf 5436465167) (lf 3440955) (lf 806234502648332300)) (node (node (lf 792726454291169416) (lf 1071941382300352538) (lf 792726454291169416) (lf 792726454291169416)) (lf 1099008066820260004) (lf 3211649) (lf 2023518))) (node (node (node (lf 106501) (lf 74775381196808) (lf 106501) (lf 106501)) (node (lf 1098979476296319140) (lf 6308888646) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9224480056518695862450) (lf 13423181868)) (node (node (lf 29139004497941) (lf 8781713105571002810380) (lf 29139004497941) (lf 29139004497941)) (lf 4228341807) (lf 3195139) (lf 9298023798844391161900)) (node (node (lf 12819095695) (lf 81370034962452) (lf 12819095695) (lf 12819095695)) (lf 1744981) (lf 3227975) (lf 98415820636174)) (node (node (lf 97318390243469) (lf 90166128066596) (lf 97318390243469) (lf 97318390243469)) (lf 8120999977) (lf 12886040640) (lf 5369200691))) (node (node (node (lf 9597689991) (lf 666609716033650700) (lf 9597689991) (lf 9597689991)) (node (lf 1564839) (lf 130849266450512) (lf 1564839) (lf 1564839)) (lf 991351) (lf 13423296570)) (node (node (lf 1261038683667218452) (lf 8707601871202370748430) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 11806492703664705601592) (lf 3326221) (lf 1117024661869101120)) (node (node (lf 125905692598437) (lf 738675005310926874) (lf 125905692598437) (lf 125905692598437)) (lf 2039961) (lf 3244381) (lf 84667764465690)) (node (node (lf 131404458762415) (lf 11811651632) (lf 131404458762415) (lf 131404458762415)) (lf 13429788191944845590572) (lf 17046790270) (lf 129754385449040))) (node (node (node (lf 122891) (lf 738667310877016076) (lf 122891) (lf 122891)) (lf 16711622825) (lf 17114816731) (lf 17047289982)) (node (node (lf 85232590831888008332066826) (lf 78073916080142) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 876635) (lf 3309861) (lf 1117024664419237990)) (node (node (lf 1384489) (lf 84667093450778) (lf 1384489) (lf 1384489)) (lf 12913288357382577635406) (lf 3482023) (lf 12013928496)) (node (node (lf 1369129474381430824) (lf 753734) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9298226494919463764140) (lf 117661167542358) (lf 630578723212591112))))) (node (node (node (node (node (lf 90117) (lf 5682263782215928414216) (lf 90117) (lf 90117)) (node (lf 132504104607919) (lf 753744) (lf 132504104607919) (lf 132504104607919)) (lf 13503584176538181550126) (lf 131955623551060)) (node (node (lf 1155085) (lf 96766418878476) (lf 1155085) (lf 1155085)) (lf 137451705688242) (lf 70926889492573) (lf 136354743648356)) (node (node (lf 8043492070650799079562) (lf 1071934784022495246) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1679499) (lf 3440943) (lf 2023475)) (node (node (lf 2751766537) (lf 1071941381092065306) (lf 2751766537) (lf 2751766537)) (lf 8634112179769926238370) (lf 3506547) (lf 573491))) (node (node (node (lf 1335443) (lf 9127559176) (lf 1335443) (lf 1335443)) (node (lf 1482931) (lf 1062946276331094064) (lf 1482931) (lf 1482931)) (lf 111830139851395718072385586) (lf 102265856147496)) (node (node (lf 95667109314694) (lf 1071933684510670860) (lf 95667109314694) (lf 95667109314694)) (lf 35738221912093) (lf 1148555360443678910) (lf 1117002670025932840)) (node (node (lf 86322065875085) (lf 738671711339446292) (lf 86322065875085) (lf 86322065875085)) (lf 6375989263) (lf 3440961) (lf 16577036300)) (node (node (lf 33538393350181) (lf 11006607396) (lf 33538393350181) (lf 33538393350181)) (lf 1892455) (lf 13087506460) (lf 16577839214))) (node (node (node (lf 10000343173) (lf 6051171644292049518604) (lf 10000343173) (lf 10000343173)) (node (lf 417815) (lf 130849266434118) (lf 417815) (lf 417815)) (lf 8389566517) (lf 139649520484396)) (node (node (lf 7822122132367603810436) (lf 666610814203101198) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953575599) (lf 3547567) (lf 1144046258425413678)) (node (node (lf 1581209) (lf 81370169344020) (lf 1581209) (lf 1581209)) (lf 134154714497172) (lf 3260747) (lf 16577101844)) (node (node (lf 129754184655012) (lf 1062939679261327396) (lf 129754184655012) (lf 129754184655012)) (lf 7449976939) (lf 14362435670) (lf 12013142086))) (node (node (node (lf 1122313) (lf 84671790792716) (lf 1122313) (lf 1122313)) (lf 4362543157) (lf 2089207) (lf 13423345728)) (node (node (lf 10268876937) (lf 9530114062) (lf 10268876937) (lf 10268876937)) (lf 1859779) (lf 3391763) (lf 1117018065336205412)) (node (node (lf 8412526037914533249156) (lf 738675009874329626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6376087579) (lf 3277151) (lf 16577232932)) (node (node (lf 1071953480082833550) (lf 129754184122416) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 139104396091597) (lf 109961767116830) (lf 129754385449052)))) (node (node (node (node (lf 1106053) (lf 8707529810309797806088) (lf 1106053) (lf 1106053)) (node (lf 132504104607913) (lf 1048656) (lf 132504104607913) (lf 132504104607913)) (lf 1144046262788374758) (lf 1144039662764933220)) (node (node (lf 9887652997285959254020) (lf 9395994636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 35738222026797) (lf 114852675792889672658419804) (lf 16913399932)) (node (node (lf 15944730714125) (lf 693635710502256660) (lf 15944730714125) (lf 15944730714125)) (lf 1794187) (lf 3375413) (lf 12013600776)) (node (node (lf 92919941079177) (lf 1071941381092147226) (lf 92919941079177) (lf 92919941079177)) (lf 7315693605) (lf 3449251) (lf 1466448))) (node (node (node (lf 1089541) (lf 9127854088) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 1071953475720167472) (lf 1482805) (lf 1482805)) (lf 2056439) (lf 16107503656)) (node (node (lf 1812111379) (lf 1071933684510752780) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 70927023841345) (lf 6862999537914772619308)) (node (node (lf 52228882882575) (lf 9932865556) (lf 52228882882575) (lf 52228882882575)) (lf 22549241934) (lf 3195205) (lf 135799081844748)) (node (node (lf 59927477755949) (lf 11006902308) (lf 59927477755949) (lf 59927477755949)) (lf 1108016365720846502) (lf 13087604776) (lf 98418102501424))) (node (node (node (lf 11074183301) (lf 8781289767206029213708) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 8590704710) (lf 1564857) (lf 1564857)) (lf 16712114405) (lf 13423247412)) (node (node (lf 2080579607) (lf 84671925010446) (lf 2080579607) (lf 2080579607)) (lf 12819325087) (lf 3227913) (lf 1144046258828066868)) (node (node (lf 1351717) (lf 81370169442324) (lf 1351717) (lf 1351717)) (lf 12618104422856248672278) (lf 3244369) (lf 81370034888724)) (node (node (lf 61027123601455) (lf 1071946878650384420) (lf 61027123601455) (lf 61027123601455)) (lf 8255299691) (lf 1966091) (lf 129749620408371))) (node (node (node (lf 756688309476966532) (lf 693631314603229196) (lf 756688309476966532) (lf 756688309476966532)) (lf 3825541145) (lf 8523849851) (lf 138551351017536)) (node (node (lf 10268876937) (lf 130851414065166) (lf 10268876937) (lf 10268876937)) (lf 178127595274244) (lf 3408153) (lf 1117019164847833190)) (node (node (lf 6912598055) (lf 10335518746) (lf 6912598055) (lf 6912598055)) (lf 68725718556701) (lf 3309929) (lf 135800692457508)) (node (node (lf 1450033) (lf 655420) (lf 1450033) (lf 1450033)) (lf 139104127590573) (lf 131952670761000) (lf 130850474614894)))) (node (node (node (node (lf 1597573) (lf 738665111048454152) (lf 1597573) (lf 1597573)) (node (lf 1080969475564880044) (lf 1048668) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1144045712696983726) (lf 94568469331996)) (node (node (lf 918828892453707914) (lf 9396289548) (lf 918828892453707914) (lf 918828892453707914)) (lf 33539064504349) (lf 16980590836) (lf 139654889193596)) (node (node (lf 51129237069837) (lf 8707556838504631844884) (lf 51129237069837) (lf 51129237069837)) (lf 5436465223) (lf 3408183) (lf 135798813491208)) (node (node (lf 101716168319113) (lf 84670986027034) (lf 101716168319113) (lf 101716168319113)) (lf 130307497681061) (lf 3416479) (lf 1466460))) (node (node (node (lf 73733) (lf 74771488800776) (lf 73733) (lf 73733)) (node (lf 93091568007182266614972436) (lf 130849266434108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1859795) (lf 98967589650476)) (node (node (lf 7748434236364146507923) (lf 76974404632588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95509714816837451367415836) (lf 1729453183866994752) (lf 9297996777246626889772)) (node (node (lf 10671579287) (lf 792714903646765076) (lf 10671579287) (lf 10671579287)) (lf 5704933395) (lf 3342661) (lf 1112518859728715788)) (node (node (lf 59926403915789) (lf 792723700679311396) (lf 59926403915789) (lf 59926403915789)) (lf 8121016421) (lf 12080734260) (lf 1112518862144634928))) (node (node (node (lf 4764852231) (lf 81373255860236) (lf 4764852231) (lf 4764852231)) (node (lf 1564851) (lf 129749620588624) (lf 1564851) (lf 1564851)) (lf 16980549813) (lf 136351522422836)) (node (node (lf 10671546503) (lf 738668408912248846) (lf 10671546503) (lf 10671546503)) (lf 17114325151) (lf 3244301) (lf 1026930679088971840)) (node (node (lf 88255274414894044227608580) (lf 8781713109969049321492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 2040021) (lf 3408215) (lf 12013748250)) (node (node (lf 97318524477583) (lf 8781713118765142343716) (lf 97318524477583) (lf 97318524477583)) (lf 1639378441399517284) (lf 16644595832) (lf 12013535302))) (node (node (node (lf 900812294652502150) (lf 90169349013516) (lf 900812294652502150) (lf 900812294652502150)) (lf 16711622837) (lf 16980599003) (lf 1966280)) (node (node (lf 12416393353) (lf 78070023684110) (lf 12416393353) (lf 12416393353)) (lf 1646728) (lf 3244315) (lf 9298185950421209350228)) (node (node (lf 11745419399) (lf 792718202986954778) (lf 11745419399) (lf 11745419399)) (lf 12839492372788973043740) (lf 3309933) (lf 1071946879254511652)) (node (node (lf 11215908654132681343016) (lf 15972810812) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9298240007368016167084) (lf 131953878720570) (lf 76974940848136)))) (node (node (node (node (lf 1597575) (lf 96766150443016) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 96762392526896) (lf 434227) (lf 434227)) (lf 16175186096) (lf 138548935098396)) (node (node (lf 9961593105863866925062) (lf 76971183226892) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 68723570860061) (lf 2089087) (lf 8412490009113151242280)) (node (node (lf 51131384569877) (lf 738671708118220820) (lf 51131384569877) (lf 51131384569877)) (lf 6375989319) (lf 3277117) (lf 1112479277309526028)) (node (node (lf 828755251310133384) (lf 96768029491236) (lf 828755251310133384) (lf 828755251310133384)) (lf 129757741858980) (lf 3309953) (lf 15839158380))) (node (node (node (lf 2483200005) (lf 1062924286098538504) (lf 2483200005) (lf 2483200005)) (node (lf 1098979476296319124) (lf 130849266335814) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 8389599349) (lf 125355869110316)) (node (node (lf 46731190542357) (lf 1071933685718958092) (lf 46731190542357) (lf 46731190542357)) (lf 4228341791) (lf 3227907) (lf 8486529189186280128556)) (node (node (lf 87421577519247) (lf 1062930883168141332) (lf 87421577519247) (lf 87421577519247)) (lf 6241820755) (lf 3260743) (lf 78073312100366)) (node (node (lf 130304007577765) (lf 1062939679261245476) (lf 130304007577765) (lf 130304007577765)) (lf 197918938923048) (lf 13087801408) (lf 6174507059))) (node (node (node (lf 10134560903) (lf 666609716838957068) (lf 10134560903) (lf 10134560903)) (node (lf 1368215) (lf 130850474541136) (lf 1368215) (lf 1368215)) (lf 1040503) (lf 125356808634426)) (node (node (lf 1261038683667202056) (lf 738668412804562958) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12953575601) (lf 3162383) (lf 1135039060378615872)) (node (node (lf 125906229469349) (lf 738675007458410522) (lf 125906229469349) (lf 125906229469349)) (lf 1117010369560772760) (lf 3277149) (lf 84668569772058)) (node (node (lf 131403519221903) (lf 11811733552) (lf 131403519221903) (lf 131403519221903)) (lf 1639378441399468076) (lf 17047249022) (lf 8590590003))) (node (node (node (lf 221195) (lf 738667311011233804) (lf 221195) (lf 221195)) (lf 16711622809) (lf 17114816699) (lf 16107864148)) (node (node (lf 85232590957988797898440714) (lf 1071934784022380558) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1486246157188972554) (lf 3375405) (lf 1144046262183510118)) (node (node (lf 22542605918217) (lf 84668569845786) (lf 22542605918217) (lf 22542605918217)) (lf 12913288357382577569822) (lf 3359091) (lf 11812134960)) (node (node (lf 1369129474381414440) (lf 770118) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298240007367613317292) (lf 125357748936804) (lf 5460875831733246869512))))) (node (node (node (node (node (lf 286725) (lf 81372987424776) (lf 286725) (lf 286725)) (node (lf 106114751766697) (lf 770128) (lf 106114751766697) (lf 106114751766697)) (lf 140203907735787) (lf 131956697292900)) (node (node (lf 1206980094170578948) (lf 9395732492) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1126004372998078618) (lf 70926889492541) (lf 138553766936676)) (node (node (lf 8043618172539944263818) (lf 1071934785230585870) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1794243) (lf 3178801) (lf 806221308240166920)) (node (node (lf 3825606697) (lf 84670985846810) (lf 3825606697) (lf 3825606697)) (lf 1876069) (lf 3539315) (lf 1466438))) (node (node (node (lf 1597587) (lf 9127575560) (lf 1597587) (lf 1597587)) (node (lf 1532083) (lf 96763332231216) (lf 1532083) (lf 1532083)) (lf 2056437) (lf 13423149096)) (node (node (lf 95668115988618) (lf 76974404452364) (lf 95668115988618) (lf 95668115988618)) (lf 68723839311917) (lf 140204511772862) (lf 1080989266169593896)) (node (node (lf 10537312397) (lf 9932603412) (lf 10537312397) (lf 10537312397)) (lf 7449731087) (lf 3522881) (lf 98415686418444)) (node (node (lf 26941055082509) (lf 11006623780) (lf 26941055082509) (lf 26941055082509)) (lf 7449927751) (lf 10604339230) (lf 96761050193968))) (node (node (node (lf 11074084997) (lf 78074720927756) (lf 11074084997) (lf 11074084997)) (node (lf 974871) (lf 8590688326) (lf 974871) (lf 974871)) (lf 7852564565) (lf 16107552814)) (node (node (lf 7822230220957885309074) (lf 666610816484802574) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575583) (lf 3383707) (lf 7084387492795500675124)) (node (node (lf 105563720745112) (lf 1062930883168305172) (lf 105563720745112) (lf 105563720745112)) (lf 1761367) (lf 3293515) (lf 81367887405076)) (node (node (lf 129754184654988) (lf 90168544067620) (lf 129754184654988) (lf 129754184654988)) (lf 7315742819) (lf 15301959780) (lf 16576544838))) (node (node (node (lf 1188963496369373188) (lf 693631312455745548) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 3825639465) (lf 2023655) (lf 125357211287616)) (node (node (lf 12416393365) (lf 9530212366) (lf 12416393365) (lf 12416393365)) (lf 21744091220) (lf 3227925) (lf 1135032463845720164)) (node (node (lf 8412526040113556504708) (lf 96767358402586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16846119067) (lf 3318163) (lf 90163980427300)) (node (node (lf 1071961176731410574) (lf 130853695766576) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 139104396091565) (lf 131951999672350) (lf 1071986465699643500)))) (node (node (node (node (lf 1138821) (lf 84671522357256) (lf 1138821) (lf 1138821)) (node (lf 864788446912544936) (lf 770140) (lf 864788446912544936) (lf 864788446912544936)) (lf 1080995317913796782) (lf 131956831969382)) (node (node (lf 774704907278172292) (lf 9396011020) (lf 774704907278172292) (lf 774704907278172292)) (lf 35738222026781) (lf 114852675792889672658419772) (lf 17047617662)) (node (node (lf 33537051025429) (lf 693635711173345300) (lf 33537051025429) (lf 33537051025429)) (lf 1925259) (lf 3391797) (lf 16577003528)) (node (node (lf 97318121824393) (lf 84670985928730) (lf 97318121824393) (lf 97318121824393)) (lf 958565) (lf 3187075) (lf 974928))) (node (node (node (lf 872488965) (lf 792708306576998408) (lf 872488965) (lf 872488965)) (node (lf 33538661720085) (lf 6174588988) (lf 33538661720085) (lf 33538661720085)) (lf 2023635) (lf 136350717116456)) (node (node (lf 82814444134824463330082835) (lf 76974404534284) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810909) (lf 70927023808577) (lf 7084360466799689891884)) (node (node (lf 52231030431759) (lf 9932881940) (lf 52231030431759) (lf 52231030431759)) (lf 22549241934) (lf 3227973) (lf 98415686680588)) (node (node (lf 59926672416781) (lf 792723699068698660) (lf 59926672416781) (lf 59926672416781)) (lf 135255434215590) (lf 11543863340) (lf 96763197677616))) (node (node (node (lf 1105927) (lf 639588121490604044) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 1071986461069115462) (lf 1515687) (lf 1515687)) (lf 16712114389) (lf 116560312827956)) (node (node (lf 5838675991) (lf 693632414249074702) (lf 5838675991) (lf 5838675991)) (lf 17114325179) (lf 3326217) (lf 9298023806540972556346)) (node (node (lf 55528088969251) (lf 1062930883168403476) (lf 55528088969251) (lf 55528088969251)) (lf 1761481) (lf 3293521) (lf 1062947928283119636)) (node (node (lf 61026184060943) (lf 90168544165924) (lf 61026184060943) (lf 61026184060943)) (lf 16040960235) (lf 1966219) (lf 129754385449030))) (node (node (node (lf 900803497552822404) (lf 693631314737446924) (lf 900803497552822404) (lf 900803497552822404)) (lf 8120639513) (lf 8389615675) (lf 139650862661696)) (node (node (lf 12416393353) (lf 9530507278) (lf 12416393353) (lf 12416393353)) (lf 1468229559387799623) (lf 3424537) (lf 136355549610104)) (node (node (lf 11745435815) (lf 10335535130) (lf 11745435815) (lf 11745435815)) (lf 1567320846287716436) (lf 3178861) (lf 98417297195044)) (node (node (lf 26941189365801) (lf 753724) (lf 26941189365801) (lf 26941189365801)) (lf 130307497500845) (lf 131953073414190) (lf 5239505895649074839560)))) (node (node (node (node (lf 1138823) (lf 738665111853760520) (lf 1138823) (lf 1138823)) (node (lf 1080969475564880040) (lf 15838576734) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 132507192107185) (lf 125354795368476)) (node (node (lf 7527046286980775231620) (lf 792710504929165324) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 68723570860085) (lf 16980590828) (lf 1080989265364287516)) (node (node (lf 51131384569883) (lf 90169885884436) (lf 51131384569883) (lf 51131384569883)) (lf 6376005711) (lf 3424567) (lf 74772965122056)) (node (node (lf 101716705222793) (lf 1071941381092261914) (lf 101716705222793) (lf 101716705222793)) (lf 134706081079461) (lf 3539325) (lf 2023516))) (node (node (node (lf 1409392645) (lf 74772965195784) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 129749620604988) (lf 101716973625493) (lf 101716973625493)) (lf 1859763) (lf 102266124582956)) (node (node (lf 1220629) (lf 1062926485121908748) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 1729453183732744256) (lf 8486367059599694495788)) (node (node (lf 10671579279) (lf 8707655917696434176020) (lf 10671579279) (lf 10671579279)) (lf 14698569875) (lf 3162439) (lf 1071955127001006092)) (node (node (lf 59927477723149) (lf 1062939679261163556) (lf 59927477723149) (lf 59927477723149)) (lf 6913040425) (lf 12483387450) (lf 12013060156))) (node (node (node (lf 4764917767) (lf 666609714691473420) (lf 4764917767) (lf 4764917767)) (node (lf 1466535) (lf 130849266434128) (lf 1466535) (lf 1466535)) (lf 16443547829) (lf 138550545711156)) (node (node (lf 1253401) (lf 738668409583337486) (lf 1253401) (lf 1253401)) (lf 1581121) (lf 3260685) (lf 131954818678848)) (node (node (lf 125905424130211) (lf 1071938083765469204) (lf 125905424130211) (lf 125905424130211)) (lf 2040009) (lf 3178845) (lf 16577151002)) (node (node (lf 131403519221927) (lf 1062939680603734052) (lf 131403519221927) (lf 131403519221927)) (lf 1639370194860933164) (lf 16912572540) (lf 16576938054))) (node (node (node (lf 900812294652502148) (lf 738667308729532428) (lf 900812294652502148) (lf 900812294652502148)) (lf 12953526441) (lf 16980598971) (lf 16644636792)) (node (node (lf 32437673631771) (lf 1071934784022216718) (lf 32437673631771) (lf 32437673631771)) (lf 745551) (lf 3408159) (lf 1080990369707769956)) (node (node (lf 15503581351) (lf 792718203121172506) (lf 15503581351) (lf 15503581351)) (lf 52232909938719) (lf 3285391) (lf 98417297588260)) (node (node (lf 1369121227842879528) (lf 1048636) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8855504637150434525356) (lf 131954281373760) (lf 630578720930889736)))) (node (node (node (node (lf 1204363) (lf 9127297032) (lf 1204363) (lf 1204363)) (node (lf 483379) (lf 96763197833264) (lf 483379) (lf 483379)) (lf 16175169712) (lf 139648446742556)) (node (node (lf 9961593105864873598986) (lf 76971988533260) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 35738221977645) (lf 70927023726687) (lf 1026930677478359080)) (node (node (lf 51131384569869) (lf 738671709057744916) (lf 51131384569869) (lf 51131384569869)) (lf 7449731143) (lf 3309885) (lf 9395658764)) (node (node (lf 828759099802173576) (lf 11006345252) (lf 828759099802173576) (lf 828759099802173576)) (lf 134155788370084) (lf 10201686040) (lf 16577822828))) (node (node (node (lf 172037) (lf 74775381278728) (lf 172037) (lf 172037)) (node (lf 466967) (lf 8590590022) (lf 466967) (lf 466967)) (lf 8121131093) (lf 16107536428)) (node (node (lf 46732801155093) (lf 5682263785514463297550) (lf 46732801155093) (lf 46732801155093)) (lf 4228243487) (lf 3252619) (lf 9150611975841031946284)) (node (node (lf 10671595673) (lf 1071938082557181972) (lf 10671595673) (lf 10671595673)) (lf 7852499029) (lf 3162443) (lf 806234503185203220)) (node (node (lf 130304007577741) (lf 1071946878650204196) (lf 130304007577741) (lf 130304007577741)) (lf 197920146898984) (lf 1638539) (lf 6308724787))) (node (node (node (lf 11208302727) (lf 8707529812508821061644) (lf 11208302727) (lf 11208302727)) (node (lf 2023591) (lf 130849266450524) (lf 2023591) (lf 2023591)) (lf 974951) (lf 16107651130)) (node (node (lf 84122774184073) (lf 96766553096206) (lf 84122774184073) (lf 84122774184073)) (lf 12953526449) (lf 3244303) (lf 1144046259633373248)) (node (node (lf 6641602578041397330052) (lf 738675007592628250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6376104027) (lf 3293533) (lf 1062947928685772826)) (node (node (lf 131403384938639) (lf 11811815472) (lf 131403384938639) (lf 131403384938639)) (lf 139104396091621) (lf 109964250251288) (lf 12013535312))) (node (node (node (lf 1155211) (lf 8707601870102859120652) (lf 1155211) (lf 1155211)) (lf 11585104751533025091634) (lf 16846250171) (lf 16107880534)) (node (node (lf 85232590957989897410068490) (lf 78073916162062) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1679555) (lf 3440941) (lf 1135043461646352504)) (node (node (lf 2751782921) (lf 1062934181703024666) (lf 2751782921) (lf 2751782921)) (lf 15504023779) (lf 3391859) (lf 16577331248)) (node (node (lf 97318524526761) (lf 15838576710) (lf 97318524526761) (lf 97318524526761)) (lf 1957999) (lf 16107765899) (lf 6051171642093026263048))))) (node (node (node (node (node (lf 286727) (lf 666607517010395144) (lf 286727) (lf 286727)) (node (lf 132503030833321) (lf 15838576720) (lf 132503030833321) (lf 132503030833321)) (lf 140203907735783) (lf 1117018065000661092)) (node (node (lf 1206988890263601156) (lf 9395814412) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 137451504287898) (lf 70926889361469) (lf 16108011622)) (node (node (lf 8043618171440365453450) (lf 6051225691885624573972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1925315) (lf 3211569) (lf 666607515064238088)) (node (node (lf 3288670217) (lf 84668570009626) (lf 3288670217) (lf 3288670217)) (lf 827491) (lf 3252619) (lf 2023494))) (node (node (node (lf 1597603) (lf 129751499767816) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 1062946276331192368) (lf 1466531) (lf 1466531)) (lf 2007267) (lf 125355600674856)) (node (node (lf 783713206178758790) (lf 76971988615180) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723839311901) (lf 140204243271870) (lf 1080990365681238056)) (node (node (lf 1302559) (lf 9932685332) (lf 1302559) (lf 1302559)) (lf 22549241934) (lf 3547567) (lf 135799081762828)) (node (node (lf 59926672416805) (lf 129753378816036) (lf 59926672416805) (lf 59926672416805)) (lf 6912794663) (lf 13087522846) (lf 98418102419504))) (node (node (node (lf 10000375941) (lf 6493893502061884063756) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123072213014) (lf 129749620604998) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7852433461) (lf 102266661453876)) (node (node (lf 7822230218758660702340) (lf 8707529813608332689422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114341567) (lf 3178761) (lf 9297996781644673400884)) (node (node (lf 11208532131) (lf 1071938082557263892) (lf 11208532131) (lf 11208532131)) (lf 52232641470535) (lf 3178833) (lf 81369229582356)) (node (node (lf 1062946280693858444) (lf 90166262464548) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8255283307) (lf 15302418532) (lf 12013240390))) (node (node (node (lf 1188972292462395396) (lf 693631313126834188) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3825639449) (lf 13872528070710259515448) (lf 16107700288)) (node (node (lf 1253525) (lf 9530228750) (lf 1253525) (lf 1253525)) (lf 21743960068) (lf 3277077) (lf 1144039663100477540)) (node (node (lf 8412526040113757855876) (lf 10335256602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 137453652033690) (lf 3514795) (lf 98417297031204)) (node (node (lf 8781505959783715618958) (lf 11812208688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 132507057627309) (lf 1026913083346157608) (lf 1112519965682810988)))) (node (node (node (node (lf 1204357) (lf 90169080578056) (lf 1204357) (lf 1204357)) (node (lf 8855301943827497320616) (lf 15838576732) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1144046262788374702) (lf 126454038577176)) (node (node (lf 918820095354028164) (lf 129751768203276) (lf 918820095354028164) (lf 918820095354028164)) (lf 68723839311931) (lf 139105000128748) (lf 138555109113976)) (node (node (lf 51129237069845) (lf 693635711844433940) (lf 51129237069845) (lf 51129237069845)) (lf 1053962173263921290) (lf 3522869) (lf 74771488727048)) (node (node (lf 101716705222821) (lf 84668704325658) (lf 101716705222821) (lf 101716705222821)) (lf 827429) (lf 3219847) (lf 2023504))) (node (node (node (lf 1409359877) (lf 792708307382304776) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025198314593337380) (lf 130849266253884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2056419) (lf 138549740404776)) (node (node (lf 10403094675) (lf 76972122931212) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 70926889590849) (lf 9297969755648862617644)) (node (node (lf 10551816850382935736334) (lf 129752305074196) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 2752593) (lf 3260741) (lf 135799082024972)) (node (node (lf 33538124849165) (lf 792723699739787300) (lf 33538124849165) (lf 33538124849165)) (lf 135255904018598) (lf 11678081070) (lf 96763331895344))) (node (node (node (lf 1006706695) (lf 5682263784414951669772) (lf 1006706695) (lf 1006706695)) (node (lf 1515671) (lf 129750962896966) (lf 1515671) (lf 1515671)) (lf 16712114357) (lf 125356405981236)) (node (node (lf 5838725143) (lf 693632416530776078) (lf 5838725143) (lf 5838725143)) (lf 12819226783) (lf 3178765) (lf 131954818629690)) (node (node (lf 88255274414894044227608610) (lf 81372451143700) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 2040023) (lf 3342673) (lf 1071938083161489428)) (node (node (lf 11142328850567662002214) (lf 1062939679261442084) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1941613) (lf 1966275) (lf 129750358917190))) (node (node (node (lf 900812293645844612) (lf 8707556834106585333772) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953526453) (lf 17114833147) (lf 15302459492)) (node (node (lf 1253513) (lf 792711604440793102) (lf 1253513) (lf 1253513)) (lf 1468220762757849094) (lf 3522841) (lf 138554572865660)) (node (node (lf 15503532199) (lf 130852219371546) (lf 15503532199) (lf 15503532199)) (lf 1567303803656110108) (lf 3195245) (lf 98417297293348)) (node (node (lf 35737416622125) (lf 770108) (lf 35737416622125) (lf 35737416622125)) (lf 139104127393965) (lf 109963243511860) (lf 5460866824533992112136)))) (node (node (node (node (lf 1204359) (lf 8707601867903835865096) (lf 1204359) (lf 1204359)) (node (lf 1080969475564863656) (lf 15972810846) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16175186156) (lf 16107405340)) (node (node (lf 1171471) (lf 76970512056332) (lf 1171471) (lf 1171471)) (lf 33539064438813) (lf 139105000128748) (lf 1080990365010149406)) (node (node (lf 33537050976269) (lf 6493992585651732906004) (lf 33537050976269) (lf 33537050976269)) (lf 7449747535) (lf 3391803) (lf 806222408020246540)) (node (node (lf 828759099802173604) (lf 8781713113267584204826) (lf 828759099802173604) (lf 828759099802173604)) (lf 134156258156770) (lf 3383707) (lf 1466462))) (node (node (node (lf 2483134469) (lf 1071931485487333384) (lf 2483134469) (lf 2483134469)) (node (lf 828761849185206420) (lf 6174670918) (lf 828761849185206420) (lf 828761849185206420)) (lf 1728691) (lf 105564659515436)) (node (node (lf 46730922074131) (lf 1071933684510867468) (lf 46730922074131) (lf 46730922074131)) (lf 4362592315) (lf 3162371) (lf 1080969475228434476)) (node (node (lf 10671546511) (lf 81368558567444) (lf 10671546511) (lf 10671546511)) (lf 8043744303020015894674) (lf 3211591) (lf 9529876494)) (node (node (lf 11068532865974057410596) (lf 1071946878650122276) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 8121016361) (lf 13087752250) (lf 7986528316))) (node (node (node (lf 4765048839) (lf 666609715362562060) (lf 4765048839) (lf 4765048839)) (node (lf 1466519) (lf 8590688336) (lf 1466519) (lf 1466519)) (lf 16443416757) (lf 105565599039546)) (node (node (lf 1261021641035644936) (lf 738668410388643854) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 70922862567473) (lf 3293453) (lf 1080989267780206656)) (node (node (lf 99517413531813) (lf 90170288537626) (lf 99517413531813) (lf 99517413531813)) (lf 1646745) (lf 3195229) (lf 84666422288410)) (node (node (lf 105015240155279) (lf 1071946879858491428) (lf 105015240155279) (lf 105015240155279)) (lf 1639378441399517228) (lf 16913031292) (lf 6174670899))) (node (node (node (lf 106507) (lf 738667309400621068) (lf 106507) (lf 106507)) (lf 16711688377) (lf 17114816747) (lf 16913072252)) (node (node (lf 85231410240267290920763402) (lf 78071500161038) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 876623) (lf 3195173) (lf 1117024664285020260)) (node (node (lf 15503515783) (lf 8707655920994969059354) (lf 15503515783) (lf 15503515783)) (lf 69825364418591) (lf 3309935) (lf 11811577904)) (node (node (lf 1369129474381430828) (lf 655430) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9298240007368015970476) (lf 116561655914580) (lf 8707493781512778776584)))) (node (node (node (node (lf 1335435) (lf 9127378952) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 96763332050992) (lf 417827) (lf 417827)) (lf 958515) (lf 16107421726)) (node (node (lf 96217938911367) (lf 76972122750988) (lf 96217938911367) (lf 96217938911367)) (lf 35738221977629) (lf 69826438225983) (lf 1035937876733116456)) (node (node (lf 10537361557) (lf 8707601874500905631764) (lf 10537361557) (lf 10537361557)) (lf 5302181903) (lf 3350935) (lf 12013633548)) (node (node (lf 828759099802157192) (lf 11006427172) (lf 828759099802157192) (lf 828759099802157192)) (lf 1099008066820260004) (lf 13087473688) (lf 15972810803))) (node (node (node (lf 303109) (lf 1071931485487595528) (lf 303109) (lf 303109)) (node (lf 974905) (lf 6308986950) (lf 974905) (lf 974905)) (lf 8121131061) (lf 136350985551916)) (node (node (lf 83418980840616371454885892) (lf 81373390077966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8523341855) (lf 3318163) (lf 1144046258291195948)) (node (node (lf 1581215) (lf 81372450963476) (lf 1581215) (lf 1581215)) (lf 6241820693) (lf 3195211) (lf 9932529684)) (node (node (lf 130303739076749) (lf 90168543985700) (lf 130303739076749) (lf 130303739076749)) (lf 197920146882600) (lf 1638595) (lf 130853897093180))) (node (node (node (lf 10134610055) (lf 666609719254876172) (lf 10134610055) (lf 10134610055)) (node (lf 2023575) (lf 1071986461069115484) (lf 2023575) (lf 2023575)) (lf 974935) (lf 136351925076026)) (node (node (lf 10268893321) (lf 9529950222) (lf 10268893321) (lf 10268893321)) (lf 106115624272048) (lf 3293455) (lf 1035953272043389028)) (node (node (lf 8412526040113757855906) (lf 8707601877799440515098) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6241869851) (lf 3342685) (lf 84670985691162)) (node (node (lf 131404458745999) (lf 11811913776) (lf 131404458745999) (lf 131404458745999)) (lf 132507057823949) (lf 131951597019160) (lf 8590909520))) (node (node (node (lf 1171595) (lf 8781388846397831544844) (lf 1171595) (lf 1171595)) (lf 94905178124558541550665754) (lf 2072701) (lf 126459138850916)) (node (node (lf 120407194837147) (lf 1071934784022478862) (lf 120407194837147) (lf 120407194837147)) (lf 1794253) (lf 3457325) (lf 1144050660901109880)) (node (node (lf 3288670245) (lf 1071941381091983386) (lf 3288670245) (lf 3288670245)) (lf 15504007331) (lf 3424627) (lf 491571)) (node (node (lf 106114751783081) (lf 15972810822) (lf 106114751783081) (lf 106114751783081)) (lf 69826438324271) (lf 16107765955) (lf 78074452492296))))))
set_option maxRecDepth 524288 in
private def p15549 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13320b3c32b0a921344042407583662672039c073001601d20afc0510b8900460b3801102bd028e03f806103ba028a301c27101810c6e301831b063a296251dc023018d263e26484d18b1e1342457c1ad13e121ae016886a8ab7156c2ba852e90db263c457811510d9263e088811d131d28e623c84a493a70164021806a8bcb179418d8313140925c608e8a5290d7061c2a9457d8afa108a404c01902c11fee01c838914f117962f289e88dfb155c2a4456f8ade163c2a445e58dfa179237fc1c90a0d17d605f84e58b0e1392278c4f10b1a14a2141c225050515ce2b285730be91bf64fe848913f118162438a40814b01fc05246038bfa28ec1908a388bfb0c5c18a8a488beb0bdc53b45f3884e10bc24b45ef88ea0a0a21cc2e3087117b613a82de8a3715d428d44d98a3e13622f5c03305cd17a618c88e08bcf016453f45578b1e155a2f2c1eb092a107434545e394e60dc22efc07d0bbd178603f85df80b202822ecc02d010d175619781fb0a1215322e8c389071e274a2b5c56b05d1173618180a08b8b00b403345c382fe29f22aec5b30ab9170617e83030b7308a411380288a0f00b40c385068a13159428441e5807207922dac137027209822d9c5650ae51016202830e84cb118c1668264894b118c252427984f20672140c2250501169618585488b4300e42cec0870a570ca4292c4d90a3e153a140c2cb0501144628885d48a2f0b1c16f44cb8b0e132a288c8090b6a02040a0813f0b42169414d80f512e1143e2c7856e84ff087407a827e87070d8c09480f8866f0704043430b8b1e14aa15fca63099d079604282e70383136428f8532803f15842c68546803b14942938594802b16f400a85cd03820afc285801d03ca033420a8494803b0704010801d06160d3419b85cd002a007c006841b083a0f741f2850f08c611bc20384a50706092c12c8165032d143e2e6801503820afc28581e4857f007c006814104ea082c28782b9083a0f741f282be87070c34010801f0446114c1c1848e83cb16e40f285d082df05bc1d6450f803a003407380c282fb0b0c28740b9817214440be450f82da07fc0f0450d81de01b2230c4610ff50e0e21c83dd0705142e23082790ff5130e168840c89830964125819c88d309d4163820b05bd0afe0b282df04b2065a15ac46104f211a211cc46108d108c608d886a8407130c287417d843608c200ac01506ae16f2066c46308de128200ac0cd0bb2142c00a84a90ba900562ce8203028203342858459002a08e415c813f0b6610fc2d485a10bb2169405c82bf02f908e61018141003a00340608203003a00340a080c306a208e42fe40158406005400682b50672050403586fe8573088c137845304750ad610182b50c060d442fe42b5802a0034035813f028200742e08351047217bc2f185e1018202e437e4203819a142c2dc81e5895a17620e8c4650a19033628580cd03ca11bc2318a8b094a128415a82cd05a60b441fe85e50bd6177c065826d08b202041018451091e0fac10785f50be617b410e816903e207444b2812913c1080e1dc860483cb11bc23184a50942094c20381e508a2080c2f483b30bcd080e22885c483cb0704186830b0042007c00e848f07ba0e0c21c8a91066d07061a885bc819b033428585d5095e16e2066c1c10b5a173406682030b5d0336285859d058e2a4c13684590b5217542da8169043a0a6423682b903ca145c2608513048e03342de834d0b852a4e0408285844a0a12548c34d0b79071613782de83830b1c0e0826f15220b7a0e0c5cd00fa08240e2807d003e003410483e102c607022c4c3e50929148e291858b0b11080e03f820315252a56228849282fb032c0be45c587721712549c40903c52026040822510112a4610485cc951f088c137823a9217242c0898938951b114c24944ed8b1613b2404c2c1050108e613784570446007c00682388a17142c2e84239847212541ee83e502c1200e230844f04e611a22bdc0bd01b1142e1aa85bc898b13142bd842289d7142c275450d86fa0eb2285c5930a19099623d84a482fb099410d818302fa142c11945118a1a130427580d889d30364123851109d11fee22484688dff17042ce801d001a168406180bb027e169437ec08100fe1fec40481291005139e111823884fb06d44ec41e5843a09f20f1c1e304b2079224cc57509cd08de1118236892b12642128494850f089423a82868a4310bc1cc43ab848e144429043a188ca05c41bf83aa87370e6c21383a08db31b6437e84ab0dfd2a2e16384a49513049403e8047011d15ae29883bb097f12fc2b54a8780fa06fc188804901212a1653b8a7b0ae315c4296c5870a592a0e13a819d0a07096416f41d183a2091c281858b0a292a060dc8090833f05bc1d74199833209340cf4a7f80fe028a53ec037034a141e04381f509a2163c2834a7b871200cc1744a79810e12f626984bd0a5a0ba253bc38907a929d626a8a738aea156a538c391007e0ba2537c0310306019a536c3cd061d29ae07180c094d314c427cc56509f1299e19f83728b2f073404d408780ee021a2a9c05100cd026e03c809a86970d2c21185530b2615f229ac58d0a69142e123850b0a23165c2884a6580a6026a26dc58d09b5037e06f826094c7163427846f988ca05bc130428588f60a121d8c17507611aa637c83b50d51) (q (ReplayFast.packedGroup 6 0x1922177c31f05dd2d460d7808a88b30ecc338426d871e0e2446c424788b209b40658246969f194433382890cb91ac60da86b08d6706ec58e46b1835e269a355c6ab0d721abc14486b28d571aac35882950d591aae14782a10d552d3601c8086969715241954b4982fe08b40a94b4787120ba207cc4f101f129a6534815295a700e45694b4588ca118c2094b43835206944da42038406108a5a0c31906552cfe2d2832a967b0cac01e86e2967706b40d381ab10e916561018594866f00e419b82e696730c644774b3788ca118c2054b35809e019a599c6a10dc20ee43764b3187860c5c2714b2f82321bac53a836e965b0d7418a85149657014c1784b2980821a7a593c49d06f50bbe02982ee8bfb17f405f829506e52c962448372954f0d7c5534b238ab60dca09dc55b06dd03a609d80e8964304d40504ae3826a1782375c03502320212371c5a505cd1b7e08986a38072021234fc31115c50fee401815c87e70fcc18083fa88e311c4239830e83bf077c09c80a48d3b101c25345238a461a8c34f83b30d39148e29183b9076e1b7a291c6eb076a1b8a233c4af04d2119c29182d8950b29ec542852d05ee152c1954b1f86320cac270809a963b0f341fb4b1b88de129258cc35d06e12c5e20a840c962b0c5c1954b1389c2067a588c051161f17bc586c5390af12b96271856d07ad159e02485668b272b942c94b0b86120fd2584c4cd0651038607880e104c1163625d84d28a9f0c642c6832889c313842a74b0789c6151a2c6c54709b61632575c5ef07862baa266c4cd0a9d2c1600480ad815a12e257bcaf705e12c0e19385398a72152a55dc3cd082a076c0518abb07e9149629280849603163c0308afa95ff15e4292808695fb0d7c28a4afb8b0a076c2da82dd031e083257cc035010d2bde1da85528a0b136c282415185d214c429984f9099a0544003806695eb11fc1fc4af381d6274a578ca6902a12bbe2668066818f005c06345138b66144a175c03f07220baa576c053063e0262575c5390a792ba61858a7a813b073404e4597864a165a26ec1cd033e137429c85ee95cf15142aa4ae58596041a23dc03d08f52b8e0de809085f729cc17d44c7898e2b8629a85ee81d30164548857f01d12b7e13080e981d2274a56ec32109c52a460508a9114fd12f625e808a95b703ac56cc0590b352a461678a908aa3132426885908a8715442a14a5981d2296256bc01902c52b56027806495a712f404244f38082023a04ac311037e012404a4093862206f404944e589ca13ca568c1a5010d2b3e191812901392b360518acb8b6a1782564c31d074a0bb2563c0ef0b352b1601c81a514f30e3c53c44578182030c22b84e695870bc40e483a308192b0600c806a957f0e141744abd863a2ab255dc1d1081929f60bc806683330664312402380460582064ca7d04750316064800f01892ae60d08086931f04d454d486b8096058401180c2894721ac4c785d883cb046419f81e488f70cfc17341d583760752166c2cd08f6128a2f7c31d0bdd2ade050805f04c12a761928a9c956b0e141fa4ab3808a01640c8858b81de01aa0ecc35f01f507560228415032208440ec821703aa162c06fc0ed01bd2ac626c8084955b0e3c5564aaf871e0ba2556c2e9074a14a429a82f0955714dc2688084955301240dc808c954f02ac08780f881a3098406880d300512a9624183da80db005c0364a9395260ba2551c0ef00e52a8600580a0953f29640354a9d809e165a54dc11f0b2510061d284009533075c1414a8b823200d40454581823e1602540c33f05d5039602580e494cb15dc20045fd86be02ac07d45ef874a0bc22cdc045032201aa2c9c0af0205164601680848b1f076c53f458d809e02622c5ca8b00d5161e0d685d88b0b076c0524583809e026a2c0c0af018515fe0c6819504c1079603b81e48af30c4c195438380f60e0a2b3c07d1501119e22c846681fb01ec07e40f780f603da07dc07b01f515061d986ec81f301ec07c409d80f20272117c21b045d08ce10d8232813301e404c408580ee0212044c0770111022e03b808a8a4f08942f7431b86360c4c2fe44ef8a4e13ba28fc58b0a81091e2c5824689c3147c27045158b1e1452004c58f001113de2c784f68aa3159c2a844ff8af213fa2bec5930af902b62c980ac8acb164c2c845618aca166a28ec5650a3912ee2c384ba8a73161c29c44e38b1a138a25bc58d096d15162c685608847161421145438b06108a2a0c57f084514fe2c0842285f7150c17d453d8a820bea28ac53f05f5144e2a282fa89c714f417d42478a2a091a25cc513048d02b627180ac801312e400444bb8976002225bc4b7001115d6090808f05fe040a0cfc31f00f229920b7c46502dd0416232819e81030204082410181020402083c081020d029e03f80a68943118c25044a388c6128a081c0810205024e03e8092812b01f404a408d80fa0232253c463094d02ce11480b28477088c11d43ad88ca0eb21d8c46507610ea623283a8875f11941d74149844e0522050c07f0141024603e8090811f01f404745638aea158a072c26101ca2a5e11a80c095270c2c2644a9183a609822bbc5650aed15c6071857095170b7452c4a7d8096058252cc05b14b1076616d81d90429296602e82608ae3030c00b806a87ab0ba42b883d482cf00e40b344cd8a3e) (ReplayFast.packedGroup 6 0xc4c5b147a580a21e923d4cae90a911e9657b85788387070c04647098e0e1c221eac3a507120f0c17483d50ad614c40f68a648f230d7c598475f87861d7a3c1c5310b660f6a3bfc3890d011dde07b89648ecb0e442b2475f807e0e440d383d48eb70c4c18a8a1e8eb30f0c4f24609872e125c1c484890c111d5e1958549061600f45a34751862e0c4c52647478bca0caa3a2c3a50ba11cfe1dc86888e6f1a241db86868e2b16944d3470980d6037c1118227085210d41cb81628b4b15e42d28b548e0f064c0c582608dff0f0c07b45f5807e2d8a17bc389007e069c5b182f707a915961e183d48a3b0f0c572451b8b660f62091c0af0246030a07bc07b01ed122e5aa89a088fb01fc02c80450b71084e0eb80a5058a084a011c00f004510860268a7d1011107e1c7891a86f706bc4d0430994ea022a169c2f30b7d0ace0308a9085630ac4088811d13210ac64bf8113146504ee19f813b08f507660ec89a88487075c09c80a6848311ec2788aa6843f0c5c18a8a5c83b306bc4f941c183b6077c1e68415081e0b4c21884a48263070423d40fb80a22bda07bc36309c5034e02885ee80131cfc00481a10442087c01c8077010e133c25b804d01a500261bd80090e6d03a60c9806a81a7028409a80d28013002407440d38ea207643c84009870a002401c82e90a661364069808681d3002407b87a913d61f5c07481d90bea11fc3ac87470a36263a07bc00908fa03dc0ec80fb0eae03a4243875e81f717d403b813501f61d140d4811d0b1a013405385e10392141c38340fb8072263c08f80af05fe0c241fc847f01d21ef45b485490e12134419c80e715a2030c025876481ef0dec12182210842090420f821d04360f3c01c87bb0352021c26b84cf0a3a298c37f875b022203dc07d82b305620d8c16b81310916159427a46ff807201dc10f82210f7606a404384cf096e013409a85e1014e1bfc38a447d80721e943d6811d08fa0212384c2e70e071694197451b85fe0c241fc447d89a21ebc2a48b6881d3087410d80390352047428d40d38eee06a43bf400986f61cdc06980e9082a1e7c3c48221043e00e403b8b150a92002438480510f05034e23e8211042609d406942198582149a069c219014a29fc16280d300c21c0c130447d8432074c0eb8a81042e0b745c8852708f9139e22a84e69723087432e4a8181d22a040eb81d3172111f623e82829723086c5c88b9582b619425c8c21d0436066c5c882710506191a540ca8107e511f6215847d0b6a09841fb805f0b992e46212842f07392ade2da8ab6950308740eb85270cb90b4e0ed83cd1502163c20782110426029406982d304ea1be24e9c4510739037606e89d2969312743464b2b80722e442bc4b1785d22bc62d28b6881d31e44074873f86f61cda074c5f503b201640508a7f059e08643a8870301d21cfa00fc2f7003d2af601f8af0807700ec5a44aad807e2ab200ec4af003909f601f8abc835b06b413e4075836a01d2540c1db162d1a4e01e8a808d230c7c595466d8d2219b4257869297272e4419540c9819200425c8c5a505d11f060d0838507f10dee1bd879083cf0b0c0f347b985d21c3e2d28b1486f70dec01c80790442087c29484b700a61e0a1bdc70f0bea1cfa00fc35d07fe2da400f837a8e1f1c3c03c87c100a6163408e87b88e1f1c3c07581d90e1e010c01c82e716820ce42a484d10d46042408e80c3015e1d5a387c78900722e44029804f0e1d2e4618c80790442087c25b82bf8a8e0ca20ecc1130dbe0afc0ec4b8f8086038c2c041d9844208740ec458d8442087c01c858d0d45130e261840a8dd714a417445f58072088410d86eb067e04642fa84d295630c4c5584b8d862e2abe59f8aae9517038c2cd44dd80a613720e0c1c11515143602c850c97170e942b54b89808615c25c3c3a50d0d2e1607189d303262b3221cc1ad0ff50b86170843895df061c5778a7a95eb0dc41e08af4970706fc1fc4a9986ca029454c81009703060c0188b6e95e32bc417440d988f60362577caef0a652b761ae8adc887701642c74101815e040200ec26908760a3c23682d9003a12325bfc45309cd0b4616884a688cf10ec2334551805a013c2a880668d671054359427384e608ea561c31f1585146e04582b30a36135229ec52d0a79145e13b85168aeb04d40908575011e005c2e64b7d86aa0ecc3444b7b88960ad25bcc2d7090e12ca5bbc1350bbd2c4e589857895a300dc56845538632013c0c385528a0b2a740e681f58a0a07d25bac3070825171602885c50af12dce02985ee96b7160c0b4804f013200b403280cb057a2d6a583cb07064d2dc624e86789013002c404437d86fa0ea25b7c319009e0cac2e2c4cd00cd154e19584cd0b89057e2bc84cd02bd131e02884c70aa504ce1a88072816302c4099810296db064410b4b6b8a561baa5b4c31506592c2e17f8b0a96cf0c5c5b2cb3f08f52bde01985490a8e152c185853509962bdc1744b63967e2d1a561c05309b614d4561809a96c300e41734ab180a20bc22bdc1ad010d157e1b88ab10abd08f618b893081b7099c2bd40d781b608f406b4b5f805a2c225aec25b03392d6e13584e89613013c18c8b0900c928ee0258a3b02c90d0619883409573134455c4b598a56021256bc00b15ad2d5e269852d16ab00fc55740c78086031c0354b538516))) (q (ReplayFast.packedGroup 6 0xbcc339841701461e1c3c28afb133d15d618a85a087af120c1eb45698322202456341b5836a1fea1ecc19110122a2a0dac039036a0f641c482e90a5a152c5a089ea8acb045c08e894e8abb0e443c18a708a7b0644551451d86321672286c3890ac9131e0da89ea88cf0c645b143d9836a237a1eac6e306550d861c883d8846b01640748acc81530f0c53b40038152000c4ee40b7867e0d745924065816e0192072c187098d000e001843901c907ce1e5836109c5039650380a9800602a407281f310621e4451040e184de0982054c0e1015207cc00141df871e2af2070c9e30153000c21c80a9000603843a880ef00720cac2a484d106162b440428b6105d226ec20c86110e8a02ec343891f020a2bca054c00301c21d440778059007202a4022806b0832041419586870a920c2c5be82e881c3016401c81df0146178409b82351686021c26885490af2038211ac05901d21e6c3ce8acc83e703e44ed41c380722d8a07cc0390f590396001843901c903de01c8b2b0af20e142a48ab902c103964fe8003062600e4195854909a2021c0d489f081c31f443e68ac51376011438440a9808a143204fc1f30ae9005e19080f68007027c550801707aa15d40018968802f027c550801708ce000c4f58a0306be12244ee89eb00f617940d581c2802f0f540018017140625cc054401787aa027c050805f002e028c0ef800314061e3c3c580e104c203944b98928813f000c04f813512d1027e09383d50006027c023855d0006280a04fc12708ce0f54001809f140609041af807b13d6122407c8125011a068403d831b0387147450440f99266250c4a381ab0642147204fc12708ce0f540018a030482027c054c929024a070a04fc12714060904054878f013d02a6114853c813f027c0198a0306be028c09c81270b6a03842ae8125046a039406289eb01520ce408a80f905cd157612089288a7b088c3a484f981ce049406040e5824a2a5a04fca03024e090405180e5013e2084077850d00d61e2c3c785b504e21a5c49440e586be028c09b81390bce29fc3888713100e005c07081250186039419c881305d627ac29781150912178a233c003140d0f560018888807715741ed40038076000a1dfc3c30a790eee092808c83e7002c59041c794e20e440d883be807700ec3818a7a80771e444fe4003838e000c40d81c70006278c01d805901de01042ba806b02f21d6c3ac83bb07aa07cc50f43d596d21ddc2a341f392ea28ac2a181f28777287451487bd03e70e241d28569077500ee01d881b03be016407780410bbe01ac09b875b16960c2c538877d0ef21c1c4cd403b90621ecc3d8805901de01042ef8b77159a14340358a27024e25dc13882410d2e24d2001c1f3007627f44fd89f916d215242a3830b000627fa01dc4670076028c0ef83d488cf209c3938a1483e716e40f9846709f20124414875f101d13e62ba882510462da42a388290a862032233c0a303be16e40f983d5904a208c5b48549061611ec386870b100a2adc0708389024a0b9419c8a71018a08d440741f380b203bc020806b007607ca1e8c48907b50efe244878283e701042ba805906260efc0f98b690a92151c1858a710dfe03a40c580030f460f42001c3c315ba000c5a343d18f422b2a0f9c31312d6284403d836303e60f521dfca0d142e25b41ea807b06be07ce0008aea80770164077804100d615d405185df024e183401d8251032e1e545b485490eaa01ec1208b2d0e860f440928339011a03f60ab80c4807718340208575007625ac5b48549061629c423d89570ea62e14484403b8bbe049c02c804100761704544874104821e4a01dc60d06c6177c09b81270bce072402c81df01de010403581790a1a1c1c56682710d2e00ec5b482410a920c2c538891480770e2449589a3015629c40d385310a5216cc28484f9097e298c1ed81f300760efc07e82b708cd18362ef8127008215d4506879712da09043cc805901de0104035850d159a09c434b892c8b732854413872708320164077804100d61c9c08285b908c61f9c1d286fb093a1fa22dcc07f00b20104082872d0b721f941d2860c8e5b01645b4854906162d544d380e90e491c9e02c80410aea177c093872d0e661e74393472d8eba1f8c2e0824115121d32393c5df026e049c0ef805901de0104035850d0aea2b34383827112be1a5c4e48241123d1a5e0928726838f071c441453d8a7a29c2304c489022a0dc20e3c1c70e8e223a0e3c1c70fe503b618582e481d3011407680e8838f1a5c30481c68e4f0d44062460981de1a5c2f286090e5a1cbc393899183561224193c389064e15bc1ed472d80b2011403581930e4b062c5654609885210c421a847d0e4a182439648b985860b7a0e3c1c716761a5c1cd83890c751a5e34b887d116a1cce18a8731967e2d5234bc8b5062a1cc43998059008a03bc035818b032622842da8acd064e029c45c8105083215342a381c9074a15dc29a869708060ddc176497388f614bc539833f021e0d7c1b7434b867a0cec1a547d7858e129a3deca2501ee25ca3ddc03316c51ebe18a8b628f53068454246ff934a26a44ab83150dfd1e963d784c88e8f1ea43a3479186261e922a1c07b0f210d06198854306811ebe1858b54896f06ac24483d787860f5a1e8c2f90616155c17283d106d902de05b84b68f5b) (q (ReplayFast.packedGroup 6 0x2d0200bcb57002d0a8e3d28b34853f0a7c15182af05521b22151c29f0d720ab4356429f85460a9c14f86ae893709c45bf429985560a64362428b85160a9414e86c6856f0adc36c86a10db90ade24d86b0803b0adc00e44e9815e164a223ca8709d102f622380bc82af075c3ec40c180e6003c22b815701811bb601c8afe8dd72a1c2e046e986321cc2371c38f0c191b6e18c87ba8d7b049455446bb8986078204ec325013901b6241848913e9003e007806c8d631b6435886a1895a1a82358c4a90db51a86257870083ff07fc13a88b883eb0e241c7887c813707d404d40b786221632032c11b016d00be017806486ff0164053423382e20dfc1d640bd84ce02f4119410f9132215408788648d3712a4335464d94fe0b3c05045cd824a13ca2b5cb0d1561100603a81d78f3615ac2e684010f260794113822303ae06ec0b2804b0e81075e2b5879b080200e40eb808709a61344296854916d22d543b845cd8f3615ac21a84290b9a06ec1ce45cd8f3615ac1c2840100720ba4569852d0a96173408e87928b9b2c543df8b4103821ce2200c4010e3e10a421b8093024a0d0c3b082230f021d043c9833f045a1932200c25f150e1c1420085cd0e691006543822304be1c1401981bb03821c5c18c8b6f065605e42a48401002113e61118229008e13e2324c3111511173658887288b072c542708a9c8ad71e6c2b58779036a160c01c859d062a1e5a2b5c31115121e143c9831316960c2c2b545c1800e000a2c6c12109e5160e0da81a90f0115ae23d87408a8700bc0c385c48a1b192432b82950cd513a621a8429044e088c0dc8049072e059221dc1b904010efe18b859c84bf06ec100c1910b19075e3b081af0f0106d612a82530492095c130418d8a86151a054c50d01520004570856c827b04141be83a102c10376028827c802f00dc5a84007802e2b6c00b800700862bcc09285e703fa0232003c43b000e224409e80170876179c0e983af09d20e6c0eb81c9000e063438d871910ee03741d2838904021bd20c6c3c314e214c44438577036904f621d85e703a60ebc274839b000e21f434d88a0802f2acc1df8017087626a200bc059002e0634554856715b204f42e6418d877e245427483bf002e027c2c1803d008201642c5856b031a065402c824304ae097c55b4583923e257c4b989c8802f2acc1df84e9000e21f4428887b078600f45718861002e0e24375456b8bce010402c8179032a07f404885c107122a442b583a50ed50efe274843b077e027c2c186a114e214bc539893113e6284450b896f021e02da350c95314be25cc4cb4583877e027c3508a710a52160c1e181b113de005c4b346a189d2107c503469b874a0e3c33f43bf8876001c44884e9000e2b8c4468863064201ec1b183bf111d178e3878a708b0700fc3b244e9965213a400380ef0b050986391871f04c10fd617182fd060e0fdc4e983f48b1b01142da458395b221ca274cb29000e222459480070876224420fc03f17190afe1c78b8a85630c5c18a88b684d71aec34d83b70d79077e5aa838f14d1042e085897a83b32da44e7400783b209ac579817908760c6c02c8a8b01c6107c50489a103be001c55689f683b309ac579818d032a10ec18d80591516038c12182bf09d20ac40ec870f16aa1d843b18ab689d304d408f8144856300e421d84e9056214ac04544e995e605e402c8a8b09d226744d589a50612268a274c03903be2d540038533155a163426c84e913d10afe579805903fe29fa135c0ef04d60afc20fcad906f50afe13580ef15b210ec0ec80ef15b210ec3878b55057d09ae2c180ef15b200e44f5826b083e0ba429984d9011604744a0426b81de2b6401c89eb022e09aa2c6cb8d12ad160e21d831b0b410f664858111023a244206ec0dd15bd0afe48a89a113522d9c4d1426b8116134c296848a82631bb437483b70d41032626d82be818f0e8406440b584d6178c05a8075018e0cdc529813112890cde01c851c818f01d401c808709a614b45aa82e909a215242678535066e0ce407183d90322031c4fe869107660ed4401862c87b326ec2bc89c284d7178c05a8075104e00e404384d30a5a0ba426584cf0a6a2cd41da869100ea27f20c7c05304f902d605a85e30072063c04284d10a9201d45a08a06831f01d42c141898a5a152c5a04133831e062413040b58d62068405a819107b20e145698109026502d62f186b100ea1b8c38188270072021426984cb099e14d426d80b500ea01dc0278ad50b1a09ac4fe470380ea25c44f546e3809601d401c870302121c1c089811d12fa039c05780c3146a0ce43718b688e0f01d4507470386321bfe01c8b588d6301d435881af13e11ac603a86b113690dee1bd89ea82d3083c12681688b07160c0f281171461160e49d811d129913a6088808a84d700e459a831f05de117c04c4169849607a204cc26b009e160c04c816909d1041e057811f020d0c2601c811d06121bee2438b188d2f0c5c48144e981960af42744571815e047c060413381c6010c09985708c1b1c0c17445e380ea23a22f0c32506c604a4593406f808601bc52c80728b730b1c20745b58446089c0ae40e184460382263c385101110061858abe863b04740888986861f0d9c18741b5863a100203ac7fb098e1fec0da85b501de2b6403a45b5836606840da83cf01f2) (ReplayFast.packedGroup 6 0x29221fc0a9095e174a052c2e3014910f6183843b858616e221bc2c303c1055e00d815687eb093428142e188c611bc170420184c608021cec4a90ba5009e171802700260fec225839c85a70bcc27042bf8066062417483b50ad50aa62a882a9076a2b4a13ec31f00720f520fec31f0dfd02a621b89e7060e0bf4171801300360afc0418a890122023c2b3869f092a068409089f514260b4c17980630b16001c21f816f03fa081c21e840d00a602a413e843b12a902a64ea80a913ad0b4e1cd86010bf612241c789d4857f0b4c15f843713ce004c00d858b032222042238b54857f282c21b89e70026006c01c83f505a6162c003817903220afc18c803916822e4c2a3838f0a6a26fc5b989d6857f241447c82bf11b50fd621b815f13ce006c2c780b505a60c1c20a8b3705c6004c00d858b03aa05bc1fa4447914a10dc4f3801b0a5214d4223884d000e163c3fc80d31175111e0c48a0a87eb10340fe83f4887f0bf445288390b1a17345228985127e09cc4fa4437887e0b4c17e8447115a163427985cd14ae263408484371291111e0f585cf083a113c2238a871125113e2d28a00888f0bf4440858d09e617344e68963021210dc491443f85a6173c005843f141600e40f58ac5088e1f544df823511f2100428e444788021bb221fc1eb0836173a21ec8c9120209cc467443b93322984139c10d04e510de4fa8273807a09ca1cbc451072d0a8e0c182a2886b00cc58b443186ba157a214c1d102610036009800d07d211442388492882f0f040e8840a881f0f74339440193ea06a44f343f785ae1ada1e9ca3904b20eb426142c58fe201d440b40a588960e5a021c2c505860292007c043001d0f4613a820505bd099e29580888173099c21f80b88783102c0ba840e876f1b54377828f0d9d0e7e11983ad05c600a21ccc523154900ee1af8115036200ec1b843738a562b421b7c17f057d0d0e2978a730a6216cc08d848906e60be41e942cf86ba120c1b6415180660542139c0ab06be0cfc23d85290a5e298c24c8a730bf9098619f836f0aaa1564271852d07822ad43494257931e04d408f8a9884a7061c5b74249830e1412117c03315262cd2109c50f07a104ce244855c80bf29fc02f8211042604ca114c2770471089e1638a38844710f4198857c81a30b3c068420188860a8411740db817a13ac06d41b3889e09ca0d5c433019a0fda0cdc319062e212a0afc6290ef201d438f843508520f3c3bc8447073e13e411187610f021d041c8822d0c9d055e09f80a0801718c40ab800b033606ac3c0400b8ef218c4005819b02be10a421a839902ae10c421b838909f20d0c24b81b303621e020d9c7670e7a1dbc244833f0de5057e00587610336055c0d9871e801718c40ab82010f16057c113800b005601242c7840108ce1c5a113c19b03420954129824904ae08a20afc20102ae1e2c113815f009201d439a415f833606842da844702f2057c39a420183360684100870a844f055c0cd81a1086a10a411382230f160c5c1cb816500562d8a114c5b5088e05e4130815f82be1e120cdc19b0c5108960eb87c283370f3c0cd8416836b00b4072419b8c621e6c1248429087608e411481b5086a10c412a84470922066c1cc82250716123c3ba8767090a18ba112c2250446193c32d863b0d0a1a0c1048295076e1992247c22504460ee41c5865f0ca61a3c14a8766887708a438582290ef2092412a819d030e089431182230c4210c421484970ae618ba1dbc4af13e908a611481b50caa123c2bd82290caa055c21a8255036a0eb421482490f5610ec11c83990eda0e2c1db457b8af610ec3bc457b82ae089421a842904460e642bc83890a92193c32d850f07b615ce14a8780876f19fc31d8683040e0edc30e448f8caa055c21a843108521e9c21d87d307321da41c587c7091e1ed42438684845306d431881570bca1e2c27c8b63007a1d020dac78b0cc215cc0da82290af21e12114c1d7044608a42a484d10af6022457c802b021229ac3a0457384aa094c124825704c218a43c586610e16161c01684d70ae61672330c7790e3e10043c54655879e10540eb87aa8c630f3c314c1d70f15189e1d985d28c3b18b431483b30c4d15be32a82890cc1148e2b7832c88cb12a431843f99116277c0d289a2861b0b1c252410f808a043a046c04101190ace2328522821f062c08742418252090212ec25d05650c0e181830d07f118664e889c7123a2d9c4e0457f8cea1164337427f857609fa1f8c61b0c3a12a430c43d9875a148a118c31107e105ce4f5811b022a243a0a3c86d13dd0386161817301c1043e0a38160821708c408783d90232042a087c231021d01be2bf806e8c0705dc1d645ef87ba0e5a2a0c007016908c62a08231109e045442d4231821a08c22a0c11707b1138637085410ce10c8e27086a90ded074e2448476814f0b04141406180c2074c05340c180660c8c2a881e5010a134c26584cf09b62d6a039c5790a720bba007c073001e180c060459395e211ea290c48316310a9e02982a70bdd12f6020809088ef01d4442443388ee12821c0c33f165d054e01c811d0979053e03f8a6c800b054c002814e861f10942904149804e0524219842f07020c3a270c4e10d4a0ecc35344e187720edc37a42af809e00cc57742ad95da13842bc42a9805a2aac34842a78a72)))) (q (q (ReplayFast.packedGroup 6 0x23d2067c791034e0c4c06781fb0dda070c105841505e206840e088d08417150440b41fb834e266c37681a70415033e0d380cf1032069c0678313007226dc05e83d5022e044419c8921171e25820ecc36511fd00de01b8aae834f00dc1898aae81f700dc53c40cf962a15242688b0f000202142a3853515920c4c2ce8b11054e001420f80cf034e04740f5845f06160a9c03b831300ea0b9c17481d906620cf41b4838700122c1c1e581b701af13fc29f40cf962203ec18982a716222c3c000859d083e070c0678009162a152418582e9070e0e342a3853515920b9c198800508be134404283fd00ee03bc1fc81e506d22c1c1e5842309de035c20d861083b30d4c16240bf8156043405f41a791ae001c40a41a589b6026207ec2a10c95033e00188d880e7047437d4049834a00dc28e4021862212f2002c005009202dc01040058092001407080728043033c0108a0e81c3048455440cf80420b82039c1d90043012401080b700e603842bc85490616025623d892e80e700840248121011a068407083130af20e243ab854904262492010c021000a03840248121012a0a143c8880a80430384189875706261eec4024005800a1694024802100e602dc1a9407380420f3c1ab40218092027c3c887fc800b0124090800501260d6c07e85a501c20a1448f4005841a0d3c0298b0f01c20c4c00282f70eae2482002c34f0af2151c1e78049000a00842c68301083a2b0a002c05301520e9c039845f0af21534284854909ee143c58f82ad057a033c18982bf034e05fc1c5824f03f600141cc826305b2086c1d542bf86261d5c0708914841b0d3c10682bf01c2245c2c989b2869f1e4438a8049016e03ea1a2c3cf069d07661a289df0a86208a024c04903b20b8618987570689083615f89b080930764189875700920384484404983b20c4c3dd81d906b60124070836f0372201410686eb117d08360c880530b160064404815d08aa2a3c170820c86df07641e780e10626000c1b788c11322230a1b7c2bb01c224b21adc3130eae038415f8914864f20242c541d983b2283c543832683b30c9c0708313150e07645b2891283b30764070892e868b03844954285850a11ea193c0e106260c9c1ad8b6506890d6e3988906864f0c4c19389730b4a24521a2c73112b50c9e39889a284132314466827313dd076613989f081f7169440740ed8a5211ea070c0e101da03ec2e081d911c903f62d289c881db076407080fb024a038c04681a101fa0c4c2e0873107360d4c1368579064e18542a4836b01d90766070820900a62c3c09285cd01c6023418086e90d7a04940ec89a8841303ec07081250b9a038c0468301041203f6007835101c603f45c442098736014c58783130652151c20e8ac30ba21a020ecc31306520ab42a38127158608240a240fb81c20c442e640e18c920bcc18980e10d7a0e6c1a7866f071e205c07d81d881c319241a2879101c10d163248791024a0bcc189832b0a9201cc1858345104e0e24172833901ce0314401835a81c3000c3ff405b8032016c070815c804300844114365800e20fa1acc4ab0d190d5e2e088d086a7170446c434f87120e6c179866e85db117422f82ec804300cc0104341862206f455d40d180f62bf2061c1090185004e00980d0829f004c0a74307802611f2182c01308e10bf600984048053004c01442f1879a0a4c2bc42e38466104a170c1c9163d06360c68b14857f0c4c2fa4123807e2e4a075c0eb02450aee09482ac849f0e2c0bf824e854700fc1b7402f806215242a3854b0616132c17482e700ce0534017429b958614a214cc03105450a4e5618546850b14b42a5857882a3060c0a840a5814a0d0213fc2d703f5097e2668b68849f0f6c00282a103f5091e08f81008077122401d421d895612b4347420b83522672053c10115360d9405342018cba185c149865083cf09c40ad84e682ef0fd40f34171802605c40bb802881530c4c054857882df1cfc340415788522cca00dc2a1003502a629c82f0804f00cc584402582da1032010c2bf0b89006e22182010b2a1232009c5bf06aa0d5c0138013003611442e3401b8042173c054802705c6006c25685ef0c0d006e2e7800b004e0b84012860a80270b8c009801b05e601ac0b786270b9100962e7802705c617ba010c5bb0b9e009c171802108a217ba010c4470ba600841dc85c6804316ac01085cf0416106a010c5ab05c600840b7846916ea055c0be4021804210f458d802680430c1c0098021003600941e0839f0815080e4ee81cd11c5009e01385d683e7093c5ae40bd80ee02f20efc31117050756152829882cf00e41744123808e048a085c4490451009e23f8026820700fc0ef40bd8626059a052c32103e5023e12f81d4804f0294013835302820094009814301860bf40478305027e040c0858202814b02942dd4027814a16ec2e98027040604241828025027e050c08185a70bb6167c10e80bd0b6d087616385cf043a11b414d82bb04fe146412387d70d3a10242e4816b0b61080e0a085a2838b0b040e240bd858e0a12013c0270bae0e74054402788960d5430080bd004e0d542fd40bd86aa02f41a985f6817b11ac22d844106b2200c1a785dd0be217e4198821b071e0e1c10180bc814b10fc2eb4027814a2dec013444b86aa17fa21fc43f088f0d542df40a587c2) (q (ReplayFast.packedGroup 6 0x4b418584cb0bd60ba459a833b030205ec0a68b0481f3097c53740218016267c07c80fb06222a2401040fb801603e4443805914fe07242e1800713b503e600589f70016267c00586e911c103de4cf89e90346276a076c8430e66212205ec38f162d02be01c8319066e1f045c940a58232021a04dc11d16b100de18c80368113002c4cf800b110e022407d409183a21042044c1af13d1021e1ae813a80fb060c081405787de01561828a8c80a704544344051826a091a014c0af023e115a010c3110052053a005c0530042002c0288415079a00144f5811d00ad008605e802100aa014400289eb023a00140f282a9100d008602a800b000a093c01c837b0042021a02bc6a31586133a02ac00b00a2015c20a83cd000a01f420a83cd000a2a1c02a407d81da246c14c880680af10541e6800516520156076885880a30f3c02b800513d60474005805106f60224269852d000a122a028c00511c606ec0e0400b800a002c4ee402189a614b40f28b551235002e0028a030016008402a800513d606a408e808909ae133c284853502a61a441da827f141500860108a8700160f3400289a105362d52010ca8700160084002805105322082029c0051405008600581eb0041002e00283cf00ae01f400288e3079e015c005800500a60f3459b83070469002e00583cf00ae0014029c9eb0352128c410400b879e015c002800b00a6016453f81c90b862682005c00b11c61e3c11a407d958a2682029cac511a9008603e8311079a001401081c908260e8c348853714060c2c23d85cd1251008600289eb00a60c7c0cf84df0a1200840d081bf03ee03dc04d407d80820c4403e800505fa11e45438265094a0c3412c824b032e02444f58589014a173411b40a58a1a029407bc2d702fe2712076cac301d9036e35d840c80bf013451c405780ae017a034c38f02a1015e02b8068819f1394553405780ae02f6324805481670bcc31240a982c608cc191401383260554009405780ae0d0402a405780ae0152052c62f0c420a5431140578622053c0028a8700520bcc02b8198805301fc02c85e70bbe010427981dd01fe04dc0a48029066a02ca02bc057104101a60028a0680c3068c4d0405f800a238a02bc187030626ba02ac0051111014600289a0809b09640e884c2803f2cdc02f40058f220134028800503fa047400f881c80a31e440268791000a014403a80bd023a015c02a89f080af001408e801f10010156002831300a202f42d081a1003e044c406813503820bcc03083af0ce20e94002811d034d01463c880bd000a007c028882f106a06a43764051823a2072026c823003f007c07c8004803f001400f8541006b007c05483fd0832033c022800506262c3c000859d0342014200fc0cf003e00d40548b0f009a2a2a00fc0f700aa02a400f89de80ab02a400283130072167400f80da80a304f45c3403581ee02a402880cf008a0ff40028035062616740d0813d161e01341d28b3d017619c42c580690c1d014607b80a9000a01dc1898b0f162a00042a48547061614d456482ed003e1d2c1ea8167129611141c380a4803f001408e811306262c542a3853505da2b242a684bf0aee14242a4830b161e00042ce805500ae0a9c1d28077019e052c00483d502ce01441b4833b070e14541e5834b0afa131427a84fb036e072c09784b9003e06140fc8269077903de0548005161e2c540008524815302a40678191008a162c00c80cf0322011407b8004817b02f4002416b846a10ac11a814f085a2b8c1b340db835227b2054c0db0152277c00281fd023a2762054c00503fa014c189827d0af216845898b2b015215340d481ef076615844f6836b096a100206dc0db13ca001418985a1035227ca06dc1d701b6001401c83130af20f542a4833909a2239436f81e5117e2e3c46540db800a033c11a8ae30af2152426887550dbe1e52028c38d067a0b92002c285000a0144156884480a3098c028820b01b607ec0f583fd000a0c4c03c81c30aae0a4c28a888b0e421c741e283c716d208342a68547059e120c2b084db0a6a2c7c2b58aed05de05ac0968377039e12c41118500855b082c0fd80db000a161409a8b690a92155c445886304762212149cb410a8e136c29a8aed06ea0bba131c263050b00144464263841607ec06780050386155c106888b0fe60b3c290859303220ce40848b8910a50836002889284171e44002820b0fee22c445a80cf008a08340fd800503120aec23d886f0a7a03bc42e83510b01082e0fd80db019e0014127820b0fe9093e20a83cd166e023a105c20d01b607ec20a83cd05262da20fdc1fb000a082c44583130656151c29a82ef09b62bb42a68561000a22144498b7906ee2232105c20d079e082a106c1d70f2208340028845019e036c0028723046908ee1af86088417000c002884481b7082c06d8b11049e098c11d800509ba2112131c0ef019e166c0268b0e849f001415387ec84770014153884681b71e4406d421381de1c9403540db800a223410680cf0426001c02c80450296106c343867306a203bc1aa834d0cf601ac30886890cfa0ecc1a4868101b62e52109c05901d201141be83a907420414213816315e608ea0b8c171073d033e2d280cf000a21ca0e5c1cb093e100a106c0050fe5082e002889083f7001444141c386262d2a0d3c837000e) (ReplayFast.packedGroup 6 0x7458d80df070a068c1f58021014601140a180f900d6074402d84108147042c1e7822505e619d4051866f077202cc13a81f309821be422c40df8042093c06f404d80422a1c1e7800b044a004c026810f03420f940e481cb014a0b5c333415382a60f8c0b54153879e002c1128021079a2cdc11a410f809a002c02e81c90396029416b8636809b0134010819101bf0bcc20a8672809b0084543802101be0f3c00582250026054c1f280111006043c026804502c208cc02e81c9039609ac0ac82d70149056635a83b50d310136179804d0c49054e01080df079e002c112801302ea052409ec0451006118456b827b00d5043e01084150376085a06fc021079e002c112801301be2a1c1ee83eb070a0704047805d07ee029202fc3cd029e017c20b40df879e002c112801307ba00841f58b6d079e002c112801301470bcc2074091912e25e40898a2c809b19bc0088803077219d200ec259058e0b0c048401b86aa006a009c021150e00740108013009a0f3411a816b07ce2cda026c0130342013400580a18392028405282d70086121c3358141027e186c051811d022a029c4334043946e010c44e40a5943622543ad85a0814702840c285e90b42227408d8856814327ac44b80438bd21682009c021003a002c00987870469004e009801d009a0084005804304ca02841f9846901b502860528803011e01740a94043801600840878303008a010c05080a31006023c02e81c28087002c010810f008a023c0b780ef0085036e0228326814b03ec4f5889711e6017419b40a3879a05940be82e281430f34011880902e210dc209405d82da27a2021c00b079a0084401819d02ca11341198a3b0826078416480fb112e28b44f780a5126d004e026802100160f341c98395002606841f683e102b20724021814f07a6105a021c385027a070416b86670c5608a41fa81d10e6d004e010801d008a017403f8059014629fc32680a10086118c06f801300d5010e00e805d0042010c0b5405d8042007402681bf08c6017411382c701f2036c0f08b1d05fa11a40cb40f9808a09340c580af82862a7a02ec00b00420e141ca826501f20f3402e80af039e054a02ec0210726011402e80db0316162a0dfc00b009a00841ca8385003a0f3402180af037e070c0e7c16d0381070e31f86410952190a0dfc04516f608e4079c3fb01e62b0206dc1d101b505b60b689da80bb017430180db879a0f7c06d416d8352221a057ca3d114a02bc47c413d9436225405788ee811f229420081c880870f341ef8416803b0bcc0e1808f009a007402182c7061a10bc09e83d107ea0f6209ec3f3080e15fa021c01d038600841e6808f03be013400581bf039e0f34021827504de0042021c04302da0acc09e41bf82aa28f4452883913ce154c47c401d83860f3c00e81be839f06840aa81c8837f002c026808f037e070c1e681cf03aa00820e7c1cf0cea0ee405941cf84e205b20e5c9eb112e15d44f741c9947a29144528a4b039627d20e1c2f3100600841e6808f03be013400581dd04ca073c0d0851703da028c13c8ad714fe072409b81c283db192c09b821b0f6e23cc4f58897145a040c41941dd811e01340ee8229084e2a0c1fa83ad0cde02cc1da867083bb008440181d582960f3c00dc6770c9619e4331846b0956006a0e7c803033a004421284c10949072e08e831504cd070e44b89d90a0e20ca0dfc6e50da606fc25586e6811f002c1c281bf011e0bcc0ba83df038616f40aa822705f905560aa86768387023c17983cf03860076132801c8387002c1c281bf011e05ba0dfca3d107210d452541a38e561f140df87c882eb0bcc33940fd81f60702047c021150e00841ca822910060bcc1c2800b0cee198c07e81c0809b00841e68415166e023c0264157914a06fc52540f983860702026c021037610541e683f3009a0e54359831100160bcc1c281a301f2056c0ab813102ea084207cc0f90381068e11481a28387200c11480fa838327ac44b89ef037f00e458b401d8cb2198c33b801d0ce9069e019803d00721fba0d2c27502d9068e5bd8216833b200c15a801082a7054c31f416d898207cc0ce86f902da104a0cfc62b0c7a07b4322419992da2834139892c832f16b428885a903da16ba0c9c66706b21a2a012c4c104ea00920c1c1830ccd061608b89ea83071a24256868c82ff1a2c34484af0ccd054e31b84af0c8104be09789f480ab0f941f18055002104660a9811882df19b410e869b0cd1058e31784650c59055633a84a90cf1054e0a9829116a5054e323829d0cad0546260814982de18aa09ec0a3156d04de286856f051e0a84323405380a627aa012c1f3033a1be40124111822204dc4594111823a04444c94117822e229c08d8858822f047408b894080a70c7402988a6826f0454438412f8aca217c08d88b281f703ec35581d50d920a4436640fb85aa0a2c35540f98c72192c15582910cee149c32c4021804204ba034c29911c50086005899f00d2002c010881e81ef0b5c2ea406980d2002c47080f913f500c607d803080d3002c0108069103d022637e8b1880d30224005834101ee01a209ac03f0dc504be00589f6823318cc31a82890c6d040e18c802d03ca0ca45af8547034a2dba07fc02d0a3903e602780f881f704a42a740318062013c03c8b690a9e15242a5802f0256))) (q (q (ReplayFast.packedGroup 6 0x2dc4ac4019802a237400a83cf03ae0034000801713360c5419685470a8a178400c881b016e259200cc315065a1524185854b007e01e4027854f0bd62e4c5b7802f025a04ac0c0817b029a12ec3bd83330041005e005800513fd00061e781d7001a00540058001002e0c5c4d2801911e20dcc424401993c2012444640179456274445b80491205000639983cf03ae00344688015079e075c0068017062a002c00c81cd065a151c26d809d0b2e2b3c0008873024e006424e851d03520fe4015868d059a091c4ac402b800a0c545b58918803300144d6401780161ccc00289bc802b00541888093151206f40848121002e2814005801911c60c8403c892914060d74130401994aa23ec4c58241128d005e00a8311001606f40d5809302422a240f5815f001a005c00c8025833227ba00eca5d12a209cc4ca40198d3e00ac05e4017933a18640848017093a1afc0a086dd004a0a9438040179396021c4904015802e005400588a91156127400e4017802a07ac0af800d0032270452889eb023a005a00cc01513d60064501401d806a1a3200cc039003900560f5815f001a002c00a8018804b1afc10b80250db9006601a8019116e107c43d401996921ccc43f4015802a07ac0af800d001600d400c89ef006e0c5c01c809b141900de4e88037120500665a480630032272c01b81d8803300144de8019145d00d63eb84a1019a0b44212817f056a0852012c29d09361b2a00cc1af061100560f5815f001a006416a8015001604d419785490a9a152c268830b0ac2132c01280ed10ea1fc443f887b10f200cc59a87b9093a121c1dc84b0804b2d34351816703420e141f9847f0966009408e89c7093a272a012c9ef093a26da00ec11d090e10c200cc00b003200940bf4019801601340c984610a16093412581e904290056410806913410036543800d00350046002805c801b003400c8011002a002c082800d00320074344868707661a0200ac01501b6015c02f4011803200540084025819a060a00ec01d0a1604f200ec04507d62dec079846080230fa41828a94801b003400c801107d6002c0f180cd008601540c184490a16200c249802508ea2d3c4ec40118022003400581e300320334021801d021600d400580cd003a08640858141027e040409f814100b6197430b861f02b603d40cf8964803b060c28584611006067c12589d90a4e0462008c00d0016006400883eb03c60334021801d00ab042c01aca83029100760c184490a16124c0128475003a2762008c00d001600640668035070a01540218183057200440a881f304ea1be4169404383c6279c0218a0a80ab11240ce4035806a015202dc141027e050c10086890ca2185c30f8611019602e202ac1e30c8a080c038403580aa069c5c9400d810206ec00c805b001a15a4505805b02160b740dd800b019a00d40bc81ff012219142e5868d062e2c541ff854709c6284c1ae8a18806b00441918453018d00360068a950856028416d82dd0069016e4fa81bb00162db403f8a0b01422c2c052805b02f2024458a854909a220ac04781070222028a047c12f0145016e008805b011d029623a82870a4e2a341658011153605e40978091162a1524268882b0147164444940a194160e1430680331055024645d8905108200e45b740818376002c00c80cd012208640508b0b0101028600c80910376002c54a847304320334040c141027e020431e868d0c2e187c32e8297028e03d424e897e812306ec0058019019a01fc0c1408f841e0ec4191407f8a1605a42304071915629540f2894680ab0bd411e821f07020ac2021c0430c8a073447640438f3e22ec4828a610fd6040c42040258c56199c0f88644803728040028a0a80332a1c00c801b0086015400587d7000a01c44f5814107e204fc0298025022d015602e80a0808709dc401822905be0e5416083f30342010c32e868b052a194200dc00b00321f5c0dd83f3072a08a400d4035832202ba00dc00b03760fcc1be8385003600d451e8b8714b500d600281568037002c0dd83f306fa006c0c8805480370bcc0aa4019950e006400d803480e3279c047800514b6137447e403583760684050800b02fe00d400289e7107a296c0da88ac8037068400d405f808a2b5c2c5401b9006002c0a583cf00be0b3400d405f826e010e4f580050395006600c804302ea00d60bf83cf140200d4505404387e62db4179801900160df41c2813102f2079c02182cd01fa03ec00289ea80870adc021401987e60e5411c80f107e62dec4018175008a057400c835500e1015639b8162809b129c250824b084a08e2021c3f3070a27d414f8ad30ff208bc4264025823e029a00fc255003d008611080ac803f096c12e401d83662d3a009c091023a0454433400b80422a1c01083cf00160894009801d02a60f3c0058225002600740218021009a007c03f810b079a0bcc01283e3029e089c0d28054804b0094599404387ba0fa402f401f879a10540dd81db003d00761e7800b044a004c02680df003a05e405183e500ba023c0e580a50282010c07b8613023a226a051c275079a10ec16f401d803a008400583cf044a004c02680df0146011405483e51012050c03540a9808a042c1fa832301520eb402dc42f1519007600583cf044a004c02680df07ba00742f683cf0016089400983dd009a) (ReplayFast.packedGroup 6 0x64009401d804a003a00cc00f000a009400e8039001e002400680190376064402283190b16131c5c9401d8032003c54383190136221a00cc017000a0c64007800b0e6226f200bc41f0039003e00289fd002e10e40074017801e00e403a8020801f00640078016804706c419f811b0101003e01380090b82003c55480e10d7a042401189f516d215242ab830b0a422d1c01e89388047008c49588e500ae25aa007c389004e0c540048041073600bc0078125013a010c0188036808700241a88b888063038c018402f805e009a01bc5f5133900be18a802f0bea2452017c03d0f5d009e4f7802701c21af40cc402793de009c017809d034226940998a0c804f0e240134031832a08140a2820700521b5c1408695051a1b42017c91d038e252a013c02b14190066004800d0032009c0048191071200c4429802f06722bc4172402f80122e24084888b03a600ba018c47700a2222a013c0090b8207d4013887315e229c2013c06d024621ea011c489005d005e0068009800a207c019800904a6005c00481eb0099005e002881f0046005a012c00b13fd008e0048023004a00142c188e0804b00140058649013e00945218a2f127a09cc4c14025800a00cc18b83d513f20cfc4934023800a221c0048017000a07ac01983bf01060172010c00300fe00145b18a208013002402d401d800a267a009c41f11a50026002801d01120024009801d0042027c18d800500b2010c18881bd0c92024c08489fb000a00cc58b813b070a012c4864021800a29045218a87083e26e200ec0090026057c00e83450ace06e41808086803b00240098021013e007455486bd021200941ae8b69027615242ab83710912249200ec0090026008404f80310066007458b8b69072215244ce855700a208ec484401d93de00740c685e312b90086019821f16c5004e00980230042002c4744021804600840098009006e002c019805501c22aa41048109062a0d7409d802680ab002c019826d0c1900de00480318f520272011c0210026002436d80310016008a018c00b0d7a00143e587cf137600c4523402180262394002800b0db62902009c0130012008401b80550c9206f4188803301260424090820906ba2c5c09d8385009622f202ac03700662d8c474404b865215242ab835f15ea0342013cb63118d008600980090db6008454386bd0047062404a40218db6023c324818908f60242009c0090026283c543802111fe107c46b40218532268a009c7bb06320c5c47f4009801200d403a808c8013002405080350042008c0f28005127a29245b4854909a21a8c12b80128047001458a854909a21a8c08e89e88043283c508800500660bcc58a841f0f72152c4dc8385099606ec2108a450486129c5b88a3e801300240108a1111d61e7c0f28319019203fc0d080a3063200cc1958b9307aa01540138549070a0ce40bc80d501321344011874f0d46012c06140a385321dcc08140218042002600280a100660c5c01a8077016a002458a841f0f720e1c1c685a10a920f541c284d106161a8c051811d06760da428a83cb036e13f4276851f047e091439d80d9004d028e47b810906720c5c2d081a100aa009c0bc80d50176268c435892a8143028403a8033000a22744518317031a0f54433833f04ae215a050c07503361eea04ec0470775026e5818b7281232e0448a408f9702269a046c0050113002c4fe40879602076c5a2408189120e4417580810a620be428d408196460baa03fc313167100de18a803680e306a4457400d801a014e20e800b083500360298001001901b618c83151091014e006806d00a612544f880050c0a1a2a036c00d00a6001424a806d0d16121451640539406281c006848300a501b6036868a80d3045430d405986be0d744c0403786321a5a006c00d000a2802006c03713ce1f743f08a3d0016296c15189c5008a003402c80e90425018e51180051441017e4ee805b800a276a007c12501c6003c0464057807a04340558b4709e20e0a02ac03316dd01360018049800a238201bc04d009200da026ca0700930124026800513f10126036804880a71254345405180ca156c23d404d940627ac24480498d1617cc1cb877e808700144fe4037800a293a01ac005110d00be0448b6880570cfc1a1847a802b00545024021800a228a00cc005113d00060008a050002005600289fa800300ac01089eb05ae006400a81eb093a0004005802f013e229c1ae8b79090e16642ab86fb06da04240c2833900a2039c06282cd038a1b72017c49d140627ac5bc85990aae1bec029864902e5006600a802b0042000424e800b13ee1a3400c81b5104100ae01089dd0042005424e80010016001c4f582f30de20b343eb80cd076d008600a80010016008421980cd003200ac1908033000a2e4c1c2823107e606842d088868057001440f40219692005200cc4a705a204e41bf4015802e0062000c001140a000400a802100561274101800b13d60b5c01782d102ee1b72017c6c30fae1b02015c01500022772010c0010033002c50440018002239c010800b002a000400c81cd03c61912010c0150002278200cc0051491000600b8001079e075c00680190042127418a832d0a9a158446f8b7911c9008624e8315039a0cb42a685470ac2136c54e8acf0e620c440108b7912b6163440a40219022)) (q (ReplayFast.packedGroup 5 0x22c00d800903d612740398b1906f206dc240834701ad003e02680750013005c02680090022004c01c838b005e00ec02d4009802e0024002801f037207ac0af80130d7a016c0208afb009a00bc01c807b002a01240078020802f07ac00c80088027005c004804b04ae0012006c0130019006600c80470d3e017a00cc01700b600a40174017813e0012009c007000b0014012400f86420142002c02f0032005400b80050126048402d800f002600fc024833f045a00e409480cf017d003e00786490099005e007804c8027003c0088a870099003e02d802300560f0c1928079002e004c2448045001e0d7402740138912008c01583c3064a01e404e81a1002a0d7456e804f0ada0f5c009402380560c9400283c30d7a038402d848900ba01e4011835f09c601242aa8a668047001402d80e10d7a00ac1928079007a014401b40178046005c028c35d07860152027c513009d001602b804d00be003402d8051000a00ac124803480af016c02f800d005612dc2b684db00c1015617d806480a32a1c00c404f83620d8200cc00900a20064010804f00aa0042027c04b001a013c29e80710071013e017805b0036013c00a4055831e009a028c015005e016c01a811d005a021426a8a7300e6016402b80c08097012c024404f80d601ca025c1e5005d00ae00c80208053012413980388033002c0148097016a003400c843900550066031806d003100ae02a8187009d00a6014800d0016013403380348053002c0158009024a016c24a8029009a012c0178069007100a6005804701ce049424a805b15120bfc04e81a10d7a07ac0af85710052041c27480b104560944141806f061e00d403f807d00a101fe02583890d0901c61a88b8e80df03ac1a8806e8057002c015406d94f601b4299402b809a012402d8389005600ba025c4850912012a033c2af00bd00660068018809f00cc02780670992134403885d880db1364036401f849a007a036c1ad0bb101ae57385e080c32a7401a4005800a018202ec00502e5016e00289ea80b300143ed4057800a1f7a02ac0051075014600289c2809b0014503404b800a295a024c0051251011600289428087001452d4041800a1e3a01ec005121d00e60028968806f00144c44035800a2082018c0050f1100be0028a02804f00144fb4025800a238a010c00514110076002878c803300144164017800a2702009c0051389004600289a0801f001448d40099112001600480050039002600b80390012003c0038083062e00442ce400f802e004c0048045001e00340778191037601ac40483850e1e059a00bc009003200d43758016803300640244013800a) (ReplayFast.packedGroup 2 0x4e003401a80030066002c00680350012000400280e50085001600389e68007001400380028013014c003c0070016003a003c021004e0014003803501ba003c00283cf0636001c01a8009005a01dc0098015004e008401c8031003a034c1b185370a7613442ab85150ac60f2c1e4802f0226)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15549 : (runProg 6 (evenMask 217) (s15549,get4 s15549 0) p15549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h56 h72 h80 h85 h94 h98 h99 h103 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s15549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6737 u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1234,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z1234,Z1234⟩,(R Z2829 u56 56),(R Z4584 u36 36)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6958 u128 128),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R (R Z1494 u85 85) u94 94),Z3170,(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨⟨Z665,(R (R Z7162 u110 110) u128 128),Z665,Z665⟩,(R u101 Z1892 101),Z3538,(R Z5871 u56 56)⟩,⟨⟨Z1003,(R (R Z7365 u99 99) u111 111),Z1003,Z1003⟩,(R u121 Z2532 121),Z3839,(R (R (R Z6406 u21 21) u85 85) u94 94)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7657 u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u57 Z2925 57),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z7006 u99 99),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1513,(R (R Z3258 u111 111) u128 128),(R (R Z5378 u36 36) u56 56)⟩,⟨⟨(R u80 Z699 80),Z7213,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u37 Z1972 37),Z3614,(R (R Z6051 u21 21) u85 85)⟩,⟨⟨Z1095,(R (R (R Z7493 u21 21) u85 85) u104 104),Z1095,Z1095⟩,(R (R Z2593 u98 98) u116 116),(R (R Z3978 u8 8) u72 72),(R (R Z6442 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6883 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1367 27),(R (R Z7784 u99 99) u110 110),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u57 Z2951 57),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z506,Z7041,Z506,Z506⟩,(R u91 Z1580 91),Z3331,(R Z5538 u56 56)⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R Z7266 u104 104) u110 110),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,(R Z2140 u44 44),Z3665,(R (R Z6182 u21 21) u85 85)⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z7541 u104 104) u111 111),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2700,(R (R Z4014 u8 8) u72 72),(R (R Z6569 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6918,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1393 91),(R (R Z7842 u110 110) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u101 (R u65 Z1703 65) 101),Z3390,(R (R Z5775 u36 36) u56 56)⟩,⟨⟨Z932,Z7318,Z932,Z932⟩,(R u37 Z2290 37),Z3750,(R (R Z6350 u21 21) u85 85)⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7573 u21 21) u85 85) u111 111),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2792,(R Z4150 u36 36),(R (R Z6628 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z6759 u111 111),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1242,(R (R (R Z7610 u21 21) u85 85) u104 104),Z1242,Z1242⟩,Z2841,Z4688⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z6963 u21 21) u85 85) u104 104),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1501,Z3178,(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨Z671,(R (R Z7175 u21 21) u85 85),Z671,Z671⟩,(R u101 Z1901 101),Z3550,(R (R Z5977 u21 21) u85 85)⟩,⟨⟨Z1016,(R (R Z7372 u104 104) u111 111),Z1016,Z1016⟩,(R u52 (R u34 Z2553 34) 52),Z3860,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6816 u21 21) u85 85),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7676 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2934 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z406,(R (R Z7011 u104 104) u111 111),Z406,Z406⟩,Z1517,Z3265,(R Z5412 u56 56)⟩,⟨⟨Z739,(R (R (R Z7219 u21 21) u85 85) u104 104),Z739,Z739⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z3632,(R Z6066 u99 99)⟩,⟨⟨Z1109,(R (R Z7499 u21 21) u85 85),Z1109,Z1109⟩,(R (R Z2641 u99 99) u116 116),(R (R Z3986 u8 8) u72 72),(R Z6461 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6896 u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1378 91),(R (R Z7789 u99 99) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2973 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z511,(R Z7052 u128 128),Z511,Z511⟩,(R u91 Z1590 91),Z3352,Z5606⟩,⟨⟨(R Z878 u85 85),(R (R Z7271 u104 104) u128 128),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2188,Z3690,(R Z6202 u104 104)⟩,⟨⟨Z1148,(R Z7554 u110 110),Z1148,Z1148⟩,(R u37 Z2712 37),(R (R Z4032 u8 8) u72 72),(R (R Z6584 u99 99) u111 111)⟩⟩,⟨⟨⟨Z187,(R Z6924 u104 104),Z187,Z187⟩,(R u27 Z1401 27),(R (R Z3100 u116 116) u128 128),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z7104 u21 21) u85 85),Z605,Z605⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z3432,(R (R Z5779 u36 36) u56 56)⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2336,Z3793,(R Z6366 u99 99)⟩,⟨⟨(R Z1200 u85 85),(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2796,Z4294,(R Z6708 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6795 u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1250 u72 72),(R (R (R Z7621 u21 21) u85 85) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2857 u103 103),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z296 u72 72),(R (R Z6969 u21 21) u85 85),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1505,(R (R Z3206 u94 94) u128 128),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z679,(R Z7182 u110 110),Z679,Z679⟩,(R u101 Z1941 101),Z3572,(R Z5998 u104 104)⟩,⟨⟨Z1027,(R Z7386 u110 110),Z1027,Z1027⟩,(R u34 Z2560 34),Z3874,(R (R (R Z6425 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1330,(R (R Z7720 u94 94) u110 110),Z1330,Z1330⟩,(R u121 Z2941 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z7024 u110 110),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1521,(R (R Z3285 u48 48) u56 56),Z5443⟩,⟨⟨(R Z749 u16 16),(R (R Z7225 u21 21) u85 85),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u57 Z2067 57),Z3639,Z6090⟩,⟨⟨Z1113,(R Z7506 u110 110),Z1113,Z1113⟩,(R Z2646 u99 99),(R (R Z3996 u8 8) u72 72),Z6482⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6903,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1382 91),(R (R (R Z7803 u104 104) u110 110) u111 111),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2977 121),(R (R (R Z4834 u8 8) u56 56) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z7082 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1597 91),Z3373,(R Z5694 u56 56)⟩,⟨⟨Z906,(R Z7285 u111 111),Z906,Z906⟩,(R u112 (R u108 Z2260 108) 112),Z3713,(R (R Z6241 u21 21) u85 85)⟩,⟨⟨Z1173,(R Z7559 u111 111),Z1173,Z1173⟩,Z2758,(R (R Z4038 u8 8) u72 72),(R Z6592 u99 99)⟩⟩,⟨⟨⟨Z191,(R Z6931 u128 128),Z191,Z191⟩,(R u91 Z1422 91),(R u121 Z3136 121),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z7113 u111 111),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R (R Z1788 u33 33) u36 36),Z3441,(R (R Z5785 u36 36) u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z7332 u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2353 u38 38) u48 48),Z3813,(R Z6382 u111 111)⟩,⟨⟨Z1206,(R (R (R Z7585 u21 21) u85 85) u94 94),Z1206,Z1206⟩,Z2800,(R Z4432 u36 36),Z6717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,(R (R (R (R Z7626 u21 21) u85 85) u111 111) u128 128),Z1254,Z1254⟩,(R (R Z2908 u104 104) u116 116),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z322 u8 8),(R (R Z6986 u94 94) u110 110),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1509,(R (R (R Z3210 u94 94) u110 110) u128 128),Z5316⟩,⟨⟨Z689,(R Z7206 u99 99),Z689,Z689⟩,(R u37 Z1962 37),Z3593,Z6046⟩,⟨⟨(R Z1038 u116 116),(R Z7397 u128 128),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2589 u116 116),Z3888,(R (R (R Z6432 u21 21) u85 85) u111 111)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z6855 u99 99) u128 128),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1355 u94 94),(R (R (R Z7771 u99 99) u104 104) u111 111),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u121 Z2945 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z471,Z7034,Z471,Z471⟩,(R u27 Z1564 27),Z3319,Z5462⟩,⟨⟨(R u80 Z758 80),(R (R Z7242 u94 94) u110 110),(R u80 Z758 80),(R u80 Z758 80)⟩,Z2117,Z3645,(R Z6126 u94 94)⟩,⟨⟨Z1133,(R (R Z7533 u99 99) u110 110),Z1133,Z1133⟩,(R u52 Z2662 52),(R (R Z4006 u8 8) u72 72),(R (R Z6501 u94 94) u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6909 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1387 91),(R (R Z7810 u104 104) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z7092,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R Z1629 u16 16),Z3380,(R Z5747 u56 56)⟩,⟨⟨Z922,(R Z7309 u94 94),Z922,Z922⟩,(R u112 (R u108 Z2268 108) 112),Z3745,(R Z6261 u104 104)⟩,⟨⟨Z1183,(R (R (R Z7567 u21 21) u85 85) u94 94),Z1183,Z1183⟩,(R Z2778 u38 38),(R (R Z4046 u8 8) u72 72),(R Z6618 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6953 u110 110),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1429 91),(R u121 Z3143 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z640,(R (R Z7144 u99 99) u128 128),Z640,Z640⟩,(R u37 Z1885 37),Z3495,(R Z5863 u56 56)⟩,⟨⟨Z989,(R (R Z7344 u94 94) u99 99),Z989,Z989⟩,(R Z2403 u48 48),Z3830,(R (R Z6402 u21 21) u85 85)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R (R (R Z7599 u21 21) u85 85) u99 99) u110 110),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2804,(R Z4560 u36 36),(R Z6730 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6748,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R (R (R (R Z7606 u21 21) u85 85) u104 104) u110 110),Z1236,Z1236⟩,(R Z2831 u56 56),(R Z4606 u56 56)⟩,⟨⟨Z247,(R (R Z6959 u21 21) u85 85),Z247,Z247⟩,(R (R Z1495 u85 85) u94 94),Z3172,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z666,(R Z7165 u111 111),Z666,Z666⟩,(R u101 Z1893 101),Z3539,(R (R Z5902 u21 21) u85 85)⟩,⟨⟨(R u52 Z1005 52),(R Z7368 u99 99),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2537,Z3840,(R (R (R Z6413 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6812 u21 21) u85 85) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u57 Z2929 57),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z7007 u99 99),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1514,(R Z3259 u128 128),(R Z5379 u36 36)⟩,⟨⟨Z702,(R Z7214 u128 128),Z702,Z702⟩,(R u37 Z1973 37),Z3616,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z1106,(R (R (R Z7495 u21 21) u85 85) u110 110),Z1106,Z1106⟩,Z2594,(R (R Z3980 u8 8) u72 72),(R (R Z6444 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6887,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1369 27),(R (R Z7785 u99 99) u110 110),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u57 Z2953 57),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z507,(R Z7042 u94 94),Z507,Z507⟩,(R u91 Z1584 91),Z3339,(R Z5583 u56 56)⟩,⟨⟨(R u112 (R u80 Z822 80) 112),(R (R Z7267 u104 104) u111 111),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,(R (R Z2168 u98 98) u110 110),Z3666,(R (R Z6184 u21 21) u85 85)⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R Z7543 u104 104),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u37 Z2703 37),(R (R Z4018 u8 8) u72 72),(R (R Z6570 u99 99) u104 104)⟩⟩,⟨⟨⟨Z141,(R (R Z6919 u21 21) u85 85),Z141,Z141⟩,(R u27 Z1395 27),(R u121 (R u91 Z3038 91) 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R u80 Z602 80),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u101 (R u65 Z1704 65) 101),Z3403,(R Z5776 u36 36)⟩,⟨⟨Z933,(R Z7319 u128 128),Z933,Z933⟩,(R u37 Z2291 37),Z3754,(R (R Z6352 u21 21) u85 85)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7575 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2793,(R Z4214 u36 36),(R Z6662 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1245,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z1245,Z1245⟩,(R Z2853 u103 103),Z4692⟩,⟨⟨(R Z272 u38 38),(R (R (R Z6965 u21 21) u85 85) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1502,Z3179,(R (R (R Z4899 u8 8) u56 56) u72 72)⟩,⟨⟨Z676,(R Z7177 u94 94),Z676,Z676⟩,(R u101 Z1902 101),Z3563,(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z1018,(R Z7375 u104 104),Z1018,Z1018⟩,(R u52 Z2554 52),Z3861,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨Z35,(R (R (R Z6817 u21 21) u85 85) u128 128),Z35,Z35⟩,⟨Z1307,(R Z7680 u111 111),Z1307,Z1307⟩,(R u121 Z2935 121),(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨⟨(R u1 Z411 1),(R Z7014 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1518,Z3268,Z5431⟩,⟨⟨Z742,(R (R (R Z7221 u21 21) u85 85) u110 110),Z742,Z742⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3633,(R Z6068 u99 99)⟩,⟨⟨Z1110,(R (R (R Z7500 u21 21) u85 85) u128 128),Z1110,Z1110⟩,(R Z2642 u116 116),(R (R Z3988 u8 8) u72 72),(R Z6462 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z7790 u99 99) u111 111) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2974 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z518 27),(R (R Z7055 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1591 91),Z3353,(R Z5649 u56 56)⟩,⟨⟨Z883,(R (R Z7278 u110 110) u111 111),Z883,Z883⟩,(R Z2193 u44 44),Z3691,(R Z6209 u110 110)⟩,⟨⟨Z1157,(R Z7555 u110 110),Z1157,Z1157⟩,(R u37 Z2714 37),(R (R (R Z4033 u8 8) u56 56) u72 72),(R Z6589 u99 99)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6926 u110 110),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u27 Z1402 27),(R u57 Z3106 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u108 Z606 108),(R (R Z7105 u21 21) u85 85),(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3433,(R Z5780 u36 36)⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7326 u21 21) u85 85) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2348,Z3799,(R Z6368 u99 99)⟩,⟨⟨Z1201,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z1201,Z1201⟩,Z2797,(R Z4298 u56 56),(R Z6711 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6798 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1251 u72 72),(R (R (R (R Z7622 u21 21) u85 85) u110 110) u128 128),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2858 u103 103),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z6970 u21 21) u85 85) u128 128),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1506,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z680,Z7185,Z680,Z680⟩,(R u37 Z1959 37),Z3574,(R Z6000 u104 104)⟩,⟨⟨Z1029,(R (R Z7387 u110 110) u128 128),Z1029,Z1029⟩,Z2574,Z3875,(R (R (R Z6426 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z6830 u94 94) u99 99),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1331,(R (R Z7721 u94 94) u110 110),Z1331,Z1331⟩,(R u121 Z2942 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z455,(R (R Z7026 u110 110) u128 128),Z455,Z455⟩,Z1525,(R (R Z3288 u48 48) u56 56),Z5452⟩,⟨⟨(R u80 Z751 80),(R Z7230 u104 104),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u57 Z2074 57),Z3641,Z6092⟩,⟨⟨Z1114,(R Z7507 u111 111),Z1114,Z1114⟩,(R u52 Z2649 52),(R (R Z3998 u8 8) u72 72),Z6484⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6904 u21 21) u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1383 91),(R (R Z7805 u104 104) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2979 121),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R Z7086 u99 99),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1598 91),Z3375,(R Z5711 u36 36)⟩,⟨⟨Z909,Z7290,Z909,Z909⟩,(R u112 (R u108 Z2261 108) 112),Z3718,(R (R Z6242 u21 21) u85 85)⟩,⟨⟨Z1180,Z7564,Z1180,Z1180⟩,(R (R Z2774 u38 38) u56 56),(R (R Z4040 u8 8) u72 72),(R (R Z6598 u99 99) u128 128)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6946 u21 21) u85 85),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1424 91),(R u121 Z3137 121),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72)⟩,⟨⟨(R u108 Z611 108),(R (R Z7119 u94 94) u99 99),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z3445,Z5805⟩,⟨⟨(R u91 Z979 91),(R Z7337 u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2354 u38 38),Z3816,Z6395⟩,⟨⟨(R Z1223 u56 56),(R (R (R Z7586 u21 21) u85 85) u94 94),(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2801,(R Z4498 u56 56),(R (R Z6718 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6806 u21 21) u85 85),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7652 u99 99) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R Z323 u8 8),(R (R Z7001 u99 99) u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1510,Z3211,Z5321⟩,⟨⟨Z690,(R Z7207 u104 104),Z690,Z690⟩,(R u37 Z1969 37),Z3602,Z6048⟩,⟨⟨(R Z1039 u116 116),(R (R Z7489 u21 21) u85 85),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z2590 u98 98) u116 116),Z3891,(R (R Z6438 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6860 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1356 u94 94),(R (R Z7774 u99 99) u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u57 Z2947 57),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z472,(R Z7036 u128 128),Z472,Z472⟩,(R u27 Z1565 27),Z3321,Z5494⟩,⟨⟨Z761,(R Z7245 u94 94),Z761,Z761⟩,(R u34 Z2122 34),Z3647,(R Z6135 u99 99)⟩,⟨⟨Z1134,(R Z7536 u99 99),Z1134,Z1134⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z4008 u8 8) u72 72),(R (R Z6509 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6911 u110 110),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1390 91),(R (R Z7817 u104 104) u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z7094 u128 128),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u80 Z1640 80),Z3382,(R Z5748 u56 56)⟩,⟨⟨Z924,(R Z7314 u110 110),Z924,Z924⟩,(R u108 Z2273 108),Z3746,(R Z6269 u110 110)⟩,⟨⟨Z1184,(R (R (R Z7569 u21 21) u85 85) u99 99),Z1184,Z1184⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4048 u8 8) u72 72),(R (R Z6625 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6954 u111 111),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1430 91),(R u121 Z3144 121),(R (R (R Z4872 u8 8) u56 56) u72 72)⟩,⟨⟨Z643,(R Z7150 u104 104),Z643,Z643⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3527,(R Z5865 u56 56)⟩,⟨⟨Z992,(R (R Z7347 u94 94) u110 110),Z992,Z992⟩,(R Z2406 u48 48),Z3833,(R (R Z6403 u21 21) u85 85)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R (R (R Z7600 u21 21) u85 85) u99 99) u111 111),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2805,(R Z4568 u36 36),Z6731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6751 u21 21) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1238,(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),Z1238,Z1238⟩,Z2834,(R Z4678 u56 56)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z6960 u21 21) u85 85) u94 94),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R Z1496 u94 94),Z3173,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z668,(R Z7172 u128 128),Z668,Z668⟩,(R u101 Z1898 101),Z3545,Z5954⟩,⟨⟨(R u52 Z1007 52),(R (R Z7369 u99 99) u128 128),(R u52 Z1007 52),(R u52 Z1007 52)⟩,Z2541,Z3841,(R (R (R Z6414 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z6813 u21 21) u85 85) u111 111),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7673 u110 110) u111 111),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2931 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z7008 u99 99) u128 128),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1515,(R (R Z3260 u111 111) u128 128),(R Z5404 u56 56)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z7216 u21 21) u85 85) u94 94),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u37 Z1974 37),Z3619,(R Z6058 u94 94)⟩,⟨⟨Z1107,(R (R (R Z7496 u21 21) u85 85) u111 111),Z1107,Z1107⟩,(R u52 Z2600 52),(R (R Z3982 u8 8) u72 72),(R Z6449 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6888 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1376 27),(R (R (R Z7786 u99 99) u110 110) u128 128),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u57 Z2954 57),(R (R (R Z4822 u8 8) u56 56) u72 72)⟩,⟨⟨Z508,(R Z7048 u111 111),Z508,Z508⟩,(R u91 Z1585 91),Z3341,Z5587⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z7269 u104 104),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,Z2170,Z3668,(R Z6189 u94 94)⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z7545 u104 104) u128 128),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u37 Z2706 37),(R (R Z4026 u8 8) u72 72),(R (R Z6572 u99 99) u104 104)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6921 u94 94),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u27 Z1396 27),(R u121 (R u91 Z3040 91) 121),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R u80 Z603 80),(R (R (R Z7101 u21 21) u85 85) u110 110),(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z3415,(R Z5777 u36 36)⟩,⟨⟨Z934,(R (R Z7320 u21 21) u85 85),Z934,Z934⟩,(R u101 Z2322 101),Z3756,(R Z6357 u94 94)⟩,⟨⟨(R Z1198 u85 85),(R (R Z7576 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2794,(R Z4238 u56 56),Z6702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6766 u21 21) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1248 u72 72),(R (R (R (R Z7618 u21 21) u85 85) u110 110) u111 111),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R Z2855 u103 103),(R Z4696 u56 56)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z6966 u21 21) u85 85) u111 111),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1503,Z3180,(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨⟨Z677,(R Z7179 u99 99),Z677,Z677⟩,(R u101 Z1903 101),Z3564,(R (R Z5980 u21 21) u85 85)⟩,⟨⟨Z1021,(R (R Z7376 u104 104) u128 128),Z1021,Z1021⟩,(R u52 (R u34 Z2555 34) 52),Z3866,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6821 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1324,(R (R (R Z7699 u94 94) u99 99) u110 110),Z1324,Z1324⟩,(R u121 Z2937 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z429,(R (R Z7015 u104 104) u128 128),Z429,Z429⟩,Z1519,Z3271,Z5432⟩,⟨⟨Z744,(R (R (R Z7222 u21 21) u85 85) u111 111),Z744,Z744⟩,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z3635,(R Z6078 u110 110)⟩,⟨⟨Z1111,(R Z7503 u99 99),Z1111,Z1111⟩,(R (R Z2644 u99 99) u116 116),(R (R Z3990 u8 8) u72 72),(R Z6469 u110 110)⟩⟩,⟨⟨⟨Z88,(R Z6900 u128 128),Z88,Z88⟩,⟨(R u91 Z1380 91),(R Z7794 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2975 121),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),(R Z7063 u111 111),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1592 91),Z3359,Z5661⟩,⟨⟨Z887,(R Z7280 u110 110),Z887,Z887⟩,(R u112 (R u108 Z2254 108) 112),Z3694,Z6222⟩,⟨⟨Z1158,(R (R Z7556 u110 110) u128 128),Z1158,Z1158⟩,(R u101 Z2729 101),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z6590 u99 99)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6927 u111 111),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u27 Z1404 27),(R u57 Z3112 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u80 Z608 80),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u80 Z608 80),(R u80 Z608 80)⟩,(R (R Z1786 u33 33) u36 36),Z3434,(R (R Z5783 u36 36) u56 56)⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7327 u21 21) u85 85) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2350 u38 38) u48 48),Z3810,(R Z6370 u104 104)⟩,⟨⟨Z1202,(R (R (R (R Z7582 u21 21) u85 85) u94 94) u110 110),Z1202,Z1202⟩,Z2798,(R Z4406 u56 56),Z6713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6800 u110 110),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1252 u72 72),(R (R (R Z7624 u21 21) u85 85) u111 111),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2889,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z298,(R Z6973 u99 99),Z298,Z298⟩,Z1507,(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z5179 u56 56)⟩,⟨⟨Z681,(R (R Z7202 u21 21) u85 85),Z681,Z681⟩,(R u37 Z1960 37),Z3575,(R Z6005 u110 110)⟩,⟨⟨Z1032,(R Z7390 u111 111),Z1032,Z1032⟩,Z2585,Z3879,(R (R (R Z6428 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6833 u94 94) u110 110),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1347,(R (R Z7724 u94 94) u111 111),Z1347,Z1347⟩,(R u121 Z2943 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z459,(R Z7028 u111 111),Z459,Z459⟩,Z1553,(R (R Z3290 u48 48) u56 56),Z5459⟩,⟨⟨(R u80 Z752 80),Z7235,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u121 Z2109 121),Z3642,Z6094⟩,⟨⟨Z1115,(R Z7519 u94 94),Z1115,Z1115⟩,(R u52 Z2651 52),(R (R Z4002 u8 8) u72 72),(R (R Z6498 u94 94) u99 99)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6906 u94 94),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1384 91),(R (R Z7806 u104 104) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2981 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7087 u104 104),Z565,Z565⟩,Z1606,Z3376,(R (R Z5713 u36 36) u56 56)⟩,⟨⟨Z913,(R Z7292 u128 128),Z913,Z913⟩,(R u112 (R u108 Z2266 108) 112),Z3742,(R (R Z6244 u21 21) u85 85)⟩,⟨⟨Z1181,(R Z7565 u128 128),Z1181,Z1181⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4042 u8 8) u72 72),(R (R Z6600 u99 99) u128 128)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6948 u94 94),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1425 91),(R u121 Z3138 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z621,(R Z7126 u94 94),Z621,Z621⟩,(R u37 Z1879 37),Z3462,(R Z5853 u56 56)⟩,⟨⟨(R u91 Z980 91),(R Z7338 u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2395,Z3823,(R Z6398 u128 128)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2802,(R Z4538 u56 56),(R Z6726 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7654 u99 99) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R Z324 u8 8),(R (R Z7003 u99 99) u110 110),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1511,Z3219,(R Z5376 u36 36)⟩,⟨⟨Z691,(R Z7210 u111 111),Z691,Z691⟩,(R u37 Z1970 37),Z3603,(R (R Z6049 u21 21) u85 85)⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z7490 u21 21) u85 85) u94 94),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z2591 u98 98) u116 116),(R (R Z3974 u8 8) u72 72),(R (R Z6440 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z6862 u104 104) u128 128),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z1365 27),(R (R (R Z7775 u99 99) u104 104) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u57 Z2949 57),(R (R (R Z4809 u8 8) u56 56) u72 72)⟩,⟨⟨Z475,Z7037,Z475,Z475⟩,(R u27 Z1570 27),Z3322,Z5496⟩,⟨⟨(R u80 Z804 80),(R Z7263 u99 99),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u34 Z2134 34),Z3661,Z6178⟩,⟨⟨Z1137,(R Z7537 u99 99),Z1137,Z1137⟩,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z6513 u94 94) u111 111)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6914,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1391 91),(R (R Z7835 u110 110) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 (R u27 Z3014 27) 57),(R (R (R Z4845 u8 8) u56 56) u72 72)⟩,⟨⟨Z593,(R (R Z7095 u21 21) u85 85),Z593,Z593⟩,(R u80 Z1649 80),Z3385,(R Z5749 u56 56)⟩,⟨⟨Z930,(R Z7315 u111 111),Z930,Z930⟩,(R u37 Z2278 37),Z3747,Z6282⟩,⟨⟨Z1193,(R (R (R Z7570 u21 21) u85 85) u104 104),Z1193,Z1193⟩,Z2790,(R Z4084 u36 36),(R (R Z6626 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6956,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1469 u21 21),(R u121 Z3149 121),(R (R (R Z4879 u8 8) u56 56) u72 72)⟩,⟨⟨Z644,(R (R Z7151 u104 104) u128 128),Z644,Z644⟩,(R u101 Z1890 101),Z3530,(R Z5869 u56 56)⟩,⟨⟨(R u52 Z999 52),(R Z7350 u94 94),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u121 Z2516 121),Z3835,(R (R Z6404 u21 21) u85 85)⟩,⟨⟨Z1228,(R (R (R Z7602 u21 21) u85 85) u99 99),Z1228,Z1228⟩,Z2806,(R (R Z4574 u36 36) u56 56),Z6734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6756 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1240,(R (R (R Z7609 u21 21) u85 85) u104 104),Z1240,Z1240⟩,Z2837,Z4684⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6962 u21 21) u85 85) u99 99),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R (R Z1498 u85 85) u94 94),Z3174,(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨⟨Z669,Z7174,Z669,Z669⟩,(R u101 Z1899 101),Z3546,Z5961⟩,⟨⟨(R u52 Z1008 52),(R (R Z7371 u104 104) u110 110),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u52 (R u34 Z2544 34) 52),Z3854,(R (R (R Z6416 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6815 u21 21) u85 85),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7675 u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2932 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),(R (R Z7010 u104 104) u110 110),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1516,(R (R Z3262 u111 111) u128 128),(R Z5408 u56 56)⟩,⟨⟨Z724,(R (R (R Z7218 u21 21) u85 85) u99 99),Z724,Z724⟩,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z3620,(R Z6060 u94 94)⟩,⟨⟨Z1108,(R (R Z7498 u21 21) u85 85),Z1108,Z1108⟩,(R u52 Z2604 52),(R (R Z3984 u8 8) u72 72),(R Z6458 u99 99)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6889,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1377 27),(R (R Z7788 u99 99) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2956 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z509,Z7050,Z509,Z509⟩,(R u91 Z1586 91),Z3351,Z5596⟩,⟨⟨(R u65 Z859 65),(R Z7270 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2181,Z3689,(R Z6201 u104 104)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7552 u110 110) u111 111),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u37 Z2708 37),(R (R Z4028 u8 8) u72 72),(R (R Z6578 u99 99) u110 110)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6923 u99 99),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1397 27),(R Z3075 u44 44),(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R (R Z7102 u21 21) u85 85) u111 111),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z3417,(R Z5778 u36 36)⟩,⟨⟨Z935,(R (R (R Z7321 u21 21) u85 85) u94 94),Z935,Z935⟩,(R (R Z2325 u110 110) u111 111),Z3763,(R Z6358 u94 94)⟩,⟨⟨Z1199,(R (R (R Z7577 u21 21) u85 85) u128 128),Z1199,Z1199⟩,Z2795,Z4290,Z6704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6793 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1249,(R (R (R Z7620 u21 21) u85 85) u110 110),Z1249,Z1249⟩,(R Z2856 u103 103),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R Z295 u72 72),(R (R Z6968 u21 21) u85 85),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1504,(R (R Z3205 u110 110) u128 128),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z678,(R Z7180 u104 104),Z678,Z678⟩,(R (R u101 Z1904 101) u103 103),Z3570,(R Z5993 u99 99)⟩,⟨⟨Z1026,(R (R Z7383 u110 110) u111 111),Z1026,Z1026⟩,(R u52 (R u34 Z2557 34) 52),Z3868,(R (R (R Z6420 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6823 u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1329,(R (R Z7703 u94 94) u99 99),Z1329,Z1329⟩,(R u121 Z2939 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z7022 u110 110) u111 111),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1520,Z3277,Z5441⟩,⟨⟨(R Z745 u16 16),(R (R Z7224 u21 21) u85 85),(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z3637,(R Z6080 u110 110)⟩,⟨⟨Z1112,(R Z7504 u104 104),Z1112,Z1112⟩,(R (R Z2645 u99 99) u116 116),(R (R Z3994 u8 8) u72 72),(R Z6473 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6901,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1381 91),(R (R Z7795 u99 99) u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2976 121),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u27 Z531 27),(R Z7067 u128 128),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1596 91),Z3372,(R (R Z5668 u36 36) u56 56)⟩,⟨⟨Z905,(R (R Z7282 u110 110) u128 128),Z905,Z905⟩,(R u112 (R u108 Z2255 108) 112),Z3696,Z6227⟩,⟨⟨(R Z1170 u21 21),(R Z7558 u111 111),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2753,(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z6591 u99 99)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6929,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1421 91),(R u121 Z3132 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z7109 u99 99),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R (R Z1787 u33 33) u36 36),Z3439,(R (R Z5784 u36 36) u56 56)⟩,⟨⟨(R u91 Z971 91),(R (R Z7330 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2351 u38 38) u48 48),Z3811,(R Z6378 u110 110)⟩,⟨⟨Z1203,(R (R (R (R Z7583 u21 21) u85 85) u94 94) u111 111),Z1203,Z1203⟩,Z2799,(R Z4430 u36 36),Z6714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1253 u72 72),(R (R (R Z7625 u21 21) u85 85) u111 111),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z4764 u8 8) u56 56) u72 72)⟩,⟨⟨Z300,(R (R Z6983 u94 94) u99 99),Z300,Z300⟩,Z1508,(R (R Z3209 u94 94) u110 110),(R Z5303 u56 56)⟩,⟨⟨Z688,Z7203,Z688,Z688⟩,(R u37 Z1961 37),Z3591,Z6030⟩,⟨⟨(R Z1037 u116 116),Z7395,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R Z2588 u98 98) u116 116),Z3881,(R (R (R Z6430 u21 21) u85 85) u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6837 u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1354 u94 94),(R (R (R Z7770 u99 99) u104 104) u110 110),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u121 Z2944 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z463,(R Z7029 u111 111),Z463,Z463⟩,(R u27 Z1554 27),Z3317,(R Z5460 u56 56)⟩,⟨⟨(R u80 Z755 80),(R (R Z7239 u94 94) u99 99),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2112,Z3644,(R (R Z6117 u21 21) u85 85)⟩,⟨⟨(R Z1117 u21 21),(R Z7520 u94 94),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u52 Z2656 52),(R (R Z4004 u8 8) u72 72),(R (R Z6499 u94 94) u99 99)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6908 u99 99),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1385 91),(R (R (R Z7807 u104 104) u110 110) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2982 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z7089 u110 110),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1621,Z3378,(R Z5739 u56 56)⟩,⟨⟨Z920,(R (R Z7307 u21 21) u85 85),Z920,Z920⟩,(R u112 (R u108 Z2267 108) 112),Z3743,(R Z6249 u94 94)⟩,⟨⟨Z1182,(R Z7566 u128 128),Z1182,Z1182⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4044 u8 8) u72 72),(R (R Z6605 u104 104) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6950 u99 99),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1427 91),(R u121 Z3142 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z639,(R (R Z7139 u99 99) u110 110),Z639,Z639⟩,(R u37 Z1880 37),Z3489,(R Z5857 u56 56)⟩,⟨⟨(R u91 Z982 91),Z7340,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2401,Z3824,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2803,(R Z4556 u36 36),Z6728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7655 u99 99) u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u57 Z2918 57),(R (R (R Z4780 u8 8) u56 56) u72 72)⟩,⟨⟨Z343,(R (R Z7004 u99 99) u111 111),Z343,Z343⟩,Z1512,Z3231,(R Z5377 u36 36)⟩,⟨⟨(R u80 Z698 80),Z7212,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u37 Z1971 37),Z3613,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z2592 u98 98),(R (R Z3976 u8 8) u72 72),(R (R Z6441 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6872 u110 110),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z1366 27),(R (R (R Z7782 u99 99) u110 110) u111 111),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u57 Z2950 57),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z484,(R (R Z7040 u21 21) u85 85),Z484,Z484⟩,(R u27 Z1572 27),Z3326,(R Z5505 u56 56)⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z7264 u99 99) u128 128),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,(R u34 Z2135 34),Z3663,(R (R Z6181 u21 21) u85 85)⟩,⟨⟨Z1140,(R (R Z7538 u99 99) u128 128),Z1140,Z1140⟩,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z6526 u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6916 u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1392 91),(R Z7840 u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R u80 Z596 80),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u80 Z596 80),(R u80 Z596 80)⟩,(R (R Z1654 u94 94) u128 128),Z3388,(R Z5774 u36 36)⟩,⟨⟨Z931,Z7317,Z931,Z931⟩,(R u37 Z2285 37),Z3749,(R Z6289 u128 128)⟩,⟨⟨Z1194,(R (R (R Z7572 u21 21) u85 85) u110 110),Z1194,Z1194⟩,Z2791,(R Z4106 u56 56),(R (R Z6627 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6957,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1470,Z3158,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z648,(R Z7161 u110 110),Z648,Z648⟩,(R u101 Z1891 101),Z3531,(R Z5870 u56 56)⟩,⟨⟨(R u52 Z1002 52),(R Z7351 u94 94),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u121 Z2529 121),Z3837,(R (R (R Z6405 u21 21) u85 85) u94 94)⟩,⟨⟨Z1232,(R (R (R Z7603 u21 21) u85 85) u99 99),Z1232,Z1232⟩,Z2821,(R (R Z4576 u36 36) u56 56),(R (R Z6735 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15549 ok15549)
