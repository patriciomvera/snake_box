import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s14312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129756331868240) (lf 57349) (lf 57349)) (lf 12819325087) (lf 16175194321) (lf 1144021519011135528)) (node (node (lf 113810124972175) (lf 130852890607726) (lf 113810124972175) (lf 113810124972175)) (lf 1794187) (lf 1139548161054703804) (lf 117660831187030)) (node (lf 52228882915343) (lf 16711868629) (lf 3178821) (lf 78074721787918)) (node (lf 434227) (lf 13208400242012121219110) (lf 125353990381668) (lf 738675010411118600))) (node (node (node (lf 1597603) (lf 129753379094542) (lf 1597603) (lf 1597603)) (lf 55531042054213) (lf 8121131093) (lf 1144021519413788718)) (node (node (lf 10403094675) (lf 1071964472044535876) (lf 10403094675) (lf 10403094675)) (lf 7449731143) (lf 70927023808577) (lf 1144039662764933220)) (node (lf 86871888822416) (lf 1794203) (lf 3359063) (lf 130853897338990)) (node (lf 9002857885867424759956) (lf 16711983305) (lf 864774700667502616) (lf 8191246156226359771144))) (node (node (node (lf 4764803079) (lf 129751902584846) (lf 4764803079) (lf 4764803079)) (lf 1646665) (lf 991351) (lf 1080971125435793466)) (node (lf 1261038683667218452) (lf 62128917192777) (lf 3383707) (lf 1026916382216585262)) (node (lf 15503581351) (lf 69825364451415) (lf 3309935) (lf 12013830272)) (node (lf 8120639541) (lf 15906726115) (lf 1080971123422527516) (lf 78074721861646))) (node (node (node (lf 7379454317793297612932) (lf 12617810048) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 14027399305) (lf 16980599019) (lf 1135012668542779456)) (node (lf 12684861595) (lf 46734814781461) (lf 3490079) (lf 98415687041032)) (node (lf 7449468943) (lf 195720855199842) (lf 92368641548328) (lf 103363489366024)) (node (lf 139101174472891) (lf 110621361578709332567638062) (lf 810740301231980584) (lf 114361826902096)))) (node (node (node (node (lf 1204357) (lf 130857722544238) (lf 1204357) (lf 1204357)) (lf 17114325151) (lf 111830139851395718072385586) (lf 878307492130979886)) (node (node (lf 7600842271574514024582) (lf 1071965575582695494) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906513101) (lf 140203773386943) (lf 125357412614240)) (node (lf 12819095695) (lf 16711852185) (lf 3162439) (lf 11007000695)) (node (lf 1482931) (lf 16040911047) (lf 131951060148336) (lf 882795696045457416))) (node (node (node (lf 4630683653) (lf 129754989707278) (lf 4630683653) (lf 4630683653)) (lf 7822338331541218279556) (lf 7852564565) (lf 98965375418420)) (node (node (lf 117110136348821) (lf 129755660681286) (lf 117110136348821) (lf 117110136348821)) (lf 7449731087) (lf 70926889590897) (lf 1117024662070427760)) (node (lf 319523) (lf 138553096569036) (lf 3514795) (lf 882803942785318926)) (node (lf 1515699) (lf 16712081577) (lf 1026927927625547800) (lf 8191291192222633558024))) (node (node (node (lf 11208302727) (lf 129753379143700) (lf 11208302727) (lf 11208302727)) (lf 44535120437257) (lf 2040055) (lf 954868683447631936)) (node (lf 1253525) (lf 1513271053890756686) (lf 3162383) (lf 1144013271063314484)) (node (lf 1333096278779019272) (lf 105785658223678075989245982) (lf 3473779) (lf 108864269082694)) (node (lf 3825541145) (lf 139104396091627) (lf 864777999202385950) (lf 936833394284298266))) (node (node (node (lf 1171595) (lf 129755526758468) (lf 1171595) (lf 1171595)) (lf 1695949) (lf 17114816731) (lf 109964249792584)) (node (lf 12684861595) (lf 2007253) (lf 3309873) (lf 98417297653768)) (node (lf 130853629116558) (lf 15369789605) (lf 98965711314996) (lf 129751768432648)) (node (lf 1135012671898730652) (lf 140203907735727) (lf 954855489308098600) (lf 12617613440)))) (node (node (node (node (lf 1204359) (lf 7231790287708884205582) (lf 1204359) (lf 1204359)) (lf 1597507) (lf 2056439) (lf 963865987097739310)) (node (node (lf 9731956873) (lf 15839232128) (lf 9731956873) (lf 9731956873)) (lf 13758931085) (lf 1148553160883421374) (lf 136352529055840)) (node (lf 10671595665) (lf 136353804779672) (lf 3195211) (lf 135802974732358)) (node (lf 1482805) (lf 16712081639) (lf 138548129915004) (lf 90169081331720))) (node (node (node (lf 13221568645) (lf 1062958373240619022) (lf 13221568645) (lf 13221568645)) (lf 56630687899719) (lf 16712114389) (lf 1080971125033140276)) (node (node (lf 7822230220957885309060) (lf 129757271294046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 14027448463) (lf 70926889525313) (lf 1135043458626453624)) (node (lf 1026913085091496068) (lf 1135026967093543068) (lf 3539301) (lf 936847138716516372)) (node (lf 1564851) (lf 1117019166727536808) (lf 1135014318682636312) (lf 129751499931656))) (node (node (node (lf 13356032135) (lf 129754989805594) (lf 13356032135) (lf 13356032135)) (lf 114912455614601) (lf 13872528070710259515448) (lf 105562445185088)) (node (lf 32437673631771) (lf 941365585509941392) (lf 3293455) (lf 1144024266179592264)) (node (lf 11342749833) (lf 1144036915530023070) (lf 3449251) (lf 1071964475467087940)) (node (lf 16711622837) (lf 1080994218402152652) (lf 107212987695134) (lf 108862658150470))) (node (node (node (lf 918813498284261508) (lf 108862658052166) (lf 918813498284261508) (lf 918813498284261508)) (lf 1679499) (lf 208915598884980) (lf 1117002671837872200)) (node (lf 12684861581) (lf 52232641372183) (lf 3359031) (lf 999897532694511624)) (node (lf 532527) (lf 15906676933) (lf 107215269789760) (lf 738668413341253640)) (node (lf 4362592315) (lf 9372026984762365821102) (lf 1035935127954047016) (lf 129755526561860)))) (node (node (node (node (lf 1335435) (lf 1062934183984447502) (lf 1335435) (lf 1335435)) (lf 1630403) (lf 1859795) (lf 1080971124630487086)) (node (node (lf 14026940557) (lf 1062971571004227652) (lf 14026940557) (lf 14026940557)) (lf 5436465223) (lf 70927023841377) (lf 139651063988320)) (node (lf 10537345169) (lf 6376087579) (lf 3211601) (lf 135804585345118)) (node (lf 101716973625493) (lf 15503794345) (lf 756688309610414104) (lf 7305793433487435923464))) (node (node (node (lf 11074183301) (lf 936826796409225230) (lf 11074183301) (lf 11074183301)) (lf 7896134315035445444742) (lf 16980549813) (lf 1144013270727770164)) (node (lf 14429642899) (lf 16040845519) (lf 70926620958785) (lf 83572548173848)) (node (lf 3154452519) (lf 53332690034719) (lf 3539303) (lf 108863664980038)) (node (lf 2023615) (lf 7449960547) (lf 864776899690758172) (lf 882783601685987342))) (node (node (node (lf 9740205152082650513412) (lf 108864268959814) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 14027399365) (lf 2056315) (lf 1080969473014235200)) (node (lf 8043618171440365453450) (lf 6107603027) (lf 3522841) (lf 8855337970971087274030)) (node (lf 1433647) (lf 15504023779) (lf 3375485) (lf 1071971072536854608)) (node (lf 11585104751532957909018) (lf 1957999) (lf 1135014319085289502) (lf 130852890706030))) (node (node (node (lf 1216014782356905990) (lf 114360216191056) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1695883) (lf 16980549869) (lf 1080980471888609364)) (node (lf 10537312397) (lf 14967038151) (lf 3440955) (lf 1071955126732570632)) (node (lf 7583834159) (lf 134706081079493) (lf 116561319952468) (lf 639585922467348488)) (node (lf 12953575599) (lf 8657969263) (lf 1116999921246863400) (lf 999907978323411014))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 114358605578320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 17114325179) (lf 16175177937) (lf 810743599766863918)) (node (node (lf 7600770206283894702214) (lf 891820490975920196) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8634058124478226382986) (lf 2089087) (lf 1117010368419266646)) (node (lf 10551960982613777399830) (lf 14430150809) (lf 3195205) (lf 98416626597914)) (node (lf 483379) (lf 13208400238163494748198) (lf 125357412974692) (lf 7305604282303086018568))) (node (node (node (lf 7158066364012550996100) (lf 1071946880798015502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11953868501719538221060) (lf 8121131061) (lf 864790093830291508)) (node (node (lf 1220629) (lf 8191291226307494019142) (lf 1220629) (lf 1220629)) (lf 5302181903) (lf 70927023743073) (lf 1117019164512288870)) (node (lf 105563720745112) (lf 16846151899) (lf 3162463) (lf 135805659086958)) (node (lf 9002839869819446395028) (lf 16711983273) (lf 878307490654584856) (lf 1062958372837965832))) (node (node (node (lf 4764852231) (lf 1071934785230585870) (lf 4764852231) (lf 4764852231)) (lf 44535120453701) (lf 1040503) (lf 1116999922454822970)) (node (lf 1261038683667218440) (lf 12396716473473078771784) (lf 3178761) (lf 1080959577745129518)) (node (lf 1384489) (lf 69825364451359) (lf 3482023) (lf 16577233024)) (node (lf 4362543145) (lf 16846266603) (lf 1116999920441557020) (lf 90169886736404))) (node (node (node (lf 7379454317793767399558) (lf 891820489365307460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1646729) (lf 16980599003) (lf 1135014321366990912)) (node (lf 1286299) (lf 64327135043605) (lf 3375401) (lf 135799082385416)) (node (lf 7449468943) (lf 195719848542276) (lf 107213659177000) (lf 882782501905924104)) (node (lf 106115557138589) (lf 110621361578709332299202606) (lf 837761898996252712) (lf 122058408296542)))) (node (node (node (node (lf 1335429) (lf 15838838912) (lf 1335429) (lf 1335429)) (lf 1581121) (lf 2023669) (lf 900815592314437678)) (node (node (lf 79724190736521) (lf 129756332261456) (lf 79724190736521) (lf 79724190736521)) (lf 14027432077) (lf 1148555360443678942) (lf 126456924258400)) (node (lf 14966579343) (lf 136353804878024) (lf 3227975) (lf 107764153155652)) (node (lf 1532083) (lf 15503777959) (lf 131954482741360) (lf 936838891574001672))) (node (node (node (lf 9463472261) (lf 7305793436785970806798) (lf 9463472261) (lf 9463472261)) (lf 8412634141899923931268) (lf 7852564533) (lf 107214464090164)) (node (node (lf 6641530511650192507012) (lf 1071965571556163654) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14027448519) (lf 70926889590881) (lf 1135039060579942512)) (node (lf 15235063971) (lf 119860996178076) (lf 3375461) (lf 129754385727502)) (node (lf 1564857) (lf 16174882985) (lf 1080971123154092056) (lf 936823497874341896))) (node (node (node (lf 13355786375) (lf 129754989756436) (lf 13355786375) (lf 13355786375)) (lf 13490512069) (lf 2089207) (lf 954870336271843392)) (node (lf 10268876937) (lf 1513271053890756680) (lf 3211535) (lf 105562780729408)) (node (lf 11342766245) (lf 140202699579551) (lf 3252619) (lf 1112497972765573188)) (node (lf 8120639529) (lf 139104396091621) (lf 900827138461597726) (lf 129752707989530))) (node (node (node (lf 1269899) (lf 1071964474460454980) (lf 1269899) (lf 1269899)) (lf 1679555) (lf 17114816699) (lf 1035937878545055816)) (node (lf 10537312397) (lf 1745045) (lf 3375413) (lf 891787497708085256)) (node (lf 130854635823246) (lf 130307497681093) (lf 107214464483380) (lf 1071933686255829000)) (node (lf 1135011022429913244) (lf 140203773452463) (lf 963877533915988008) (lf 891820487754694724)))) (node (node (node (node (lf 1335431) (lf 1062930885449515022) (lf 1335431) (lf 1335431)) (lf 565315) (lf 2056419) (lf 107214061436974)) (node (node (lf 14026940559) (lf 8191246189211708604484) (lf 14026940559) (lf 14026940559)) (lf 1941709) (lf 9408965512754617893054) (lf 138547794247776)) (node (lf 10671562897) (lf 136353670561944) (lf 3293515) (lf 114361222922320)) (node (lf 1387172460663054386) (lf 16175128777) (lf 138551552508028) (lf 882808890184990728))) (node (node (node (lf 10000375941) (lf 8781541969884674048014) (lf 10000375941) (lf 10000375941)) (lf 98530627489893313900199942) (lf 16712114357) (lf 1116999922052169780)) (node (node (lf 2080579607) (lf 130857722445934) (lf 2080579607) (lf 2080579607)) (lf 14966972615) (lf 70926889394241) (lf 1144050654123114616)) (node (lf 8412526037914533249156) (lf 138552693850268) (lf 3359079) (lf 936847139119169562)) (node (lf 1466535) (lf 1117024664419893416) (lf 1143997877564981272) (lf 1071931486695702536))) (node (node (node (lf 1122313) (lf 1062957274534281242) (lf 1122313) (lf 1122313)) (lf 1646791) (lf 1693419988264583224) (lf 107215269396544)) (node (lf 10404368998033204142098) (lf 1080978823360086160) (lf 3326223) (lf 116557897007188)) (node (lf 828755251310133384) (lf 70925010329681) (lf 3473785) (lf 1112519962998456388)) (node (lf 12953526441) (lf 1135039063399416012) (lf 1026927928028200990) (lf 114360216289360))) (node (node (node (lf 918820095555379338) (lf 999913477492162640) (lf 918820095555379338) (lf 918820095555379338)) (lf 1695939) (lf 16980599021) (lf 1135017070347386952)) (node (lf 1286285) (lf 12618104422856248672278) (lf 3424567) (lf 1112511162878771208)) (node (lf 925743) (lf 15906676901) (lf 109960827592776) (lf 7231763262812585050120)) (node (lf 4228341791) (lf 9372022478413690945710) (lf 1080956278874701864) (lf 1071964472849842244)))) (node (node (node (node (lf 1597579) (lf 103365100027918) (lf 1597579) (lf 1597579)) (lf 1728707) (lf 9224480056518695862450) (lf 1116988374428614702)) (node (node (lf 14026940553) (lf 8781650085962545086532) (lf 14026940553) (lf 14026940553)) (lf 6376005711) (lf 70927023841345) (lf 1080989267981631588)) (node (lf 12953297049) (lf 1827035) (lf 3244369) (lf 15838838835)) (node (lf 103915996881045) (lf 16712081637) (lf 783709907374686232) (lf 1062957273326321672))) (node (node (node (lf 13221798021) (lf 1062971567380348942) (lf 13221798021) (lf 13221798021)) (lf 8486430125394151096454) (lf 16443547861) (lf 864793392365174842)) (node (lf 14429708439) (lf 14966972559) (lf 70926084087873) (lf 86871083057182)) (node (lf 6912548903) (lf 69825498701911) (lf 3162479) (lf 114361223118928)) (node (lf 2023591) (lf 8255299691) (lf 900805696709787676) (lf 936826797214531598))) (node (node (node (lf 6198790635083801870468) (lf 114361827098704) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1646789) (lf 8389615675) (lf 1080971125838446656)) (node (lf 1286173) (lf 14430150867) (lf 3195163) (lf 1080959575597514798)) (node (lf 385039) (lf 8634112179769926238370) (lf 3416479) (lf 1112519963803762768)) (node (lf 1126004373065261234) (lf 69826438291503) (lf 1144021518340046878) (lf 11007000704))) (node (node (node (lf 1216014783430647814) (lf 129757271588958) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1794243) (lf 139104664527037) (lf 1117009268907638868)) (node (lf 12684861589) (lf 122609976631495) (lf 3506491) (lf 1112519958971924488)) (node (lf 532521) (lf 134706081079461) (lf 117657408987222) (lf 738671711876186120)) (node (lf 12953575583) (lf 7584211025) (lf 1134999474403246120) (lf 129755660779590))))) (node (node (node (node (node (lf 1106053) (lf 129757271392350) (lf 1106053) (lf 1106053)) (lf 12819226783) (lf 132507124990160) (lf 878300895061114926)) (node (node (lf 7600842263877932630150) (lf 129755526955076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 14027432133) (lf 70927023726687) (lf 1135024766928781398)) (node (lf 10671579279) (lf 16711868569) (lf 3227973) (lf 11007000627)) (node (lf 417827) (lf 16040911075) (lf 126453502009446) (lf 1062934183581794312))) (node (node (node (lf 1089541) (lf 90169483984910) (lf 1089541) (lf 1089541)) (lf 11953940559313576148996) (lf 8389566565) (lf 878307492533633076)) (node (node (lf 29139004497941) (lf 936857582734803014) (lf 29139004497941) (lf 29139004497941)) (lf 7449862223) (lf 70927023743041) (lf 1135033563021803622)) (node (lf 105563720712336) (lf 14967070875) (lf 3277151) (lf 12013633664)) (node (lf 9002857884217955877012) (lf 15369576617) (lf 900827138058944536) (lf 8781541966586139164680))) (node (node (node (lf 9597689991) (lf 103365100077076) (lf 9597689991) (lf 9597689991)) (lf 40136939708425) (lf 974951) (lf 1135014320964337722)) (node (lf 1253527) (lf 1513262256791076936) (lf 3227913) (lf 1135002773273673774)) (node (lf 2751782921) (lf 69825364418591) (lf 3359091) (lf 107764757454916)) (node (lf 4362543129) (lf 16040943843) (lf 1135014318951071772) (lf 129752305336340))) (node (node (node (lf 7379454317793767399556) (lf 936856485639094340) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 876635) (lf 16980598971) (lf 1144019867797536832)) (node (lf 10537361557) (lf 1745107) (lf 3457321) (lf 806222407751811080)) (node (lf 104465350049934) (lf 195720855199812) (lf 95667176431662) (lf 891789701160681480)) (node (lf 139101174472885) (lf 140203907735783) (lf 864783496760524840) (lf 15839232140)))) (node (node (node (node (lf 1597573) (lf 130851279994990) (lf 1597573) (lf 1597573)) (lf 12953575613) (lf 2056437) (lf 900827139535339566)) (node (node (lf 9731956877) (lf 129757271785566) (lf 9731956877) (lf 9731956877)) (lf 1679557) (lf 1148555360443678910) (lf 131954482479200)) (node (lf 14966841503) (lf 117661972889752) (lf 3342663) (lf 135802840514628)) (node (lf 1466531) (lf 9076870067985174806694) (lf 136349106659448) (lf 129753379045384))) (node (node (node (lf 10000343173) (lf 1062957273728974862) (lf 10000343173) (lf 10000343173)) (lf 8412670172895966150788) (lf 7852433461) (lf 1026927929504596020)) (node (node (lf 7822122132367603810436) (lf 1071986467645800528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 14966989007) (lf 70926889590849) (lf 1144046259834699888)) (node (lf 810740302977712260) (lf 138553096568988) (lf 3391845) (lf 1071955127135223822)) (node (lf 1515671) (lf 16711753897) (lf 1116976279800709144) (lf 1062971566977695752))) (node (node (node (lf 13355835527) (lf 1062957274131628052) (lf 13355835527) (lf 13355835527)) (lf 13490512069) (lf 2023655) (lf 963875882702389312)) (node (lf 1253513) (lf 132505178579089) (lf 3244303) (lf 109960827240520)) (node (lf 11342766217) (lf 1144036915530088654) (lf 3375481) (lf 936856486645727300)) (node (lf 8120639513) (lf 9298240007368016167116) (lf 954870333990141982) (lf 12617810060))) (node (node (node (lf 86321394720901) (lf 107763146424388) (lf 86321394720901) (lf 86321394720901)) (lf 1794253) (lf 9372081034554964132026) (lf 1080973874818842696)) (node (lf 12684861589) (lf 1761367) (lf 3391797) (lf 891811141637423112)) (node (lf 1071961176664227982) (lf 130307497681061) (lf 107214867136570) (lf 76974941798408)) (node (lf 1135012671898681500) (lf 9372026984762366017742) (lf 92368305651752) (lf 936856484028481604)))) (node (node (node (node (lf 1597575) (lf 666610818766503950) (lf 1597575) (lf 1597575)) (lf 581699) (lf 2056403) (lf 1026916381881040942)) (node (node (lf 9731940489) (lf 1062958376864497732) (lf 9731940489) (lf 9731940489)) (lf 1679501) (lf 70927023841401) (lf 138551552344160)) (node (lf 12953313433) (lf 1794139) (lf 3342667) (lf 135803645821008)) (node (lf 11363716797751741530132) (lf 16175128745) (lf 139647641542782) (lf 891816089439748104))) (node (node (node (lf 11074117765) (lf 891790800135438350) (lf 11074117765) (lf 11074117765)) (lf 98531217785703672605851654) (lf 16980549861) (lf 1135006071473012788)) (node (lf 5838675991) (lf 16040714439) (lf 70926621089889) (lf 1144050657881211000)) (node (lf 1026919682161262724) (lf 1826911) (lf 3408231) (lf 107764153352260)) (node (lf 1564839) (lf 1117024664285675688) (lf 1144021517937393688) (lf 90169484083214))) (node (node (node (lf 40134926082057) (lf 129752707891226) (lf 40134926082057) (lf 40134926082057)) (lf 13490512009) (lf 2040053) (lf 1026927930309902400)) (node (lf 6862900449933387776138) (lf 1080978823225868432) (lf 3375385) (lf 131951059927136)) (node (lf 483375) (lf 6913040483) (lf 3187075) (lf 936857586157355078)) (node (lf 16711688377) (lf 1135037413930598604) (lf 1080971123556745246) (lf 122056797683806))) (node (node (node (lf 918820095354028164) (lf 129756332064848) (lf 918820095354028164) (lf 918820095354028164)) (lf 1794255) (lf 139105067180221) (lf 1144024269602144328)) (node (lf 1548445) (lf 14967038163) (lf 3522871) (lf 129754385678344)) (node (lf 4362461225) (lf 16443547813) (lf 109964250185800) (lf 7305550239107557474312)) (node (lf 8523341883) (lf 1974385) (lf 1080971124227833896) (lf 107761535811652)))) (node (node (node (node (lf 1335443) (lf 882795696448110606) (lf 1335443) (lf 1335443)) (lf 1859779) (lf 2007157) (lf 1116999921649516590)) (node (node (lf 936828446616682632) (lf 1071986466840494148) (lf 936828446616682632) (lf 936828446616682632)) (lf 7449747535) (lf 70927023808625) (lf 1117018065000661092)) (node (lf 12953297041) (lf 1794259) (lf 3293521) (lf 15839158412)) (node (lf 134702859460773) (lf 16175112393) (lf 878297595049787416) (lf 882780302345797640))) (node (node (node (lf 1105927) (lf 8781650056275731136526) (lf 1105927) (lf 1105927)) (lf 8486466154191170060422) (lf 16443547829) (lf 900827140340645946)) (node (lf 14429642887) (lf 16040714383) (lf 3195139) (lf 810743600102408238)) (node (lf 6912598055) (lf 53332690001951) (lf 3211631) (lf 135804585541726)) (node (lf 9076653869361316282518) (lf 909419) (lf 900827138327379996) (lf 129751902683150))) (node (node (node (lf 7379382255801213173892) (lf 122058408493150) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 13490495625) (lf 8523833435) (lf 1116998270033264704)) (node (lf 19059154970) (lf 8043744303020015894674) (lf 3490077) (lf 9372026963314640552008)) (node (lf 909359) (lf 1876069) (lf 3383707) (lf 639588122027474952)) (node (lf 1126004372998078618) (lf 110621361578709332567834702) (lf 783718703467708456) (lf 107764757135428))) (node (node (node (lf 1216014783430770703) (lf 130857722740846) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1925315) (lf 16980549821) (lf 1135023667417153620)) (node (lf 12684861581) (lf 9076798001593970114710) (lf 3350935) (lf 78074721230862)) (node (lf 925737) (lf 1892455) (lf 9664815200) (lf 1062930885046861832)) (node (lf 17114341567) (lf 8657969233) (lf 1135014319756378152) (lf 1071965572361470022))))) (node (node (node (node (node (lf 1138821) (lf 1071978766501003358) (lf 1138821) (lf 1138821)) (lf 17114325167) (lf 958563) (lf 864786795295408174)) (node (node (lf 7600842271574581174410) (lf 129755661172806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1712333) (lf 70927023595583) (lf 1144031966183538774)) (node (lf 10671546511) (lf 16711852233) (lf 3342661) (lf 12013830284)) (node (lf 417811) (lf 15504007367) (lf 126456924602470) (lf 103365099978760))) (node (node (node (lf 4630585349) (lf 882808890587643918) (lf 4630585349) (lf 4630585349)) (lf 8412670172896167502018) (lf 8389566517) (lf 954870335466537012)) (node (node (lf 46732801155093) (lf 8781650087062056714310) (lf 46732801155093) (lf 46732801155093)) (lf 6375989263) (lf 70927023611969) (lf 1144040762276560998)) (node (lf 105563586494608) (lf 16980287645) (lf 3318163) (lf 16577036416)) (node (lf 93696104730989123072213014) (lf 16712081609) (lf 107212585041944) (lf 891787501600555016))) (node (node (node (lf 10134560903) (lf 882795696850763796) (lf 10134560903) (lf 10134560903)) (lf 44535120453641) (lf 974935) (lf 900827140743299136)) (node (lf 10268876937) (lf 1513271052884099144) (lf 3326217) (lf 98965710962740)) (node (lf 3825541129) (lf 105785658228184424664186958) (lf 3391859) (lf 135802840907844)) (node (lf 8120705081) (lf 16846282987) (lf 878294296917508126) (lf 891797398010511386))) (node (node (node (lf 1155211) (lf 999906880422395972) (lf 1155211) (lf 1155211)) (lf 1486246157188972610) (lf 17114816747) (lf 1144021520621748288)) (node (lf 10537361549) (lf 1745093) (lf 3195179) (lf 806225706286743560)) (node (lf 130854635823270) (lf 15906676963) (lf 107214061830190) (lf 999876092217769992)) (node (lf 139101174472861) (lf 132507192058031) (lf 878307491728326696) (lf 130854501318766)))) (node (node (node (node (lf 1138823) (lf 738671712278839310) (lf 1138823) (lf 1138823)) (lf 106115624304824) (lf 2007267) (lf 954858787842981934)) (node (node (lf 114908697059469) (lf 130857722937454) (lf 114908697059469) (lf 114908697059469)) (lf 15906480325) (lf 1148555360443547838) (lf 136348770959456)) (node (lf 8191210140077751713934) (lf 136353804877976) (lf 3162443) (lf 108863664783430)) (node (lf 1466515) (lf 15504023721) (lf 136352529252472) (lf 1071946880395362312))) (node (node (node (lf 11074084997) (lf 8781532962685419290638) (lf 11074084997) (lf 11074084997)) (lf 1630279) (lf 16980582645) (lf 1080962875944468532)) (node (node (lf 7822230220957885309074) (lf 129756331769936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040730831) (lf 70926889525345) (lf 1135043454868357240)) (node (lf 1026919682362613922) (lf 138553096503452) (lf 3457381) (lf 98417297752084)) (node (lf 2023609) (lf 1080990369708572840) (lf 1116999920173121560) (lf 1071986462813962248))) (node (node (node (lf 13355901063) (lf 882795697253416986) (lf 13355901063) (lf 13355901063)) (lf 14027399367) (lf 2023639) (lf 963877535526600768)) (node (lf 1515673) (lf 1080978823360118984) (lf 3260687) (lf 1080973871396290632)) (node (lf 12416524453) (lf 1004422578034032798) (lf 3408249) (lf 129755526881348)) (node (lf 12953526453) (lf 1135039063399416036) (lf 963877533244899358) (lf 107763146522692))) (node (node (node (lf 7526974222789667537028) (lf 129755660976198) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1925325) (lf 2072701) (lf 1117002668079775816)) (node (lf 1286293) (lf 52232641470535) (lf 3473717) (lf 936847137911209992)) (node (lf 385065) (lf 16443613413) (lf 105562781081664) (lf 5460875831733246869512)) (node (lf 1564735) (lf 8855513644349823500462) (lf 107213658783784) (lf 999906878811783236)))) (node (node (node (node (lf 1204363) (lf 738675010813771790) (lf 1204363) (lf 1204363)) (lf 1614019) (lf 2056371) (lf 1035923581135798318)) (node (node (lf 114908697043081) (lf 891820486949388356) (lf 114908697043081) (lf 114908697043081)) (lf 15906480269) (lf 70927023841393) (lf 139647305891936)) (node (lf 12953313425) (lf 8255168603) (lf 3178833) (lf 122057804316766)) (node (lf 103916265447589) (lf 16711999657) (lf 139651064135806) (lf 129754989658120))) (node (node (node (lf 13221601413) (lf 1062963870798839822) (lf 13221601413) (lf 13221601413)) (lf 8486466157489772093634) (lf 16980549845) (lf 1135014320561684532)) (node (lf 5838725143) (lf 13893165199) (lf 70926621089857) (lf 1144052856904466556)) (node (lf 1026919682362613892) (lf 69825498701915) (lf 3457383) (lf 135802840711236)) (node (lf 1564823) (lf 1925227) (lf 878297595318222876) (lf 103363623616526))) (node (node (node (lf 9740205143286557491204) (lf 107764757332036) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 13490512009) (lf 2039993) (lf 1035935129564659776)) (node (lf 8043492070650799079562) (lf 5839167571) (lf 3408153) (lf 139647641436256)) (node (lf 1342130966965370914) (lf 7181475939) (lf 3219847) (lf 129756332187728)) (node (lf 12416524441) (lf 1135039063399366860) (lf 1116999920575774750) (lf 15839035532))) (node (node (node (lf 1171471) (lf 1071971071530221648) (lf 1171471) (lf 1171471)) (lf 1925327) (lf 16980598973) (lf 116561319559252)) (node (lf 103914386137229) (lf 14430134471) (lf 3359035) (lf 135805524836360)) (node (lf 7583686697) (lf 15369543845) (lf 116557897359444) (lf 1062927586511929352)) (node (lf 12953575611) (lf 70926084202577) (lf 1116985075893731368) (lf 936857583540109382)))) (node (node (node (node (lf 1597587) (lf 936838891976654862) (lf 1597587) (lf 1597587)) (lf 1613893) (lf 8121131109) (lf 1135014320159031342)) (node (node (lf 1812111379) (lf 129755526463556) (lf 1812111379) (lf 1812111379)) (lf 5436465167) (lf 70927023808609) (lf 1135032463510175844)) (node (lf 12953264273) (lf 2056411) (lf 3342673) (lf 15838838903)) (node (lf 9002857885867424759972) (lf 16175112361) (lf 810731505138958360) (lf 7674737322161552801800))) (node (node (node (lf 1006706695) (lf 1071986463216615438) (lf 1006706695) (lf 1006706695)) (lf 8486466157489704943750) (lf 16443416757) (lf 107214866743354)) (node (lf 1253401) (lf 1712209) (lf 3326211) (lf 900815592649981998)) (node (lf 11745435815) (lf 69825498701855) (lf 3285391) (lf 15839158436)) (node (lf 3825639449) (lf 16040960235) (lf 107212853477404) (lf 1071934786035892238))) (node (node (node (lf 7379454313395251101828) (lf 130854501515374) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1712329) (lf 17114833147) (lf 1116999922857476160)) (node (lf 10537361549) (lf 1744981) (lf 3440927) (lf 1144046255204073568)) (node (lf 3154436111) (lf 1603345245797105732) (lf 83572548526104) (lf 90169349832712)) (node (lf 106115557187765) (lf 110620845065368920025317422) (lf 878297596123529256) (lf 108864268763206))) (node (node (node (lf 9961593105864873598982) (lf 15839035520) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925339) (lf 16980484285) (lf 1144030866671910996)) (node (lf 1302559) (lf 14430150857) (lf 3547567) (lf 98415821291534)) (node (lf 1369155863667130408) (lf 61029808365639) (lf 13087408224) (lf 666607520231620616)) (node (lf 12819325103) (lf 16175194349) (lf 1144006673658003496) (lf 108861047439430))))))
set_option maxRecDepth 524288 in
private def p14312 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7bc10182070c76181c0c180d10272040c0d388c909bd00662b9801884e3001c08f853700a609c4299857d093e1652138c00702360a0413883928a6f014c29b8007050209c42b0c11b065d06560c0819489cb112c22f848a89af06240f281cf08720682235c55d0a9907862a184e4834b062c23581dc8033199425c8696800f0a0413881e1065603bc02981e104e20a041958007093e00642b9400784e20a0419484d70656001c2f6858504e20a041958019823a15f2003c019000e12d425c81a5081a117c2d986650b0204740968568834b0064003856108f215dc32c83cb026216340c481a48aef00640038581023a04b42c885810ad321142bb80a70ad1158624084390b1a04742b085918b32157c2cf45618032001c09685910bc215842f445918abe15a22c6c019000e04b432485a10c461586053884483c3014c17582e90b1a03d42b0847703c2048c2b98589096a12e42f286590cca112c104848d07d205bc3034573893e128432841e183ca078410680530bba164424f85730bd917760be84b50bd91646034859102de157c31786390c060fa40b445918bc617cc2ff844b091a0fa40aa85dc8b1b0064003858d0b0204b42c845ad88be12022c8c0670f99163629b83270246162425a849f0972199432c844b08be082424083ff091916262f6858582f619422c0c189039e06822b9c55f0c5115861408271065e14dc2b981e30ac115ce2f684ab0bf515862af8629095618d22afc1cb08820604211819388a6064c2a2c3b50a9d14de29b8693095a194229bc4ab09721982299c44b0abd13c62a1853689db135406044c18982151420444d7850209c407a832a89ab135c1dac55b09d90d662ae85328583069c27884d480a7014c16085f706b215cc1da85608ae7112418285ed097612bc2f285fb0abf07f422f8611091d0ed61fa858100d2019c30b809c86b317fc25185ec8583014c2c282c106b20ed434b84a50ca10ed625d84a30cc90d661da811f06b10ed630b806900ce02741acc595094615f2160c58500a60a04138806900ce16240fe86150c2e0b0404e858d0afa115c18384af041e16440f3832a8583185430b85890b0a014c1ac82c100d2019c04e857c858312bc22b861703fa01a403383b5058202742b943b580d2019c00c8007041e02742af85910ae6079402a812d0f150d6630b844b07ea1a3c18885ad06260ecc1da866f095e10ec16d83590582015435786ef08be106a30bc00f000e1e6230ac589023e07f422580530b1a0c14308848f08be15f425785908c230a0413c8115069d183e21e816a8b13162400780070c17098c46e458980a616142c4459b84861bb22c4c06900ce02742b784bb0af9161602983f50b0309e4138857b84be0b3a271c2430f110f9e17382288347062c225846b0835017e140827100bd067e0c4819e82d706240d1405f82320caa029c3e70b120a0413c827100a6097c200805f02d617dc337858d00aa16b4347811f0226046432e86b30966112c357845f09160d3c1c9c303065505ae200825f04f209c41cd82d102d615ec1c984e30bb90e4e02a84e302f60e4a2bdc019000e04c21c9c607023e166a0b5c019000e15ec305405f80a6100412f839300be0e6c1388007003608ac00782790476006409885810c16185c30a816b00c20c1418486110c1e08c411088628b03001c00c857b8262138e034815b02ba208a1c9c39100bf186c0b785f680a701a4033800f000e014c1c983910b1a027446d806080a7014c0348067001e001c02f88df04f209c4034801b001e001c02d85650b1a16141cd83a70456160411d857309c608c42bd83010aee08840ad877289c701a40ad877480bf09e4138801b001e001c46d858d07360e9c1828309045608ec02f405384f209c403480670036003c0038053013a16342b0856507360e441d3822b0b02161411d857300aa157c18283090af615dc118822102b620aa1f3c06900ce23641ec858907ce0fa420084e300a602742b088930b1a157c1d380550ae5224e034806700a602742c28595050209e4138801b001e001c470823b0b1a0e6c182830904560d342b985810af615dc2be833b0462088444948e180d2019c029809d074e1632271c4e311c2236c2c648e180d2019c00780070b1a237e04e879984c60182271c06900ce003c003839b074e1e64030809d0ac216042c2844500ce01a404e813b116a14cc26084e3029207242af4799801e09e411d8271000e006c11583050612236c02fc05f0ae616042c2857b0aee0884118879891b701a403380cd01391626007800711b6162446ec0cd00c1162613c827100d2019c2c482cf0139236e034806704c6097c04e858891b301a40b448d78aba148246ac45f091905ae033875e82d305a40da816a91a70c8406b42d5806a0b52468c0eb00ce00cc03748cf85f208e2466c067052e00d403845058a961412465c295006603e403748c98aa213ca11dc2190475231e0338037052201c2359c6b30d1e129c32e41d783a6075c092408580d2021216ac06705a923161df82829187031c05544e78aae139a460c16100f50c9619282828a13155428444f18aba13c245fc04300f522f62aa84c889b7136c2ab84ca85ab0a2c03842d385a609a416a42f385ae0bca1f5c44b07d622ee0a0838c91730d541b048b78302064a45ac3550701) (q (ReplayFast.packedGroup 6 0xb4230ac0e30c292406021823291ff010411944638ad2088a1ebc39b02610f3e1e7826f07ad11862308463050523a614a88e891fb108c22948fb809a0adc04248f9840e0fa430b48f787ca124247ac0a7018123ce14f82c711c601ea478c45f091d23be2018289059d23b618d82b9050523ae2fd84730651236e46d80648adf09dc246c56f069a082424648e981e60caa277c3bf0d5e0a0a0f0c1e109dd239e13f83d0837b09fc19540cf85ca0ba437640c5819e03140de48e58576042c04148e389a6147a470c4bd0a2d237e09b851e91b7142c28d48d9802201822d9c02b052a01d2279c5b309e50976019807480f3010c151807881f303e403a403184ba00c20edc0d903b6035a46ac04b0432095429448b5809622d2460c2a91181234e45e8554919f00ac073806e91970cbc195843708c2106a2a5c2530a951a3e10c868e91930dac1bc841a917f0f7c29384d091770b9c1258228916b095c2a548ad84421952453c31b0651222e2198457033d216e0098132864b0f1c19246078432181a065c05103790286050802d05d6032c05646af843a1aba3f0c3bf064b01ac19241db8402076a2a5c2b50a9519463f0888b0ca220ac42d489387120eba415c2970f3300d403a4607877e181a1c5c38b047900c6147803080b700bc02d4775854e040403e477383f2083a2c4c10b05761622376c3c30782106a359c23502b20df41f745358bf6106c1e1828289ef0ffc1df8534809301240d040b189ee186a057c0b1001202ba29ac37306d21aba1c0c35502760e0421485350a260d82357c293079a17b623c84730bf617b420d469785260dbc1b385fb065e0cac23981ee80630dc4018422b849a08aa1c9c36f0725196611283f50cb11a4e103848c8d1f094c294466f877e0ffc14983d08ccb0d8429684088cc309dc1e8465d812a01c2314c2a90c5119661ae83d08ca303cc3f0464d877e0ffc1e841938482064a324c3730261016e0a8805a8b3f0a542cf463b81e618e614a803700e918d61c48236864b0ae4192462f85f208da314c03f11810da609583688b67149c1ef4385807e01e21b4c369070a0d6a2b9c03f00f5156e15b804d0111155e0a880608aab058430d455184a608ea2a5c3890475152615b804d0105151e0ad861a8a8700fc29dc15b00f5019614c806489130ae4244452f888a15ca294c2b3119d13fe22288b4870711141c14381888a0e02111c21304450896109822485e7111c179445188821142229c44108a508d610a82348467085411941db8316076a27ec2990b65136627f84d8834f15440d344bf89fa12fa269c4fd09a5099e2ab82668007155c00144dd8a521372296c5430a5d148e2ad85468a27156c296450b8a96142a25ec555097914462aa853a8a1f155429144098a921022133c51104cd13ce2898266897b143c13341a789e6069a001c4bd000512fe25f80028c47037c037826d01ad186e15188be806300c411546178896235230ac06b11a5035603580d481b301ac06c423f843208fa11bc219046d022603480888917112c24541dd83160772249c44b09251236225848c81af01ac06b42dd84360b72039c06700e501d603380748453085c1144491889612420d0c1890341184622688ba871b11341c6423d843208f211cc21904710d6e10e835a844f085c113422b842e08aa043c069010d020e034808280e3019c038406f80ce01ba17ec44f05f914fe03388ca8a4b14fc292459186421642303c2b5050517ee18f85fa8b230a342c846038636080e15982028a8309a413a832a8a4f149c2a0422d842e0b9c11645ff890a0f82084c2bb06360422024c0390261011e0238048898f02542634049809206f2263c067052a03cc015806e826f13f4263412f80ae0bb405f830c80cb091c163406380c60014032400b826e002c09745fb863a106a27ac1a709fe13d22fbc0350265120621784808be700bc0a8813687cf085c146825d00620f9a2f6c21b050517a610b803b045517963298667093e197a2f1c31b065511a6234848e8a8f151c20445e1802604c2270c52909c1177612f82d28b930a5403380f3011a01ca2dcc31b065d0f1e1e383c5083516ce14e829b114d167e033859e8b430a1c16842d581320b522cfc0f300e51226244835083b711940ed4599843a106a2cac4010af5031e063805c8b230b9c195458d886e12022c4c069008a02440414585852a01a404680f300dd15de227844b069913a629384e88213042c1a74017802e002414b8074820f041c08481bc8ae704ec45a456f84ee09fc1a7448f8896123a264c4c90aaa130a087c1ad0356043a28ac51504cd15a628185188abb097c16844c58a9613122a2c3a9062107660c180d103b114de0c181d881a70c6408080d28a07155c281453388fe0cba290c401059d13de285854b099913b6053819489bf157427b446b840a059209fc1f9027d0e4e1b3841a860715140ca427989da065209fc13f02c909c61fe83f91159064e066805c83030604211819284070be41a741ef85ca106a0c9c4410382064a09cc0ef065502de10383ee80bf074c0fe820e80a70ea41d183d08033110421082f308a611ac290400784e216240298271097215bc02984b904e2001c29b8019016e0c0c02f40b78bca072c22f844b08820a0413c864d0ade046408985b90b920d3c19e80b7091e) (ReplayFast.packedGroup 6 0xa7441e448988fe0a4c1ea4463917a15ca1eec47f079d0ebe13183ae878f07f41f843b3889a11241d943c583120634096428584be0a121ddc3bb114a09143d543bb848609243d343b98eaa091437743818a2217fa161c35305850dd61c4854b056a18d41c083b305ee0dd422b83c7016e013a11ec04b04790ec6143832e80b7032407782eb00b60b821c0c25311250d5e16f832d88c60b1a0f7c2e903dd0c5e221844507b90c561be83b0815f0bac05742e185d60cb20cfc0c901de0cb409183c5015d02b606482eb015905661dd83170979053607a832c8283115c188410b809a0adc11d80d391f6050410240838106034a084c2a512b903ae18d84888157032407580aa8023172400840e38576042c04440118022200206fc31511d1020e0028009011a041406f80828023172400882410492090c07140fb84ce14f2071c7690ff602440668063116a053410240ad81de02b2008c19f0e3e1c6c084880501c6004402686150ff61f2c18c89670536009c10982c70a32145c28182670a120e0448e822506ae23fc21482ef0cc9038e4b387d701c61f1406480fb0fc9038e0138109100a0a6c16385190a06089448e84290a3a149c38d871f05c2256440480e302b20ee42ff880a87730ee433240e38a32140c48e82e1004e089421482df0a2e142414d871b0e3e084c4b680890ab615043fd80e3008208d43e583550cca25724b6c517020a1f2c1de895c92b30424402829b058e0f641c089590ff5042608482ed05f21fec14c88ff0a16146c4b382c68c2b041430a419f833e1da24b5c44906211c6638c8717020d067e02287d680b7067c057404581220114066805a892307f424846cf84a61b3a07dc2eb01f50e060208299004e146428b851b0a061424262891d044a23d41c080588aa7050c46f412b82560d6a278c4f10aa5154615b855092d3050c09848b9885213fe45c84ff06b214aa2abc02f04c6155a367c4050d9d259e1fe880a87bf0df40cdc3bd07bd03ee0cd80fa847f0adc11f496582ba0f822a4c95d0a2d08162a4820511f50f7e0ae83de88fb258c195847d0bf5258e197832d05d217ea4b0c189031a04d249ac26d04fe0f4a11fc44d089e013411f43cf85260f3c49a83d492af11fc4ab4535852614d24afc293079a09fc19442a1854223fa4aec319097903660c7818b01b1256e12182c6921b090c48640c7808a024406349578a66254e13f832e926f09b413f83d4810f0aec085808692030034010812c91fb09a413b83d48d930a4c23f80f50b71144628885168bff0a942ff46bd8d7a0f6c36442a385462402229c41f08a5034e04680d286670a8c19945e9884617a22c0c1c111f915f614a89528ad3078c2c043c583ca255a1b4c3c506d1039607282c68a670a4c2be40498092002a072c5690449028607280a088a3038414983210a6503a623f80e8816f02dc1f642518556094422848c78132231a481c04112311fa614c824711e90cc6143890281d30c840748330818f00b40634401880224da0bbc1770fd1020e06b827501052566026854a9177097c49b48918506166610d85988a430abc2904285855624da01dc03b0a0d096612c8377050921861b8825a8b3f02642cf4507851a22ea0bbc0f310c104de28085070a0a22f409b851b00f601640bb82c690c322444158860920309144804229806e0b9c1144451813616820e5c1cb08a10656213819492af073c0cfc439033d2556103849083ff07fc0ee49438552250a359c1d10341188e15186b28b0310fc05485808afb11fc1e944db8afe15f401140d3820a037c311806f002209a4041407f8202034c26d807e92a703f43cc495188fa106a4a3c9470fe1065e0cb814f0259253e0498902929b22f429d494b8a76245645e8914928f251c44240f980660a5407c4947852a03f44a348d185160264468494984fa0fca4a3c075006a21a246fc041048e237c032462f856618ba4a1c94300f524c617c893091a7234c28b48e191c20b0a4a2c3bd07c11b4624286d08bc300142f0494389a2149c1f04941853e00fc16388df91be016249fc29500e1233e14a88ce86f70dec1b6841a91370a7414d889a91cf09b447345e9838206521c1c13b06aa0e0a142c2850bd124f614e82c68ccb0eec332493b877e0a4c4768469050519361b982970c991ace02188bd0a121acc03d419d833a106a49cc29700e5247601382490445096e12d82e7123924de14382ce926b0a4c13f83c90661093e155824f05a123d602082348a530dcc1e7438b843214a2126c24d0bd1032e0df88f480a301441c5404f809e032a114c291045124ce15582ad05f924c618d82b3069916561578594925f238c16440578082091402b492d87fa0b2a1c2c03f053e0e1426489189257013415b82388c6b0ad431a451388a6144c2a74929805601ba113c24b044d249e15682d0924b0a741fd82c6803b0074099492385da24861518900923f0c84474491d851a089a07dc0fb015d110614a80fd00e9069e22081cd0166069a48dc38907de05942a8c04d0aa12466124802700ad245e14f807a922b145c16340b98172008a03fc043054601fa489c29f058d24460148222921f0b1c0148462921b0a64163490b889a112c1f64909807e0162483c04700c12416015809500b90cce0218234865b0cb41368332840b08140b349038562))) (q (q (ReplayFast.packedGroup 6 0xea418944e785fa24cc1a8447d889e25aa136c27504da0b421d8c15d0bfd0d5e13a83b08477258c23e82e505c1037e149847f0d2e258c197838704ea037c009823a829b0d5c0a64281863a0a0413a80e088f70084006813088eb09f413583d287c309f413583d0862f11d423d8598830b092409b86591281055e27383bd02ba0c5c13383e105b2117420481850306055a270c43903411186046807c87c703f41ee434788c21632081c1f30a6e040c27084fa847b12142ff83e304ca0df41a382ed047904de01f829f004e092409b450188b60762166c2ad059a0a0a0c7c18f0a0113f636c89550db913561538161090a0f8a219c92509fe1fa2210c03f121213244604367852a1e6216bc42105ae148a024c1d10866012444540cb86ce1354065446786460d32061c0b5018502f621986b2817302f405c418d88ce13941e9406d831a00cc03684030e75063639f806d831a01b401984030e2506360c681890a0a0e7c27e81348a0b06340c4812d09fb00d438e44f3813201f2277c13b01e113b61248940831f22f4314402d8312063c016448f863223821a5c34b041202ec247841505f912fe135832e897b0dcc202449384d609f41ea41d983e60762011c5bb0b7a008a245c27312910e2e3288793048e220a12ec17701160d4c328420384d609ec19540518636094c17c838b00a2080a086c289080615ea028c10d00a1050616f88e8818b0c8412e405180a2013c0628140858b02fc1884079853e140428288bd0a12146c03c8921067a0b12233c4670915123606685e10aad061e0c28187097d0f2603482bd118906f613781bc84bb0864155828281ef03dc12e42eb88e60f2423c889082730bac09c446983f6083a216c2ad059d093e04c824e832f155c4838013032d100620185dc86e30ba4453425d852e09720cfc2eb033d0d9e21680e281d70434075435b80661d5a1a0c29309dd0cc613f88ca80ff0d04328807f06b6024c198435b8682097c328422b84be100203fc3410ca2097c03f40978db6255436f407f8682194414387e510520d04328835b110e0d9c04583710f2e025c49480db045614fc42882d11096027c157807f02c6223a1b8c3410ca2026416882af111e09d431d8885048a0d9c04580f3065e05dc27286d086cf0d043288099124d0d6e1a086510556026416843418682221431d87e486830afc1ad83410f2d0d6e26387e486870cf404543418ca20044414829f04920d0444982c6868300fc14f8339929a145a045c3390fc500ae015808b00e103861b3848c806f00dc0704339911a217419bc0f3105508b61f680b708d108ae04b88ce840b0fa434941e1802202720a4c0a50bd103c645b81e10291038e0df84ec81bf0f041ad40af87f6230447182ca815700bc42d8060810f236c3f4404d81de03240574033806608b4115804d0e1501b61b9806c809b1cd43a280f1105500b601688c2806708b4019804d07fa0fec1b9806d010e1c82036c18d031201b2043c64d0e4901b6466882b00da04d2026c3fd0e8100e623f814c806708b4026803306e606340c48033007204d2019c7070312063c01980aa809b0dc42a9804d0b36021c06f87210e1e1bfc469893c810f0dc41168553009a1b9c0438707036606c40b3859b042606340c487210dc21c3c14e893d06e605741de88df0a32147428b82670286149c284813307c20a84002834101c61c5a043c1b30aa606c40b38371045a01342cd86e7082e062404688cd010e124c27e82c70a32145c28d85030a121314111807d0dd21d2439587e912061cbc05386bc80fb03c449c404d8366013403e808d040901f610980df0482092437c86e511f60a741de834305920cdc13384f3099614f41be807d07c218bc19f86f0866f0ef419c84d10a4e066c1f0837d066e12f219cc07b00fa00f419c871a86870ef428c851d0a2e099c29388bd03360f8403e837d068612f631786f081bf1b9c10984bd0df2249414e80de897b12f439c872c897b084c14e893d01bf146428b850304460b7c1de80df0979013602687210dc21bfc082c249124a238c314404d836606c402681670ab6038c08282490dc104160828213036606a439086350e321c0c2a4893c8aa70dc4373822d0bee154a39cc29f007e252a373c02700521b9a2a9c3710aa6166c39c83d906e21ba4395c29912b614642818223044a10a428b850911be1fa409d84fe8aa70dc42a9822c85c70b8c27f455383120dcc326800b0dc2154c38745f7856a0efc0d981b107fe246a2f9c3bf052623b21b8c22d098e1c1c0c485f2845b0dc411686f486e30dc438e45e381e60a542f1437184561d3c0138249057e06340c480110e560a7c01f815b00f6132c2668503098a0894484835d028617dc39f422d898e1c7206ac18b031e0352070c28f01c108ae4a8822b0e7e25440c681890ea908ae1478371045903861b8822a81ab038406a495190c200dc38e48fb82ba056c396489387fa05da2f9c3730be520f613185748eab0ddc09a471f806e141a2cdc2490b351c6e34786f081b3039c19080d8891b0dbc29a443d887a106a114c24104510bd613b82f50919096e1bb825a8ddf1bb42444549877a1522332c3bd021118d614e829b100d11de227830e85c311dc4a840ed81da11fc1704615844a088c1ae82df079d04e618d81388a83097c15688ee8a23) (ReplayFast.packedGroup 6 0x112c103845f11e205541c941798296041c0a9801904fa09ac10b821b0bce014c2f2844b11f2117c1e883730e6a0e4a0b8c1cd08a505562a08480829705540a9801902e2179a083c1530032041c2f3814b02e317f425985ee8297054c08385e70bbe052c0bc85f4829700640a981070296112410b8021001a01b41eb831710ad052e2f385f9097217ba083c1530032041c0a5860902e2074c13c4171803205c4310844b04fa09cc18b81b100da185c30c83ef096e0e5c30e4171894a128430c83a90c39052e0838153003209f410b82730682052c0b8844907520c5c1f8815d0ea1052e10b801504e6112c0a583170112056c3944171842e06140b8865b0cce01b41ff8395062e195c1ed8752829709f410b827308960e2c18b83ff07de052c240438b8412185a1a0c1530032074c1a0836586ca1ac425c869486cb109c00c43418032198c32f84ab0ca5074e13e826b07520e8c1e641a182ba0d92083c107042e215a083c14f06e6008400681d3020e04d421c80f90341041e1b9827d04d6041c1e8414b84e60e644774107829e052c0a88217043201b420183ab020e02741c58574820f085c00a827301121d1c08341d386e6124a0a9c34102a6055613e826b07a60e7c24941538682074c10b8021001a054c10781e502aa01b41e58317026a1cda0aac27d04d6085c1e8837302aa1cd418b4155842e1cda029c27d04d6014a0a9c1d3002a09cc0dc81b1036a07e40fd81f7062e02240aa827d04d60f441b9815282ab100c0e9815302a2055408e882b013905562b381550ad9054e1358217001a054c32e87dc8683087410b8021001a0864215847b078a01b41ff83cb02621cdc18b820f036a0e341a043c5878a180400c85f5094617ba240c0330e990f1623d842b042e003422581fd041e0c5c1e2873488f710ac00c81ab03aa17e423d85f5096a17ba23dc3ff0c2e180424f85ee885700642fe842b0bf212ac2f7442b803210ac1eac27d04d60e6c1ea442b8bfa17d425785ee884f12b42598690810b00541398085022e02221a0c5f1042e005413981f903fa07ec2ef8601091602241ed836485af112c22f859885a3017c146c11d03d509e613c8608825b0e8c09642118c8e19c4256867283971aa424f868c816302c435586a9095a196a0c9c1930d221a54254868c8327064c35584b50d61064e25784ab0d51063e0c286ad09421aa20c2c185094a12dc35a41858cce127432f414180aa16c2058c0b10cc612a432f40b1896e12c43584095896e1a42049c27311750196456864a80c709ac0068074803308640498019016206140328063011a20e404a83fb108621043268824812b0064031808d0432024c058818500ca20d441c80950ef2009c14c827b02820cb2031c21901260064058818500ca084440187ff0f820a6404880110eda009c0c783f507fe0b1c19680e5101a146428e852700c5063e04980b1043200640c280650f82004413e87db06e61c94393801b04e61aba0c2c3bb012a200c12187fe80cb06143ed818500ca203439387251016006c13984f6830b02c40c78065003209ec00d8273012a064c01981cb004e04dc112835d030a22043a183ff06810616013827d04d6008400689690309072e3d9864d0f21064e00c80950f62064c058818f00ca09f41398027039624244a084c307ea188c45941cb804e04dc11182250852010c14f814509fe1fa428684d30a75064e032821910e222ac32688a8831f024c43c80b10126006440180950f56009c10c88a50a8e132c2668503098a0894484835d028611ea032c0b1012601940138629084222f40a18517124a21e44578187804200343244065855202c400c809300ca155445e8517028e1eac04a8802828f0fec4ad40b1842e1fd40588217066e227a058c21710d90066049800d003224fc4014019803204bc3b680b1107904be006893e80cb08643ff84c70f4d00660068219003224fc3ff4019825e009c058857504220a64020818f0b16039403288df010e0cb41d385170a36147c0a3844506aa10a42c78509098a061c0e588ff123215342a780b506b20b5c00c81590a5d063e01983fb001a006c139818f127e1c9c40684f71015063e006893f0fb504be10b800d127e1fd2058c093042e086405883bb112e091c3ce40b1801a00540c9409384d609cc2ae828d031e011c13582190126026421380b10b2a2032058c76d0ffe091402087c10c52058426680b104be1314097418f808e0a3421382df04d609cc10c825f0a42253c16880990ffe1db440687c1048a063c1114427804e00a43b688d10efd0a36135821704e61fd404c855c844f0a341738226880f1554471892485870a6c1614239800a002417b82dd04ea08e21b2c15b105d02c63e087ff0eda02c4151430b88920c2a1b1c2130a290b4e22f848084f3187c256861c84db06fc052842704f1098602a84ee832b06fc0ca40dd89f6137406e425181a20942078c42b01e10946059810283af108c05283030b01055e1df83ff07d904963148161055222fa04dc4c91211018e214819b06aa0d84296815680bb0d8c2038364808f0984066809b08fa018c169806d04da075c1288125008e0174482802f08061f5a136c26101360b4c06680630a8a02ec130809b05a6033403183a906260b6c49985a0824b09b416981b7024a07f42a284e705b6)) (q (ReplayFast.packedGroup 6 0x9143d4412f822a017c193857881b7235c17940cb893a12d434c405f80be0454065817501b605f42c540db87b2045422f844b043a086c03683e50836161c21a842f0872160c2c7856b0a5e13c42c040cb85be165c2bf802b0032127c251858f0b160e6c1d380da80bf0b7c08a856300be05d42cb80cb0b160064015849d0b1e0eb41d180da81970e7c01583ab01b5017e2b18115019601b41d480190b1e04bc02f82d6825f165c24f857e8197158c16f827d04e6032c1f6838f0732036c01540cb8196045413e801504e623c401588e5027e0fbc1c7839901b5017e08a8439086a102c0368021001a017c0978317026a1f5a0d2c1a5067e171a0d2c335067602ec2f5419d843a086c0c4843c832b0874010800d043604d44b0819c8177086c10c80bb05f903c607880a90cc504c605481310d6d063e19e868682ab0c740aa417b84fe15ba02bc02700ad05e61bb824c82eb07f430b40a988de02a20acc3b306e9055620a82f482a709bc198413d854a056208ac0a90b25036e2c18575044215e2059c2170ced02a613d826b065e03c406d80b30032194c257865b073619540158115015204f208ac0f101b60454312413d8c9608841d38646822b03c406d80b30032194c257865b0736195421283910cae09ec135832906120c1c2d183a90c8e06fc13085e681b704c413d821b04e6086406d81b703fa07ec10686990bb60d4417e83430d0d036e05981d5041e09ec13580f5065d02ce00c80b3095603c43298019016612ac13d8021001a005400f815301b605e40c984db03fa045c08f85d101ae169c08a863f0306116c0f98501031e13e419a81a7092223dc1f4868b027a184a0a9c021001a005400f85bf023a136a0a0c1f7039e077c10740b3826203c432f86b503fa02cc0e7820f03c6054a059c0f10cbe18cc05981410b5e065405285c3023a163a0a0c0f10cbe09ec1358560822b07f40d240b381e2197c09886b503fa09ec00f84eb09be02cc2d781150236175c06b85c30a02069432140b382621ad410c8141016602d42eb834b0d050506078865f0c66163c08e826d0b8504c600c8483026205e206ec1d901a20372098c0190262050424b84990d19050635584a30d2904c61d3839b02621a7c241802b04f6003400a8273043219cc110867d07220ea418483010d2a1a942fe806102821a141a6833b04621e82098c39b0032126434483a700321264241844304f6003400a8273043204c4334867706120c042d383a90d020d341c885ef00c202d43458055039208c409d83830dd61e8429c848709e904c600c84990056088433440f18032082c078848303f103c600c8365003203c41cd817a81e300640bd80f10d6e0e44352869f0056087410d83a9074e17f433982210cfa10c40d18645027611140f88183061216c40e2805506021a1405a82c1018502a621880a881e3006410e82190966071c10381750b7e05540bd83eb040a0e6c345840d0d120ea42f781c302760e9c33482510612169c02a80f10c5602a60e880a9026205aa146c6750d42088433f4175840e0064259817b0c260ea40ba85ee84f3174c11085cc84a300ac00c817b0cee0e6c10bc2210d11084634d82210cf1081e1b2801883f3055433386630932194a0e9c1850cce128c32d41c781b6054a0bdc17b0d5612ec34a4187830e17920ddc44b08be01b42cc4185830a12ec2528698825b0084006812d026902560dd80950d1906ee25d84b90d51061e0c3869909421a420c3c4b9094e1ad20c2c6ad094e1a320bdc4b309621a320b3c68909721a72015c02b042e251a098c021001a0e6c1d4813082071a342e086ad0c8217542d580d101660cfc081415384f612fa065c27d04e607e41e340b184be10b2042c21d04360b82038c26b001a01c2029c0b3019500ae05883ff005605a4015805302a602c41ff8019042e0612015c05302a6006410e821b0056124c1b781a302f100ae0bd802b00a602c41ff8153010a00640b3817982f2061c34c84950d29061e24f84ab0d6d05e635886b509321a420b3c01509220a34472408582f6014c0a980b107fe01b4015801904fa09ec135821b03be078c2498179030e02140b381bb072611b42dc8490831f17442df863f04a2169a0c3c21702d206160d0861f0c3a12ac309417984fa09ec10d81b903fa07dc236839280a702c40368053028609ec1358217003609cc0c3873705d5054e058806d00a6050c10b844902a60c5c0bc415387aa02c623a802b00a6050c1358217001a061c05881af03520c5c3ee807180ea047403840b18056014c10b817d02de186439a8737062e1dca015c17b02a6014c00c817d0cb601b40b7860907fe100c0a1818702fa05a413582170432218c39b8865062e124c05887cf048e00ac3c4417b80a6050c10b8179830e215a058c17901620e843364179873a0e6c1084141828219ca0aac1550d6e129c34a41558966126c34c415382f6014a0a5c00d002a182a083c021001a0dcc09940538032041c0a5817902a6014c2f784bb094e17d447c860082a7052c083827d04d6054c0aa88f907a105560a981790296041c00c827b04d6087400d827304320f8403683ff0c2205542fc86a3075619c417582170432113c3a582310d0505560e384a10d421a9c20f83550a260d7a0a9c1790296054c00c83cb031e052c08382170436) (ReplayFast.packedGroup 6 0x29e00682cc814b003405c4095801a1f82049c00d0be5021600680e080eb003429a4071801a24ea037c00d06490196006828280c700341ff829307920a04473406187f6018202ac29f00a901860b088f280bf0a6448a854680ab1554471814680930c341d3830e805b0dcc337402b81ca22e41964023828a10ca010c299048e2434072832d010e145c28d842906aa04ec28484c506c213fc15080570a5602d406d401b877a057407d85fe80330e441f94015889e0c2a006c02b01e20054006825f00e1003600c801500be0874010800d04361124011806d07520e6c170801b013204cc3eb40238126005200dc0210091006600a82730219005600a80230036015400c401b8036047402f401b80c6080c016801a803f06bc0dc820e8037008c00a805f04fa09ec135821d0042003400d8273003e02b418382ff069a018408b84d701520064065806d07560e7409981e10e7a17b2030c02301a901560c283a7030d008e011801500be003402a844104c6078202ac02300aa0b4c030843700be09ec1358019012a04741954061804616b202ac44b08be034400a827b04d601b41d5813f1202015419580f30f990156225806d0109008e00a827d04d6008c1d283ab07a1008e225845f01a2041c13e826b043a006c13980230bd900b61318014804700cc39d401581c601c42178449005a166423282190046005405383bb00be018406e8055030a045c054830104050156011821901ba0eec053807100be0ea41cd839100aa045c054830104f20a3419f80b280ab015409183050151015602f8113017601942d386810c7e1a2c2f7869900aa072422380b50186060c0fa813b0581019610c835300de04b425385b50d0e1a9c02a81c280c301c4011805f04f609cc23383510602045c0c2839b00c90056038800d002a033403083a904fa09cc1cb83ed00be10bc224802d0b32119422c826b014e0e8c00c8185022e040c1e88270805b01c4011805f043201d40538091005a033403681b30362062413e800d002a09cc030839707da05b447d859d0b6e181401980a50e61038e03880f1085e008c02f827d04e6086416b81b1036601b403a86170122052c1cb816507dd029e03880f1085e008c02f800d002a086408e81190032029c1d1839b00c2061403a82d6814f006402f81110232047403880f1085e008c13d800d002a09cc10c80e300c201d416b835101ba02a418080658166029c03240e3803201c4217802304f609cc1d4818505ae06c4478834f0602038a078c0f104f6017c08e84be81c702cc03284bb0421037606e824304921e8206ec1351145029e253828c80e301c406a805f023e11f418880a700e2006406e80cb837e1ad406586ac81bb017c13d821d043609cc10c806d05c2045c1a882fd035a06dc10740d5830e0062054c0a90d32063c2ed40a98152174419d85ce81530cfc1a28680814f01c409840758b360ee2038c075014e01c405440d1843a086c0dd40a9815201d413e826b04e6072c09f82cf07a20d6a038c0a900ea008c038813f0422006425a80b280e306c40d4845f015201d4225827d04d6006404a820f00e20f440ca87d6815301d4225805f0152117c068819d035206c406e80d50c620704071865b041e047c0f385ab03ae1702071c0750416025400c40d58152034403a80d481bb02a406880750d52035600c83fd04d609cc167835b06e61cea054c075014f064c00c40758896017c03680750152029c06886b101aa18dc0a0819d0c8a116408b811d0bb203742e240d580be047c054806d01a216c410e821b084616042a783b501aa068c21d80e30cf903560c8805f01520b442af85fc814f01d4054805f023e008c05385b10d621a7c0b882210a9e19f41da80d50c6e052408e85c481ab09ec2b484be814f017c03a811f00da008c16b813f083a10e40e580d50442071c0e28581039a029c18140d58302189a03ac06d00ea0344078407581aa008c0368655044201d432540d580da008c00c836505ae04fc21a8167044219dc25c867a81a310d416b4075827e03c2011c07500da008c06880d5034e03c206ac0230c8e19a408a867081a3191c3348675094e006203ac0230c8e19a4097866c804719a402f826b0042003400a8273003e074403a81fd023e00640ba82cf0cda074c0c581a90c7a083c1fe8117023a035439985cb01a2008a0bac06d05ae10dc217831280eb0744334800d003e19d40ba806d0032127c3388449075207541cd839100ea02b426b407584d60084006813303b2079c18b80750fad076633586750ee6183424583db10bd05d633a866902ea19b20e9c2d7003210bc25a867083a302a433941cb8cf619c4110869c838f169411085a8838b10d421c862c838708c43cf41bb831210e420d41a5889211da097c4bb0031045625c801880bf006402f81150ae204bc2bf4095812a194c32f84b50cb5045608a842f034a15fa0c2c1d3030a194a0d2c05f0ae2045425d84a70b1606ec2cb412f8972163a096c64f0676199a037c1a50c01017e037811504d6003413e821d0042006c00a8273003e136c02f81b9036217b403f405f80de045402f8579086e006410781a903aa0b5c2c7849f0b2d01be08a826b001a04bc03781e50ad611fc3eb812d0302163a0dfc1cb0946127434841a7885e0b5a0bac4a3003104fe21b82d6826b)))) (q (q (ReplayFast.packedGroup 6 0x2e294847f02ee0dcc294847f08e60a4c04e800f09ca0f441e0804109ae002c0a7820f03f6007c04e81ef037a046c12e8052810f000c3ef404184ba0102029c6bb0d721b4c02986c680f70a4c13f831f063a0dec1e64079854a08f203bc25301bd01c603682ea80df094c0ac402d87f21352007c02d001d016e3fc83530fed016605282fc80ab012c12a88dc80831b2c36a84a50dad00f60908469024d00e601c81dd007206ac0fb860f03d900e60f581e9039e183a011c03f054e2424264807a801f0efc1ff8533001e008c42c400f801e019c04982970c0e0ad41df83ff071208b2007c0230fa20e2415a815707fe0efc05b8071001e152a014c03d0a95008e00183bf07fe14cc328402181ea0834091401d82a200bc13180cd032d005e14980e88007008400180390fe200741ec80170ed2259c0704017800600e401087f1004600741ec8017005e03341318151016a02b43e28029101500e600e802d002d008e0018017003a0afc010802d00ee1fc200ec01d0046000c4044023803a008c00b80030f7a015412d87f080470afc00880030fe2008612d8016803b000c01c801d0f7e000c01187f304860084001801700461fcc121837300860a640a88547099a22f42858517046a24341be83f5075d008e10f80dc8043008c3b5401d8072010402c8247080e000c3dc802707f6237c00e80208083016402d804100dd016e001821f01a10166001801704b60dcc14c8079008601640178151080e090412183fb11820334268805b015602d429387ef015a066c36480bd062901e600180170eba017e0a883730919016600180550ec500e602f80390006036c089880c8073005c02f80690066000c12d80bb003a1fbc1fd80ca803b091c492801706e6096c12380030532146428e85170a36140c28484c511ea23fc1be837f05da0bc403c801d07f6016a00ec01706e601041238033004e2474112890300b20b7c2148361017e07240a181a5007214c4024830f09b2257c22b8455018211cc2fd841b01460b7427080090039016e293805b0fe9020e1e180f080f30f04095405f802e011402f4063877a259202fc0690066000c3b5805f01761d9a02fc003002e0fec12d87630eda02bc486405b877a0ec2015c0f50475005e0318003002e00ac3af805b01c20ff43ed405b800600ac3af802700821c143848243053208541fd8147010e237c19680e50a2e0dfc01084290a120d84119852d05de04f4204402b800601e43ec805f0f6a098c02d87db0f8600a61fe8029005501e600180550f6a162404887d500061f6c121835304c61b3203bc0110f7900ae1218299121a145c45e85090c360ccc0af802a80b7028414980ed018e016a037c24700c1018e00180c280bf00cc031401780061f5a006c29308fe03d434b83cc8007131c0818003048e138c1148003852a000c073801710560424037800d06420a64041807706560b7c416883f07f6243a00bc00300be039c190829508a2005c197405f8006020c02f406f8006039c1b3806e80ef03e4409406f898e000c041810900be003407c83d9052a000c19080e700de0cac22882df022a0a64487882680df20443b781131029017e410800d80de003400180e71056017c1fe83fb110101be006810900de0ff4001845102ed01be00180e710560a5404a806f0a8e22f428b890d10cd01be00180e71056151c45e8517121a0b2c1a9886c801b000c07385b300ee042403c809f00de0a640068023113a0fec48a8628801b15f400680230a8e226445e851701f6227a04fc0f9013e1df203cc10901f22124087806f8f3601543d786f7000603640738321052a0cac16f82e505d2244403780790f59043e00180e706420a5419582df10d204dc48841098006039c2c8400d81e60a5403385e3057200342dc410381e60d9a04fc0f90205000e07986390006131c15f809f0f0a214c008881900aa03841fe8854813f172404f40af877a05741c0409f813e03cc4158003102e008c427409f81e620ac00184c70f01000e31d80f306ce0afc0578003002221a2001c0af021e027c26388690006008c410400380061dda057c5c9098e0a6410a8111015e1dc440e882307f60ef40a385170212032a057c111021e027c021815b0a8e000c266850b124221ac1fd83bd015e250c42b833b0172219a088c10f098e019c1ec81110ee22074070811587fa2092089c3fd01c10446049809f0a8e000c45e88670a2e03ec436410f81e6131c07c810f006a20ac2c2877d0207040c426410f81f20afc087811100222132088c10f01f21184422410f81f2203c26380f9108e008c3bd4107811a2332081c0231025000e0148055008608542a384cb099a140c001850b1222089409482e30665008e01381370a8e247411284cd117a10a4262850b0a2e008c484405b8272067c087805a81f70ff416140f186460192070c0e1010d038e2be807e81670fec05940bb857602ea070c027048e0a6446f813b0055018e15e80628187030c3eb4063877e0ffc485806281bb202406dc8610fe50356260855908e1034643087b881770c6c2bb82930175030e43087ce8177019414980c30175032e013802111bd030e23c837081770554376402588fe110407e80250c29005e00b81da81730a5423f80fd0b7102d600488d881670ff445040a987fa2032006c00d068d) (q (ReplayFast.packedGroup 6 0x4600680330ed200540008762801b003438f8011001a00ec3eb401190c20036006810300021fc415f80010022003c0d087f307f60ef400b87b90fde00fc4a184850fe9005e0008011057e003c3f9809d07f6024c1de81a102d2003411782b30f7200fc48b812512861344274870d0aca0dcc36087f500ba14ac1ac829306360e0c038817f09361b12006c001002e21a4000881d057e003c43583fb077a04941be800d04a618ba00bc001002221a415f800f009e1542008c00100661fc415b823f00d20a4c2a88253070e24ac17b808500ea11e4174893706510036059889b103a219c435886d06a6027a000c01d00220a7c00b801b001a00643d680010f5e1ec41a982c90a2e22f400187a30052245a00ec15b0021006e00b801900061e8c37b86f500a100660298011802e0afc00887bd01c62082006c2bf07ea0ff40114001802e006c00087ad057e00443bb816107f61ec41ec82bf06a6121420280968003006400d8017057e004400187a30eee1bd42f182df001a0fec14e806100020cb200dc019002e0924013829d07f60cb449282bf0a2e041416f80110bc620ec00d891f1031006e109866480330f6400b82bf07f600440f080190eba05840b484050d85006600182bf002204144188249057e0fec1ec86ce802f0afc00780170032007400d84510032005c001801b003e15f43c186c908c200943d0401f8006006400b87648037006400180170f29006600c82bf001e005c00d86fb0099006600d84510032006c00f857d002e00843c08025877a057414e831906c61dc4269877480430afc00780330032006c01780170de6010200fc5c90031006e00c80f31056005c3c34019802e00cc00c80f50dc601da00cc761002f00640018249057e003c00b801b1112009423081371065006e079882b0006009c124829d07f6006c196835d05be0f8c42c40178006009c12482bf001e084c3fe829d07f60cb416f8087002e1b2402287f880330afc00780210096006401e801f049203cc4158055058e145c45e85431045015615f800f07fa2202025c03d00660afc007802f8526019c159831b00ca0f0404180f302f615dc017403d8042007c12482bf001e02743df803d100e094c025880c807b0afc0078003006600f2010c05908c2008402c801f057e003c31a847f004e092402a814c80b30164083801f057e003c42f4059803e0afc00787e6803f009c12482bf001e084c14e83fb124a041400d832d0a3214741ae82df0852149c00f805908fe0f8c0b4809d0dfa1c040ae83bd00c6066c13386c506aa0b6422e80d480b3016419b801f020a206a02cc01f020a1eda00fc29d0492249428e852707f6007a02ac2bf001e02a2029c02704920a7c02989130116145c0b7846280a705cc0be809b0ae50036120800c809f02340694021857e0082025c3530d99011615f87ff00b61f1c1de848e8043003c010403d8e461ff449886030d1e0be4129820901fe013c1c28457058900c618d82b30aee0142017c2fb02a5004e1de801280430a4c15b80690636020c03282f902f500360068050802b0b9c283824b044e08e41b5837905ce0a3c00a88eb1191007600187a48027058c2ff400d889a18ba005c00d008a0034017801d02a20154009802101ea131c005806d00061c4420284bd0912033c1ee40138042002c263800300261ffa010c03d098e021a00ec00d00be01e200cc29b00dd004e07a836902a200bc03680cd04c6001c00e855708fa06d40758021002608ec235820900b209a41378018803b0334131847d0039003626387cf001a131c01887d3116a095c3da87db11aa01ea018c0910022003c029400d898e003400187d0801b131c3e9400b801600c4006400b812a003402588d5001502560068031001a012c00580950006131c36487de812b012c006800b0d921942006c3e7098e0032049c1a1014100363f8807900960ff400880030f7a1fec14f88d504aa201445a8353001a202203dc63507fa1f543ec8353001b058400682c880f3131c400404b898e012a037c29f0a21012e066806f0096155c3ed406f9006000c3ff402380f2227c0088841115e01ec001835b11621ec4454802704920414459815b004601bc43f408b804e13b203dc4c710150166189831105b6016203cc07b00f2000c454407b8e3e202a03cc63b100501be0a1806e807b00bc0a88054803f0f7c2a8401b804e0924072400d8a3a145c293850f00f1002e005801f0115002e005803d08a21942005c07b0426003401e800b0ca211843e48319003501ee01e800b0fda0234466886480370fe4152801a80a70954085403d801a0fdc1a98485001e00f2006c0530ca2014c007875b0eb20032029c00b001e014c42f81070fcd014e00584610066003c149847f01ea1f64391807b065d002e029800b012a1942005c0530fa61c4c005405380a6024c04a808a814305a4361409380a600cc0058093012a206c24283f705360d4c0b082c90a3a149c4a2409f925e18a204ac0f3052e255a049c0530066002c0078823001e131c14d835310d61e3c124803f067224b2029c0330016014c3ea400d81ea11fc14989530019014e007803300161f6424283f706a600f2026c033008303d403b403d8526063436f401f852611fc07a8935065d002e19b805f013a14a423f800b01de013406481990079) (ReplayFast.packedGroup 4 0x20241548287055608dc01982ed0f9604041a44013801e20241fc8161050e0a143fd825f0162201424284fd048a011c3b4400b8832103c1b686ee8007000c009800b0a821f5a005c0030026003c18d828b055a026449380f30bc616e417f800a8027000c011801b01720002001c003001e006c00c8021098e007426885270026007a001c0030fae097c01e87cc800700fc43d800f118e21f44348161013200d4001886f048a097c35f887f12aa1b4201fc099080100de12f8036807b03d423f835711dd00de14488ef08060dcc330403180da00c2007c03d006e003a01ec037004a00ee0798367004500de157822a806b0a2c127403380d60312009c3f900250076314801c805f010c017861a8017002c1a7402f92861334241850b12460d32000c0010ca100a60008712804b00044004023800221d2010c00110e5007e0008878803b00043c5401b80021f4a00cc00110ed005e0008714802b000440f401180021eea006c001106d002e1c5834c8007131c49f80350f1900060008003057e002a001c3e700030004001800d0022225431d8011000600343fd40118022003431d80010006218c2be888280232184006800300021faa006c015001a00043cd8011052205e400a800d0f19005600880370022003400080150afa1e4a00ac0010f11))) (q (q (ReplayFast.packedGroup 3 0x7fc0ee820101110046000847f0071003e032808101ad001e00384f3002600dc003c00d066e003a001c00704be001c001803d0021000e00187b68027000c40d401180061ef2007c00300290036001800c800f0044001c0070006003c0818024801f0cdc005c293002e00a4000800b0055001e00182d5006e202c01b800f1012058412c87f1050e0fe4009825f008e1da40138019100a0ab418d892700621fec1228421005e050c1db8007014d006600788090c52133c29284cd0a16131426885270996140c013801304be0fe40b08485005a17fc1be8265076e00643fd824500ae0a8c11180bf05da0b7c0244019801e) (ReplayFast.packedGroup 2 0xa004c08f0005001e15880038006001c2cf800c800b0014209840d082e1054208800700ce01d4158846100010016003829700ce00fc00080f7088201f42be80fd08fe0024002827504ee23f40078038800b00fc0008441000a001c07e857d01ee1144000847f00220f3c00981eb03d210fc0e7816a8027)) (q (ReplayFast.packedGroup 1 0x4201800a8003001c000800508fe14a400d4001800e0002001c0030076000c004828b00e603f403f4003804a0a1c12f8002800f001c0864003929e) (ReplayFast.packedGroup 0 0x6001400084030036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14312 : (runProg 6 (evenMask 217) (s14312,get4 s14312 0) p14312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7013 u6 6) u54 54),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1591 91),(R u116 Z2891 116),Z4312⟩,⟨⟨Z335,(R (R Z7566 u18 18) u128 128),Z335,Z335⟩,(R u101 Z1902 101),(R Z3206 u128 128),(R Z4624 u112 112)⟩,⟨Z739,(R u108 Z2252 108),Z3632,(R Z6031 u6 6)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z2616 u52 52),(R Z4026 u8 8),(R Z6765 u18 18)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7092 u18 18) u54 54),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1726,(R u57 Z2949 57),Z4420⟩,⟨⟨(R u65 Z437 65),(R Z7768 u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u37 Z1970 37),Z3271,Z4692⟩,⟨(R (R u80 Z825 80) u112 112),(R u110 (R u101 Z2311 101) 110),Z3716,(R Z6094 u6 6)⟩,⟨Z1356,(R u116 Z2687 116),Z4078,Z6851⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7171 u54 54) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1818,(R u57 (R u27 Z3003 27) 57),Z4500⟩,⟨(R (R Z588 u16 16) u44 44),Z2028,Z3341,(R Z4820 u8 8)⟩,⟨(R u91 Z980 91),Z2394,Z3824,(R (R Z6398 u18 18) u128 128)⟩,⟨(R u27 Z1398 27),(R u101 Z2732 101),Z4176,(R (R Z6900 u6 6) u128 128)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7521 u18 18) u30 30) u128 128),Z191,Z191⟩,(R u108 Z1862 108),(R u121 Z3136 121),Z4546⟩,⟨(R u80 Z700 80),Z2126,Z3465,(R Z5954 u6 6)⟩,⟨(R u24 Z1158 24),(R (R (R Z2563 u18 18) u52 52) u54 54),(R Z3986 u8 8),(R (R Z6720 u6 6) u30 30)⟩,⟨Z1530,Z2830,Z4262,(R (R Z6984 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7034 u6 6) u54 54),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1598 91),(R u57 Z2929 57),Z4380⟩,⟨⟨Z352,(R Z7703 u30 30),Z352,Z352⟩,(R u101 Z1934 101),Z3257,(R Z4652 u112 112)⟩,⟨(R u80 Z758 80),(R u108 Z2265 108),Z3642,(R (R Z6047 u6 6) u18 18)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u116 Z2626 116),(R Z4034 u8 8),(R Z6796 u18 18)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7125 u30 30) u54 54),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1760,(R u57 Z2954 57),(R Z4442 u112 112)⟩,⟨⟨Z504,(R (R Z7795 u54 54) u128 128),Z504,Z504⟩,(R u37 Z1974 37),Z3275,Z4712⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u110 Z2376 110) u112 112),Z3763,Z6130⟩,⟨(R u91 Z1378 91),(R u116 Z2691 116),Z4100,Z6858⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7212 u18 18) u54 54),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1831,(R u121 (R u91 Z3029 91) 121),Z4518⟩,⟨(R u108 (R u80 Z604 80) 108),(R (R Z2035 u8 8) u38 38),Z3382,(R Z4837 u8 8)⟩,⟨(R (R Z1013 u18 18) u52 52),Z2408,Z3839,(R Z6498 u30 30)⟩,⟨(R u27 Z1402 27),Z2781,Z4210,(R Z6924 u6 6)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7528 u18 18) u54 54),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u101 Z1889 101),(R u121 Z3143 121),(R Z4564 u112 112)⟩,⟨(R u110 Z707 110),(R u110 (R u108 Z2155 108) 110),Z3550,(R Z5974 u18 18)⟩,⟨(R (R Z1197 u85 85) u88 88),(R u116 Z2571 116),(R Z3998 u8 8),(R (R Z6728 u6 6) u54 54)⟩,⟨(R Z1550 u86 86),Z2841,Z4278,(R (R (R Z6991 u6 6) u30 30) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1659,(R u121 Z2935 121),Z4390⟩,⟨⟨(R u80 Z384 80),(R (R (R Z7731 u30 30) u54 54) u128 128),(R u80 Z384 80),(R u80 Z384 80)⟩,(R u101 Z1938 101),(R Z3262 u128 128),(R Z4664 u112 112)⟩,⟨(R u80 Z805 80),(R (R u108 Z2274 108) u112 112),Z3663,(R Z6068 u6 6)⟩,⟨Z1307,(R u116 Z2678 116),(R Z4042 u8 8),(R (R Z6805 u18 18) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7142 u54 54),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1773,(R u121 Z2975 121),Z4456⟩,⟨⟨Z511,(R (R Z7847 u54 54) u128 128),Z511,Z511⟩,(R u101 Z1988 101),Z3279,Z4724⟩,⟨(R Z932 u86 86),(R u110 Z2380 110),Z3783,Z6202⟩,⟨(R u91 Z1383 91),(R u116 Z2697 116),Z4116,(R (R Z6882 u54 54) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7350 u30 30) u54 54),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1851,(R Z3074 u52 52),(R Z4526 u112 112)⟩,⟨Z621,(R Z2059 u112 112),Z3388,(R Z4867 u8 8)⟩,⟨(R u116 Z1031 116),(R Z2432 u112 112),Z3861,Z6562⟩,⟨(R u91 Z1424 91),(R Z2802 u86 86),(R Z4228 u112 112),(R (R Z6950 u6 6) u18 18)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z7538 u18 18) u128 128),(R Z296 u86 86),(R Z296 u86 86)⟩,(R u101 Z1893 101),(R (R (R Z3183 u30 30) u46 46) u54 54),Z4580⟩,⟨(R u80 Z711 80),Z2188,Z3572,Z6010⟩,⟨(R u24 (R u22 Z1203 22) 24),(R u116 Z2579 116),(R Z4008 u8 8),(R Z6734 u18 18)⟩,⟨(R u27 Z1554 27),Z2856,Z4296,(R (R Z6998 u6 6) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7065 u54 54),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),Z4408⟩,⟨⟨(R u80 Z394 80),(R Z7760 u54 54),(R u80 Z394 80),(R u80 Z394 80)⟩,(R u37 Z1959 37),Z3267,(R Z4672 u112 112)⟩,⟨(R u80 Z814 80),(R u37 Z2291 37),Z3690,(R Z6084 u6 6)⟩,⟨Z1347,(R u116 Z2683 116),Z4058,Z6839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7151 u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1813,(R u121 Z2979 121),Z4466⟩,⟨(R u91 Z554 91),(R u101 Z1998 101),Z3283,(R (R Z4744 u8 8) u112 112)⟩,⟨(R u27 Z941 27),Z2386,Z3792,(R Z6366 u18 18)⟩,⟨(R u91 Z1389 91),(R u37 Z2712 37),Z4146,(R Z6891 u6 6)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7513 u18 18) u30 30),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u116 Z1856 116),Z3105,Z4538⟩,⟨Z669,(R u57 Z2070 57),Z3439,Z5547⟩,⟨Z1148,(R u121 Z2516 121),Z3873,Z6622⟩,⟨(R Z1470 u30 30),Z2806,Z4248,(R (R Z6957 u6 6) u18 18)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z7545 u18 18) u128 128),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u101 Z1897 101),(R u110 Z3201 110),Z4608⟩,⟨(R u110 Z715 110),(R u108 Z2201 108),Z3593,Z6022⟩,⟨(R u24 Z1210 24),Z2584,(R Z4016 u8 8),(R Z6747 u128 128)⟩,⟨(R u91 Z1584 91),(R u24 Z2868 24),Z4304,(R Z7004 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z7015 u6 6) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z1592 91),(R u116 Z2897 116),Z4370⟩,⟨⟨Z348,(R Z7688 u30 30),Z348,Z348⟩,(R u101 Z1904 101),Z3211,Z4640⟩,⟨(R Z747 u16 16),(R u108 Z2253 108),Z3633,(R Z6038 u6 6)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2618 u52 52),(R Z4028 u8 8),Z6770⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7093 u18 18),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1734 u38 38),(R u57 Z2950 57),Z4426⟩,⟨⟨Z459,Z7771,Z459,Z459⟩,(R u37 Z1971 37),Z3272,Z4700⟩,⟨(R (R u80 Z826 80) u112 112),(R u101 Z2316 101),Z3750,(R Z6096 u6 6)⟩,⟨Z1357,(R u116 Z2688 116),Z4080,(R Z6853 u54 54)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7172 u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1819,(R u57 (R u27 Z3012 27) 57),Z4504⟩,⟨(R (R Z590 u16 16) u44 44),(R Z2032 u38 38),Z3351,(R Z4822 u8 8)⟩,⟨Z989,Z2398,Z3830,(R (R Z6400 u18 18) u128 128)⟩,⟨(R u27 Z1399 27),(R u101 Z2734 101),Z4180,(R (R Z6903 u6 6) u18 18)⟩⟩,⟨⟨⟨Z192,(R Z7522 u18 18),Z192,Z192⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z3137 121),Z4548⟩,⟨(R u110 (R u80 Z701 80) 110),Z2137,Z3508,(R Z5956 u6 6)⟩,⟨(R u21 Z1164 21),(R (R (R Z2564 u18 18) u52 52) u54 54),(R Z3988 u8 8),(R Z6721 u6 6)⟩,⟨Z1538,Z2831,Z4266,(R (R Z6987 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7035 u6 6) u54 54) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1606,(R u121 Z2930 121),Z4382⟩,⟨⟨Z380,(R (R Z7709 u30 30) u54 54),Z380,Z380⟩,(R u101 Z1935 101),(R Z3258 u128 128),(R Z4656 u112 112)⟩,⟨(R u80 Z759 80),(R (R u108 Z2270 108) u112 112),Z3645,(R Z6062 u6 6)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u116 Z2630 116),(R Z4036 u8 8),(R Z6798 u18 18)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7128,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1761,(R u57 Z2955 57),(R Z4444 u112 112)⟩,⟨⟨Z506,(R Z7796 u128 128),Z506,Z506⟩,(R u101 Z1985 101),Z3276,Z4716⟩,⟨(R u65 Z866 65),(R (R u110 Z2377 110) u112 112),Z3775,(R Z6158 u54 54)⟩,⟨(R u91 Z1379 91),(R u116 Z2692 116),Z4108,(R Z6862 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7245 u30 30) u54 54),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u108 Z1846 108),(R u121 (R u91 Z3038 91) 121),Z4520⟩,⟨(R u108 Z606 108),(R (R Z2037 u8 8) u38 38),Z3384,(R (R Z4852 u8 8) u112 112)⟩,⟨(R u116 Z1019 116),Z2427,Z3854,Z6536⟩,⟨(R u27 Z1403 27),Z2790,Z4216,(R (R Z6929 u6 6) u54 54)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z7529 u18 18),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u101 Z1890 101),(R u121 Z3144 121),Z4572⟩,⟨(R u80 Z708 80),(R u110 (R u108 Z2156 108) 110),Z3563,Z5993⟩,⟨(R (R Z1198 u85 85) u88 88),Z2573,(R Z4000 u8 8),(R Z6729 u6 6)⟩,⟨(R Z1551 u86 86),Z2850,Z4284,(R Z6992 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7050 u54 54),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),(R Z4396 u112 112)⟩,⟨⟨(R u80 Z388 80),Z7736,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u110 (R u101 Z1939 101) 110),Z3263,(R Z4666 u112 112)⟩,⟨(R u80 Z808 80),(R (R u108 Z2275 108) u112 112),Z3668,(R Z6070 u6 6)⟩,⟨(R (R Z1329 u18 18) u30 30),(R u116 Z2679 116),(R Z4044 u8 8),(R Z6829 u30 30)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7143,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1787,(R u121 Z2976 121),Z4460⟩,⟨⟨(R u27 Z518 27),(R (R Z7852 u54 54) u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u101 Z1995 101),Z3280,Z4726⟩,⟨Z933,(R (R u110 Z2381 110) u112 112),Z3784,Z6262⟩,⟨(R u91 Z1384 91),(R u116 Z2698 116),Z4118,(R Z6883 u128 128)⟩⟩,⟨⟨⟨Z141,(R Z7359 u54 54),Z141,Z141⟩,(R u116 (R u108 Z1852 108) 116),(R (R Z3076 u44 44) u52 52),(R Z4528 u112 112)⟩,⟨(R Z640 u5 5),(R Z2062 u112 112),Z3390,(R (R Z4869 u8 8) u112 112)⟩,⟨(R Z1036 u88 88),Z2443,Z3862,Z6564⟩,⟨(R u91 Z1425 91),(R Z2803 u86 86),Z4232,(R (R Z6951 u6 6) u18 18)⟩⟩,⟨⟨⟨(R Z297 u86 86),(R Z7541 u18 18),(R Z297 u86 86),(R Z297 u86 86)⟩,(R u101 Z1894 101),(R u110 Z3192 110),Z4584⟩,⟨(R u110 (R u80 Z712 80) 110),(R Z2193 u44 44),Z3575,Z6012⟩,⟨(R u24 (R u22 Z1205 22) 24),(R u116 Z2580 116),(R Z4010 u8 8),Z6738⟩,⟨(R u27 Z1565 27),Z2858,Z4298,(R Z6999 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7084 u18 18) u30 30),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),Z4410⟩,⟨⟨(R u80 Z397 80),Z7761,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u37 Z1960 37),Z3268,Z4680⟩,⟨(R u80 Z815 80),(R u110 (R u101 Z2304 101) 110),Z3691,(R (R Z6089 u6 6) u54 54)⟩,⟨Z1350,(R u116 Z2684 116),Z4066,(R Z6845 u54 54)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7164 u54 54),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1814,(R u121 Z2980 121),Z4470⟩,⟨(R u91 Z557 91),(R u101 Z1999 101),Z3284,(R (R Z4777 u8 8) u112 112)⟩,⟨(R u27 Z945 27),Z2388,Z3818,(R Z6370 u18 18)⟩,⟨(R u91 Z1391 91),(R u37 Z2714 37),Z4150,(R Z6893 u6 6)⟩⟩,⟨⟨⟨Z188,(R (R Z7514 u18 18) u30 30),Z188,Z188⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z3112 57),Z4540⟩,⟨Z671,(R u121 Z2093 121),Z3443,(R Z5568 u112 112)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z2537,Z3875,Z6624⟩,⟨(R Z1495 u85 85),Z2824,Z4252,(R (R (R Z6958 u6 6) u18 18) u128 128)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z7558 u18 18) u54 54),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u101 Z1898 101),Z3202,Z4612⟩,⟨(R u110 Z716 110),Z2207,Z3595,Z6024⟩,⟨(R u24 (R u22 Z1212 22) 24),Z2585,(R Z4018 u8 8),(R Z6750 u18 18)⟩,⟨(R u91 Z1585 91),(R u24 Z2869 24),Z4306,(R (R Z7006 u6 6) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7028 u6 6) u54 54),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1596 91),(R (R Z2909 u88 88) u128 128),Z4372⟩,⟨⟨Z349,(R (R Z7694 u30 30) u54 54),Z349,Z349⟩,(R u101 Z1932 101),Z3219,Z4644⟩,⟨(R u80 Z752 80),(R u108 Z2259 108),Z3635,(R (R Z6045 u6 6) u18 18)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u116 Z2621 116),(R Z4030 u8 8),(R Z6776 u54 54)⟩⟩,⟨⟨⟨Z35,(R (R Z7094 u18 18) u128 128),Z35,Z35⟩,(R Z1735 u38 38),(R u57 Z2951 57),Z4428⟩,⟨⟨Z471,(R Z7775 u128 128),Z471,Z471⟩,(R u37 Z1972 37),Z3273,Z4704⟩,⟨(R (R u80 Z828 80) u112 112),(R u101 Z2317 101),Z3754,(R (R Z6098 u6 6) u128 128)⟩,⟨Z1358,(R u116 Z2689 116),Z4084,Z6854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7204 u18 18) u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1822,(R u57 (R u27 Z3014 27) 57),Z4508⟩,⟨(R u108 (R u80 Z598 80) 108),(R (R Z2033 u8 8) u38 38),Z3353,(R Z4824 u8 8)⟩,⟨(R u24 Z995 24),Z2401,Z3833,(R Z6494 u30 30)⟩,⟨(R u27 Z1400 27),(R u101 Z2738 101),Z4184,(R (R Z6914 u6 6) u54 54)⟩⟩,⟨⟨⟨Z193,(R Z7523 u18 18),Z193,Z193⟩,(R u37 Z1885 37),(R u121 Z3138 121),Z4550⟩,⟨(R u110 Z704 110),(R u110 (R u108 Z2144 108) 110),Z3512,Z5958⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R (R Z2567 u18 18) u52 52) u54 54),(R Z3994 u8 8),(R Z6722 u6 6)⟩,⟨Z1539,Z2837,Z4270,(R (R (R Z6989 u6 6) u30 30) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7036 u6 6) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u80 Z1635 80),(R u121 Z2931 121),Z4384⟩,⟨⟨(R u80 Z381 80),(R (R Z7724 u30 30) u54 54),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u110 (R u101 Z1936 101) 110),(R Z3259 u128 128),(R Z4660 u112 112)⟩,⟨(R u80 Z760 80),(R (R u108 Z2271 108) u112 112),Z3651,(R Z6064 u6 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2646,(R Z4038 u8 8),(R (R Z6803 u18 18) u54 54)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7134 u54 54),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1763,(R u57 Z2956 57),Z4448⟩,⟨⟨Z507,(R Z7815 u54 54),Z507,Z507⟩,(R u101 Z1986 101),Z3277,Z4720⟩,⟨(R Z930 u86 86),(R (R u110 Z2378 110) u112 112),Z3776,Z6162⟩,⟨(R u91 Z1381 91),(R u116 Z2693 116),Z4110,(R Z6875 u54 54)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7254 u54 54),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u116 Z1847 116),(R u121 (R u91 Z3040 91) 121),Z4522⟩,⟨(R u108 (R u80 Z609 80) 108),Z2053,Z3385,(R (R Z4861 u8 8) u112 112)⟩,⟨(R u116 Z1025 116),(R Z2429 u112 112),Z3858,Z6538⟩,⟨(R u27 Z1404 27),Z2800,Z4220,(R (R (R Z6948 u6 6) u18 18) u30 30)⟩⟩,⟨⟨⟨Z284,(R (R Z7530 u18 18) u128 128),Z284,Z284⟩,(R u101 Z1891 101),Z3155,Z4576⟩,⟨(R u80 Z709 80),Z2170,Z3564,Z5994⟩,⟨(R Z1199 u88 88),Z2574,(R Z4004 u8 8),(R (R Z6730 u6 6) u128 128)⟩,⟨(R Z1552 u86 86),Z2853,(R Z4286 u112 112),(R Z6993 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7052 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z4398⟩,⟨⟨(R u80 Z390 80),(R Z7738 u54 54),(R u80 Z390 80),(R u80 Z390 80)⟩,(R u110 (R u101 Z1940 101) 110),Z3265,(R Z4668 u112 112)⟩,⟨(R u80 Z809 80),Z2276,Z3670,(R Z6072 u6 6)⟩,⟨(R Z1330 u30 30),(R u116 Z2680 116),(R Z4046 u8 8),(R Z6830 u30 30)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7144 u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1788,(R u121 Z2977 121),Z4462⟩,⟨(R u27 Z522 27),(R u101 Z1996 101),Z3281,Z4728⟩,⟨(R Z934 u86 86),Z2382,Z3786,(R Z6362 u18 18)⟩,⟨(R u91 Z1387 91),(R u116 Z2699 116),Z4120,(R (R Z6887 u6 6) u18 18)⟩⟩,⟨⟨⟨Z161,(R (R Z7396 u54 54) u128 128),Z161,Z161⟩,(R u108 Z1853 108),(R u116 (R u108 Z3092 108) 116),Z4532⟩,⟨Z665,(R Z2063 u112 112),Z3432,(R (R Z4885 u8 8) u112 112)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R u57 Z2490 57),Z3866,Z6570⟩,⟨(R u91 Z1427 91),(R Z2804 u86 86),Z4240,(R (R Z6954 u6 6) u18 18)⟩⟩,⟨⟨⟨(R Z298 u86 86),(R (R Z7543 u18 18) u54 54),(R Z298 u86 86),(R Z298 u86 86)⟩,(R u101 Z1895 101),Z3193,Z4588⟩,⟨(R u110 (R u80 Z713 80) 110),(R u108 Z2197 108),Z3579,(R Z6018 u54 54)⟩,⟨(R u24 Z1206 24),(R u116 Z2582 116),(R Z4012 u8 8),Z6739⟩,⟨(R u27 Z1566 27),Z2859,Z4300,(R (R Z7000 u6 6) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7085 u18 18),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2946,Z4412⟩,⟨⟨(R Z402 u88 88),(R Z7766 u54 54),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u37 Z1961 37),Z3269,Z4684⟩,⟨(R u80 Z817 80),(R u110 (R u101 Z2307 101) 110),Z3694,(R (R Z6090 u6 6) u54 54)⟩,⟨Z1351,(R u116 Z2685 116),Z4068,(R Z6847 u128 128)⟩⟩,⟨⟨⟨Z88,Z7165,Z88,Z88⟩,Z1815,(R u121 Z2981 121),Z4476⟩,⟨(R u91 Z558 91),(R u101 Z2000 101),Z3319,(R Z4813 u8 8)⟩,⟨(R u27 Z954 27),Z2389,Z3820,(R Z6384 u18 18)⟩,⟨(R u91 Z1393 91),(R u37 (R u21 Z2716 21) 37),Z4152,(R (R Z6898 u6 6) u54 54)⟩⟩,⟨⟨⟨Z189,(R (R Z7517 u18 18) u30 30),Z189,Z189⟩,(R u116 Z1860 116),(R u57 Z3117 57),Z4542⟩,⟨(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),Z2112,Z3456,Z5785⟩,⟨(R u24 (R u21 Z1152 21) 24),Z2541,Z3881,(R Z6713 u6 6)⟩,⟨(R Z1499 u85 85),Z2827,Z4258,(R (R Z6982 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z7564 u18 18) u54 54),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u101 Z1899 101),(R u110 Z3203 110),Z4616⟩,⟨(R u110 Z717 110),Z2222,Z3613,(R Z6029 u6 6)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z2594,(R (R Z4022 u8 8) u112 112),(R Z6761 u54 54)⟩,⟨(R u91 Z1586 91),(R u24 Z2879 24),Z4308,(R Z7007 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7029 u6 6),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1597 91),(R u57 Z2916 57),Z4378⟩,⟨⟨Z350,(R (R Z7702 u30 30) u54 54),Z350,Z350⟩,(R u110 (R u101 Z1933 101) 110),Z3221,Z4648⟩,⟨(R u80 Z755 80),(R u108 Z2263 108),Z3641,(R (R Z6046 u6 6) u18 18)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u116 Z2623 116),(R Z4032 u8 8),(R (R Z6795 u18 18) u30 30)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7118 u30 30),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1759,(R u57 Z2953 57),Z4436⟩,⟨⟨Z475,Z7789,Z475,Z475⟩,(R u37 Z1973 37),Z3274,Z4708⟩,⟨(R (R u80 Z829 80) u112 112),(R u110 Z2374 110),Z3756,(R (R Z6100 u6 6) u128 128)⟩,⟨(R u27 Z1377 27),(R u116 Z2690 116),(R Z4096 u112 112),(R Z6855 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7205 u18 18),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1825,(R u57 (R u27 Z3015 27) 57),Z4516⟩,⟨(R u80 Z602 80),(R (R Z2034 u8 8) u38 38),Z3359,(R (R Z4831 u8 8) u112 112)⟩,⟨(R u24 Z1006 24),Z2403,Z3835,(R Z6496 u30 30)⟩,⟨(R u27 Z1401 27),(R u101 Z2740 101),Z4192,(R Z6923 u6 6)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z7526 u18 18),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3142 121),Z4552⟩,⟨(R u110 Z706 110),(R u110 (R u108 Z2154 108) 110),Z3519,Z5962⟩,⟨(R (R Z1196 u85 85) u88 88),(R u116 Z2568 116),(R Z3996 u8 8),(R Z6726 u6 6)⟩,⟨Z1542,Z2839,Z4272,(R (R Z6990 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7039 u18 18),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1654 u88 88) u128 128),(R u121 Z2932 121),Z4386⟩,⟨⟨Z383,(R (R Z7730 u30 30) u54 54),Z383,Z383⟩,(R u101 Z1937 101),(R Z3260 u128 128),(R Z4662 u112 112)⟩,⟨Z776,(R (R u108 Z2272 108) u112 112),Z3661,(R Z6066 u6 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u116 Z2677 116),(R Z4040 u8 8),(R Z6804 u18 18)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7135,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1765,(R u121 Z2973 121),Z4454⟩,⟨⟨Z508,(R (R Z7816 u54 54) u128 128),Z508,Z508⟩,(R u101 Z1987 101),Z3278,Z4722⟩,⟨(R Z931 u86 86),(R (R u110 Z2379 110) u112 112),Z3780,(R Z6178 u18 18)⟩,⟨(R u91 Z1382 91),(R u116 Z2696 116),Z4112,(R Z6881 u54 54)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7310 u18 18),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u108 Z1849 108),(R u121 (R u91 Z3041 91) 121),Z4524⟩,⟨(R u108 (R u80 Z610 80) 108),(R Z2058 u112 112),Z3386,(R Z4864 u8 8)⟩,⟨(R u116 Z1030 116),(R Z2430 u112 112),Z3859,(R Z6558 u54 54)⟩,⟨(R u91 Z1421 91),(R Z2801 u86 86),Z4224,(R (R Z6949 u6 6) u18 18)⟩⟩,⟨⟨⟨Z295,(R (R Z7536 u18 18) u54 54),Z295,Z295⟩,(R u101 Z1892 101),Z3158,Z4578⟩,⟨(R u110 (R u80 Z710 80) 110),Z2181,Z3568,Z5998⟩,⟨(R u24 (R u22 Z1202 22) 24),(R u116 Z2578 116),(R Z4006 u8 8),Z6731⟩,⟨Z1553,Z2855,(R Z4288 u112 112),(R Z6996 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7054 u18 18),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4402⟩,⟨⟨Z392,(R Z7740 u128 128),Z392,Z392⟩,(R u101 Z1941 101),Z3266,(R Z4670 u112 112)⟩,⟨(R u80 Z811 80),(R u37 Z2290 37),Z3689,(R Z6082 u6 6)⟩,⟨Z1344,(R u116 Z2682 116),(R Z4048 u8 8),(R (R Z6836 u30 30) u54 54)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7149 u54 54),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1812,(R u121 Z2978 121),Z4464⟩,⟨(R u27 Z531 27),(R u101 Z1997 101),Z3282,Z4732⟩,⟨(R Z935 u86 86),Z2385,Z3789,(R Z6364 u18 18)⟩,⟨(R u91 Z1388 91),Z2700,Z4136,(R (R Z6890 u6 6) u30 30)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7512 u18 18) u30 30),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u116 Z1854 116),(R u116 (R u108 Z3098 108) 116),Z4536⟩,⟨Z666,(R u57 Z2067 57),Z3433,(R (R Z4888 u8 8) u112 112)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R u57 Z2493 57),Z3868,(R Z6618 u54 54)⟩,⟨(R u91 Z1428 91),(R Z2805 u86 86),Z4244,(R (R (R Z6956 u6 6) u18 18) u54 54)⟩⟩,⟨⟨⟨Z300,(R Z7544 u18 18),Z300,Z300⟩,(R u101 Z1896 101),(R u110 Z3194 110),(R Z4596 u112 112)⟩,⟨Z714,(R u108 Z2198 108),Z3589,(R Z6020 u54 54)⟩,⟨(R u24 Z1208 24),(R u116 Z2583 116),(R Z4014 u8 8),(R Z6745 u54 54)⟩,⟨(R u91 Z1580 91),Z2867,Z4302,(R Z7001 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7087 u18 18),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1712,(R u57 Z2948 57),Z4416⟩,⟨⟨(R u1 Z411 1),(R (R Z7767 u54 54) u128 128),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u37 Z1962 37),Z3270,Z4688⟩,⟨(R u80 Z820 80),(R u110 (R u101 Z2310 101) 110),Z3696,(R (R Z6091 u6 6) u54 54)⟩,⟨Z1355,(R u116 Z2686 116),Z4070,Z6848⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7170 u54 54),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1817,(R u121 Z2982 121),(R Z4488 u112 112)⟩,⟨Z565,Z2011,Z3327,(R Z4816 u8 8)⟩,⟨(R u91 Z967 91),Z2392,Z3823,(R (R Z6390 u18 18) u54 54)⟩,⟨(R u27 Z1397 27),(R u101 Z2729 101),(R Z4164 u112 112),(R Z6899 u6 6)⟩⟩,⟨⟨⟨Z190,(R (R Z7520 u18 18) u30 30),Z190,Z190⟩,(R u116 (R u108 Z1861 108) 116),(R u121 Z3132 121),Z4544⟩,⟨(R u80 Z699 80),Z2117,Z3463,(R Z5849 u112 112)⟩,⟨(R u24 Z1154 24),(R (R Z2562 u52 52) u54 54),(R Z3974 u8 8),(R (R Z6717 u6 6) u18 18)⟩,⟨Z1527,Z2829,Z4260,(R (R Z6983 u6 6) u30 30)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R (R Z7565 u18 18) u54 54) u128 128),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u101 Z1901 101),(R u110 Z3204 110),Z4620⟩,⟨Z724,(R u108 Z2251 108),Z3620,(R Z6030 u6 6)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z2606,(R (R Z4024 u8 8) u112 112),(R Z6763 u128 128)⟩,⟨(R u91 Z1590 91),(R u116 Z2886 116),Z4310,(R (R Z7008 u6 6) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14312 ok14312)
