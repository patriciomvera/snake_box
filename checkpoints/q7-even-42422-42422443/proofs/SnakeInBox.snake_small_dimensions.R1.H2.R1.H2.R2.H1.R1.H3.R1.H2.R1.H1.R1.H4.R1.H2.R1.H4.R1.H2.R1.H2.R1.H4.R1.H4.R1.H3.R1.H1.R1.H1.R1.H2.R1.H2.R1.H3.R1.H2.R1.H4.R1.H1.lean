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
private def s35799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8707800054874742849596) (lf 57349)) (node (lf 105563720745112) (lf 1116994971498381370) (lf 105563720745112) (lf 105563720745112)) (node (lf 1728707) (lf 846775145632071692) (lf 1728707) (lf 1728707)) (node (lf 16175128805) (lf 5682236762817187397644) (lf 16175128805) (lf 16175128805))) (node (node (lf 9740205152082650513412) (lf 3195245) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524425) (lf 125357412614240) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 1112492472388780058) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 8781541968785162420236) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 702645109250031640) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 864790094165835828) (lf 1482805) (lf 1482805)) (node (lf 1531287650685190164) (lf 891816085010481203) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443547861) (lf 8191093040436098662420) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 900812293779554344) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 1080959575597514798) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 8781280757807751200776) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889525345) (lf 1071953479344177188) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8781587035567761784900) (lf 1335435)) (node (lf 6778429477) (lf 1035933476740448320) (lf 6778429477) (lf 6778429477)) (node (lf 98530627489893313900199942) (lf 1112511163147206668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 7674512144379207122956) (lf 16712081577) (lf 16712081577))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 4093943821) (lf 1135032463510175844) (lf 4093943821) (lf 4093943821)) (node (lf 6376005711) (lf 846775147242684452) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202577) (lf 8707529813608332689422) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136316053) (lf 1116976279800709144) (lf 117110136316053) (lf 117110136316053)) (node (lf 466995) (lf 954873081829687368) (lf 466995) (lf 466995)) (node (lf 52232641470535) (lf 103362683920444) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693423836756623416) (lf 846758102396534804) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10537361549) (lf 1144006673658003496) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187765) (lf 9372062992111659581512) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915261587614) (lf 8707529810309797806088) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3514795) (lf 891802894763343908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 8707863116264642429008) (lf 9463472261)) (node (lf 3154436131) (lf 1080973871060746312) (lf 3154436131) (lf 3154436131)) (node (lf 13490512069) (lf 806234502782550030) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 6936714439023520940044) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 107212988088350) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 1144050654123114616) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 103365905145916) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 1071953477867782158) (lf 1007699) (lf 1007699))) (node (node (lf 10671546503) (lf 85771235885084) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 6641530511643681980440) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 135802974634054) (lf 14430052505) (lf 14430052505)) (node (lf 70926889492541) (lf 7674584209669826576410) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861581) (lf 1135014320159031342) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 738665109102297096) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426148) (lf 891809492369981448) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293455) (lf 891820490170613828) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 1333096278779019272) (lf 1117009265149542484) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1646729) (lf 1062930883168067604) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167116) (lf 7231970430594467725324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11879456909) (lf 117660831580246) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 1134992877669023772) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 129754184122419) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389599349) (lf 8707800029585975410702) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 963877533244899358) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 810733701276532764) (lf 16711688377) (lf 16711688377)) (node (lf 1794259) (lf 129750962896947) (lf 1794259) (lf 1794259)) (node (lf 1148555360443547838) (lf 846761400931418138) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14966841503) (lf 1080971125033140276) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1071931485487259656) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 8781532959386884407304) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359007) (lf 1071978768916922462) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 8781650081564498575420) (lf 548871)) (node (lf 303139) (lf 1144016569262653498) (lf 303139) (lf 303139)) (node (lf 11953868501719538221060) (lf 882803942651101196) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128777) (lf 7231763265011608305676) (lf 16175128777) (lf 16175128777))) (node (node (lf 6198790635083801870468) (lf 3260783) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 876591) (lf 131954482479200) (lf 876591) (lf 876591)) (node (lf 14027432133) (lf 936847139119169562) (lf 14027432133) (lf 14027432133)) (node (lf 140203773485231) (lf 8781587004781436207116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46730922074131) (lf 837753102903230488) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568025198314593337364) (lf 1116991673299042356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 1112503469786923068) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 882802293920530452) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 963877533915988008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124085) (lf 900818887963639860) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701855) (lf 6936615357632695353352) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621089857) (lf 7674692301558441803812) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1597603) (lf 3260741) (lf 999906878006476868) (lf 1597603)) (node (lf 125906229469349) (lf 1116998270033264704) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 1112518859728715788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664420122792) (lf 666609719254876172) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 918820095555379338) (lf 3187075) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 891811143516471332) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 7231817309306648477710) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957885309074) (lf 1143997877564981272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 117657408634966) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 1112503470323793988) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 7674737328758622568468) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361557) (lf 878307492130979886) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021021) (lf 1144052852273938528) (lf 139100906021021) (lf 139100906021021)) (node (lf 1859683) (lf 8707556831907562078216) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 936838891037130788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 1062963869859545168) (lf 10000375941)) (node (lf 11745435815) (lf 1135017066589290568) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 846754799298174990) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 8191093036038052151308) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956877) (lf 107214061830190) (lf 9731956877) (lf 9731956877)) (node (lf 1071961176731410574) (lf 702645114417414168) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 107763951657028) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7674692289463813898254) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1116978478823964700) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 8412417942723020161048) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 1112518864292118608) (lf 16711852185) (lf 16711852185)) (node (lf 16980549869) (lf 882802294323183642) (lf 16980549869) (lf 16980549869))) (node (node (lf 52228882915343) (lf 878304193998700596) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 98418102960136) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 1071953477465128968) (lf 15369789605) (lf 15369789605)) (node (lf 3277077) (lf 1071964475265761348) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188972610) (lf 1071938082557026324) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413930598604) (lf 8707709956493916209164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026940553) (lf 125357412974692) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880016) (lf 963857191340261406) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5704933395) (lf 130853695766579) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 8781713106670514438158) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253513) (lf 1080950781316562974) (lf 1253513) (lf 1253513)) (node (lf 4094124059) (lf 7822257242551085383708) (lf 4094124059) (lf 4094124059)) (node (lf 16846151899) (lf 130850474541107) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841393) (lf 882790197950447642) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10671595673) (lf 1135014320561684532) (lf 10671595673) (lf 10671595673)) (node (lf 1441222253865304120) (lf 1112467182681440268) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 61029808365639) (lf 8707754990291166740488) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375401) (lf 130853695914094) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1071960073998024764) (lf 1204357)) (node (lf 15235063971) (lf 954868683447631936) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 891811141905858572) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503794345) (lf 8707502790911056789516) (lf 15503794345) (lf 15503794345))) (node (node (lf 7379454317793767399558) (lf 3375473) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7181131823) (lf 138551552344160) (lf 7181131823) (lf 7181131823)) (node (lf 1679557) (lf 1112518860668239898) (lf 1679557) (lf 1679557)) (node (lf 9372026984762366017710) (lf 999876091680899084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 102264245846074) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745045) (lf 1112511166368432188) (lf 1745045) (lf 1745045)) (node (lf 2040055) (lf 1062946279015677972) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9371846811632964010042) (lf 8389107771) (lf 8389107771)) (node (lf 105784551419033653416149022) (lf 8190993954647226564616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 846766898489557028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8191291226307494019142) (lf 1409359877)) (node (lf 1026913085091496068) (lf 1144019867797536832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120453701) (lf 1112519959240359948) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664285675688) (lf 7231817308207136849932) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 43433863667727) (lf 9664815171) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 1117024658312331376) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 1062939679261089828) (lf 7449731087) (lf 7449731087)) (node (lf 16175177937) (lf 6936714440123032567822) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910035) (lf 783712106397941788) (lf 1677910035) (lf 1677910035)) (node (lf 2023609) (lf 131951059927136) (lf 2023609) (lf 2023609)) (node (lf 14967038103) (lf 1112519962998456388) (lf 14967038103) (lf 14967038103)) (node (lf 16980598971) (lf 8781587009179482718228) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 95666840535086) (lf 12684861589) (lf 12684861589)) (node (lf 139100905971869) (lf 129754385539180) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 7305649318299359805448) (lf 15772459235) (lf 15772459235)) (node (lf 3195149) (lf 1062939680603734052) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 963886877818667092) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 806234503185203220) (lf 14027399365) (lf 14027399365)) (node (lf 7584194667) (lf 846773496364630028) (lf 7584194667) (lf 7584194667))) (node (node (lf 97316511015049) (lf 107214867136570) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524493969) (lf 756690508969213980) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271052884099144) (lf 108863463284806) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007219) (lf 846754803861651470) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667218440) (lf 1144021518205829148) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 136353804877976) (lf 135803645722704) (lf 136353804877976) (lf 136353804877976)) (node (lf 1139548161054703804) (lf 1062946279418331162) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671579287) (lf 900818886352986164) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1112492471180820488) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 1062958375522631750) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 1035945571368353878) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 806234503587856410) (lf 1925325) (lf 1925325)) (node (lf 62129856929839) (lf 7674728317161321299980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 131954482741360) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 1144001176435408926) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 11812208691) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7231817312605183361044) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044376608787) (lf 1135014319085289502) (lf 17044376608787) (lf 17044376608787)) (node (lf 105016045559963) (lf 9371846795140289593372) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980287645) (lf 6051162634893771505672) (lf 16980287645) (lf 16980287645)) (node (lf 70927023808609) (lf 8781713113267584204826) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12953313433) (lf 878307492936286266) (lf 12953313433) (lf 12953313433)) (node (lf 12953559225) (lf 806234502648332300) (lf 12953559225) (lf 12953559225)) (node (lf 13208400242012120989734) (lf 8707800026287440527368) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506473) (lf 8707746011679214305340) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8781541999571487998020) (lf 1204359)) (node (lf 3557072931) (lf 105562445185088) (lf 3557072931) (lf 3557072931)) (node (lf 8412670172895966150788) (lf 1112503466565697548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 792714907673067532) (lf 16711983305) (lf 16711983305))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 892965) (lf 1080989264223535204) (lf 892965) (lf 892965)) (node (lf 1679501) (lf 98418103189540) (lf 1679501) (lf 1679501)) (node (lf 9372022478413690945710) (lf 6051198666989325418510) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83417800140907063963435012) (lf 1026927927625547800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 105562780729408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 1112518862949941308) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 7305757411287486660628) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 1116985075893731368) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1144019866924875840) (lf 4094074909) (lf 4094074909)) (node (lf 1144036915530088654) (lf 792714907404632072) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3350935) (lf 882795695508586532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 8707863110767084290118) (lf 4630618117)) (node (lf 1368103) (lf 109964249792584) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154248) (lf 135799082319884) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 893035) (lf 8707556834106585333772) (lf 893035) (lf 893035))) (node (node (lf 1216014783430770703) (lf 85771571781660) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 1144046256076603504) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 1071946878650048548) (lf 14027448463) (lf 14027448463)) (node (lf 1085498367919390896) (lf 891809492772634638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671562903) (lf 878307490923020316) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 1117024658647875696) (lf 1564839) (lf 1564839)) (node (lf 14430150857) (lf 1112503470458011718) (lf 14430150857) (lf 14430150857)) (node (lf 16846250171) (lf 792723704705744922) (lf 16846250171) (lf 16846250171))) (node (node (lf 1548445) (lf 1080959577409585198) (lf 1548445) (lf 1548445)) (node (lf 1135011022429913244) (lf 666607515064238088) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162520133) (lf 8781388844198808289288) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162383) (lf 999902483181191228) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 846758097833058324) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408036) (lf 999895883695505420) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114910844559503) (lf 109964250185800) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030849681) (lf 954848892573876252) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080978823360118984) (lf 135803646115920) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056371) (lf 882783600880680974) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 837756401438113822) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 8255168603) (lf 135804585246814) (lf 8255168603) (lf 8255168603)) (node (lf 140204578824415) (lf 7305757414586021543962) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671546511) (lf 107214464090164) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 936847137911209992) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 846751505326768136) (lf 16443547813) (lf 16443547813)) (node (lf 3244315) (lf 1062963873080770640) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 1135024766928781398) (lf 11342749833) (lf 11342749833)) (node (lf 1925327) (lf 96767358984218) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 882782501369053196) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 138551552508028) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 810743600102408238) (lf 1482931) (lf 1482931)) (node (lf 64327135043605) (lf 882808885621522483) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114357) (lf 792723704303091732) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859659795) (lf 878300894658461736) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 1080949679992864796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553096503452) (lf 7305541231908302716936) (lf 138553096503452) (lf 138553096503452)) (node (lf 70927023611969) (lf 891809494249029668) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12953297041) (lf 107214866743354) (lf 12953297041) (lf 12953297041)) (node (lf 565315) (lf 98418102992908) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 8781650052977196253192) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 8191246184813662093372) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 8781587031169715273788) (lf 155653)) (node (lf 105563720745104) (lf 1116999922454822970) (lf 105563720745104) (lf 105563720745104)) (node (lf 1859779) (lf 846753703746043916) (lf 1859779) (lf 1859779)) (node (lf 16711999717) (lf 6051171644292049518604) (lf 16711999717) (lf 16711999717))) (node (node (lf 9740205152083657170950) (lf 3244397) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6789194545579406164104) (lf 126453166162016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 1112496870435356698) (lf 1794187) (lf 1794187)) (node (lf 140203907735783) (lf 891789700623810572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 756688309610414104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 900818891184865332) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745107) (lf 891816092325429308) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 8707601874500905631764) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148690) (lf 900827139132686376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362575931) (lf 1144009971320225838) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034719) (lf 630578723212591112) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889525313) (lf 96768030146596) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597579) (lf 3178821) (lf 936856483223175236) (lf 1597579)) (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1062926485121556492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174882985) (lf 8191020978444014092300) (lf 16174882985) (lf 16174882985))) (node (node (lf 702640716170477700) (lf 3473785) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365925) (lf 1144039659006836836) (lf 7315365925) (lf 7315365925)) (node (lf 7449747535) (lf 846766897885577252) (lf 7449747535) (lf 7449747535)) (node (lf 70926084186193) (lf 6051225688587089690638) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117110136348821) (lf 1116999920173121560) (lf 117110136348821) (lf 117110136348821)) (node (lf 516153) (lf 109960827240520) (lf 516153) (lf 516153)) (node (lf 52232641372183) (lf 135802303545404) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 12684861595) (lf 1144021519011135528) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472891) (lf 9372081006510169096264) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 792718205939564552) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 8191291207615796346916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 8781650092559614853200) (lf 10000343173)) (node (lf 3154436103) (lf 1080973874818842696) (lf 3154436103) (lf 3154436103)) (node (lf 110514274869385) (lf 1112479277443743758) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 7231862344203410636812) (lf 15906726115) (lf 15906726115))) (node (node (lf 7600842263877932630150) (lf 92368641548328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855780697969049742) (lf 1144050657881211000) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 135802303938620) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 96766553751566) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 107212853477404) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 6862891440528599253016) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 1062963868517138483) (lf 16711868569) (lf 16711868569)) (node (lf 16980599021) (lf 8707601877799440515098) (lf 16980599021) (lf 16980599021))) (node (node (lf 1302559) (lf 1144009972192886830) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 806234502379896840) (lf 4362592287) (lf 4362592287)) (node (lf 13134604253569890156580) (lf 936845488643768328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326223) (lf 936856486444400708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3342687) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 1117009268907638868) (lf 97318121824421) (lf 97318121824421)) (node (lf 647235) (lf 1062947928283119636) (lf 647235) (lf 647235)) (node (lf 1135039063399416036) (lf 7305757406889440149516) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14026940557) (lf 9664815200) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912512144) (lf 1144000076923781148) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1080978823225868432) (lf 129754386006124) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131109) (lf 936826796409225230) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094446217) (lf 86870747512862) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9150395794262824747036) (lf 12416524441) (lf 12416524441)) (node (lf 2056411) (lf 129754385612908) (lf 2056411) (lf 2056411)) (node (lf 1148553160883421374) (lf 7674728324857902694426) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 122606218076303) (lf 1116991672963498036) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441187619047702584) (lf 639588116323221516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 134705543946405) (lf 882780302345797640) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408159) (lf 122057602891870) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 999902479959965756) (lf 9518817198302440767492)) (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 11953940559313576148996) (lf 882782500765073420) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128745) (lf 7305550241306580729868) (lf 16175128745) (lf 16175128745))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 483363) (lf 136348770959456) (lf 483363) (lf 483363)) (node (lf 1712333) (lf 1112503467505221658) (lf 1712333) (lf 1712333)) (node (lf 140203773452463) (lf 936825696897597452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 864774700667502616) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568007182266614972436) (lf 1144013271063314484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916693) (lf 999902477677985843) (lf 14295916693) (lf 14295916693)) (node (lf 1040503) (lf 891809493175287828) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 92368305651752) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 1080962874132398132) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 7231763262812585050120) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926620958785) (lf 8191201135623248773156) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8781713136357328388164) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1116999922857476160) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 1071933684510515212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080990369708572840) (lf 6051225687487578062860) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 918820095354028164) (lf 3219847) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3154436111) (lf 1135033563021803622) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 936847139790258212) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107185) (lf 7674539167076483022862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230218758660702340) (lf 1144021517937393688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1117010364996714582) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 1062957276212330564) (lf 14430134471) (lf 14430134471)) (node (lf 17114833147) (lf 8707754996888236507156) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361549) (lf 900815592314437678) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 98416223772692) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 792723703497785352) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 8707863092075386617892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 1071971069114302544) (lf 11074117765)) (node (lf 11342766215) (lf 1135017070347386952) (lf 11342766215) (lf 11342766215)) (node (lf 1646791) (lf 1062947927880466446) (lf 1646791) (lf 1646791)) (node (lf 1126030764565946594) (lf 8707601870102859120652) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 97316511015053) (lf 98965711314996) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 810731505474502680) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 135802840809540) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 8191201123528620867598) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 1116999920441557020) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 9150287705672744402968) (lf 4362543145) (lf 4362543145)) (node (lf 16711753881) (lf 1071971067906097203) (lf 16711753881) (lf 16711753881)) (node (lf 139104664527037) (lf 891809493577941018) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882882575) (lf 864790093830291508) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 135801498304520) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 96766151098376) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375385) (lf 107763951730756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (node (lf 11879653543) (lf 117657073090646) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 1071955127537877012) (lf 1695949) (lf 1695949)) (node (lf 1135039063399366860) (lf 8781496932788888633356) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 114910844559497) (lf 126453502009446) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855301943827497287824) (lf 86871083057182) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107619411) (lf 130853897633902) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 1062927585975828494) (lf 8389566517) (lf 8389566517))) (node (node (lf 1515673) (lf 1080971123556745246) (lf 1515673) (lf 1515673)) (node (lf 4228341787) (lf 7379562406379015110684) (lf 4228341787) (lf 4228341787)) (node (lf 14967070875) (lf 5239505895649074839560) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841377) (lf 8707755000186771390490) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671595665) (lf 1144013270727770164) (lf 10671595665) (lf 10671595665)) (node (lf 106115691421873) (lf 806229005090111500) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 8781541966586139164680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408169) (lf 7305793462074738245692) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 7674737355146901635140) (lf 1335429)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 891789700019830796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081637) (lf 8781289767206029213708) (lf 16712081637) (lf 16712081637))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966965370914) (lf 139647305891936) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15906480325) (lf 1071941381091909658) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 8781713105571002810380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 83572212629528) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 1026922979286351930) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 1062952873400696883) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 1071953478270435348) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 1035920282600914984) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575925) (lf 8855473085556978401338) (lf 4362575925) (lf 4362575925)) (node (lf 105785658228184424664121374) (lf 8707502788712033533960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 8707800060372300988486) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 76974404296716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7305604284502109274124) (lf 1925227) (lf 1925227))) (node (node (lf 1215997190170861574) (lf 86870747275294) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61027123585039) (lf 1117024662070427760) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448519) (lf 1062947929356861476) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 8707601871202370748430) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080579607) (lf 810733704162213916) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 136349106503776) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 107764153057348) (lf 14430036119) (lf 14430036119)) (node (lf 17114816747) (lf 8707863083279293595668) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286293) (lf 107214061436974) (lf 1286293) (lf 1286293)) (node (lf 864795044787683484) (lf 135805658841139) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15772475619) (lf 7674584199774221926408) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 882808892869345340) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 116557561462868) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 96766955773972) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930661) (lf 882802293383659532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697059465) (lf 105562781081664) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030849705) (lf 810733704497758236) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271053890756686) (lf 135802975027270) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056439) (lf 7305793436785970806798) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667202056) (lf 878294296917508126) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639529) (lf 711654509474201628) (lf 8120639529) (lf 8120639529)) (node (lf 136353804779672) (lf 1062971569863491678) (lf 136353804779672) (lf 136353804779672)) (node (lf 2089087) (lf 1071953478673088538) (lf 2089087) (lf 2089087))) (node (node (lf 10671579279) (lf 900827139937992756) (lf 10671579279) (lf 10671579279)) (node (lf 17114341567) (lf 882803942382665736) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 8191201120230085984264) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 1071965574777389126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (node (lf 11879653541) (lf 1080981567642140758) (lf 11879653541) (lf 11879653541)) (node (lf 1679499) (lf 1112479278249050138) (lf 1679499) (lf 1679499)) (node (lf 62129856897071) (lf 8191237151226128269324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 136349106659448) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 837761899331797032) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 12013928576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 7674539170375017906196) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 963856088607408156) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553096569036) (lf 792710509358055432) (lf 138553096569036) (lf 138553096569036)) (node (lf 70927023808577) (lf 1062934183045595162) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12953313425) (lf 900827140340645946) (lf 12953313425) (lf 12953313425)) (node (lf 12953559217) (lf 738667312688955404) (lf 12953559217) (lf 12953559217)) (node (lf 16040911075) (lf 8781587002582412951560) (lf 16040911075) (lf 16040911075)) (node (lf 3522857) (lf 8781532987974186729532) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 891820486949388356) (lf 1335431)) (node (lf 3557105701) (lf 107215269396544) (lf 3557105701) (lf 3557105701)) (node (lf 1630279) (lf 999876089398845452) (lf 1630279) (lf 1630279)) (node (lf 16711983273) (lf 6936642381429482881036) (lf 16711983273) (lf 16711983273))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 499725) (lf 1080989267981631588) (lf 499725) (lf 499725)) (node (lf 15906480269) (lf 96768030072868) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 792714907807285262) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 1035911486507892760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 1080969473349779520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1071960072789655603) (lf 14295802005) (lf 14295802005)) (node (lf 1693423836756623476) (lf 8191201126827155750932) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1279055281468424212) (lf 1116999921246863400) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389107765) (lf 9372062987713613070400) (lf 8389107765) (lf 8389107765)) (node (lf 1004422578034032798) (lf 6936642379230459625480) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3416479) (lf 7674737337554715590692) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 2751782947) (lf 1026930675532202056) (lf 2751782947) (lf 2751782947)) (node (lf 1477224663142137864) (lf 806225706689396750) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8255299691) (lf 8781343810401557757964) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873598982) (lf 85771571191836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 1144046259834699888) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 135800692932644) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 936845489046421518) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 900805696709787676) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 1144046256412147824) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 1062958375723958342) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 6936714446720102334490) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898681500) (lf 806225706286743560) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 64328745918533) (lf 738665114269679624) (lf 64328745918533) (lf 64328745918533)) (node (lf 3211535) (lf 1062952877964492860) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1035944471856726100) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712329) (lf 846775146168942612) (lf 1712329) (lf 1712329)) (node (lf 139104396091627) (lf 1062946278478807052) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940489) (lf 116557897359444) (lf 9731940489) (lf 9731940489)) (node (lf 106114751733905) (lf 85771571429404) (lf 106114751733905) (lf 106114751733905)) (node (lf 941365585509941392) (lf 122057602613299) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 7674737325460087685134) (lf 1859763) (lf 1859763))) (node (node (lf 1253527) (lf 864777999202385950) (lf 1253527) (lf 1253527)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1071986461069115443) (lf 6376087579) (lf 6376087579)) (node (lf 140203773386943) (lf 8191201130125690634266) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 1026919680415924276) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 1112503466297262088) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (node (lf 3277083) (lf 1071971072335528016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 1144031962425442390) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695883) (lf 135801498451994) (lf 1695883) (lf 1695883)) (node (lf 110620845065368920025317422) (lf 7674737324360576057356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 139647641542782) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 837765197866680366) (lf 1532083) (lf 1532083)) (node (lf 1531287650685304900) (lf 882808893070671932) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549861) (lf 6936714443421567451156) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 837761898996252712) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 1144000075715575836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135026967093543068) (lf 7674476113383164837896) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70926889590897) (lf 936845490522816548) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 12953264273) (lf 1026927929907249210) (lf 12953264273) (lf 12953264273)) (node (lf 581699) (lf 96766419460108) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 8781713103371979554824) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 8707755018878469062716) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 936852085176664124) (lf 155655)) (node (lf 105563720712336) (lf 1135009370007896122) (lf 105563720712336) (lf 105563720712336)) (node (lf 1613893) (lf 1112492471449255948) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 792711609138135052) (lf 15504023721) (lf 15504023721))) (node (node (lf 9740205152083657170948) (lf 3309933) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 385059) (lf 126456924258400) (lf 385059) (lf 385059)) (node (lf 1925259) (lf 891811142845382682) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 8191291194421656813580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 783709907374686232) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 954862086713409588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916741) (lf 1112497972228702268) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 738671711339446292) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 954855489308098600) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 7084387492795500675124) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 6051171642093026263048) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 7231970443788607258660) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8707863109667572662340) (lf 1335443)) (node (lf 125906229436579) (lf 1080969473014235200) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 1062947927746248716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711753897) (lf 8707529812508821061644) (lf 16711753897) (lf 16711753897))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315169293) (lf 1144039662764933220) (lf 7315169293) (lf 7315169293)) (node (lf 5436465167) (lf 882803944261713956) (lf 5436465167) (lf 5436465167)) (node (lf 1657395039200723052) (lf 792718206342217742) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6641530511650192507012) (lf 1134990678310223896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417831) (lf 1080973871396290632) (lf 417831) (lf 417831)) (node (lf 12618104422856248672326) (lf 1112497972765573188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039993) (lf 8707745989688981749780) (lf 2039993) (lf 2039993))) (node (node (lf 1286299) (lf 878304193596047406) (lf 1286299) (lf 1286299)) (node (lf 103916399665309) (lf 1144046255204073568) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 6936669400828223897608) (lf 70925010329681) (lf 70925010329681)) (node (lf 3383707) (lf 8707800041680603316260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 999913475076243536) (lf 11074084997)) (node (lf 6912598055) (lf 1117002668079775816) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 98418103009294) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 7305649320498383061004) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574581174410) (lf 107213659177000) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1071961176731410598) (lf 1144052853146370172) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714383) (lf 107763951239219) (lf 16040714383) (lf 16040714383)) (node (lf 811059) (lf 7231970431693979353102) (lf 811059) (lf 811059))) (node (node (lf 14429642887) (lf 1080949681804935196) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 7379400274593406222360) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 1062963873282097232) (lf 16711852233) (lf 16711852233)) (node (lf 139105067180221) (lf 738675009874329626) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 17044242358287) (lf 1144021519413788718) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 1112479277041090568) (lf 4228341807) (lf 4228341807)) (node (lf 15906676963) (lf 999895883427069960) (lf 15906676963) (lf 15906676963)) (node (lf 3195157) (lf 999906881227702340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 1062930883906732052) (lf 745551) (lf 745551)) (node (lf 1080994218402152652) (lf 7674692288364302270476) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114910844559501) (lf 13087408224) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564880040) (lf 756691608480841758) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839167571) (lf 129754184212588) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 8707863079980758712334) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876937) (lf 107212987695134) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405299277976) (lf 9371756723147742019612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794203) (lf 129750962987116) (lf 1794203) (lf 1794203)) (node (lf 9408965512754617893054) (lf 8707745992987516633114) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592719) (lf 1116999922052169780) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441222253865320508) (lf 806222408020246540) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9003074083391570215076) (lf 7674737322161552801800) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440927) (lf 1071986465498316908) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 8781713131959281877052) (lf 1106053)) (node (lf 811043) (lf 900825487919087680) (lf 811043) (lf 811043)) (node (lf 97926681115941660810297348) (lf 1112496869495832588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999689) (lf 7674485122781442850828) (lf 16711999689) (lf 16711999689))) (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 876579) (lf 136352529055840) (lf 876579) (lf 876579)) (node (lf 15906513101) (lf 1112511164086730778) (lf 15906513101) (lf 15906513101)) (node (lf 140203773255855) (lf 8707863078881247084556) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801122323) (lf 878307490654584856) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 864793392700719162) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745093) (lf 999902483382517820) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 936845489449074708) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 107213658783784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1144013269855109172) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 7305550239107557474312) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926084087873) (lf 8707709969688055742500) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1062957272789778500) (lf 1089541)) (node (lf 810740302977712260) (lf 1135012668542779456) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 1071955127001006092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117019166727536808) (lf 792718206208000012) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 4228243471) (lf 1144040758518464614) (lf 4228243471) (lf 4228243471)) (node (lf 7449862223) (lf 1112503468176310308) (lf 7449862223) (lf 7449862223)) (node (lf 16175194321) (lf 8707556835206096961550) (lf 16175194321) (lf 16175194321))) (node (node (lf 7822230220957683957892) (lf 711654512359882780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1135024763506229334) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 1112518863486812228) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 8191291198819703324692) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861595) (lf 900827139535339566) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 16577331251) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806307) (lf 6936714436824497684488) (lf 6778806307) (lf 6778806307)) (node (lf 3326217) (lf 999889285820432420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 8781713150650979549278) (lf 13221601413)) (node (lf 15503532199) (lf 1144024265844047944) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 1112518859862933518) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 8781388846397831544844) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 107214464483380) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 83572548173848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771784) (lf 108863462883379) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007267) (lf 8707709957593427836942) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 7379508360984463310872) (lf 4362543129) (lf 4362543129)) (node (lf 136353804878024) (lf 1071971072536854608) (lf 136353804878024) (lf 136353804878024)) (node (lf 16980549821) (lf 936845489851727898) (lf 16980549821) (lf 16980549821))) (node (node (lf 52231030431759) (lf 878307492533633076) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575611) (lf 846751500763291656) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 7231970428395444469768) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408153) (lf 936857585956028486) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 117660831187030) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 1071938083161489428) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 846753704350023692) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 126456924602470) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564830864) (lf 1116979578671136798) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14430150867) (lf 130853695840366) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 6051225691885624573972) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 1116979578335592478) (lf 12416393353) (lf 12416393353)) (node (lf 8254873627) (lf 8855301932278463594524) (lf 8254873627) (lf 8254873627)) (node (lf 14698569883) (lf 5460866824533992112136) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841345) (lf 8707800036183045177370) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12953313437) (lf 1144021519816441908) (lf 12953313437) (lf 12953313437)) (node (lf 12953575613) (lf 1112473779751305228) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219110) (lf 891787501600555016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424553) (lf 7674728343549600366652) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8191246189211708604484) (lf 1597573)) (node (lf 2751766563) (lf 963875882702389312) (lf 2751766563) (lf 2751766563)) (node (lf 7822338331541218279556) (lf 1112497969007476748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175112393) (lf 639588121490604044) (lf 16175112393) (lf 16175112393))) (node (node (lf 1155211) (lf 3539313) (lf 1155211) (lf 1155211)) (node (lf 499749) (lf 139651063988320) (lf 499749) (lf 499749)) (node (lf 13758931085) (lf 135800021843994) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 1062926486464200716) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801187861) (lf 107212585041944) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 1116994971833925690) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295802005) (lf 1062952878165819452) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 96766956404756) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025429) (lf 1080956278874701864) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575901) (lf 9371846814931498893376) (lf 4362575901) (lf 4362575901)) (node (lf 105785658228184424395685918) (lf 5682263782215928414216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 1026919682161262724) (lf 963880280748900424) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 98415686975500) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 7674539165976971395084) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014782356905990) (lf 83572548526104) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 1135039056821846128) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 1062939679999754276) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 846773496498847758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 837755301926486044) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 138548129792096) (lf 1466535) (lf 1466535)) (node (lf 122609976631495) (lf 135802840416324) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816731) (lf 8781713109969049321492) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861581) (lf 1026916381881040942) (lf 12684861581) (lf 12684861581)) (node (lf 1135012671898730676) (lf 806221308240166920) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8634112179769926238370) (lf 8191093033839028895752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 891816092124102716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 116561319559252) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 98418103058452) (lf 1646789) (lf 1646789)) (node (lf 7584194661) (lf 891809492638416908) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 107215269789760) (lf 11879456911) (lf 11879456911)) (node (lf 106114751783057) (lf 837755302262030364) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756680) (lf 114361021104179) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056419) (lf 7674728318260832927758) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 783713205909569566) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 136353670561944) (lf 1071978764487606323) (lf 136353670561944) (lf 136353670561944)) (node (lf 70927023726687) (lf 96767359057946) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 954870335466537012) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 891787497708085256) (lf 12819325103) (lf 12819325103)) (node (lf 15906676901) (lf 8707709954294892953608) (lf 15906676901) (lf 15906676901)) (node (lf 3162395) (lf 108863463358534) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 1117010368419266646) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 96767358427162) (lf 1695939) (lf 1695939)) (node (lf 61030076833839) (lf 8707745985290935238668) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 136352529252472) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 963862688898400296) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 11812208759) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8191048004439824875540) (lf 16712114405) (lf 16712114405))) (node (node (lf 50029859676187) (lf 783718703467708456) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221082) (lf 8855401011470265925660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 119860996178076) (lf 6936606350433440595976) (lf 119860996178076) (lf 119860996178076)) (node (lf 70927023743073) (lf 846773497975242788) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10537345169) (lf 954870335869190202) (lf 10537345169) (lf 10537345169)) (node (lf 12953526449) (lf 1112479277309526028) (lf 12953526449) (lf 12953526449)) (node (lf 15504007367) (lf 936823497874341896) (lf 15504007367) (lf 15504007367)) (node (lf 3195179) (lf 882808889648119868) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8191291225207982391364) (lf 1597575)) (node (lf 6778331173) (lf 1026926277485690944) (lf 6778331173) (lf 6778331173)) (node (lf 56630687899719) (lf 999897532962947084) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369576617) (lf 7231790286609372577804) (lf 15369576617) (lf 15369576617))) (node (node (lf 1946263557) (lf 3408249) (lf 1946263557) (lf 1946263557)) (node (lf 892989) (lf 1117018061242564708) (lf 892989) (lf 892989)) (node (lf 1695823) (lf 135801498533924) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 6936642382528994508814) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840616371454885892) (lf 1080947482781679640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002839869819446395028) (lf 1116998270368809024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 103362683437107) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 8707709960891962720276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1279055281468424204) (lf 1134999474403246120) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 68723570810909) (lf 1080973869248675912) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915530088606) (lf 7305577260705321746440) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3449251) (lf 8191246171619522560036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8781713137456840015942) (lf 4630683653)) (node (lf 3154452519) (lf 1026930679290298440) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614661) (lf 1112473779885522958) (lf 114912455614661) (lf 114912455614661)) (node (lf 909419) (lf 693631317019148300) (lf 909419) (lf 909419))) (node (node (lf 113809185431687) (lf 107212853870620) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221903) (lf 1135043454868357240) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 103365904662579) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 999895883829723150) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 900827138327379996) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 1144050654458658936) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 1112518863621029958) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 7231862351899992031258) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 1116988374428614702) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 806229004821676040) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 846773496096194568) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244303) (lf 1071960077219250236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 1333096278779019300) (lf 1080980468130512980) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027399305) (lf 891794094777851924) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639781) (lf 1071953477733564428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97316510998665) (lf 116561319952468) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607913) (lf 1080949682140479516) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855378520966094717072) (lf 122057804611678) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 8707754993589701623822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876937) (lf 900806796221415454) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 7379508363183486566428) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 1071986465699643500) (lf 8255135771) (lf 8255135771)) (node (lf 1148555360443678942) (lf 8707709964190497603610) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12819095695) (lf 1026927929504596020) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 1062947927477813256) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 7674728314962298044424) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326235) (lf 114361021497424) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061028098481635332) (lf 3539303) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416589993) (lf 1144031966183538774) (lf 12416589993) (lf 12416589993)) (node (lf 1794243) (lf 846761396367941658) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567638062) (lf 8191246158425383026700) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 139651064135806) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1080959577745129518) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 882808889044140092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549845) (lf 7231862348601457147924) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404224882845128286226) (lf 864783496760524840) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 9372026939125384740892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138552693850268) (lf 8190984947447971807240) (lf 138552693850268) (lf 138552693850268)) (node (lf 70926889590881) (lf 999895885306118180) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 864778000343957648) (lf 1080966174479351866) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1614019) (lf 135801498337292) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1062924287440945160) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 8781541995173441486908) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 8707863105269526151228) (lf 286727)) (node (lf 105563586494608) (lf 1135014320964337722) (lf 105563586494608) (lf 105563586494608)) (node (lf 55531042054213) (lf 882782497342382092) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 6936615359831718608908) (lf 16712081639) (lf 16712081639))) (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 483375) (lf 131950724382816) (lf 483375) (lf 483375)) (node (lf 8634058124478226382986) (lf 1112497969947000858) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735727) (lf 8707800028486463782924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15944596496403) (lf 810731505138958360) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 98965710962740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 936852088599216188) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 846773496901500948) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 963862688562855976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 864790090944610356) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 792711608869699592) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089889) (lf 7305757420083579682852) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8781650085962545086532) (lf 1597587)) (node (lf 99517145063557) (lf 1080971125838446656) (lf 99517145063557) (lf 99517145063557)) (node (lf 7896134315035445444742) (lf 1062926485860220940) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664420122824) (lf 8781316788803793485836) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7315365901) (lf 1080990363735162982) (lf 7315365901) (lf 7315365901)) (node (lf 6375989319) (lf 1112496871106445348) (lf 6375989319) (lf 6375989319)) (node (lf 16175194349) (lf 6936669404126758780942) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822122132367603810436) (lf 1135014318682636312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 116557897007188) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 936856486645727300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 882786899415564308) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 864786795295408174) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 1144050653250650208) (lf 139100906021045) (lf 139100906021045)) (node (lf 193522637217886) (lf 7674539163777948139528) (lf 193522637217886) (lf 193522637217886)) (node (lf 3178761) (lf 8781587017975575740452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 8781713142954398154832) (lf 13221568645)) (node (lf 11342766243) (lf 1117002671837872200) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 135801498353678) (lf 14027399367) (lf 14027399367)) (node (lf 16040943843) (lf 7674584201973245181964) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 95667176431662) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071953480082833550) (lf 1144052856904466556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 107764153450564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 7305757407988951777294) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 1080971123422527516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 7822122132363240767512) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 1062963869255565392) (lf 14295834777) (lf 14295834777)) (node (lf 16980598973) (lf 846773497304154138) (lf 16980598973) (lf 16980598973))) (node (node (lf 34636696870927) (lf 837768496066019380) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 96766150467592) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 1062946278210371592) (lf 15369789637) (lf 15369789637)) (node (lf 3227925) (lf 1062957276011003972) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 11342766245) (lf 1144030862913814612) (lf 11342766245) (lf 11342766245)) (node (lf 876635) (lf 1112518860265586708) (lf 876635) (lf 876635)) (node (lf 1135039063399416012) (lf 8191201122429109239820) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11879456905) (lf 125353990381668) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026295952) (lf 783713206245113886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107603027) (lf 135805525164140) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 999877191192526862) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 34638710399003) (lf 7084387479601361141788) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070931) (lf 135805524770924) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841401) (lf 8781532969282489057306) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140077751713934) (lf 1135006071473012788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441222253865320504) (lf 639588120886624268) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 129754184286316) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1062952874743267388) (lf 1138821)) (node (lf 11208532131) (lf 900827140743299136) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 891789696731340812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999657) (lf 8190993956846249820172) (lf 16711999657) (lf 16711999657))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181033507) (lf 138547794247776) (lf 7181033507) (lf 7181033507)) (node (lf 14027432077) (lf 1062947928685772826) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017742) (lf 8781650055176219508748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139004497941) (lf 900803497686532120) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 900822189719748666) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007253) (lf 999902479355985980) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 999895884232376340) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 1026913083346157608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 7896071256936496496698) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424664186958) (lf 7674485120582419595272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162371) (lf 8781496945983028166692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1071964472044535876) (lf 872488965)) (node (lf 1026919682362613922) (lf 1135014321366990912) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646665) (lf 1071933685114978316) (lf 1646665) (lf 1646665)) (node (lf 1117024664419893416) (lf 6936669403027247153164) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (node (lf 7449468943) (lf 1144040762276560998) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 1112511164757819428) (lf 6375989263) (lf 6375989263)) (node (lf 16175194289) (lf 792723703900438542) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230220957885309060) (lf 756690508633669660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 1144031962760986710) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 1071964470836232243) (lf 14967038151) (lf 14967038151)) (node (lf 16980599003) (lf 8707800032884510294036) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312397) (lf 963865987097739310) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472861) (lf 12013928567) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 7231862342004387381256) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1062971566440939614) (lf 11074183301)) (node (lf 11745419427) (lf 1144024269602144328) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 738671706172063764) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712165) (lf 738667313292935180) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9731956873) (lf 102264246198330) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783081) (lf 711654512695427100) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 108863665078342) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 8781496933888400261134) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218452) (lf 1144000076588236828) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 6641539521041959993372) (lf 8120705081) (lf 8120705081)) (node (lf 117661972889752) (lf 1071971068510322768) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980484285) (lf 999895884635029530) (lf 16980484285) (lf 16980484285))) (node (node (lf 10551960982613777399830) (lf 900818890849321012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 846775145363636232) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 7305757404690416893960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473689) (lf 999907980739330118) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 1026938372113596502) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 1112519959777230868) (lf 1794253) (lf 1794253)) (node (lf 62129856929895) (lf 7305793435686459179020) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638247921714299016) (lf 131951060148336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 1134993977180651550) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 135805659381870) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 792718206744870932) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 1116999920575774750) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9371810766343270563868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 5682227753418909384712) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808625) (lf 8781587012478017601562) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10671562897) (lf 864793392365174842) (lf 10671562897) (lf 10671562897)) (node (lf 12953575601) (lf 738667308125552652) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 8191291192222633558024) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457321) (lf 8191237177614407335996) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8707755023276515573828) (lf 1138823)) (node (lf 55528088969251) (lf 963877535526600768) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412634141899923931268) (lf 936847138179645452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112361) (lf 6051198665889813790732) (lf 16175112361) (lf 16175112361))) (node (node (lf 1171595) (lf 3359091) (lf 1171595) (lf 1171595)) (node (lf 303117) (lf 1035953267949748324) (lf 303117) (lf 303117)) (node (lf 1941709) (lf 96768029515812) (lf 1941709) (lf 1941709)) (node (lf 9372026984762097385646) (lf 1071933685718958092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122309) (lf 1026904287253135384) (lf 46732801122309) (lf 46732801122309)) (node (lf 6936804533563976614036) (lf 1135009370343440442) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 1062952874139287612) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 7231970434992514236436) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 1080971124227833896) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389140541) (lf 1116998268757999680) (lf 8389140541) (lf 8389140541)) (node (lf 140202699579551) (lf 6051198663690790535176) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326211) (lf 8707745998485074772004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 936857582734803014) (lf 1409392645)) (node (lf 1026919682362613892) (lf 109960491696200) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120437257) (lf 76974404853772) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255283307) (lf 8191048000041778364428) (lf 8255283307) (lf 8255283307))) (node (node (lf 1216014783430647814) (lf 107212585435160) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 1135039060579942512) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730831) (lf 1112518861339328548) (lf 16040730831) (lf 16040730831)) (node (lf 16174948529) (lf 882802293517877262) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838725143) (lf 864776899690758172) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 139647641436256) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 936857586157355078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 1062930884510711828) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286285) (lf 1035923581135798318) (lf 1286285) (lf 1286285)) (node (lf 1135012671898730652) (lf 1112466082901360648) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 936852088397889596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1026937272601968724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 96766956331028) (lf 13490495625) (lf 13490495625)) (node (lf 8389501029) (lf 936845488912203788) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 109960827592776) (lf 14026940559) (lf 14026940559)) (node (lf 132504104607919) (lf 900805697045331996) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178546321) (lf 114361223217232) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056403) (lf 8707745986390446866446) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 878297595452440606) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 6862972507520915324956) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1071978769118249054) (lf 1794139) (lf 1794139)) (node (lf 70927023595583) (lf 7231970438291049119770) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 14966579355) (lf 98965375418420) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 891811141637423112) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 8781496930589865377800) (lf 16443547845) (lf 16443547845)) (node (lf 3195163) (lf 999913478297469008) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524453) (lf 1135024763170685014) (lf 12416524453) (lf 12416524453)) (node (lf 1794255) (lf 98418103107610) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 8781532961585907662860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570256915) (lf 138548129915004) (lf 5570256915) (lf 5570256915)) (node (lf 417811) (lf 92368641196072) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 16577331328) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 8707556838504631844884) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437539397651) (lf 810740301231980584) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 9371909845535072895004) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553096568988) (lf 7231754255613330292744) (lf 138553096568988) (lf 138553096568988)) (node (lf 70927023743041) (lf 882802294994272292) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12953297049) (lf 102263910301754) (lf 12953297049) (lf 12953297049)) (node (lf 869299194305118384) (lf 96766418903052) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007335) (lf 8707863076682223829000) (lf 15504007335) (lf 15504007335)) (node (lf 3244331) (lf 7674737350748855124028) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 8707800059272789360708) (lf 1204363)) (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848834) (lf 999876091076919308) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081609) (lf 7305577262904345001996) (lf 16712081609) (lf 16712081609))) (node (node (lf 147336437276676) (lf 3424633) (lf 147336437276676) (lf 147336437276676)) (node (lf 892941) (lf 1117018065000661092) (lf 892941) (lf 892941)) (node (lf 5436465223) (lf 846766893926080548) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 7674512145478718750734) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 1144019868133081152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 103366106546236) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583224) (lf 8781496937186935144468) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 8389107741) (lf 1144024264971386952) (lf 8389107741) (lf 8389107741)) (node (lf 1144036915530023070) (lf 7674512142180183867400) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3482023) (lf 8707755005684329529380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 1062958372301406278) (lf 4630814725)) (node (lf 6912548903) (lf 1035937878545055816) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 738668407637180430) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 792723703766220812) (lf 1007723) (lf 1007723))) (node (node (lf 6420178585566483398790) (lf 86871083409438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 103366106939452) (lf 13893165199) (lf 13893165199)) (node (lf 974947) (lf 1062946278613024782) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 963856091493089308) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 6198808653873847435288) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 1071965570347876403) (lf 16711868617) (lf 16711868617)) (node (lf 70926889558125) (lf 7305649328194964455450) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12684861589) (lf 1116999921649516590) (lf 12684861589) (lf 12684861589)) (node (lf 4362592315) (lf 1112473779482869768) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426180) (lf 882802293115224072) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260687) (lf 103365905219644) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 10920724715757726105608) (lf 1080980471888609364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399305) (lf 891811142442729492) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091621) (lf 96766419533836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697043081) (lf 117657408987222) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030800529) (lf 1116978479159509020) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080978823360118928) (lf 122057602818142) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007157) (lf 8191291195521168441358) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 954870333990141982) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 7822230220953321111580) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 1112519965682810988) (lf 1827035) (lf 1827035)) (node (lf 1148555360443678910) (lf 8781496940485470027802) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14966579343) (lf 1080962875944468532) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 1112518859460280328) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 8707745983091911983112) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490077) (lf 1062971569662165086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143286557491204) (lf 3178861) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879653513) (lf 125353654517856) (lf 11879653513) (lf 11879653513)) (node (lf 1925315) (lf 846775146571595802) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332299202606) (lf 8707754992490189996044) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 702645114081869848) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 837768496401563700) (lf 1466515) (lf 1466515)) (node (lf 1531287650685304852) (lf 1112496872717058108) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549813) (lf 7674584206371291693076) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 878307491728326696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 70926889590849) (lf 1062946280089419812) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86871888822416) (lf 1080971125435793466) (lf 86871888822416) (lf 86871888822416)) (node (lf 1630403) (lf 846753699786547212) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 5460875833932270125068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 891816088902877244) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ea475c7850ef22924526872b0ebe239e19986dc91bf025c4ed88df11b623ac4738aa7883a101c80c82af1da5276e24184732199246e10e821b13b5245e10e8a1c8be311cc0078023082e00844878917123617c42d5870d05c208c4485821d069609743f487a510e617bc21a84331f29152e11e8021001e0d4403d88d714760b841188a0d043a0f0412e87ed0f3a20741f1837f0726273c18cc2f90631054e4ca823d02a6152c2a28549148201ec48e454b91de120c2398a5d0a96290403d90cd1239152e39187250e2218342a5853f150e2a9c48e8a730e1a04d486787a510a6418c2bf85870b0a25a455c83df0ec5433e1a887cb0fd2053c12e81050226084c4ef831d85f20c720a9c1530a92120c23988ef219b07d42ba4153932a08f448e835104c21fbc3cf87cf11de05440a9813514ba14ec5394d8f812e37cc1578d8e82a705440a98133022225a40f58944a1930d4409a8ab584c21fbc3cf87cf02a10e9616483a51569431e29e857494a3235c2f8c07b116910ee24184730af10e962f886b1074a184c8634439887210ec528841d152e101c52d4a5194de101c52850c7801e00841188685812a1a121d2c5f10d6202541d286858d0a405614b82991cb50e964de80990042003c11682f9074a0a1c5008375213e417c1e68abd15821db451443a5937a431c4a483a52029431e17c89bd0322431c8648a2907424052864cabd01320f843b683b71582418639b9060a18f26f41d39015850e2802342c0950c133dfc14f8e3e8be3025c04a8017001e17c4304860711e603bc861808e8be317c404b8095002e003c34290cd08f611cc0118017001e022447988eb0c26187c20b88e70852235c6e0841d11be14ec46d84071b7d1a1623d84730046005c00790c311e6184c30f85430a92105c21490c68be311ec2398097012a008c00b800f00f203bc47988c30c26181c30f841711ce23ac21488d700f622d42a1854911be236c20e84071f810b2604b8095059219b42f88ab50d0a1a1c35690c900f203bc461901511e622d430f807b11ad405604b809500f203bc47588fb090611ec2398023002e003c867842911e6184c2a18549082e166446b88e711be236c4718585083a101c80a50cf812e025403c80ef0c3e23ca864d0c9219e430c47950cf812e025400b800f11e6433607790cb88c2023a864c097012a005c00786130c3e432404780ef1186239c475870d012a025c077823f20a221cc3d287e921960d4445a50cb843a097a864c01708f610a4239800f0046105c2a185492186431e04688d71bb7239c47588df11b6101c20e8ddaa187025c04a816901dd2ad600b800f156a430c862c169011d430e23d8473012e025447784d901dd2ad604b809508c22ad2860c873115e1f2a55ac45b01de23ba2f8c2c90cda120c23d82bb0d5e265455887110be24304520807b123a23bc2a182d5150e28943bc878503de2ae455a859b0e561d82860c60d0c32152c5538a99123a42fe386823f06a2414443987a50fd242f610e825c8be31abc4ca866d0be2290430686190a962a9c54c891d0e1a08fc1a8905104c242be43988af0fd117c638886af132a0aec336848508f642bc301868f154e1c3411f88ef05aa28941a582610fd21fbc3d2879f10e61f3c2f8841d14e6150c543891d0f0a2ad40a8872b02661d842cb8968a15f10bc357862b0d1642ba85cc779144942be55c8a870ef242ba85ac29f1bbd0b2604b82c721720b2438a8255059a0f3c85a82d90c0e23ca85cc097058e42e416c88f32177187c46b50b9812e42e416350af944a0b5447742c9812e0b1c16490af21732ac438888ef05aa42d651290b5150d42de4578852a16b1e143bc8ab5157242ce1ee90b18e561d7a857c2d90c2623ca164c42f0c5618b416c82d711d6003c0108231085e005c04682c9118542b604a90ab052e42a2855cd7b1aee10c46bc50a9812a429e6b8829f1b6d0b2611f870d08e610bc0078023082e239c469834b043a09743f482c90b561e9446f8873083a17ba164c53b0a86236c45a840700f636ba163c2c706720b22851c1610366081a08dd0a3023542961078256a14720a43e4c88b0f9142862b281888da707540e8818d05f60ddc3698342862f0be418b509f85f61cc41bd481b85f60dd21f3c3c107ce0c9c839881aa13b06cc28d8574a13706dc02680a4a1333b5c14f8e08a12f0f4c3b044e38096138a84ac1af012a012405250938a5e109a848c0950936012c05348839106209e44d8826a11f126402481bd01494236450880888530ffc214508b812a013424a80a6a1132b04545877914510d8e1af83630409421e04b80c289c7025427147998f3220d2842c3f90b7a102a3fcc3f90b7a00fc20547958f2a1fe2841c641090d42060ae8124a0ff1ad426f47f591561fd283ec56b090d41ee25b86ad09b941e63588664a0ef149c363885520eb22b444c482f915220ba839c8af100941c6138808ca0df17e4214506d80c602da835c7af20d322a43dc415982b20d0a833c8a90fa941963eb88ab0f75138e24780a689c3138423584e290cf21a4433506389ca149a126c715049a0d0a830c3d906f9417e1ec873706f141761e183e6a0b71c4c345905984aa17fa09dc5370276155282bc5ab0b8141561a282f104420e4c183505384fa09ac1a150518b5617b238dc7090e35) (ReplayFast.packedGroup 6 0x1fb2301c8af10e5132e0a78439864e41cc3e5415382a610e44cc84cb1242180c46149218e22150c4c5878d0f0225f44ce88f787a61cac4c087608c071a6c26583a50e461c942428473012e025451480ef13161e343c0897d133a0f4c16a83f30e5624843a886030cc9132e4d08775131510e60a98439099623da4e1cac10eea2a2a47bc8f7137a2a4c3bb8a18937b1e343ba8a3091ef23dc0fd87d091ef026451488f70fa20b541f783f3103626dc3ba89b1050e27da4dbc9c3050e282247bc097012a03bc3e8c8fb0eea238a265c43902a6120c2398097012a1f441e989b71452132c4de80ef11e6238c39285450f020fdc47b83af0ae926f626589b70fa20f4c0a98099139e0fcc40d8a0111e60b5414389bc939f1a6c392860d0a8a14fc1e9848308f6007c00b8921136a07b42cd814712e926d624184730ae92486389848508f6008400b869304ae1d8c3af85310db20d0a46bc3511569132e4db8a290fa20f4c21c81531242132c46b809907e6206c4fb88e305aa249614389b091af025c04a80ef11c5132e3928a2907a602643c084cb0e6e1cac4928a49136a281403d8a351b4e0da41f98dd089971e043928a2907a61c4c34d848508f6025c04a87610ebe273c3498a3b0996235c16a80ee9477121423d869b0d2628ec51a82b70a620d0a51ac097012a008400783f701de22d447b88d7075a01ec465822d043636ca298c01f002e14c451a4a3b812e0cd45ec82c305aa29424e7c71307a61d843af87230e4a008400786030be617ec52282f90466273c48d8caa939f0be434d848508e61a8c2658a3b139e087c3328cb2948b007c00b86dd068614a451ac1db028d248651487130d362a2c2a989210aaa18bc3188a450f021c0427685af099601ec55e8bd90e561b72514c017001e432a4dbc7d103f60f4c389815311e6150c4c087610e56238c3c088f6936b1e042658a48935f29ac541841d146d2606241847b03e2166a487c70306391f4648787d092eb1c4c1ee87610ec61b6415b8342921f005c007890588c243123e8c1530a9610e434d890f05ca1f44395871307ba1d7c3b0868b056e2414392848308f611cc011800f12ea26043c68913130e166c29f853b0a5e14c451b8415068601ec5ec8bd3135710c45eb49879226008400f800f03b607ac1a1894105f20bec1ca822d13ae04941d9821b021e3bea4c0c7230e4a1a6c242848308e6008c010801f001e286448589810c32151429f82310cca16d450e891709e6195465986dc9303288423d801708522834265807b17b237941a1841d0a6228524bac48308f607bc2a1859a921f025c04a80ef120b234c3c688e28fa31f443c6878114591f4650c8783151d152e514878d151510e60a9869b074b11ec23982c988b613620a9c47b08e60e940a9845b0d6e13620a9c3a50592121423d843902a61abc55886930c1a180c2a547a18f421f422a5ca9908e6003c5208995090a008400b82e705ca1994118821d03f624740478980887311ec00b89bd12ea26e435986130c0e187c21489b7118e0b8421c834b134d10e64da85ab12ea08fc38689ab08e6003c01184170042005c118821d04ba1fa43d288730bde10744d78543011e241403d90ac82a70e9404c815313322ac411e8439148a185454e88f305c228a410e834b078209743f6879d103a0f8c1bf839707062af484f8a008a4b165c0f344398d66266423d8017001e10bc21c8405121e180421489870a96023411e82e114520d2c1e082610fda1e7440e852493270bec830452594522a2c3c28779157a1bec29283e2930f025c21b84331db60abc81a490f887210bc35989990042005c007862d153a1c542038a6111e60b84118821d121e023c490898180f642a2487ca29090611ec29e8a8b21121e1455e872b0eba1d7c1ef859a887310bc35984730046003c21c88eb8a1a105246fc2fb0e261cdc36e4439812a10e41578e7710a70a7c8154439812e025484c4153874a11ec23980970046005c00781530d66184c303861f082e10a421c8993131e260442985430a92261c553898490a7260404a8017001e023c2a5879f106e10cc73d829f206520de04a8e71053e407a3cfc095086e10d473785f1853e405a2a5cd8f106e10c44294439802e11ec1d281530c3e181c2148473001e008c3098417047a152c21c808f1b1e20dc4298431121e0d4413087ef0f3e1f3c2f8853b02a204d451a45f18a96003c00b861f0872023c6c784730046184c20b883708f6181c214885308621c8c04b854f146e17c42d285291bf20abc6c84853812e36341578dea906f025c6c582af1bc114961bf8099213e1d443958383141110e62a5823d002e11ec30f8607085211cc00780230c26105c35987230906007c2a1854909e617c446f88eb069609843f487eb0fda1fc43d2879b0f3a1e844298873109e207441b843914b62a5c52b8a6f14fe1c34272841d0b4a149252dca7714b629c4376840709ca13ea53bc3c10e1a16ac82885ef0cee10745358a7b0f0a29dc1f1872b06fe1d42475c0971442287450a8aa71421237e00b847b085211cc0078023082e0b840468dda8be3008c24280210c0e184c2da861f0e2223aa2a5c23d002e11ec30f86070852008c24280210c2616d4239800f082e1c8c39287110906007c2a585f10a86152427988df11d728dc4758a0d05c2)) (q (ReplayFast.packedGroup 6 0x23ee311855491af242c84443858ae20e1244fc8d70f0e1dc455c43c38786286444f8a92878726f485c8ab8877b025c04a827904e603bc47188fb0eea23ba1c2c6fd0132427c0a9848508e600840078385077a1cac3a889cf0e3228044f189490716236c32f83c31539236e558854b06be207e1e983f705b623ca38cc6210c3619921dec153090611ec00f800f077a42242a285490a7604942cc86210c1e207c38c8a19113f1ddc54343bd82a6120c23d8023002e273c1de85450a9214ec21385990c42183c40f871913ee275c4a08913135e0e2c0878f18903f11ec00b8023084e28244f5894f14f629344948aad0716043c20e8f188e331dd448e8a7313be25144fe810f0b0a0e2c78d43bd86be120c23d8099151628044f1894915820e2c3ba8ab105ba0fdc1e8896d0b3e16240b98f5a870b273c0a986fd0e320d7c04c909f077a1cac1c289f715261dbc54382dd07ee0f3c492438586be1e1c3b88ab905ba0e141fb43bd8dfa1c643a8889f11b60ef44eb877113d50ef604c909f0042003c40f87870ee22ae4504865f071608d41de8aa2903f026484f8021001e27dc549838b0ede207a44fc15306be121423d84730e260f4c3af83f7059e1aac34986050cc91c664e7871913ae1e2c4e5471992161cac3a88099213e0084007871913ee250450c83810f12207e543865f046a0ef453f47198132427c010800f0f0e1e2c512893714ae197c50e83c3846a0ef61108aa6870b0f3c4db4153930a1c640a9870902d6058440f890b077a262c50c83530f122a1c49083850d7a1b7c37286e712b6294c4eb81ef0a7a0c744b18a6b04260f0c09b879d84ba0c9c83987e8870b0d4c38480990e3e227c471879d03ea07bc40e894112c60f0c1f1837f070a427c4fb497d8dfe0c724adc3bd11c5248604b8239047e08f4541892113610ef60a9881f0f16234c0a9878b103e1c644c2890b077a14f44ed43bd92fa0d4c39587130e12120c23d8a1511a607d40f7893712b6166c2c381370ec20ef41ec83dd13de269c1798173047a261e0e78327211a1f92485c9c71215207e38c81fb130a054c4c3881f131f238c3b888fa930f1c640fb848308e6431a4c2c15314521c642418473123707dc2bc484f87b2246a184c2f106111e6e3cd884e92f71c4c395875c909f213c27f4977915a213a499c2f9075a0d5c37f831a92431a0c1ee82cc8fdf224c3f7491b8132245e17d873706f9242e518878b15252426450889e920f0e4c51d490387be14a42cd48db92821dc44a748d7950e1dbc5494719890611cc46b85750366054c38c88d70aa211cc241857511b61dc448189c691b7026423984830ae6248484f85750e12236c4c58a53152627dc1a986e50a4a258c1e3890714320e0c1f1881d0f3a227c38f490788e6120c2ba890383f2238a46dc099213e008400787870f16240c365872b134224a45188a0914de07e4116891b13d60e2446d49038132427c010800f120e1d244818a250cbe08c4485831f85f20c7a481c099213e00840078a6f03f208b4481890912f625dc4ca89850712197c0898987131d24265378099213e246c46d88cb0712233a46dcefb11b6044c46549078132427c3a886ff0df6242c0fc89331207240c4838917121124ce010800f045a24cc4bd8977130a263c1c48113130f088477d49339196233c48bc3891475242e010800f045a28444be890b13de272c48b811307123bea46bc1530e32025c04a85110a1e24cc0dc8a510e8e1d3c4ce8201040e271c4c387870f1625f44858a2514621c4c1ef85250ebe154c50a868309ae04d4510823f11ae01e435780ee930f054c4e387190042005c4c58a1915261e2438983df0ec22a1c3af86830d0e095c4c38365061a1abc34249c78ee21dcc50c499d8042003c1d683f3045a1a124ccc687058d24ce010800f14ee29bc1168a4913322a3c3c3877d0ee2271c4ce8977132a26842b889330e5624bc3a88aa70cbe08844c749c78042003c11689c7123624cc7ba49c793ce29124ccc09905f62662499c0990ae2427c52b89c71265279e04c89e7158a0e241e9881b1409292653b8a6f01320fbc40d8a8f0f0e1df43b88a611492279c522838914092986010800f14de08b404a857114c2240c497897b12ee0e3c0878aa7052e386a530c021001e29bc1168a9712362a9c1cc89c7871e271a48dc21b1236277c53089ea956b1cac3a84aa78132025477d8f3b0326390254bc94505c222e2547c021001e08b44c5891313ee275c10d83891df629140878571128129de04c8a290ae2427c1008a8f143229dc3c48773150e2a4c389872b07be1d44355875e951f1e1c3b8878b14622894389872b07be1d44353875e94ef026404a8a19128227dc1c18f071e8e064c7284a718fde224c4514a6f85f20d5c18d4a618e56296e32f875094af0e641c4893494a30dfc24184730af228a452483ab148929264c5877d1339291651d89d70efa279a51dc3530e120bc4373821b146b1c7c1838a2d8ffe2272514ca29151e1dfc50c4a298efa1e2c51649cf803e003c47bc5110259207e38988f68a4b0f7c29247a38f46207a4ccc3cd06e9149604c80970286149242cc85910f3224c43c48979186053a3d2c7a5112e1b1a490c48308e624824c0c751124306e42ba48c38f9a1ffe45687fe90e71cdc3b048058f4a201419347ed9142) (ReplayFast.packedGroup 6 0x22fa21ec7bb07cf22ac41241e9916202647aa80971d8607247f181c3012a397c241847308f6235c45c859f0b36213c46783691f7e06c478a8037013e1edc3d788191152210c3dc81e9118e204426f8fdd094a41b444f41e9816207a2148c74f0af107a60bd8290810f017c04b8ec3012a397c4598955055e3fa40f4842f087a3f2c01c83e701d2021c2268fdd1faa129403180b50f7622ac3d88825013e064448e43e7885e025c7618485012a11ec0778dcb09ae11141f3443d812e3b0c4aa82af1fd222cc22b842f012e3b0c242809508f603bc6e584d7087a0f9e02b86931faa179c25588ee83d3017c4ae81e91fba1f541f38fca8fab008c00b847b086241bc7ea43e788e6008c00788ea83d311cc23d80618d5a136202fc06111ae070c04b8ec319ea02647aa80951cbe33c445c81e903da234c45a834d07ce372c4948457089a3f2c7ea803900c6017a1f3c061117207a445a81ed11a60d3446b81c3012e3b0c67a80991eaa025472f8cf1005e015c02fc05f11521ebc04f405f8f721f5402f80b308ca0aac0bf80f507cd23ce83387ae8a4b149404f48b99172235e04c8f55012a397c24184730322064c78a88358a2215d2292c40908771edc40c882c80c302647aa80951cbe003c00f80610322064c78a81ef0a22049a030c1c3012e3b0c67a8cf103e607ac0f788ff126e0d3441a88ab0f76017c25884a51fd23f7421d88d712621494155893f026a0f9a02fc0b50172018402f83e6906b025472f848308e61ec404f8039006e3f2c84e8f14887707bc0f5843b0386025c76184850046003c00b847b05520f6c161823904aa09244798dcb01d2023c7ee842f094a02e43dd87b90f8622ac4548819104a211441a84d10d361a3c292842d1faa0fec0318421123a23fc864892e923b02647aa80951cbe120c239800f003e064c78a909d024e3f2c27a8039081123ce04b8ec301323d5404a8e5f090611cc007801f005e015c05987bb11561ec4412809f032e064c7df8f15213a049c092874f1f9613d41898fe707f2103c2de8f8291df108c05a88e79066226c3de48d7890a11ec3568694913f14bc7ea4291852211a221dc1eb0875225e42e88a9108920de14f8fe6903f41ac05a4811812e2662400c8a110011e7e08983088e4322bc40846858e121c822a5c3a7213d0fae00f800f02c2049a1e1c3cf07d50e962e286dc870b28b418442d1912e0c22010c8d7070a0f0c00b847b02a6235c1c2854b0e221bcc312860f0852008c24280210c3616d4239800f082e0e9404b881f0d260f7412482c304e609fc168866511de1a14506878d146d1a16856879f106e1a1421982991f350e1646b8153070a186c4798ab111ce227a479c153070a186c46b88e7113e270a473c48508f6025c38983d3216225041f5c249059e0b0a1c2c385075a0ebc1d188d702a600840078235074a0fac4ef89fd15320884477894513be026400f800f05b6430c092891d03e6043c4b481731dd90fae46b838508e61214332800f075a008411a83af07460dfc04c83eb11ce28044a489e3153a088432a8f4302e623cc4b648e78f0e27dc4eb8a7f05e61b9c4734685812a3a1c14b8fa487d7054c1c288d708e61214332800f075a008411a83eb0d0924a600b800f0fa305a404543eb88f6183c388848507d60b3c16d869321621f4246dc2f10dce236a492c52f0b3524860b482009207140c36e48f383e623ca46bc3850e9a235a473c22111b71c241a48a3491af008c242802102a6185c30585b50c42236c198835f06b2239c46b48db82a6188c31088db0e261c5c46b855303f6249246dc01708f6054c311860b0852185c31083850906008400788db1206235c16e823512420a0c19f892503f607cc2aa85530b3e13b429b4925931e23ca490c2dd0c46182c136848508f6025c00b800f07da05a4161808b0d3203a43a786b89207236c01184850042054c30b860b0b6a239e481881f8e561d7c40f88e69207054c30b86af0d4e008400782350d09236e01184850042054c30b860b0b6a18841c2848308e60be41d683b111ae1cac36e85030ae9207e395848308f625ec481875e870b054c1c282f906b21bfc18d848308e614441dec1b30ae90e1604c909f02a6121423d84730046003c1c2881f0de61894310861b082a136449083bd11b6277c4fe8a5d14822a64203838904423e12490c6f30e561c643a848fb87ba1a4a46dc00f08e6008c20a8099213e12140108665046a1d44494872b0eea2a8c5268a0913d6299c1c48655080e3fc240fc15311f6152c1af892111b62a2c3ba881f1581236e49088fb0042003c4a7823511b5248647d8021001e236c4ad82348a97152c5438ab10f1628922a5c54b12421e1c50c48db91f6026484f8153124a256c4a78a8b0eea236c560494f82a6121423d889f12421e1c389872b129e28624adc153090a11ec5438ab10f16227c51287130e56253e1af83d30ebe0fdc16789418c0a1a4a492c929124a1e1c3c58941144a0d7c1fb83d3113d249623984850cca28044f18a9d124a2ac24a0c92912421e1c4fe8a25059e0a1c4dc492988e6121433289f713ae2a1c53f892584420e2432a8f8c92431e243c58a8692171bec52d48fb870a120c23985751216054c489838511f607d447988e30f16234a489c35f07a60b741fb490b870a054c46b89b503ee))) (q (q (ReplayFast.packedGroup 6 0x20643fd47dd90321f723e1c8190f8520e64558838801722ac005485b90d2216a3efc8690fbd2176449886e908322b444c483f915a21b2409c8ad10251f8645787e08f27226c3c94833913620ca405c8a910151e3e454878e907b22a442e4469907e11a241dc83d08d120e641d8468901b2104234480b907211a2193c80d064d20264058326900f20241934791900e0c9a005c79100151e5e3cb800a8f271e4c005478f8f1e002a83ac1a1014a11bc0c4506d895641b2839c047082d41be38990b08a63056c29850618e26425a82fc0992141062e04c818a830f02640c3418d813206320c7c099031d10b61ff842c884b0ffc21240bf812e02fa063c097018d1d76389875c86fb0bec1be437b85f60dea3b2c7130ec91d7e389875e831302640c444f3880213ca054c095015102ae04a80aa81470254051441587fa10523b1c7130ec5040e17f810286370be418d50598e2a41622ffc7150bfd4156377905488570ffc215442787fe109a2dac4030b69104e1fe841288330ff420c441787fa105a062c0970189030604b80c0814f025405340a5812a029229bc7170a6d3b6e1fe8eda857f131415f48c787fa231a4efc4b913bd222e04a908e911313d42ba485f9112222c42f503b8686057c1888124a0030f9c3d44ac587f22b142044eed8aca25a276dc053092214642f184189da712f42434a498ac629226fcc3ff087e231a4b4c49112d137ae2af8de1897624926c7cfb71b1e40024a7c097129d030e06a80972146058428883f503fe22fc03782b50186376e23584770ae9369e15a90a49b23035404b81d32142080c00c80ff07de0fd405f888d856a0d0a430c8611119363e4d8829f1cc936362e385d70db9362e1fe850d08312f5e3aa867c97a7130c2af88ee8f33002c21087990f2d2b16088807e94f7057453d4ac187ea2a5a55ec0e714af118452b4ab9809e08c2558c06307f61ea43dd883100fe020405a80b7084204d41e5823d151d2ab63d487bb00fe02d4553c149038607fa54bc067152d2a8e1f782bb05d52a761fd842100fe147c0a4850d0a9d26c604a80e1093226c254cc0db14e52a5e034834294f729ec093493f812a038424c893e952718d433e4a8f925a01fc545c3510f392a0e248809501c2426a53fc4c10abe166a53dc019011129de857825c94e7025424c81b700820292533c4310072299c2684a6b805e29aa3d6c8190f5929ae52e8a67908e29863d8809e94bb10d42684a5b8b4a134a52bc169012709fc048c091001a024a529c6fb0ea129461fe84910a1a014c20a4a4d80ba24b2363c3270d8e41d4403423784ee0d0a117c237002608ba15fc09700de0afc0614a498ac21b724dec9bd094e12a48214a4585020d0a407c3271042203a3ebc8ab0fad04ae012812a94831bcc3a84a37808a09e411b48eb87fa124422c804711d528d61fe848908291ec645587b0946310042434a2d87fa014c20b4a2985f6417a512ca1b14661dc45154a218abe15d24a7c1d3129d1cd639a8760942b117c27049c788b626d22d1c09701ae077c062848b0abe271c26f859f0b4628548594a1d80ca010c0444a19934215e21bcc2fb07ae0de250ac0c50d0e167a508c2fb06f128362ed82329413157c41a4877914221da502c4ed0db9226644c86c693c7006c11847e790d21f9a4e3c48b0abe278c2b947c589ea15ea042c491138d020e45587c48003021400080829403116c27049fd88a226d24e3c3fd138e15ca4fbc5190a12270a4e3c5190a12271a4f7c11d0f8f226c3e349eb81e606024f3c86510af228442b49e38abe077c06b859b0a7226d21bbc2fb06ed277e04b806501a603024edc499139f02540db80c90151272e2af8578938f121c4e1c6490c8e1b724dec9b9206a12b481849b98946128481d49b7812a26c24dac48b09b5138e07184e2936306dc05449af804e121a3adc75b0b3d26562458994934f124484e49a18e620dda4cec4871333100c36e499588ba136a4c7c35f07ed07a623281e893170574045498589161ab426f496d819a138a3dbc8190f6d25a62868574928b025c4a249638abe167a4aec499036e157c2cf85750af21d644adc6fd0ea125661fe8495009a176c20b49558132253e07d90a09293025c03280cf0181251606480c1001a250624c8097019224fe0db80a48b471c5c38985a2926f1c5c3898598926b11c423585f90d5e1a4a498c1b9040d24be0c981e8925b00bc040492981e2049a3edc88b0fb5247617f82fd005523fe2fc8441085123be0ef859a8a4b00e429248d78502058c04748c780a2124428d8414917f07640ee8342910b08fc82845a190c222122cec5a108ee167245cc4790902166a439c71307b221ca3b0c7130ec10dd617d8374916b01fc3dcc7b911521e9a459c32f0656079a458c5fb04ad210e4218468913f0f9c4234881899e213e3db881910990dd61eb8374904b116c26d47ab91361eaa408c8ab11011f56310855286df0bcc0b9836e89af0bcc1b740878ab607240bf405f812a397c02f81b905363efa02fc48301323d5404a8e5f08e615e402f819708ad017e241805f08f602647aa80971d86021c0e48fe308e6167c2bc884f012a397c49a836908ad07a6079817e810f021c02f88d7037224b2043c1e9010e017c04c8f5519e63efc1b4895907aa0dd222bcfbf0e9e20da0f4c1e900be) (ReplayFast.packedGroup 6 0x3ec0c6518d8abe15ca8c5c7a90f6242ba8c4c415082e171c2825187844a00aa8c2c55b02fd460e8aa848690a321744284a77847e29dc442485589ca149c27f897710a9460637c8725063145fe104878ea2fb145420a517b900a1fa41304ed387fe3b4a8bcc075068507a60f480b4a2ef03ec8bac04322e714440b28126a2e30f5c1bb516f8d6619928b6c403227d42c629484f2a0d702d4835809ea0fb125c3a4851d0af53ede320809920f9363e1eb886c929f015c03f443b8876027a363c4bd129d0db61b5836d0d8d024e0498d8f2162459c7db516b893645a602580aa9da719047695167893604be07080a8812704bc0b48092a2cb17f421546d38da6417a049c12f22ca024c7db5073892641ca049c0e701254596230812ea1db011487651638d661754314822f0df20c6a8b0c4af039202e28afc3cf07ed45760ef84c31291456e06784c5057e22fc4a451598ab624ba8abc51f0bce10b2854c4c5215110ee21d840aa2ab19148a9c6430db9454609281270e0a0c628a7c0f30326021a8a6c4230552179c34951498f6e210a8a3ca490dba19142435145812e1314899c6a70c824512879c5b70815427631e88389fef09640404e6589263fda097ce65025e43ca683c641097a1a9c84e4251895e44ca097c251025e341a684d1490db9341e6848d071b1e451c7db514b842245262fa85b4a28f175424b86b304e643d43358631045e120432286430e920d7436e831b0a0614ac07e84f2a1ff00941184ff78bc228b2128ce65025e3edc6c790f30d66125c2ea827321ea443c335862b0c6208bc32187490bfe0d741288ab995720c6a764c42311af239c836412f8896235a094c12f002204a22eec071097e035447f9087056a22fc1fa816b040d172e24b85df0b9a3fda208c4930b9617742088a490af6197424348d79cca235c87f8ec885d7035484b82bd057e07740ec88bf20a60fd417551458baa426489f514380ba00bc3d787b3105e1eac4138423149a102c20491418b5608fc2f686ed10ea20fc2e0513f892e198489ec74914631d0c5248a310db93fb67f687aea27709cc89cc04f0462009409350ffa1fe3eda89bc5e7084543fe6848d071b1e42c406a80c3220643ca801c4970ba217147fbca490af215d43a189029fdb18f440548d79fee10bc73284551fda0a5c46b4f898f761ef46e8c3e70f5643e246bcd8f1f12235c15790ff2005235e2558dd100ba00bc6c7864d211a235c3dd87bd07ce1eac419840b081201fc5268421084616ac3768135022244d61a885c1029e1f4c4385133839202d2898c7af20d24462888c053222144be035844f0fa109a61348088a0e7174c83950e18ba64382896c441082d44ae2a8860d0a9d44a602985e10831449e4048884a24b421c0f580c6a2470f6439b8764874b17441d2512187ba1d7a88fc44b1135447632086a72237125c33251198962424a88bc46b222b11e4332480990f22022889c0c100da0d0a888c4930bc2362a887c6410d561992886c0db014d442e3ed8468a2130fe402e84330f2e20b420450b1836e42c2883c6410d4e1992858d0b121e63992858cfb721623b2406a8d8f0366440a882c55b10861f740bf5103892e1acc13985d50cd60bb4117874914dd440634d8664a1e343c4289c6450c86141628285130db942c673290b1052e3e246c790ff8c823edc87ec49721e942c673290b121e505660b38158a1f710bc3e850f9807210cc52690f7843a102a858d003032242c480184b1015a06446c782af1f6e235c13880450d66175417382ed04620fbc10782cca1eb1acc2ea8664a16312c41578fb701ce235e6e888d7216143ce14b8f88a1e3124c35985d30cc943be02580a2a1db09e404450eb8f2e20b20a0c499136d04f609e8141005543a683480b4a1cf1f6c3df80b4a1cb06dc871c499009a02aa870c04d0932362a86fc019011543762fc8424a0fb130483e50db855202da86cc52f0849435e3dd80b6a1ab156c07990d38c7208243cb8842a1a318e441c50cfa002102a4aec4c112b943360b48090a133084484c50cb88c21552864c84110e9431e0cf90b2a187083c0155051833e41422f1c5cf0bc61b7281dc04f207542e602290b8a177179c3a98678a17309c404450b381f60622560c3ef158142c66e890af805e027a856c49100a2146c20c50a981aa0af484350a1897a42762fc8692a137015c05a415f82aa057c1a150998b9217cc2da509781aa0af426280c4a127015c847c2af016d423602b80b6a113162c4055063897e01c4063505181f6049a547c279011d29ae2cf8a5d8e6e0f641bb4a198392021c00280b4937b009409249b98abe13042cf49a1889610a24a7c5f9085109ee038881884d309a413d834291ff12fc03880c091af015c3d79069016d22be0178a8e915b0bec50c46d381321b4a09dc717027522ae24f8a6a9153127c52e48a18086235a3adc4c10eb522163868884913712ec84948998e1a41422f7c70d0bdd17b638685ec88130fe4204440d87f21032207c3f9081d102e1fc840a8a4f1c3c29348938e1e418a38ec7090e391c7e384871e883f0fec20f442387f6108a182c2f106090c1e178830686170bc4185442187f61082437c19f129d21b617d89a090d326f4410c49f1371206625e88fe8fe720843f947d390421f4a403c8a1100d1e5e40c87968ff7)) (q (ReplayFast.packedGroup 6 0x13d4205805d07f2133c454869b234a22448b6920b23e61e9c834882f226e4802905d1f71e3945b61fc916d213948068fb8d191a2a40340db82eb0aea3b3423b8481241947ce376807f01020d44084800b041b0824105c20d041624a2448c05d0f5220c403f80810846108409a88910d4247dc8074891910a21ec301885b1122224c2d286a4a34b22a401a840909ea102c1fc8639210a1a7c53b883922db155c89ac1b70ae929de02e87a9106201fc040842306a229da78cc64122da121a682d0c911092ffe3f78802958b4694859492984ba482c2e044f9a3be2ffc7da8e51085e0a7c02e803507f224a47838ac51152483c34d8fbb00ba330c65f8035085e1ea44188a4d00fe108c12c814d0bce13e40c88193200648047a34bffa3be10bc5ff8e63226a341478c516381aa077c1024d0582c2340c682803503661444061857d025215d476386ff0aca157c2b080571eb23fe40e480b50f760f9c14f840b1ff616dc8f951359a06341401a9135108e2b143d88057013e3b1c0c881931b223d6289ac3f91a06341401a84d10d36458c7fe82eb1d8e015c89a920f87ce484420451638d423ffa89ac7a909a2133c6818d05006a020412c91351ff63ffc0a986a10b4a3ff47fc84c122660a5c7c351358d463ffa602c6af05d52ffe2178c0517fd43060d980c2980b1444082805d006a0fe44948c05180206cc06185751c0e155c2b2855f1c5e399c0e480b50f761ef41f3909d0f5620cc205807f0102108c210813506a2053c86088849253041402e803507f20a7c8b187b107ce027c205840903220a5c2db86ed12522114424882f0f56108c210807f010216ac09a91349253144402e88a90d3615d424085570cca20e47c6828d02c2013c494800aa2c700d48b15209834a36425ffc035085e2ffc70d829f1e3a1acc8b192078f620f9c903809ea3db1204332516380ba1ea441891ec97ff017401a83f924122ffc423884510922b141f3882f0f5639a42058409084601fc04086b30b6e179c08482590c52002c392820922c639025ffd20900ba00d41fc920f07ce102c20486ed09ea13dc9088bff1c5e300e0d285650ae92ffe7348c0317fe16dc079800b041208342e0910f10d639ac3d2855d2139484627a87b1013e0644088810b0aea01fc00585570f560a3441d520f9152133c02e803507f21ea43dd883100fe02042118421029a052c11f85e7241e13e4088810708124424411820904ba1fa414690b7101613ac2c08526a41f39a47368c01180a1a6c35085a51cd6399c17586410982381c906c693055241b227cc23f07f2027c29287b309f2209c14b840b04ba415c905c83f0fd5482602e803507f218e49048847108a212456283e7107220bc3d58bff1806421420584090aae108c03f80810b7216ec27a84f7029a08fc2ba825d034a1fa4717855d0f49482645486a3053e39b2903c40b081206442db84f5240b1994901c4810ae9480631485650a8a15d28ffc65508152b1601a884710921ec41f387ab158a027a8fed1e5099d47de0db916699f333e422a91031f65056e0b5815b0685440e07089b699ff43a43d34cf9a20633fc67c91f708aa39828fdc19f03ae42ca8fbc09323be10bc22a91f6a3f303540e981fea3ef05847d9802f020a47dc04f8191053e0a5c7f88f850a2244ee2ea913aa3ef00bc02e87af0f6620bc3d591ed8842108c52691ed00fd47d63888628a3e71acc8a9c66b0cca1cb48a951ef8bb642b28f6c135047e0d440a787cf0fde0a5c12e4cf999f2440e22a8dcc9fe71e4c3d94cf999f233fe22a8fea99fb130c0ef80c099f347b404991df085e11547d98f171cc233ec67e8cff19f23fcc7ab91f32206035476291ef11521a6c14f8ff12006159433586650aea1bf42819154a2070a7c14b8ff122063e128f9c1a51ead3fce67c8cff19fa33ec7d9805d07f6064c07988ab013e1a6c3d787b30f62419c417878f0f56211c2108209041601fc04084cf026a2ac445783511d8a0dac12e82eb03021fc47f9855b10ce1a842d351f183be080a8f7c05d108a2124834882f0f56423405a8421052e0aac1568137115d47b601780311c3547ae8748844a3d31f0c42651e7901621128f2c7ad10993bee14b8efaa3bf12948ef51e3906621228f0d0a900de476a882c0f32209477e24f84a109463ff47da8ec71ff247760ef9096a3b7035484b82bd117e0fd413782e2a3b3006404751d78082475624c80aaa3a71f0c42151d181f20d0a8e7c0490155442e885818086db0db40c04a118e6228428e6c5b7220d4276254909ca397203c45351c98ad2121a8e3c03f0b7a103a8e2c063095602d28e1c4610121470602491bf837a02aa8dec55f037a20d2839c45920e545f622a917ca3771154463519b8a2a466a6c7c18d1b1e06228dcc06b07fe113444d519980d646628dbc041234546d683491b3855e41b28d8c041035602928d7c209001546b62bc85750dfa1cb436e51ab88961b1a8d4c071223f0ffc88f51a789ea10221ecc73707b21d7a8d2c3d70319468e0d580aaa343070c05c519f90c21f028cec50d233710fc20a5199889e1b1a221c443118d29161368a44933b157c24b85750af2143c281874322aa26728cbc0fb035245ca446c0c1111a421a8cac35b0635464e2038a1ea323142c8aa488d87b62232838c04500ca0344838518f8352) (q (ReplayFast.packedGroup 6 0xfe4017900f252209646b08d65013e1ecc3d581190aaa10bc4968525149a015c02c805b027640fc7758f3711fe2b240a6811306f206945848aff1ee649f41b391ca96030e0c58050cb8dfa020c37990caa517147c56cc4ab24312b265648ad302262b62944d289251637f2948c191033204a479b528b84fe3f9a944d00f250240b401a928b0f521ec43eb929125123cda947c4a5099d4a2601a928f1dd64a5489a9288a52b157c2b2904f1ee60654949c0f3010d4a2e12c8555006a10bc9458080a52304a40c881bd013e3a52947c03501924a22945c05d089640fa09dc1b30251020e3a68749201e1bf437d8169010604ec940902c827737f40a4900f02321e9c834813b25163a540cc81971e6e3dcc0f7928d8aca431a945d1350192038c2af85651dd641248278f73094a1b460e4909a827705246fe81190f4e1ea43d88035013e3a5489a80c90abe1594775904f14323dca08cc03504b2000403e842f086e10cc02a9049207e122c25984290c161362041c74902d237f40a482590e9a403c37f86fd0df61bcc367813b085e00043d487b101064a0481680350da23cdc08c849925133a54943c199013d1b463a481691bfa1bec37e874d201e09640a486cf0de61bfc09d842f00021ea43d89281205a00d436886c911163a5404f8191032e0e641ca82a11ee605547f38b011f6203ec13183ef207504660a4900f02324a160ca81991ee63a54941c56522690466807809f1d2a0464181863f1f6104665698119035603cc7b9528189222e1420c8fb1009a0a8474a413b827640b4590c491082504ee590813b20912c866fe80350292096421b8b03164200043d487b102c23cdc08a8ad7013e06dc74a413b8916153426d84b5096604ea93fc1bf025149f6372871ca4f70f7c3b152798932070405547098e120d540998806a4ef1a8c7df45e38bc62e160298418871f0e541cc838f170949d602b8cff010149ce14d829d1c7123de17c82ff11ed49c62fc8693058649be03889a0a4db06e41db526b827614dc2a08143040149a609c81e6a4cf00d48679264a4ab048492a5265886e00d403f5263894a02da930c4a5116b015c45a80b6a4bf286492ec84509a1496e42284d29433419c83484af1431496602b80631af110ee01c843aa4af04fc01552558e0a0c72929c2a7054a3dd2928cfbb05423dfa927c05701654936021804901dd492e25284d0a493227c2685247807a1022922c4d1007a483a921c49f09a149062528eb8a47f120423b923d8e2a1c4c347523b80ae020291cc04f024948de1fc81990a4948d623e8483066e01dc48e5233a0ca021a918cc4b20da34ea8e8c04f0252049c17c91d0a45f2a5c047522d8c6a128c405481f80ae207a2cac1c30a3e1652915c1c30b3548a602080db011515f603184228aef15dc237857ca44f0f6c16252258e620de2911c4b909b548863aa8592a43f0704054521d87e60ba290dc1a520bd48660318420a42f15ac0eb859aa42b0784102515182ba010c1f783f307ea454454b80f904d1484e42784d2915f00bc02b908d016a24b403f83cb026608f4457416382c60c3c092426981ce09a2908c05d0841483e44f8408a41b00e404f520b801a468a900c4c5210d1cbe226808f0a86109a335c6130461198e33184710cd5093e015891d049e0d0a396c72d0e5e121a160c2c103ba03128f9c431099d474e1fe8491090d44d624c9134a383122c26f51a58dce1c7a8b6c071097e421a89bc3dd0d0e41ba881c6830ec54216089814e86f306141bc4ffd8942133444b858e9e33129426891e9016d3b1e395876099f31ac424684d897a307242ad91d3016929de2af84c1090d22468f188a881ef024c67c80f71b7a22448818dbc917313cc8a94891885e373c6ba829f1baa00e4049849f1bb2224441688270f6e21245e78bd1013e13440c886a12006443c6eb48919b9e35d414f8dd5012600e4205840909ea16dc6ec86b3093e0fe444888b90c66199245cc80b108a134435091071bad224624f8bcf17a2155c2b98575004206440d28a671b4a1a842ad8dd71ba6130478c487780c602d227cc73d0ae503de27c80f7093a127c25184a51f6a3ff476382bd0196421c00680a681ef03dc8818fb48fd70abc3dd906c8c7f012c05345a990ee215c2f686c30a4d13fe45c859905d70f7c3af40f780ba00d41fc842f05d632fc66181b701ee208c4168827105e1eb44248423084201fc04084cf1152179c09a82590d3622447dd90030c523efc2a285a50aea157c7dc40f79982330c65f8cbd00ba00d41fc840b08121bb427a85750afa155c2b2855f1e8e3ee427f8fbb0e9245ac5248f751f7e16a410485a5099e211c4228849213a20e4005882f0f5618fc07b84230102210411f88750bd913fe01a840b07f218e4842883914ee211c34f88a885d700d41fc842f05d6470427f42eb80ba10bc411882d104e0f9c41787ad1092108403f84cf115204d434d889105d618f435087ea85d7017421781b722ce346468a900d01c20bac5568ecc93cf190433348918c721a8c3f5c80b09d616042d389e70a4d13fe02e803507f2102c2048891108e2114424882f0f56108c210807f01021c342d5823f09fe47cc90544ff86a204d420484e508161bb41fc8639210a20e412e87e90fd642dc4bb889309fe1564084884105ea002a448c0350812) (ReplayFast.packedGroup 6 0x10d480b83ff085e34ac69685a5204a157c44d84bb0a5e01d4212859b0c0e07840ad8552a54340ac02b92a1108947e650e842f05be039c86651b5a36a211250eca1d25712a9e024893e90cf12644334a1d954e1adc80f869b143a3b5c25284d1108e211442487b120d21eac8fc8ddf005e42bc02b8191016a01fc0e18149256a3fc41f98200a56b06440cb81991eca255479251f98d6e407c25282df1a5634b407392b51e4a00dc04f81991fe20fcc17182a920da47e295ac0e7008605740448055016e0aa456082e2a3f3113c80b515988fe00aa50ec0d50d6e407c34d8d2b1a5a2874017915909aa211c42487b10f5642bc8fc814900fe017480b916d11fe0ae415a81d302be3d940c98f24a3f3064410391f907e63d940cb8ff0a2b31adc80f92b7143b1adc80f8ddf22ba409495a86b7203e377c8ae902509421a6c26688470fae05a48ae902500ca0b7c50e8f25257e070c0e991591ec94afe10282d7017d479e8f384cca57b0104032808c954f2a9c95cc9b11ce94ace10180570292070c67fccff00fd2a9e35b901f05be1a6c9598b23154e3b5c8668ddf256f4adc95c92bba56a409295cc1df22c6130c16b80c4a56f00bc95986b7203e1a6c0a492b7204a33f45b18055202e01fc8f29242a56f1adc80f92b58b4a40b2553c4a509a2211c42288490f6241a43d58aa7219a377a553c4a500ae00bc85780b500fe064455352b38d6e407c34d82e101aa039c76b8ddf094a015c01784d1108e211442487b120d21eac85780b500fe0644958c1c302920802956c2971ce9480615e9200a55739d414d8ff093c700344f148ab8f82218433e488f895242123fdc67b0ff6223a16fc2df0d6e407a16fc2df04fe377a16fc2dd05a60b7c12c869b1a5634b49558ed722da405c24f84351156134442487ab255a07f40ec92af83ba414a956d16d202e10d40a4800091570b7c16992ab1dae45b480b869b032222ac0a08e74a5570b7416f82590d36015c25292ab1cea00bc135902d255a064404f87af0f6641a43d580b500fa070c0a48204a55b12946958d2d255a134c2d28207040640940f0815aa55b015c422884920d21eac05a807d038605240fe52ab85be0502954c4a500ae1344953d1e501014a9621a88a923ca2932951c499014d4a86834908e92630fcc49851b1836a028a0e8c499236103fe07f81d103114a7e189822c8d8f01c43634b058c7a2c122efc5df0b9a1b722c9c4bf10962114430883d0b26163c0e1851f018e10b415485e70cfd4a761579260a3db11bc8f6529b86920c2a94cc23f0bdf16ac2f7456f89461a7c2694379813215bc1b98378a52f026420081010ada062424381c3093a02d28e5c4ab23954a5622384d8a5231ac424684dca513147c2a75285891a1d3c0dc86690af2177c2e68a48945b122451652818946134293ec641092e29dc39a8486a4d7175424d9106a29b018c834882f229a02da915c49b015147f601a84370811478e01c8408a19311542868b208c6f16ac31b90c91131472e417906900c6486405a851f245545e602b88af043a24b28b8c48b09b1459606a82b9056a056c45f8204a1bb125c240865b0af5432e259844509b5421602e8422a09f1cf432c503f832222227b9c5d50cc5359607684e09ac3111467c4b6981922d8e0ef88fe96c30ffc21f889a96bf0aa41494b4f80e21aee1ff889a8a03110451644fd8a021aec27e4b4b868e42125a4c137112504662478118968f01d48b24b4380e645e25a0c49508292cfe1ef818e961312cc25a8536960b1d5433c498f8abe12ec2cc42db85b6263a569c29b1e392b2e21b8057094a1ebc3d990690f5602dc05a808124ca04cc1e5823d06a2132a564d1fd00fd29c602e843300fd26be10e80808257013c095823492030974452ca710e3d2206440809e90cf0044055483f80e212fc2134799897a437238ec71f107e22721bcc9af0319046602080a4821b10fc209405b886e133a02cc05b00b21d343a4900f0dfe1bf437d810d06f21c7424c81188e3b046444581b7226a3cdc052856500963dcc7d8819506062b4a367c4b509b50de680781191bfa052480780c901c644d477590490abe159402b84a5209e3dcc0e4909b0f7a1eac94092652059045e2488418821b1d3437d87490dfe01648078a990231020e8f184d080b701643a68749201e1bfc37d805b036e046202dc74d0e92403c37f86fd02523cdc94287490dfa1bfc0948f3700b21bec3a686f30d961b7c02d8b3f16822d1c5a48b4b12020d4c10f8379022e043438e8fb11bfa228c76d885d205a170420385ad168a112c22d8551207e412428f805d093e1e6202dc7490dfa1bfc0948f3700b21d3480786fb0106016c37f86fd0de61b2c3678b5f16c60d5493e88a510ce2d842a885550b4e112c2bf926b0a6e07cc19d8b4f0ec216245b240838606020a1bcd00f02523cdc1818fb1008a08cc01283790aca06348b8818886f3403c7b9837b06d22da40898b428233046474a413b804a08ca02dc74d0e92403c37f86fd02763a5424c888b00b63cda1b3c4990c7d04ee02c874d0e92403c37f86fb02330a84041c22f1f6101663a687490dfe1bf437d86f301060164944888b1e6e1264807805b836e0294564804b1f620c0c582811115950166379874d0df61bf43a486ff01064a2480786cb1d2a432c6fe9281205a))))) (q (q (q (ReplayFast.packedGroup 6 0x2af46ec479188621fe208cc0df02311aa60c48477018107a60f490ef1cd916b626784f7a1a2211a0f4d2ff1fea07a421b900509ee4bfc7fa81e9086e401421784331ffe12cc4da436d891a41fa0f4c0b1200a4c0424681e91da212e406b86b109bd07a60f480b1200a4c0424692ff1fea00d43588fbf01da0db426f83e7234e376a0f4d3010162401497f8ff5032206cc0d2920d1e423d843d7906920ce16b4768805703d24b340e184b50abe472c49245ad891a169e22d91f889ef03b47df436d80ae123497f8ff5006a2ab424e84b10d52137a147c12d004a08d2061c057155902c698092ff1fea02c442383e723fa13d401a87b1013e06440618f2103263d8411dc565092e15d2061d2ff1fea02c442383e723fa13d401a87b1013e06441f580c31ffe21148348d231a3e376c4ce900b0f223b442ee8fbe81874bfc7fa80350162211c1f3840b0b6e47f427a87b1013e064442487ab00ba43e452692651f2209640a4811122723c82058d2ff1fea0fe46918d1f0162015402b805d1da23ffc11d900b0942030c7b0855b1f7e1774854819120223fb4906423b816201747ff8055223d02c697f8ff5006a347469080b1051e3d8411d8ed1094a492c267836d2016157c27b87af0f6641a43d5908d016a499404083cb047a07141a8851d900e21942d344f78d3616dc6918d1f013e06440c986551e42403c24b907d0aea142c8a9436d8d3616dc97f8ff507f22f44319864f2236403a11dc28f1ec202c497f8ff5006a0fe468e8d210a3a3c840c980f3241a14943d787b30dda13dc833882f0f1e1eac2d69265010205340a5823b12aa3644805855b06d936465e9851f0a5e10847ff451d8a3a255625084a3201640440ef90971f7d14766918d1f09a214749839277180a404228ec0b109a21a6c2db8d231a3e403c24b89550a1614748a9495581621344807849703661a6c2db9204851f02c40618ed124960a3c32a900e818706946918d1f1b223efa058d2ff1fea00d41fc840b0876499c411882d032241a43d6808101623c840c981071ec21e5c10a80c3094a128424f8ed1201646a47ff40c39a46347c68e8d211f7e36444578ed081634bfc7fa80350816208c834843b03220fe46918d1f2626402c2508fbf01863b4405880b51ec2070c4aa5313a5fe3fd493380350816052421d819110460fe42af91fb1ec202c476881df03fe03547df40b1a0d2129484680b502ea05c405853118a5e112c3cc530f80e246aa986c4b92617116c8b84b4d890e2666200899880c312dc03046a98d52404208ac11516994bfe87792fea61312cc8b850d980a6467285dc4bb0a5e436485d859ca60f128c34f84d0a60b2064981c00d23394c0614f900e945b114c51652ff88aa39b497c900f14a20a947c84a2d8bb628b297ec56b23f54bee2b281a512d14be62e990c8a5ef114c67c4b6381aa2d8a97ac493087e174c20952f381c60502978c5d3164144a62499128a33b12448ce50ef836e3efc070916721de403c14c8f908f2312bc02b80b5039602dc1e5857f259a3d8401a8d1d1a42211c42483e70f56102c204808100fe0d4411e879103861bb41fc8d1d1a42159490d90c701e23c8400584f70b5a21042ac80b0a43310cc90c52ef809a14345a052ed8a5e153a975c451118d4b36056900b259a4a5e25780b4851f4bac7368057092e348c68f81a525da44648088641252e0a5c7df8f91221e0a3c96452ed834a15943dd83e712d23fd42ba84f523c54bae24b81b7025e3efa879d0f30cc94ba625a84dea5cf06444b4469781d226d2348c69708f21a42885c3690c7a442a861c3ff00ea430a972c0e121214b8e3b1887307a60eda344c6890d1a121a5a4c58716914656382812123294b861a78684a5bf144418d4925924a3ffa96ec54902494b6e14b82991d29098603d826090030df41ea82e4860b2074400829706094b6611e825c86131bac18452d78dce0c1a96ac35725a71bfc18c52d18532393a967c3dd0ec54b3676881c9201522ae1ea869484d3076c0f08268903f207c85745df896222aa147c7430bbd02c605780b10f1e0a3c40552cb8af616dc27a840ea31700bc02b918b01014b2635589e6a58f0d64381822906394b16154869b05c94b0e2db843aa58311940bf52bf86ba0c6a8a6c4ab2299119623280b494df1c140918a6ea57b1eac03e50758e9e199a41dc8271075238e47288e3005526560e981a120ea029400c846b0181217e07489948cff19fc42f858e90c71f0c4315173808647648b952b9838245a295ac74d0db94ab62af84b50b3d4a9e038802a81a303447e352a1861a09dc11651f981ae488a054c0e3015146fe834925c904b12d441246d1895e1b42838c049093246fa50ec9cb0e8e1d342af85750a061b744e1840314ed226e24780e301491a6623f8698862f017421a92a711510b7e26181df128905b61ad831681a347e450e842f0d6e407c16f816d202e10d46ef907101a23e5c95e92ac82db47e450e842f05be34ac69684bf00e2109c299889b01a202440b6888c91371adc80f83ff143a10bc8fc80711136409425084bf0852179c34d92b50d5e40ac816875509a6164e038884b0b2621842338678a3f31adc80f869b1dae47e46ef86af256a4a8295bc4bb21b122ae45580b6931f14bc4c752a1894a4a8426952b5943a1adc80f8ddf205a) (ReplayFast.packedGroup 6 0x335624c920a997310dc9334c9789564862649c03d250d31f6371871e82c7010c0b14c69866a48d262ec49b014d0d261a492d6932b03244ca4c5981c246c22bec4ab0af9314e373929a989f126490f4be180a245f25e6c34923490b0626282c0978f159c8584bc1893246f25dcc0512335079626181e507ba031a5a0c499257129be1d58a6e90ef0eb496a47fb809a2d023fbc35b24a90a263239098815f02bc3fb874f05122f1c331869b0d622ee23fbc289015e1acc3fb85b70baa125c3a786670902110c02b829717811fde35980af0f8b1d3c331479580721fdc3ca88270f6a103c90681910f890a2643b8bc7015e1d3c24b803907f2198c88386690d36027423c8633051201540318ccd089e10a42f384b105e60bd415787fb05250a2625882af05112f1e2ea8297192d21de05786b304fe21da221c03907f20bdc17a878f0886208c0c887c5081d2ee65e3884d19a92ece832818295730bc42684a09892e41d243bc0e70e5f0fcc1764465957208ba178c89f08150a2617b82f50f261ef405b4181892e09fc359804521ea17548878231041e084423c8461003618ac318872f0bfd02be14d80ae81d706a48bb40af997a02bc63e85650132125c01c83f905ee0bcc17a86b301d63404769809d096218f415782930fee1e543c987c100ae2f3417881a9234242ca075c49707f20bdc17a80630f1e1e4c41187f7030216dc075840b08662f320c0c2f305ea1994887863308ca0272075c3f905ee0bd4031878f1046102c2178431012603ac27040af87f20bdc17980af032e060468584af0392156c0c187db0f7e11a41449160830302bc24b819310ee0644504417d81da0db2057c3f905ee0bcc17a8443241a1ed43d7879520ce05f40c080af08ce0a4a178c877157a0bc463a82918346125c14849ef8aca06942bc42f198ea125c2b281a50aea13d41788199197927462b288888523159414842f180720bdc17889ef2419269e1e782ca91f71d3c6c8487790ee2ee447d8c5d00d60a5c627804518a609c4073844f011923ee01c83f905ee0bd403187930f7a23ec24b829b2366314c62c809d0e9e4b2243bcc5307f200e417b82f500ae1e4c3de887711f70a7c6304877892e446404e92c90e9e0a6c62c4465855e0a4a231c7930f791126074898a88870bdc17a80391fe64832208c8fb0d1d028e1f78202813b02746a584431a5e0fe40518c2b00720bdc17a8411241a1ebc3c780631a7e12cc02b8be108920a7c6ad929101d633a2208c0a31856110c697803907f202746a582f705ea21dc3c987bd0822324c23181c3016a12bc0eb8d5488c7118c63484111926028c61584431a5e00e41fc82f705ea02746a588770f261ef43cb81912166155c2b58d55095e210c14480b68823028c61584431a5e00e41fc82f705ea02746a588770f261f643de878f10461ebc24584650392355425a855f14e610bc20884da88cb0bdc1798465030521de03180571a7e2f8434bc4b308921a5a231c191014630ac04e8d4b0332064c68d8c93091615942bc874f1e41110e22188eb17c1110e04e8d4b08864bac634444380ae028c61582f705e6110c2ab85650abe324c6aa8193030212bc0e490e68887028c615809d1a9625a40dc8d1b08a229441508cb8882303b4674409d814630ac04e8c69006e10446978463108e1ec42214463814630ac67484111a5e21dc252809d18d2118c268869b20d2028c6158c69006e0bdc17a82f111d614345f08057211a1e3c15483fb1a7e10fc5288b2113a24b1c38182e507e60c7a43bc42f14a23d82231c0370f5e110e04f819103263bb46494411814630ac04e8c69006e33a4252887708221ebc4118845250e027c8f1840b09a2346c0c88d68882333a41fc80a318560274634803705ee0bd43c7805708c5027667480a31856129404e87af104621142218c9317660bbc0d98fbf1a5e0ff424890ad0a36231c4d38ddb090615842b184110bc6356c1528cb89f7f00e490681971a3621dc8f184d1081635a627a86550aee1d3c6ad4877886e118e55e8be0888706a407d856523f635544d38d2f0886016c8ba8be0888716946b4409d894a41a47f68d2f118e027464981a90aca42cc0e18877087e34fa04ecfed1a5e146c24880a3185602745f08057005e118c0e481b31442355204ecfed1a5e028c61582f705ea110c7df8d3f013a0fec031878e9fdb33a40518c2b05ee0bd41fc80390f1e015c5f08fed1fea324c0cb8d1b01ce05744984ff5832245da7f6c0a3185600e417b82f507f21e3c02b8be100863efc8cb8c929f7f419c67482f705e605f40e180e7036605740ff4f91809e4a7a7b0c29719713c8614f8d5a93df27bc3d94a73a3c640fc90649b787f21492426c4a507f20bdc17a8057086e00d426887971099028e67480a31a960376072848f136d028e539802d1e4231a40de90e3014634bc06e803517c13c86018803b007a2f8465c8d2f01ba125431f4a739e42015c5394f219e4229ce5f080dd14e53c860db84a505ee0bd48718d2f07f210dc00580e11559118e17b82f520d21e3c23180b49da301749324e6d893e10d48424dd98916488a6c8c565035a15ea691c1a306e207540c34d2183ae15ac0d181889a3f122c865498b8086262a68ec6ad22e1267625a917092ab05948b947d180ca033c3e8492583ba2912432cfbf03d2)) (q (ReplayFast.packedGroup 6 0x16945e98fde9ba3211c4248dd1228120ee01c809b254a3f9425184d1108e21243d883e70f56027c8f1840b0b6e4d14095c4f510763c44437812b1ea2065c7dd483b8222064c41d52a58cda4a94957416782ce3f7a41dc00110763d42952c2f124864a9410e9140a68b40547bf5343837215da41dc25910754d061ab8342a67f29141528c98a67b4cf414f8082a67b020c876933b9efe026c80a504d8942413295cd2b91fc9265639285528fa301143e846a98d52265299cc4ad20fd1d6e2af875aa66f208c8d3533582c206bc092408393b6020a999c4c303be031a998c9330401020e0418e56a65f18d433d532d90461fe2995c55722691aa600680110192074c0d086a8a6530a647be5323835e049a91ac3110251456e1b48ad48107276c04149a18e2e1c4c2ce468b8e7a13d42bb4083810610bc21b843117fa2fe46b98e5500ca033c25f842911fe17f40ee81d9011329140ac80908107020c044416780e21a2a041ce5b02ce48d40414167893e128472a91a91cb1020e72d81671cba456c72a80710c6a020c72c83f909a2211c425884507ce218483f89a123fa38b42f384f50cf60aa4991527f834a376c802515b9cb6020c72c81671cba18d480a8e3f006a0fe42688317108e211412c83e720fe102c71685b71077074c87f921a82cf059c9878e5482cf19b40418e59006a396c5fd8bf707f2134418b927f108e21144248259202a41fc1f387ab1c7e38b48fe840b1da2074c43781a5243613d42db81490aee08040088025126608ca041cbd30a3e14bc72a8083242102266b9915d1cb2128472d81671cba1a7c72d8d7322ba396425084d102ce397431a915d1cb22fe45fe83f9108e21141f3907f0ff238b471f81a50111059e8ae8e59019e01945fc8bfd07f213148ad900502ce38b471f86390ab620ec3fc53278366049a94dc05d25351a2e29781df0b3a10b434580c6a64b270c208529b806a4a6c040532383a606946ed80c6934312fc4d0529ba422108c7688135253513de27b84d0a6430fe4868531f8b4a360a98ec1d3243530fe8ca831b0dfe15da0b3c04502ce30fa98dc26d08c2291422193198e22154a60ecc21183a22fa98bd2d3025143b6067806502d243b213ac3cf0589022602280cf00ca05a40ff808903ba076413a5315804a48e2989c6350952202a980c635095220e294fc3d30ec5141e283929e9fe714447f952ff8e4a18a2924d2490ff14b8e28f9210a44f489c6d552cda59a36aa96bd0711e294b5615486908e731ce41bd52cd96820a746de52b98d423f9a957d30f1fa1450602e849f006a211c422884907ce20bc3d591fd081642148a08080a53f03f45e3529b912621644425295842216d293fc05d24fd4a46038852f085906f624c81bd0af54a1e084878ea4ff127c01a8847108a21241f3882f0f5647f4205908524220204376823f09ca18da43cc879114549be25f926ea4ef162c41c526789ea415e1f391fc90d7415c44c860310d52a3e0228461151d495691184cc82af128c24f903c81f3010c0ab80f9024d09d613a8265068548d63518e5ea2fb04e41a14ff3862649fa0f1c4bf22f9063e26181e31fe6063a913c04b234712648d15223a45a211211bc267046d429683f88448bf717ec85241a781f6069c91c521f8aca062a90cd1ad090d484e47f922722d9482e0d68576a40b47ec2ba874d149147ee2bc85770a1e29228c7c565231d031615c80c507a20ba28c3c22b230d43fe00890fea3eb0be417e82349fef01547fb89e2a37b0a5c65551b1871e316c0c98c7ea34b0a6c6eb51a187e60eea8cdc46f0902199a8cbc06f1119462606a807111fe0764446517d8e2a1c5c038842ca2ef074c0c550ef8d6617541398325045e0be48775175892e198c86e8668a2e7065c0cc8d94a2e3074c2b281a520be062c00c911b1159451e14b829b1f1d446e06a82b903ba02fa889c3f310c943be06a911721de0ad415c86c522130fd413e82eca1df035484380c505ce01b495750e7892e3fd63a78ff4a167125c8a350b1892e19842408572a15b12a49085099894241fe2ad880a82570c4c095822f0292096400050758d663dca186c26f061940fe17c82fb0771404617f82fb0319403e21884d0a01710c49215005834a074c82f8ff38032030261fc27501112eb60d685650af102be0578c3e93170194067898a815f3fcc05782ef175a3ffe0dc90029feb3efc5044ff3987e125c3a781b91fdb19a47dfc4810af13d8644f84d49e43058491c4c4988de12043344c3f815e0a6c65e432183aa430c81d40af815e0c8461f829b189136468c8857a987f0c840578d690baa0a5c61f4d698d661f122a5c6ff0a964a3418d4c9fa426027a589c4c303be0312585c015005208b2190c6b306410c36186822e8d8b22fc88946bd8a0615ea221c71702860d0a192c71523e90c8622180d506420c9435e86c505e619345858443193d2c2e10985d504e6198c17382b910da2bcc4948b128f2b1a8418b444381aa0bcc17a84970e9e282433184790c6612042db8795088601545854c9f85360a5c64f4d5b8f1e1e9a6aac4970e9e06e44e54bd7895a2f5a5afc29b10c90bc601c843105e2490a585cb5f210d2be657c86771615352e189822e860b0e241824d3f89664a525e8c4af17a134be22a91889a3700d48844d0192f64b8a582c4ad1609) (q (ReplayFast.packedGroup 6 0x4e9c65a8c4d18960fe49d58ead0326149427a85770e8e1d34775939b1dd23acc139830d21fe0a241728a490dba4e3c29684f2a75731346258eb3275315940dc80ff07e609cc186822f206e43fc17281d5031a0d0c1d38255268618ac2a28628a74f31346258039108e21243d883e70f56324c04f84091d9a064408884f526863b449328edd00aa376c22584290bea4dc29d2c45d1ac94d4625a9350a7470cac16652b186a2015c84680b5047a4ac29d0c44b25d94e7e8a980fd11710ef62af83bca73b116c25a8cf8a72b06240c681d506ee21b43228660a69b12042bd51518bea42ca560c15d15824542961d069105e3eba53dc04301ce29ea958c1330796132a0afc29b02bd49d60c892c282bf4db40af48b9a3da22e281dc0ed0e5d3e7e14b8f9e9e870a5c7a1415f957a057a7d7c67310b13d8635990e682cb17544f181648f973d84205415f82be1f2c139809324ea3ebc81d529d829207ec9a69260a077129402782732722084c14f80391a32345c6ea8d1326b61ec41f3809f081606442db9395046243fc0a48155041e4a74930903b201a0aa41f786af05c949d6139829f1d9a3ebe02785d521fe450a3e5c15f01263ac47d787cb19470a5c6d647cb815e1294082803900ae493c2058cb9104620b483487ad211a02d491d823d079604cc1a8814f0f96201414b8ca2a49f16dc05784a50072125c8878865228e1a849cd92a9108a212410e90690f56328c4574faf853e3c8614b8f8c9d630a5c758415f82be0c4c139804f045a00940d88f209b23015c65bc94f094a4ac405a4c438e9e125c334415f82be310a658c2971b6d310e01c840b188632c435981b121cd32c61f3829f052e32c2187c94f25620c3a658cfa5094a32c2621ccb7052e310c35981b107e64d646b48a090e9e125c2e884811b2132d634d86af25023ba20afccb50b6e35a414b829f02bd32d62db8d69196d32c665a8cb126b636da7d5cfa51be208748c54d5b8d66445a65bc29f1d65057e9ce815e861f015c9278081051b0aa412c82e482bf06c41f99359053e00e465a8cb11b6e3e947d784a50d5e4d6c1f3840909ea3ec40af82e504b249d40e192ae82eb015c04087ad24ea356c0ba828d1085057e2528cb707e606c415482b7057642340af906902522114187805b271e169410081db1f554e766db8fa5223241a4422939b1f613ace14b8eb2a7371a8494052218962156c0e492209ab7015c93a808102e2356a9ccc74f22e94b56230862a9693179c96a48598afa2b648e2906d048a226442c8b48a72f0f4c34a5395881610242db84f522714e3e15b938ea7271c54388862ea7230be417e822ca71f0aec1a1418f94d6063a9c6c40b081216dc27a938c8ce741b4339857ca71b013c18981bf051d4e2e22d8dd8a7131adc98553878d6e4c2622d9308a3831adc06c84b923814d0617c9340a06f06b487f905e9beb0dcc36e4ded9bda40dc2198df49bdb10c421b8deca70b1b2c18f5383905e48429a9c19f26a52f6669b843317b1458e06a8b130572077c4d08cfd00de130c8b15381847e24061a98900a2cb0fcc9be893102d645928b1c15b0d8a0fd48b1537f8bda4dae430884b260d220e441936aa6fb0fcc17144cd8b4a13329bdc1d71bc14de60e1921aa6ef2af46dc537581da28029b9c1e10b354dc63a3874d14921b74281852b1bb613cc9b7c019084d4db6076934ea17305a4073893095832b0485c536b8c6a1a7432c5369891615e267fc05719fd3aae38986909d3f3aac0c98e9ea6cf488c983531586264c529b2d0ff045e4d0c9b1c3a703194d8628191aca6bf0f9c4228849081641a43d59178a6bb0094009812ca6b71ea43dd88aea6b30be417d83b2a6af129492591e901714d560e1921ea62f05840d98511262e4c9a9a9c0fb20754c5698a8f90a6a3157c8e54a7b836629ea9a7c6b71401431e07d91428643159407f81b3009e02642b290c701f60c82866c0e704e24332059c2ed05d2096415480b2827304e410340b380ae462c49681910f4e080c83480b2827304e4101534d85520b929a5c4f5241f483c26850e9838643a29a4c7b107ce29ca059c1c301654d1e2b989038a1e240a99fc70b0e1a19e20d3c313034d4cf6245918ca663064c04f412b90de3ce2041c08302560a7c7ec416582ca2a3a997c5110251487e0d2921ea64f14442bb47cd879a0e8c436479b829e1e6c3e652b9836615da957c161036615dc1008877025145de0d2856522ed4a9600c9142a50f1c941b2514382c2144499351418866293285fc1b926624d0a6e8d28700fd2526253907e8c770a040b4931a8a6718ec2ac880a8257020c09584370a66225614f8dc68a6704ac217808300ca225425f81e3084e14cc3e880cf02d2252404881dd267e338c5224895825610c4041883b853e3f42352c2a51ef1180e37d85e48bdb128c997416782ca3fca095d33d01060a7c095849d0946127c2508fe502ce3f42095cdc7107604ac7e8930f257104ae41d92b91076017401c809b0cda04ac2058cb9104620b4413882f0f5a21247369211149a133c09a8351047e17b480a825c8bdb1fa43f98603216e22542f686a50d861694293412b8cda16dc6e8812b0f66450c3d5821d14993746411882d105e1eb47368a4d217e3b42095c09b23c64d143368dd1099e00e404f812b0f4e20bc9088fe70a3e) (ReplayFast.packedGroup 6 0xa5465253b7809a4672506c2fd05f228329dac43701652f3e1388df4935710dc4d54bc385f60be45de8bc3179e4ece181836915fd4ec615e84c50c821aac3494881806e22029d7c1ab2023159480853ad838240fe3a7903ea75709cc2ea9075076208ba8a9c49722a61d2433153a98e9e41d2859c5d121650026004922ca09f1244286918d209e2c829d3c7030db94e8e2958b8ea72b0a646b84a4d852a39824dec02f0626013c02e8a4d00fe09640a489bd1f214dbe14a8e48a6c70a64720536184e64e429afd39b1d294d6e6d28e46a6b30a54781535789ea4a0a5c7c101171d30fe1ad8c3ea5e310bc52852b588f214a427f529d885e49d613985d50d6641d46b4822f0c621d2495f45598ab2149a927c84710921ec41f387ab215e47f40888ed0a40f212445444f989223b6c02981170b6e173c32c8a4909f1469614d8f16a2f3176c8645175852a35d28b9c05d0862211c422884907ce20bc3d5840b1cda02042db85e704b218a2827c5b7209d43c68788f60a17f1cb436e50a5852a219282fc011178d3eae14c8d7e9ec311549784f378ba635a2790c45b0d6e137277dc35304b93bde31e90a49dd70a6414f8e429dd30a6c14b8f849dcb319c63183429d9f0a647494eb38d463a5a758c6a10d3e3a5274ec63d26713a665f68beb068537d602293909bb30a547314da5852a024a6cdc2951801364625184a11d1d362622e8dd89abf35746af83429a8f15442b085369a871c5c2a84d21852e32ca296c0390f620f9c04f840b081206442964d178e9e2eb2689c747256932de14f8f9e99470e8c0c64c61853e318207ec50b01fa049a147c313051d31b68b98da50326366a147c04f051d31960d8874f264d0c860d9832098c30a6c7904bab89164d443d78a73904629ca5c7c50309e509be13782630685227e0ea8371243d0a3e20584090b6e13d4147483582c23fca3a6c48b0aca20d2383c40b081214b62db84f522e90c3e24f91f281672af405941e985363bea059d36d0165057e3329155089614ac9b788b8816702cc296810a81670c3c0af80b30e9a14b40f4420b8536328a0f4c0b30072125c0f4820b013e10ec3d885b7108e443c8d2939b16bd082e24b86b30322064c0cc8da5194615945c741e9853e00e41fc820b00ae129401c83f9033207a42db840b1972208c08390690f1e0a1484641e98166125c359815f0cc6443c3a481e904e608bc4998707063507a60f48497221e00e492791470816227c9cd452d81661acc296474d97561d340854bab8e9a2eac14d8d889757125c5d590af08761ec42db8847221e0a6c767939b03d12eae24b81910326066475385650d663ac45c7c2730baa43fc9ca474d87e61acc24b874f0f8a06e483a89e70ba24684963831d0e0f0b94292c32d27450c3e18780b302be1492296c7c524ea3d82292c37302161494359852d092e02bc01c874d27361c1c0c890af08762b2c2db910f18d91c1e02b84a50d6602bc01c8b8f0b6e102c65c8823105a41a43d6923b25621c1c5d59002971f125c8f68665221e15d43218c6f18d64d825b5c22f21fe47b49b14ad380724d7c4234855892e198c8cd92750af11d3614d81e88a5b125c01c9207108d149614d8d9a86e706e47b0430f8166057c187829b1d390c3e3a79075052e3a62085c29b012502ce55e936d02be0dcc14f803907f202cc0858df11e5e024c0cc820b8876082c292410b853e00e41fc84a5021610ec292809f0f5e1ecc83487ab0a5a082c14d8dd48417027c3d987ab0f5e1bb402b918b129e374410e820a82170a7c0858dd503323682085c4a5053e00e41fc8057061e06646898d170e9a042c204474d80ae00e41fc882d07ce1eb49ad894f247608540838796861f0a7c56940b3853e00e41fc83f3037202cc21d8525013e1bb43d787b30f560c3c6f88f2f1f56015c8c5894f1ba2084c105c14d04150c3e01c809f0f62211c3d987ab0f5e20bc83483f90a4a10ec925928f1f5e36446fe8de90f1a112c5b540b38e9a06e41f99359053e00e40598d491be23cbc0c98f6d052e3e949d485b70816208c41690690f5a0c3a059c74d03720fcc9ac829f007212940598bdf1b42064c14b8da91b6e09cc9d482e50b6e17242ec82a90816208c83480b90386417c90f81011be902ce25281b907e600e41fc8057196a1024059810b8222042c4a788b50f5205de142800a816700e41f981b9196a102427a934308161bb42db80b300ae12949ac829f07f231846328c671e6e0a5c9ad8f0304e64ea4186822f253a0b9477b83a7217e0aa40ba81c324c242349ab835120d21a8410588451e6a002c947938f01ea05dc2d2878d028621545c74cb580ae208c41690690f5a32da3a6c29f00721a6c357874d0876027c3d787b30f6241a43d588472496351c6a18df1208e12c48bc474d8d5e0a7c01c874d1a8e350c6f88f2f208e12c414b82af26b622d41f38c4d822210223a6c6af0d360a7c01c84a52496211c422884907ce41a43d5840b081216dc29681930222253c6fd8da9052e0abc6db80b904e6070c81b452d9b423184632917886e70a7c1b9829b1d990dce14f8d931dc2057c7508c4d189600e41f9852d0b6e102c21d8823032620bc7568eb30b9217643a686dd06e61d1c936474d8aca04042818d2109e63b9428f852b0942484476e452d853e364c77081b907e6)))) (q (q (ReplayFast.packedGroup 6 0x248631a8bd088870f6c22142cf859e0d7c8af42db82d2125c90f921b034a345c008892103fe023c1e682da98b70204958894e87e30fc41034c598aca06a42ba40d381a63622479c037125e23cc9984c538192422a628d0a303660c1443b9326989700c46e84c418b5e10a2282c5af0a0930ee04180ee94d729ac8bb4c258a26474a5d3c7bb1062211c5d3451b8a360ef25d3c67324952e6e0eb921a93ef27dc5f54b67821e314a12fc30717fe097a185c34702260c2a5adc70d0b5634125accfb305423dda1c7c38f16ce2d641c18b5a96cf0e4c1c48b66972f30945cd8b970eee2e9a5cdc7750f1a2e6a612c7890f0e1dbc5cc4c118c8616d25f5c3fd092229da5f2d08707b603025eec4bf231104fe278813f02052f0e02b9296912322447364bbb8372124a506c05304e628325c3c071097e10a2182c1b302c24cba0bac7d702fd0006000830502ea2e1c6048cc722ce4b940da93b8970f0004182817505364f4c67d482180864202000c30500024f4c41082f90eca0a6c14b8ca094c3064c5304821a3ee2084469cd9b17e1222e06a82e890430be43b2c2731041000618288d3000202843b248218baa08ba050c2fd05f217544108bf9212245ac050823490430a6c9e98cbe8ecb1d94410462f889618ba410c82119d61a84679482186520cd41418c990c823154679849702a620849d6888a95f31d3c9a1482199e61b64199832905f20fdc65f8303104227645c38a770eee1d845c6482185f216943c68cdd139a29da317c5f90c5d000618280010eca175417e82f90eca013c11a476591160be417f80492669132e24d80c921290006469830517ba2fac4d584cb000230ec6168c1117ca46d494044cb91a60c145ee8beb0996222c2ea8bbb1849132e19a8bdd06660b14469830517d626ac5dd86d905f20324354909116261d9441084d1108e211442483e7105e1eac2048c1d1786132c6208e6d1da2312c0898af89897316c6284c1d836a48aa5f5cbeb183a30ee5dd8ceb07f2128c9408847108a0f9c20484f50c7a4cac4054beb97d62fe4000cbbb179233ac21b82f92502211c42493d10f620f9c3d585d5013e10241178259255200040888c3a97d72eec19a833300e212fc1629213224a418c99981f317d6307621b8bc897d7074c5f58c1d0f62211c26892810942355a60ec2fb05f2027c1d991b097d7074c1fc8335065230b46c88c1d17d63bdc9404bdd91a62eec1828bdd18952eee01a803d1775312e46989ab199e19b44698bc91883127c807884707ce102420586ed10921eac422882f07f2017418b8e6d24223b441a8929b110a08fc291887b10d61e8410b8dd1029d309617c822f04b22f2418b8cce97bb12f4320833506661a9c9384bb1812e0bf417f83ff254d28de320849714ed234e1828a9917f24f4417c8a36919f05a4465c4610a9d222e64c829717f1132e6818ca918be4ecc6424305860a2f7455e8ce288c72af4041430582ea34ac21b8305184a338c0598463094612846ae91dd1aa5118e1828c2502ea34ac6718437016603542318191241a1ec442387af20ce1344265888b0386077c0f68d530ab624bc8518c6291170c1461281751a56338c21b80b3066a0ccc1948337212e357c3508d6289970bfc98e8c8e88c70c1461281751a5610dc17d82ff0166118c9e78c8e88c70c1461282fb092634540cb915a860b338c070936119660c1462586a9191e118c2498d152766222c631449385f60be49ea4463866a0ccc1948337035e06d477293b31a290c1667180e102ea34ac2528057060a0dae411882d20d21eb405a9265038605240db81fe860b015c2528ce301c24d8465981751a5600d421b8bb123fa102c27a830506d602d40e18187191e07246a983c5836e1264510418785f60bfc0d0818686d7015c01a843707f20bbc17d82f90f7a1eac932923b047a0d4410f821715fe1e4c1e281310212132a182c1751a5610dc01a840b00ae12946719361196602dc3de87ab043a48ea0bac49319c605d49e6919c82eb124c0ba8c8f051706948084175a79a05d417c828b05f62bfc249836b184a3164182436b892605d417c828b066a0cdc62080ad279a0ff417e82ff119600ac9818076860b0da468a41759882124c69d83fb094a02b49e683fd066a0cdc07380e117ba01dc6128435005e247404c8d21191e4e4412c817523150a2e62080ad279a0ff419a82fd066e0bfc145802b00ee124c8458bcf27950a2e62084931a76018c1fd80ad05f6025404c88cf184a323c1b4836b1a2a0fcc469834507c60a1c182828b246200dc07984628927124c9e68d8a988331049dd512d892644b29ddd3cd2776338a5e1cbc317754f1617e82f9278931069e682fd05f231049dd93d7196609cc11653d7a79a4eec10980d521164f2a9ddc4931b17174c6c54c41a79a312c9eb93bb18814f5e541829717c944b62e9912ca7ab0fcc1d953d385f60be43a781b907714f3697c93cca7670bec17c93b29b370bec17c8d9b17f20fcc0dc83b2a7a30a5c64c53cf83a6061a9e6c053009a4f2e6908c24a7930f9c9235173806a45ca9e3c4930ba6198251bc5d5146d4f162ed8234a78702541fe804d12394f0621880b2a6072f3c6904b61a6062d829b0c04b26c14efe422856ea77b19043558a08a07f06fc81f53bb85fa0be42f0823498b70a5462d53b999f6) (ReplayFast.packedGroup 6 0xfe43ed8a991cbe1a5c0748fd5094e11a4319829b10ca3b947f38635130a3fa2772c6b11411277e04381c313be3b0a6e9c4311ba53b363588a009d974b0c3d74ec98a1e4632734c3fd0922474c2b985b1217d399e048808d00d205626eac3fd239234ba6aec4711ab9374e8dc8fd49ba3126c8e74da78b3616742b48c8e888708f485e43e986b24b4a124c24908850f961ae92de86470fa419183e4915b07cc0fc88ad0315182680a86089b17012463093629abf318c7284d4580e24cca28dc4910a3505de14d81769a3b00dc9984d1984c6369a4a4c3fb1291345628892ae8bf7099c2fd4bdd83c62f72562c3fb2139124e0668ef6836b06d424946f181f62b12185c6f10615343e24586ce971f15845c7456d8ada4e8a3adc1e10eb52ee60d99326970300046a24ab189562ac231bc5bb0c6d19fe256867e8b2712b42c94b03890246b2497c45b1a390126024809308b624ba556cb81259e2e92497cfbb0092024c282c6b71ac90dae0e980d511fd06862378569082a141420b4049834201247f8836b16c2057a1b5c0491fe212440d0836b1cd22c0c8338aad1d9a2ee42868f1d18063d742ad892f038623fc06a8fba96070dac73487af00923fc424881a1177214348ce8f1d180600b49988f5c955b0dac73480491fe212440d090671772143478e8c03229e3d721b5c1a100924edc7f841a180923fc40d090e51cd106860d08ffb093e01247f8836b1baa10d4017805d153b42bc3d787b3105e1eac22a8a9c86d701244758ff0834301247f881a11eba064c2488be11e3906860c88eec8093343c6ea8fbb086e012473480b31a2a06848b1815e834313246878dd51f7610dc0248e690166035468c8d1524123d74860855b1e3a23cc58181c311fe3fea024cd0f1baa01241b58aad108a41a40d08ecd10b3015c157926286d72164766895d02be0dac6878dd523fa2da627a83c492bb169443248598092343c6ea8437034221146c541a1809218f40d08f5d07f2426416f815e80933eec68c8d15201a01246028ecc8093343c6ea8437006a01241b5840a8093357c6878dd500ae129421b8fbb201a2da46868f8d03423d7401a83f906d647f427a885912ba1ef43d5894f2476052410b80490015257602b895d0169216627a87a90f7620c44a786d110b205240af92ed1ff5357e6878dd506d647f427a8d5e86d7343c6ea8057094a3eec070836a9abf343c6ea8057086e3eec8068b691a1a3e340d08f5d006a0fe48fe840b08963fec6ad87a7129e48ec0a482170092002c3dd883110b1012607880f31e3a01249914d5ba0d220bc42c4b699a1e37547dd81a11eba346468a8aad108a41a46028ecd1a22257636881c312ba057a556cd0f1baa10dc02d928f0942477c7668b6902bd06866878dd50d523b3402b84a503423eec0708437006a2ab41f3935723f9343e6878a9902ee39a2687cd0f0992118c0598a991cd1343e6878fba9a23129402b91eb00b5343e21b8abd1ba93436025893e9a17161c0af46958d2a1a3c15485e71d912c0e0498035086a129c68c8d15249e47cc4c38f5d160602cc7dd4b03a412020a4c3c435094e156c99888f30f5e161c9c145ed8d3e17b2403c3fb262517162228b4e82ef0a7c7dd415f82ee399c581815f1f7205dc73381811ab5169e24d910c82ef2a640af41718b8a42ca0afc15f02e23b2c06a8fb882e3057c2d38dd10126399c6e9802f1f723b948038057094a342c6878d5f1a22261c78d8d0d108e211442487b120d21eac857908d016a24b403f83cb047a04cc1a888070fca073c0b8817707f20fec7f78df91ff13436432815f1ba63ee477290071abe169c0498dd11cce3434688c4a5032207e4857918b0f5e1ec412c9069108e423496284d0930f374c6e88e67005e261c7ad93310f62211c68849879ba63ee477290071abe169c6e880931cce12946858d0f02de261c688cd0d10c9261e0178057108a212483487ab211a02d4496807f07960d4411e814b130d34366e98fb91dca401c6af85a70126125c6888d0d27364024808d003220d37466e88fb89f1706dc8b54ef78196020a772cfb9053e399c6e8c0e102bd366e1578f189b1313448f2894e9abb1924697415f82be126473384971ab70a7c803415f9ba63ee40af8d5c96070a5c7c5415f9a1a34448788fef006a169c04986b31abe057c804910713ce16dc2058823105a41a441787ad16063fe402e849f1cda02042f3825927620b9c86d8eca960719043598d07097a17e415d8ec70d1d057e6868d1121e23fbc01a86b31abe36246cd884710920f9c3d58409081613d42db8d5b02be43bc7c5415f8b6e198c6888d0d043a0884040805d1ff2112c0af86ff1605366e2d380931b174e6c4324d898b4e024c2518d5f1d9602cc02b8e670c7e3e2c6b187bd211d358e01a87ab104e43dc91d4d5f8b4e024c6888d0d086e43c47f74d5da00e0a7c733863f05323e2a564c49f086a2b2239ac68f08221cd26abc4790cc1354e219914c8b4f354c2d3445388a601824c2c4b71309169e9a78fb883a3122c2d340df81be07426a9c0ed1f7134ee24583ff0966111c3968cf90ea1348629b87d49a2f10c48f14d058022437a681c2a71fcd33ee17c8359117d07f60ae81b103f9239e4738ad8996720bc56c4ca99e923f140e48eb6991f1a1c8904c63a4a6494262fc3db24d1)) (q (ReplayFast.packedGroup 6 0x12cc6b0405f8cba02a478a80f91faa33cc02f8cf70bda12fc1ff844b0a220c140b0854f0aaa49bc37c852b22a117b632e80a91e2a03e47ea81a10bda03bc926815d00d6113c04788a104f2319498b45ed81523c540d985ec8cbb3f9c0d0829f1cbd145691693be88933a743d740f981f2397c0d0c0a925ad03e607c8fdd0342372c0548f150a22122c62c8f5525d63f2c0b081b30bda035c76186d11f123e0c7f98b5e834302a478a804308ba4a9422440f9883615fc0548f1502c206846e580430a2206cc07c80fd0a6e232a0d0c5151f9600e404d81a11d8613240548f1519ea33c403c8acb215e03bc0c885ed82c20c145dc90a303fe0eb41ab851d87a20fda28ac0a91e2a0684761816100c6129c1fd80510a2a41447aa81c917a247143dd90690f6221144758dcb086a42bc26881970ca22ee4432874f1fcd06860548f15034246ec7e541a18992020c0548f1518ca2d7a054c0a91f9623ac0548fcb0a1a068428e80a91f9612448fc8ec31b960ff402f87fb1642300c72f8f550b5e3f8c25a855f267a474c32e86fb0e5a26022d7d14f20ca1b420d0c0a91f96124428e8dcb19e6017c67b8fdd10be397c97d850d1eaa2c8420a80f30326347400887b50f5e218483381a11d86226c7f19185038616bc21a8fd50d8e49bc7b090631fd2179c7f382a90bd916be67b805f19e602a47e58fdd0a3a14345908491082a00440d08ec311363f8c42f8e5f25f63d540c988ad1b9600c444089871faa2e1c41f84bf0b5e14ac2eb8a491cd1226e28684910abe130c8c68bc70df639a20d0cdcb10be397c0548fcb25f63d5468e87af20d21ec4248851d0a1a10540088193164222b4679805f19ee015c50c80b51fc606845e38fd50bae10d45d3889a930b15ac9bd48ad893e12942508fd51d862d3c7f141a181523f2c6798cf7038607247f186bb1bc24adc00681a0913710847f44495809a357424a84c11ba9217e05490e51f95147605484551f95115e02e8ac88843270c5f543a3a396052e240914c81a712d426c40a981a6372c22b8e5f0932052c7ee80a908663f5407190ca8153052c7ee84571cbe034c6e584211d86015c01e80a91eaa03cc0db80e31136012c7c183a3018612ac68f8fd487470fe48d740a982963f7422b8e5f093206ac054414b88ae397c0698dcb086e052c7aa83a326ae491a1d1c4571cbe052c7aa81ab0aca034c6e584211d86015c2528499104620b483487ad016a49940e18149243e07fc100857907460f34456414b81a6372c2108ec300ae10dc252803d07f233d467880f3130a47f442f8823104e052c0a690690f1e212436880b524c64a3c0e382410a3926160698dcb086e108476180f3094a115c72f803d09ea0f147f181c90da233fc3dd81110fae021a22bc0d31b961084761805708ae3d540798193241a1ebc834906714324b047f181c30abe37847ea8433175604647ee445788ae13d46018837892e20da22bc09b034a034c6e584211d8600f422b8fdd01de10dc92384a507ce030a22bc0d31b9606942b29369130a26dc0cc8456930b10bc2198fd5096633e441b488f80fe4d243d4485f886e491c8009264823703cc01e81930236478a210c1d10106125c21089cf1cbd10867ee80d31b9610847f184a10106125c21b83f910be11dc26284bf26923fa47ea8831108e223c940921100b619bc2c0884310161edc539485f9fba034c6e584211fc612840418497086e0fe4679805f19ee04047aa81931a3a10ec3d787b10b6e4264423863322021342080c4970aca4c7460180270202143c8c144218106125c7ee843700be157c2618bd305be13fc28f8e5f1faa4d2402e849f1062108227fc3ff1da614bc243864509fd18ee09a9076822b01048d140df81be044408a40df968a044c5ae40d381be3d540d280d31d86033c0e9824982d207fa069c0df1eaa2a6472f80d31fba33cc67b8249085e10c47ea816900d62a3c7c182db054a3f9a16dc06b0ada05a42b281a501fe125c16d9003180615e40ea863b0a1e1d0c04786dd002611a62fa8c1084932a6472f80df1eaa09247ea806b02d211a47f384970522300c43284f5246d11a61528a8f1f05092654c8e5f01a63f7406f8f5502320664432889f1532397c2b281a501fe33cc67b816905223f9c1528f8308c22914022817f951e48bc00d92a08233129401e809f136e10ec4408ecb14cd037e54c8e5f01a63f7401e819301be3b0c252809f0f5e1ec450c88471fc6374c8dc924b136e10ec2678ecb1fa9037e0b480d31fba33cc06780df085e10c40488fd5107e23fc8b682810491037e8ae8fe30ab6034c7ee84a1010603cc54c8e5f032600f41fc80df038646143ec87db104e11a420586330b6e310c5af40df819e01940b480bf040a07fc0dc82cf2385034e34b80d31fc612d442f40d38232037c833857f01a63b0c0bf92931ea905fe22e848b0aca03a40d281691806138407f80910a06348208cc48b0322046472f8199032603a44328f55175a159422e8169040e341465140df891633cc67b882301be064408c8e5f0332064c07488651eaa300c148889f0aca13d47f380ff23c6471c2178f83148a011473340df9046122c6798cf702fe3d542b280df1cbe03a40d28c0301fe13d48f1842f09c21ac40b48d030122081c43283ed148905fe079855b130a277c0bf49858ab6) (q (ReplayFast.packedGroup 6 0x29840af41199b7a014472880c91d6a06dc08081071f6a00d40498437106e13d48fe8827196a21240f9805b1bd62d3a080c05101c63942028c05111d60462028cdbd00a21aec7d981011d6a4bec7a384510916026c6618cbf118e3c1c2d7815f0abe12d4069850d146a4cf400780530cb6357a080c0d700a336f4017809b198632fc04980ef00a2025c7d98107187620dc21b8fb5169a12fc78391a902be04047a3819312ba220235dcdbd0136035c142411981d2046216dc29f009104667d9803901260b6c7da8431019e1aec75a8f0702d204644fe815f009229cc3c8840b1eea16dc547827913c50b6e7d9809300d6026c06781691d6a0b6c5478d5e80a3024c02888eb1e0e024c6618cbf1b7a03bc5af8bd314d604fc44d849116c203da535c55f0986077c535489b812e143444d8b2096bf057c4ae8e51171e2d7c21a8fb50a1a294497a8d5e96bf057c2508b5e971f057c250842f16bf22040c992fb1e8d2d366618cbf10de125c7a38b4d02be156c43285a516be133c7de884707ce47342054b5f80e212fc2d2875527361a847fe91570b252d762d291e6969b125c0d984bf07fe025c2af8bd320fa121c29a9154906f1324251849f094212947de8fb502be3ad41ff8097146e020a35dc0511f66033c75a82db02ed014647580510d76201e8ce8fb48d7713244638491083603da297c44b08aa3ed40838fb289ff14bc35d88071bc10b6e16d84611f6a2a6441b8e5113fa3c1a16dc4ff05b636f227fc44b092e2d340af86bb0976157c00b84fe969b10dc5a684f523fa209c424895d251d2d3624b8c0314c33d1c42fc1c912ba344216dd1b902be112c6618cbf153220dc7288f0705b63d1c2ad81c911e504668dc8fb5198632fc4758fb30232064c7a3846110bd280621a888093fb27f48398fb293fb106c8ef8cc3197e10c424b89fd0322064c7a385650af24d243a48743108e21944cc900f061e1694350815f1f6e3ef24fec4310836477c08c88811d6a45745a74825892e300a164c48d0d620b22142ce51050a20945008f46850b3944142842f08663ed42598cf902ed0a1601a920d03223ad44fe815f050a1e9c411894f24761024205814904b213d408885b7043a2d347834285895e00d41fc805720d21b445e180b71e8e070c90d80f1050a1e3a4feceb50ce227f2500ceb50f5e41a4368815f132a27f63568fb4932b10cc9a84825891606943d988270132300c2b2936909ea1bf48f184331a763ed2356c4450966330c65f91b90a5e485c6de8f47104a1b3c26c80e31ca21b1c356802f1e0e298444346ad8d36111435d852f1d6a12cc6618cbf0d5a33e44ca8fbd00920784258863521752096259852f088a1aec6618cbf08de166c403c1e113291ede6618cbf078a4cf472887b7085e11442228fb31f6a19c475a81df255a035c589913714011ede245855f0aea4cf425a8d0f01a607ac0fa92ad0aaa1cac31086f30ea221940a9865a8ce3157c5d544df93fa3eca253c1071d9a041c2478049094e20940af44a79b7a10cc08387b7104620bc24784a7096e19c426f47b78ff20d9c7ba46718d5a041a253c433094e4844247803508b6136c23b86711046102427a91348ce33ef443287550c6a129c2bf83fb100e41fc2c08f47173e06ac4bd8578820f024c24f8dbd08661edc26781071ca2024c3388b4f92ba057a3dbcdbd020e394424c8093093e10cc01a805d0836211c422884907ce20bc3d58409242201fc27a851f029203dc2a7410781262d3c049849f086600d402e8cc3198232fc65e9243099e1a6c5ae8f0716be1ea43dd883100fe0204908851f173620b43db809f1a3a064408881071e8e346c5c7821515623ad4041900322a52e6e68b840b1f5e3ad44328bd30b4a057a5afc7b107ce347468b840b1e8e13d432a8c03092e01225aec093093e10cc921869b006a330c65f8b5d0f521e9c1f3882f1a2e102c90884f50b6e195428f92b90092125c3a4939e96bb01742198035010201fc0d981050126127c921869b1986330465f8cbd17720c1428886ff16ba102c4119069105e4ac49088eb50a3e020c24b9003273d2d7602e8433006a020412c807f029216dc10e8b4c969f10cc01a805d108e212492783e70f563c1c205808121f206cc0b085110b6e09645a6d1391ee919be33790848ce3024c2198bc11e0e19c45b492468ce3157c24f843300ba0fec411882710920b7c75a91cb098219c25a2c4111d8d2b2e2b287b48d2b018c2558694932b2d1c5a1815b13292b2615785de94e71294411882720d220bc4248a45a38a2b642c384ce848f091c01549df8e661d724e7c1bf2731260613c895582d2278c54748cb8936025425d855f09fd22b6351805e9143025c26290828ce3134441790691d6a02dc05a81c31f7a19cc3388fb51016155c6f0485f8abe06940b481d7173603fc100818b002200641e68a45011d20de0b4851103660c142aa895504f246023fdc47124051b5636586d50bc91ed61ff84b3090d06ee0dd8dd083430ce4195828280bf068402f46c78a5e12ec0b085070896447c9d092b70aa6145c2fa87250dba2d0c2b49372815326dc21d8a670f623b2c054405f9cbe20dc02f465da38a47a418740a9908e0c3a02fc05f1fc602a478a83bd0152144478a465b8e86196c3a48b4c81f314441de405f81f23f5432e805f0bdb) (ReplayFast.packedGroup 6 0xccc17e82f9188a0b0c25586930bce421441883e7081616dc11a463188863264025809500f21644663833506660cdc3188ccf08661a14165847300ee247422d89ac8d0b110c4b68c988c6333ac31a848f0886326402580950b22331c32683f90db61b641ff8bb1123a311423980550962192c3da85571072435a2c8c443145a3262221c2130c624f4414a8bf9275a01421a9c59106a6338c3428c99053e2fe402584430c2e4e42342c59106a618c614c8ce286a7164432686b106a517de14f85f68b231adc3598b810b2226c45dd8631054a0a9c650463197e20a8c600459185fa0be45e786af0d664d845068273170208b4117802d0b6e164414f8bb48b2316445dd829f185a302461a8c01086e102c3a088828bef0a746004597853e30222c8c29f182d151e26181df12c514be3008615170d149e1628b1289f708fc12f447399d60abc6224443809647d220bc84925010dde21b92a886b70be417f882086a7000466b4321866a0cdc6228bc90642331c9e1931100ed0c86252843709a2211c93383c4850b12842d284d3112e1642127c55b23cd092e2cb83df02861d8436b85368473206400684410f3211c43248415082e13b46c64225886e00d402b84a50caa134478c82232552211411e835120d20894221422b886a015c2528791081619542688f1904460c5c422823d06a241a412e8225816a1fa409fc3cb02662012090c4370445040e02b8cb880570c84081824b07560e841d6837f06b615dc3fb8121044a08ac2a3853d03f607c41f6921f027e08e401584df08e508e690f813f0aee140c11582290e060be400b801d06ee4d0412782390426172436e872706a613ec1428ae115be2b443708900850b05cc14244fb962a2bcc58b85f715f50d4e5728aed15ce17dc577428586de2054484828516662cd457b83530dc21c7a142c3c7050a2bd45958b2d06a61df434244738af211cc8c344ef853e394a26fc46d0af1121639d899886ef1c4c479434189be2822129c6e50e35093e1e78253049d0c8612583ab075a15242bb4285826e161c0e787e50fc6215c40985270d820dba132c04504c90936252843719fd01961e883cf00c9089e451889d10ba25dc2e186c309f5088e2528d88841f020c7e34107890a4562015c48308fa00aa081c4ef04960eac1d083ad06b60be42bb87f70242140c2a485470a7a07ec0f883ed243e040c1078223044e093414283411136041c2da91fa841f0e8490f83ed07560eb4107828586424d042ce8376841f278c1f983ab075a15dc38282f9041e14bc9b48631050a18b2318c63111621ae22fbc6e10a3514be1078341090229242fb85b484cb099429748f393420dda277c24b07560eb462484970af104fe09f810309de15321bbc7110e2e0ddc6468d5911fe23ca49dc341232d23fe47f893b02e62b6c3be8ae092772c5c3be8b1091ff2bac3be8aee91e72b7c58a817315d9231e236847f0cd1229603780c0820f11cc23681069137121423f810686df0f1c1b74881927624f4015469988ea1a62032c065017d217e32b80d0900f024c6e684351fd51f2e56d8acf0b122b8a3dbc49b0cc11946235846f0b3d0dde1bb865115e2161457446ad90ca057c2d280928ca3161c2c48b2e8b8b0abc5ab4253879e094c9a0456b9db202cc70a452f841e08c2253c46d08fa15d2125c35b094e092a28dc23d120113fe11e8efb06a61b9445244a7894e07dc61f44a7a32a1bfc25344df88e24d32253c11f0aed0dde59b8b290b1a2baa190c71307a64d02142c3cf0e2a09549a0424b82c20c6a123c29d1cc108661e68376831f063c10c8b730b1a2dea10cc5890b0e2dda0c7cb5316a216145aa411b9f921a7c7e141078496091a028c051020e3ecc845810704323eca08cc9871401041e0838e5100a20502083c1191b7a00d408d815f00a2063c0498107094210dc7da82851d6a020c47f8b4d0386074c4038f06850b04646de818f012610dc08d815f09420fe402b828500920c847a386d117a241a4328925c864304646de818f012610dc1428049054a3dd408d815f0942041c7da803500a2330c65f81a506423c1c29780c315ae0f9c8f1840b022219546c442858232063c0838fb51b7a024c21b811b02be00d424b82851e8e02642b28ed31f7a219435085a5255234443e58259038616dc10e921b21fe3dd2142c1191b7a063c049811b10be057a0c7c09b023236f414280512715046e028811b012612d44e3411b8232063c7d9811b198632fc26481070d8e3ed20c7c51b02373c1c08d8119198632fc0c78fb3020e3ed4167c55f089613fa0c7c18f043314348bc8f611abd063e028908a8237014425a84df0232014435685c51f6a129c728818f023619c475a418f89ea1eda08dc05119fa006c0068b1303be04642e28fb5094e39446de805d0d5a0fe401891e3105220b43e4818f1e8e046c079819302921e5c08e820506020864167822d1ee9063e0ef8051096a15ac0c746ad823236f42198fb50b8b171435641198232014441bc1692385046613c8118900f3d1c24ac55b11e5046654c8e51052e3dd2080c095092903de0b4806b089a48a2028c0511ca204647d9804d100e04647d980511ca24bbc20d80511ca2040424c80f700a2036c72846bb8abe06dc4b4411980a2394406d8101012601447288dbd01923ad408c83c52506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d242bc88470e861d240108685250226640af8a371ebd0b9e7a382e71eae10dc63f8c81016630147af86a101610b9e63f8c8104d725a42b08563076507760c9819104d625a428685610ac64d0c0ee81b50a1a0b9a1d9cd8d21910b9e24882e70d460a9464a85e31e890b9e3a784911922178c7a141dd832600dc173819104d625a428693430e9e158c2b08491036a07747a88c7b054a178c79c41dd87e60ecc28693430e9e25a42b185610922077461e8ead0bc60a9475142e784d610bc21a82e6803712442b085631b1a104c28c801a85cf064c0c8896908ee15842868b21032215dc2e382e7190a321c68942e78a1a2c842e38491082a00340c884270e2e06d4902426b832609ac17384371e9116d62f3926e803711dc2408a490bea006c2da4429892e1d3c80191fb0af217d423b8c110037006c21442e784d6064c01b819105ce3d241accd550e9e125c9a1857909ea1204504869b241e12847a742e784d6132403c809b032600dc1ac80ef032231e463a8f491ea23a9425282e701850d6626480831e9109ae0c98037020a06440da880104d6215c34d83f306b202cc75483b3894a015c111924b02922114874820086b31a6c0eec3f301aa04e4101893103ba0d64171916d04b2226c829435985720ad40ad829f192109ae135874710020fcc42b888b01aa0bb417482b906fa0ecc1ac827312f909ae400882110ae46841f98883112e228c14f80b319220354176820304d633ea451cf650d3e3d9a441c883111702cc7548f6511161a8c7b4488b80ae3c6414692a891070af4445482187e64684400869b1106225c41082bd2152425c06a82e322da01bc12c8cfb11370c5c64348218166208244bc821053e3dc4251934b2685220e4008857886e208614f8f64903322cc100480187e61d3c3e2d1a124da1acc50487c50c8a4b1c40044178d36105a409c3f301aa0bb2402ca490a12270c8e947e3891a41e2241c561090611dc0b847b580520054118479988fe11b4333476188fe11b439d86668e9711fc23686648e8b11fc23686b30ccd1cee3a2874b13311c6e37f831a8dc3032460e46db83824e62361c72d12b505b622085091641047e08f816c89af0f1c26b81cf0fce205a05fc0d5263a074c00c80be8d83032c0a0414b8982208c0a584dc80cf1abc13f80e71546019a227c06b089e023a342c4a112ba016a254c2af095118c6394836e8bef0724368855b1765164691986d082eb1b440e4855b01e605d43dd44dd8862472c41144d9890241f48c844a9886e015c6b187bd24c5124e01a90cf247511ee22c8a5088e716945c542e787ce089420540c5893245a2036d08700da0b9c062826e88cb1b942728840888f0cdc027918087b70f6c8be444386ba1be4232918086170c2c4618b4a875315a42cc4151826a054219bc6f9257d05660c28374828b1be41ae831c811b051492b408987522842034c9df12f6199a033c08d00d2019c044408d811602341368158864312942518e1285ff10cc05942fd88664212177c63d0952210a0dac1b500020bbc5c0807705f21d9465582fd182e4eb46d242fd85f21d948de42ef80ee0d4c9ba42cb8c6a12c442141b580ee0b2c9b081b505320a7465042cb80ee2eec2fb422b957a01da0c3c6390bce128c34f867a820f03b422884e081432a0c05040bd801a46aa050ca0d11a501de2218c990142335c000864d00ee31140418cc700a64f1203bc0a119ae0b2c6678447179200042218c99175e0bbc03b804b00a62fe42398cc680ef0b2c19a8337088e02b403b80a119ae2f24667843500ba02f40008443175e0d4c17782fd05fe041c1908cc7006a11cc5fc81870d3e33ac6a98823045511ce01a843515620f9c115432188864f1464c42cb888e2f240508cd7088632641908c45059610dc86c8cc68643028466b80010c9a110c64c80831762014c66342cb8142335c1658bf9088e2f242218c99094a11ec190804f18aa0a2c63b911f0b5e3372190c0ad06a60bf417f8321020e423415490a108e511ee16580a1088e335c2528bc900ae2fe42218c99001a0c8405a81c3051631dc3688deb19b90c8602b87bd0f5624b412c939085970ffc0508cd70002110c64c8095009624745d88055115a061e0508cd7188a12942238bc91e3213442398845064241a466e86d1016a31dc0e18186817b111c5e480a119ae00042218c9906a60cd419980bd199e12fc25e8c4519d60b2c02b869f08e62bf478c80ef085e10dc4ac8cc6817b2f2423d84750142335c000864d088632641a984350926020c2628cc719d6014c34f891d017a11545924493979201740508cd7086a124c66e841b08f611d42218c99066a0cdc6228077123a012c0278bf918aa16bc1458c768927028466b8001098613046228ceb0d3e11cc78c44478886326413c8df4814302845e480e906a62852050c4431932111c0508ce2888f110c64c84d9009e31542498bf90b22331c01a835309164c341458c4518ee064c2d7809f19ba1ebc0698995088e333a26cc45b0916164466384d9199e10cc221807909262fe401a8baf06a60bbc26e8c4518d24d2455844dd8972035c26e44d9891612cc1a984d889270d4c2478d3f088632642c880790c9a012c318848f198e0cd417e833705fe116c83d849300ee041c2218c990b22331c6678433096e012c01a8353066a) (ReplayFast.packedGroup 6 0x462060c3fd08fe11b406090f5205903061fe805901c20a7c73c405987fa016423f87df1cf211b402f80c11f3243d414f902c81830ff402c87df1cf2017c0da80c1205a34d408cc6b30ec20a8443240c187fa01643ef82a51cf1016602c874d00be11fc2368015018202cc08c8c5d21ea3854727803f06ca0b4c204436580be06d408c86b300b21d3406080b3002a317427a8253987211fc23e846d0806008c23a913f0ba228c42b94119802a4a8c02f80590e9a030405981b51d2a2af41ff805f01663a0c70a8063187200a400a8d83006a236416984090f22102c1298e4f0b6e1c9c13982331332046446242d387fe3a0c23e847514e61374748425380be16f47278273118a16ec2dc8c3307fe094c47a853f0c1a187c47088ed11e2139434f8b5a84a730cc61b825309fe227423284fa82331bfc38286f911f2237447a865309fe3c62060c0590e9a017c2368029002a007423a90870232030416980a706ca08c430a88d886cb0d9496d8fb086cb0a7c96840c18232007423a805f018207640da83650fee20046b382991975200600e8475210e0ad420183ff240217fc5f2888d20a64bfa3fbc01d08ea421c15a840307fe48042ff8029002a09cc19282330c520d744464365823206d402f846d08060ff41b285e50c7e1fdc61c829f1acd1fde00e847501820764884888c8f8b056c9434365803a11d484382b5018207645f286c90e061bd4446905307ea056c1b241198dd6017c00e920107fe33f443484750182074c55e80590e9a11fc236801518ba43d43e28119007e1fdc2db8297081638f47418e911d2e208c31e89488fef1acc3a541199f423c147a28e4f1b763eb401b80b102310166375805f0fbe3a2c14f9049036a01643a1874480b31bac6a8847d08da100c4cc8059268d1f7e00a92a28e9b1bac1fe83ff0e9a37b480d84351bc51f1600a802722851e8e0a4888e8e9b005400e90fa8dd74db402f46cd895641aa34bc6a30d423f92086c4910a1a0432342c573024615e2266c4a1099913ee70a8e831b06235c64b42438e221532120c24304821e4a270c3f910850f5e3958a40872f0a7c797432393821dfc4df43078dd6086c1838bff25b10b461a3810f0dd60e74168408997420e5c45387a3172a2e7c3c5834f0646022482e8b7e86472e7c5ca8ba1072e229c3d1878b06450e5e5ca8b9f0f164b82044c39701122e8a0c2c4a324a902261c1839517222dc40c283d70111136e0fc81f3031d11be10f807b09f50c263d0814e833b0d1c184419b902e1f7c0ce80b103350d8e0b9836284bf1bbc10f825e87831c34122813e86c704cc26b4155807e483a015c155005506a61e0823d069645ea074c6410d4e1a3a048c1a90e99022e22e816901d211dc04884e106a6136c102836305ba1a5c2378a97011648a402286b10c1113b6326860889b7117407484e102d202443ea814308ba03a42708169012218842aa84ed161226d2237c46f09c20cec10283d30faa136c27685e38c42155226dc5371612167a23bc717263111be23b846f09b5177624188a08b9702cc35a842f1ac90d063a7834088b3158c396857a8683282426c83408633158c2bd41d19b46172c24b8bbf177a02c46ca819102c20c145dc90c118ca144407c86ff22760c644598d14816306440828193016207446368da308b21d3c2e5445988b2172e14f8da8893b14349a1445987e61f120e8c1d10326116455e8f4c88b32af4171c19305c63d4422c86a31ea911660c982e31ea211647a48169054a3ce4022898104f216dc22782f11e95116622c8a51054a3ce222fc6a100bd0fc60ec892486b31a9c4f342e3832606440cc82e311d63d22171c64d000200dc0288359085e10c41718f4a81bf041427a80df066e1552171c4970e9e15e423b81dd0851074614f819303a2117c07484e10d621adc7a841d18916064c058810503222ef46368bbf1b521d3c21386b12006190c330417d88ee4da2058c1930332064417180b102fa0744753417d82fa074414f8eac86db1b140ad83f082fb1d3c9b4847702fa074475240b185c602c40c98199020a064474f8093093a3d343a7934301aa0db48d087f712610b8e0588193033204140c882e301263d346458c89015a0fcc1b6829f1eda125c3a78d55084e4d0c8d086cd063a1fdc40c436d991632241b6849d853e3db21b6c4970e9e172c7f642e3832606640c885dd05c6320463f805101da0b6c1b685cb0d6a445a213d1fb240a140c68942e388b606440c980370bba28b40da84270d0a122c02b80ad093a178c07683f312621b3c10181490386317c05a82e30f7a096495e45e39e9210cc7a544278426122c0308685093a178c7a48c7918ea31ec7a58f5307f2109c5588f512692155c980468589664e1c67c829f1ea1178e07683f3256624c224ec49d0956136c0768f4a8bbb122c0c98191052e177479e896908a211dc26d80ed1e7117760c9829703323cec6398c71013606442ee842f08663cfc21493870c1117760c982971e7202b405944538916114a213c74f250a12049b442e7949248620eec7170e2a1092058c19903ba0b6c0cc819303ba02c497c8f56816306440cc819303ba0b9c21b85dd02be157c21380b08bbb06640ee8051086e06440c9803705ce31fc64084a10d0a483c92781111eb2088c2ee8ea6884f10dc24b8c7f1902)) (q (ReplayFast.packedGroup 6 0x15ae06383fd048d029e2368015014d0c2e099830a848f4aac14f82468a7f13bc068436386c614fc54a8767152114fe3b8877d158d0d8e55f8ac30ed62a3219cc965128627e41b18914814f02ac0fc80a6818f031c2df421b843608744ee40c787fa14fc6658cc70baa3ddc063873b052a3eca063c0c706710e46517805906bf289c3c08a1a818f14fc063825906bd0ce61fe853f0baa3ddc2e88339018e016420184010ad6196c52587990c26208446f821b13e6274c1c88357063a0a5c7d981bb1ca5196e23f846d0c2a199a2b5ca0f0ad618643064339818e096429f805907c20ce42df835f0ad6196c30687830c32292a1afc3fd08ea10bc1af8cf91f850d7e1fe83ff1f8210d41af465b8ad6183430c8a428ad71854309856a8b7f0ce4463435f86be36fa2a5c67314950e961d28ac70ef22a421d2c7850eda2a5219cc53f07fa331c19c435f802a007448243398a7e11fc236840307fa008c23a8806850700a400a85d50465031e02c80c706be222c1418339131a1e343bc8997226e268a141c35f018e11fc2368283074a44dc33243a58506222c1af80c70c9a016423e846d0806008c23a83ff0e960d4c3539059074a266c5548623148e196c1fe83ff0e2e349420e8a74874b0d3c3b98aa5155e1b8c2d5871d0b7d0a0e445835f0506016432f874d06be031c32683fd08021c4c1ee872b1d8e152c1d2488b86be031c141853f00b211fc23683fd080225fc19c8a250e2644dc3958665198e0e92421ca330ee2286a40cc35518f9152e9ce88a686bf0d7c2a546eb95861db455f454b85060164375897e818f0a0c02c80c712fe152c375c99f0f0a26322a5c0590a7e0a0c063897f03421c441fe86f30a96265c3bb89a3198e222a2a5c0590a7e0a0c063897f03421c441fe802906a6197c39d84431f660e4c4bc41a192fe266c3c5898c818f0a0c02c80c70a9626a437581a110311bae02c86eb138a1c4c23f84750e760ccc1a9906f13761a4c3c4860f137d1bae3bb8773137618844df454b818e0a0c29f805907fa152c42186eb0e22228a421c53f07fa1c4c45146eb87fa1bac4218a2714660d4c353860b0e76288c33b8d3090870ff437588430ee6226c559484387fa226c55d47e387be41ba2a5c28300b206842a586d38da61c6655f878b15211b4e44780588a9701641f4ca2f070728ac3be8a1a818f031c1af41a188fe11b4310861b0cc105667e482af1d6d031e29f80c702b211b41c1886d213e46dc0d04383818e14fc14183e907fa3ecc133c2d313e20e4c4e4415987fa215a063c2830a7e11fc2ea83830fc6175413b854b04ce09e402c847f08fa11b400e8475004e210c33086210e32031c0ac86d306e9210e17d847f08da100c011847510da0cf489e454b88fe11b40148015015619a411a92250a950e0e13b85d5050614fc014801510860e0c11a86ff20e20c6a1c1c5d508fe11b41c18664900f332c89e438384ee099c13c83fd07fe0d4c3588623112e03bc46a88d111b20e0c403489787fa007423a80c7199622fa421c5d5118d1c6607788428507225c141835f88fe11b43338617118d0a0e44b835f0a7e0a0c38c83f691370d4c665873a8e330ff445183fd19950ce623f846d0e310a0e1af853f003a11d419e833306720f3c1e883cd0e76031c44d847f08da19942ea828291371ac41af828304f2226c0fc916b01dd226e464828711a10a0e23683fd002a0a0c8868856912f14fc1fe8029002a225c44d865f132208c443b897904423dda44dc89b134601644cb87751319229e0008d269137226c44b853f07fa1c4c1e983f71147331c39d489b912e016419583611336226c4cb87871319226e353906f13461dc44c6489780b2267c44b899b0efa263244bc059112e11fc23686130cd1225e4cf89970f022632447c77f0f0a2a32446c71311171cac4cc4883922607e41dc485796b2394a421c8f911ea1dfc46a4821948e292c3b38a4e90330c8c4d448019002267a40bc61b04591fde3fb8aaa900325fc3bf899a8fef2aa43bf8a228ad7283c523877f149514fe359805908fe0ff423a856b0a7e1c443898d29247a34c43508abb0ef72acc3b88a888a7f11d423681b5080611fc29f460d8c1a2adc559877f144d1d863b08a8d15221dec54447618ec22adc3c38abe8ec31e043be8ab28e9b1bac55d877315651d164ec877913d91bae37587770f122b0a375ca330ede28aa339c07b124d18363068a2f0ef628aa306c7890f062afa2dcc789151915ae35984fe8a7f008c89e874489ff11d498544fba0d220bc33944dd805e22d21b2d19314250b4e1c183891399094e1c4839b140d030623680150155016602f836501820164375847f08da0ffc07080e701aa3a2c7418ded1b06385403182d3006a102c2db825309ba45bc74a44dd8d3e366a129c05901c20d9406086eb1d160ffc74180e71b06035470a8ded006a0b4c20585b708fe00a400a84751d2e1abc8a687a7247609641298e950ff208c47274465827e1fa412e425381820d9402c80e101ce360c1ff86eb1bda035470a8e8b05a63a5c35791fd09ea06d412943658182016437583ff06ca02b402f80e71bda02ca054c431095602a490643658182026c02c86eb07fa0ffc02f80e701aa37b42b541198baa441a060c05f07fa01640708e7901823e6408c82a5205904661fe8d351a66) (q (ReplayFast.packedGroup 6 0x162053c0c70322029c38e412d874a28cc517876b1435029e09680a70e22031c0c8847d08da100c1fe80150802009c37981b51332344c398818d015608b21a2c39114661dd4513422d845a02c473081951c6108b678b8ef1032e3872096c22d014e031c0c88015004e04b2116c22d014e1be417c8711018e064423e846d0806100468983e50ae904b696e812c860f1bcc0da888c845b031c114c1910e39089e1168ab70f1a2a420d6c3491449029e0538059028a0fa402c86d3028b05140d641bd8e261cac1a98998828b06f402c80a7018e06d4421872b0e26064423e846d028906f602c84030f161e240de834915121c4c3958353120506f60638191094d06b606380a700b228ac0c8847d08da0d2454687130e560d141a9814593321bf42ba40c780b2100c0148015080206b40a281bd018e1b4c1a487130e56089c546834506a6344c4858234844f01643a681ad028a06f436983490e561c4c2b88213080610041a7878b0f122a2452a83530dca344c4858323044e1c7a063c0c7028a00a400a835f0e0608c2063c0c707fa01640de80a70e9a06b4183860d01a2051411487190efe195c54f435f818e0ff402c81bd014e1d340d683070c1a03440a2821308061004400834b0f6a180438c87f70efe1d0411f86eb11be280c12e83bf0fda20741f141bd828a00a400a83830cd60d7c0d680c700b206f41eb839187221e343bb8a94837b051410e835f018e11f41fe86f9066e0f940de824687070d7c0a280c708fa0964310838307621be419b83e504e606f433943b1828a08760148015102e08d20a2c74d043a0ec48c081bf02890ec610e81ad0e9a031c02c86d3060f01641d886ff156a0d2210ec307043a016436981ac843b0c1c0d68059043a0e061a285b915110d163c6878b1565087602c81ad060e1d341a487130ae20874201840106a6344c1a2878b13ca08841a4846d07fa3e141c08a03180628a21a2c0590692276454683530e261cac4cc86df068a1c7c44e87ff20a90d261a48a950ee62a321a4c78b0ef22b0a183c1ad018e0164183834906be0f5c1c18621131a1de44d14383818e0d7c1eb81ad00b211fc1fe847507060e44307930b0d1e17421c8cabb0ef22a221c1c9970f1a26321afc1b90e990d26183821d0b6e06b4063805907fa0d2410d8ca486931bcc388840307fa1004689899907ae1cc43a2821f1f0a0e044fc877914150c1e10e81ad018e0ff418389e9068a1bbc1a4899f043e3e5c1af8607155608fc2d585c310e21fcc12e435f8caa2ada1a4c1ad00b21db45484307835a016411680c707fa034432b821c845b1e143c18a88843b06b405380c700b20c1c10e83490dea08b21a4c60d1002185c550877f153d0c1e20183fd060e180c191ca810f162a7a183c40308021c4437a8a810f1a1de454d874b154908760d68059043a08b65508785150108760d6834b014e031c02c83fd0daa1bd430680d1043a2afc37589e50e82323c1838322843b01640d6877f120e27a20d6c0a7018e016420183fd035a08742f286f50df61c0c5158a2f0c1a273406886170e8228ec4bf421d835a1d3405380590806100450f821d06a608b451785711436284c376835f12fe1884515877114661c4c6898349139a2f34110822686bf029c50f822d145e031c1fe821d01a20d4c0d6874d080610041af83b51a26086c653435f814e1d341168a2f0ae2284c3768a1b035a0d244e6821f06be0e0c515435f87fa06b4053822d145e286c1a489cd043e3e1406386f30ea21cc416989f08693029c06380590dfe46043a88a2b0e561dc4519422d818e0ff442f821d835a1d3405380c700b20ff4513822d145e18343298f97069208744bf4349814e0d7c02c422d88060ff42008a1b0eea1e1c5198a2b0e260f5c68981c10b2e34aa0d6c74d005200540d6822d06920e441d8823486931d340d6822d06fe029c50f80c707fa03441da89cd0dde0d244038a2a876b0ec432b8a2e845b029c0d68a1f018e0ff41168a2f10be0e421a4ca1f042600a400a89cd04660d243058803144621742d585c28723029c1c8422d835a1d3405380c700b215c450d8a13045a289c3ba878714660f5c5154383844e2f32116c0a7143e1bb410980c700b208b451587711466089c3958bcd0ea21bfc4e6422d943e1bb41098029002a1884303823314460cdc2d581050b86214427e41ad814e031c02c81ad045a1bec3a88a1b0e5628cc3ba8771144e184c515422d814e0e440538a2f00b2184c1c141ad8e9a06b405380c700b2196c517822d045225fc1c8821307fa034440386010e7e28ac9c08a22845b28bc02c8029002a0ed4116861b14561d9c4c98a328cb707041fe83b10cb6197a1afc62106bd201e01480150c26188411847198e3201623ccc2991eed1bd620183fd0de91db63c68621156d1bd637a85e48e9b029c49c80590e9a252c3c589428e9b029c49c871d018e016420184010e22250c3c68779128e25443a5c3531a260f5a371c53b0ae515ae389847d0052007423a80270b36051c4ba834320a622c2053c0a70ad5135e544894713c22aec4ff896b123e0e2c0b981330b12135a2b5c6e30ad51c7623e84de8dc7029c1f980c70ce70ff432fc4ef1f8d196e1398b0a879f11fc23a83cf272d034e22d80d28ba31744351869d2041174680f86a1205516fe20184011a25) (ReplayFast.packedGroup 6 0x1e343bc88f1037a23f20a2c78b11e9049650b85851465043e1d289a2814b043c052812506ae0fdc09280a5028a23748ca831d07a207fa092c0a5063a22f408780150052007401388cd11c604941e688d107160142092c0a503da051446e86fd021e01641fb832906c2223447a877111f902960f6810f08da005418e80a506fe0eb4466874f0c12084c10e88db11e9043e0f681b5076a1bf444688fd11ca11d41e182dd036a07b41da86fd111a016400a831d080600a420080270ee223d438886130a9214ec33586dd075221dc0d48125116e08d446688bd021e3c021e7c77b0eea1dbc54643c3879e01641e188e4879f06d40f683b50dfa223447e43c78de622321e1c77511e10efe3ba8058876b051446e43a18dfa22321c3c4331bdd0c760f681450ae223720cdc76f0f0e2a520a2c14503da100c014801508020074013805903361c4c395831d11c60e1c47881b50f0e1b7437988f4870f19b40f6872b0e26100c20083530d061b7447686fb0de61bfc47488f5119a221443c8bcc833713d447e88e5014e01643b8877511ea23c4309861f033508d61d08386828b13d40f688c5028a0c7447e823511e20164053876f11ea189430d819a846b185c05386230335051646281ed028a0d4c310805911ea0ed411a888c876b23f43b888e4828b231427a81ed08fe11d41da868f0c1e1814308819b02890ed61e781ed08fe007423a8ec7014e33f41e186930c0a18440cd43ab8536014211ac1ed0dfe1bec36482dd06a600a400a89130fbe1cec11a8608874b0e942c48952874b15fc2c2835b13110e36219838c874315fc2c2835b11c10e7e0418ec0873b020c729439b8d3e39721c6c4311b850e1e2c488c086df100c20082f9274d0d8e041811b1f8d0d7e7a68fdb1d763f5c0e4895706bb0abc75d435b88020ffc0a18536818f031c0918a2e825b048c0968ac6869f161c53e425f8ac2097a12bc35b04ad0d3601a8a70868f0d1c3cf42ef87f60bba1a5c03908150d0e2e4914a8673176c280406f80de346218ec3d320dd048e39e8122863700bc55842d785024c6a168c5610d79098631a863684bf1b5c95a425781ce2b02125c471160508a624f8a66844f12b4299421b87f64c020f8c28b241107b609188f88353086c4c8822112f1066e47488d9080e23720a3c34f14a9048e23e846d0af2031c0a3819b00b2286c3c08a270c26287c05381a9024607b20d4c0c7028e06a44e641ed9426101c30f8a0e8353031c0a3819b00b2286c3c08a270c26287c374812d1466181c511847d08da15cc0dc81a50a921514514890d0c42283c4f8834712fe0e342374147833604b423e840108ea0ffc0a3833b06660f4c1e883cd03520fb454a8a0b12e6167c37c853713da29f41c68d0a828f051c0cd836107ee11f423681b90af1051e0a381b70181051e1f9819b06c2051c236819b08fa087437c86850635051e23f846d028e199c0da83f307de066c1b0812d08fa11d48c081f10e3a07dc0f682270a76166c2b5929e844f11f42368572828f06d41f7819b06c21c4423e846d0052007401382d705ba08a438e81ed0c0e095c1a186e3028d07c64f6839b1b15066e02c819b0efa031c50d805903361df423e8029002a007401381f103220d8c3b088e307a607cc0fd8965031224541cf822713f20bcc39483c70c620ce440a857f0e124a7c8818687150a09144d941f18052005400e8027128607e4471419d879a0d5c1d083f6833704b40638a2b15860f4c0ce835703360fdc1d5871c8337031c515805903361d820cec9e5018e28ac0ce839d04bd06760638a2b13ca07c41258923033a043c12fc94b03f223d2125c0c7145608a623e846d1235089e1e9891683e3031c515812d15860f4c23e80270ffa1c84113892303e207dc4b78189129618c448b8a02844f04b456183ff044e04cc09a896f049629d2113c0c71456279447a81f905a2252a096c0590ea604b41b1419b85c223d20b9c36f02e6066a0d4c47f08fa0cf41e68484825b016409681a90ed21dac54441a9956e1dd4548412d8c3e184c0968aa10ea6029c23e8015003a11d41ff8a4b080e299430386210a9214ec5488aab133e023c2a58a790b32161420e8de6825b184c02c876b1502187c02c876b0ea61c2c23e8015003a11d41ff812d147229542a4853b122a188453685990c0e26340478135150a01ec1a8841d047e4a645ea8de710fa1d5c407412d80b21dac05384071471031e02c83e1018e1d4c09640c780b21b4c02c80c70c26089a063c059044e031c563860715562a8405384030802188430f899f1496101c53286f711be281c11f870d077e0bcc2a48927069a01ec29d8a79026a10e40a841238dee048a063c05908060ffc3c28229018e06a44a183a5044e416c6478613150a1b2c39b8a810c4227e44c68387069608fc30f8a3906be152448a807b04be2764091c35d0246201c18e41a9818e09840d443b1949e2a942038a6884c301643c283ff074a089c4d9824b14da188402c8227131a0d2c11e86070c26187c5428a8114720d7c20e85490bde245443e87f304c106a606380590f0a089c4d989650c42263402c8227074a100c20086070c3e2a1451c870d06be152437b891511be04cc03d89f905e606a21c1c967080e257a1afc0a700b2089c52a8613069f101c54043499536101c52f40c78da6)))) (q (q (ReplayFast.packedGroup 6 0x2ae4907900b11220c5c2d586ed109208fc3d5892906a20d320d0c54f0c3e15420cec0210ae5066e2ea911c831b102c27d8822830f17cc0b9c0150c82131404b84970bba44fa0a8c057094a211442490690f5602dc05a923b129e0ab415581331515051e118822f04221c1436e412d85ea0bdc3c7412586fe0dec1c741238e022812090c2af1fc1044e7e280831d79043e1c68fcd086e3702063c01507b228dc43940c180e245b425f82a9030e10b2055c2a300a1029e14e8050814b10d4855408f893e472c92e40598e2e090a00ac015014d00a624f9173099d008e01a8120803b21148054015818e007400a845b02250056011801d014a100c014801508021c4402c808f06a60b8431086131a26048c07182330c11023e27f801c80b3007423a8059037a4c2a02cc059043a023c388810e811f008c02c80ab07ae023c00e80a5043a1884309812301c600a400a823318c60302091c029088503060148015046606a41338e408157007423a93888047007423a82c8803b00740558023024a0162047c2fb0e62048a011c02303f20292011c0c1094e023c011402786620cf41fb402381560074052847f08fa11b42018029002a008c23a80272286151429c8599025a07cc499817300b2066c1a986230c2a0b841198c3b227a06a4657412d8156094a092c21d0c3e06b2091c7110de62662055c0ab0e26100c20081b51a2502ae055812307ae049437e80a508fa11b402c81ed03f215d2092c0ab1569048e389872b046a0074052847d08da1a6c1a986230c2a187c89b899907422c2c02c81a90dbe048c52e857503f204940d082d3134a146c501412583220ffc7c38093045206dc72041238e26043e1a985be8157007423f846d01561874311866481570674389872b046a06a4389872b046a0a0c326847f08da100c011847500f644f2047c461003901ee0008caa803b07ac08986f30e2206d44cc873107fe02ac00e81231bda029404781fb00f608740f981730a76129a03dc0ab07fe07ec6f681230226029431086130c0e01ec0f981730a760e0c1d88589028d01ee03d82010a8605ca03dc0a503de0d6c087891514da27e4542898d152a01ec1a8870f026a054417983c9047e10e2087c3ff0b4a043c0928779125629f4557807b0651023e08980ab014a11f423a83a90b3e14ec0f9821d0c2604b200ec113014a11f400a801d08ea05a4047862100b208740c681f30b3d06360898015003a05a4047862108fe11d4307868f014a039c06786f30e2206d44cc87310e4e11f423680270246186c13c826d031a016410e81f310ee269c26b86650d2e0d7a0f5c113060e031a091c113018e1bcc05580a5002a00741ff81f903ea01640f5861b0c26023c10e8123111907ae02c80a503d607d40fc8113018e1bcc055847d002a007423a83ff050e023c091888d0b3e07ec0b9853b025b051c0968364850f016408986f3015611f423a8621043a22341998ec70b3614ec14340c7818e11f405281f909bd0a1e0a383650f1a0d220fdc1fb086210dc6f341fb870e40c2096c7790761044e0898253014a07ec23b8553025a044c02c828703370f3c561819b15750a1e052847d0806100423a83ff06a60b8468981f30b3e14dc197833b07ed094e0d6805882e705cc54a834f12e505ce0b989650b0a25820b9c5890b1a29b2096c1130259048e4d58bd88227044c0b981228443088421984311be108866f48437206505ce1108172846b100c200831c82e705cc1c881b5074108860b98113015606d41d0834900b21e1c0a3417382e606760da828682e7044c091c76100b1044e38980a508fe11b423a8353046a0f4c170812302260a1c55f822113d20d5c0ce836f07ee281c39381f303f20dfc1bc897102e62532110c0a503f6048c1a98287124e100c20086e7179a22743ff822111be1c045328a5d06fe0d1a110c301014a048c12988831476267a089c235024602940fd80ab0226249c55f8aa11032101c44e8a650ffe0b544f4822116ce07e44a642d588fa29bc26f4113814a08d40fd8353015622341d086df0dfe0e443e682d50646101c1c08345179a0d54089838907090c8e4ea8a5904420e2446d42d593ea101c4fd423586a608d414380c6846b0b540558353143e101c11a8a1285ab0d4c05580590da622341d086fb0646101c52a878b14c50a1e37d888c846b0e8406341bd86a60b52055c23506a602ac14381bd05ab0f1c06341bd8156283c51c81bd148d0a1e5078a39149e1de402c42358156283c51c8235148502ae51c80a5074a02ac0fd8287148606d41d6428786a6223437e86f30aa902ae14383a51472100c00a8401004e293c16a835300b21dc452387110c420d8430986f30c0e1b7439880ab228624ca055c9f3147a260c2368029002a274c119821f07160ebc39d80ab0c110e2e51f8a4f014a00a400a801d004e07e48af8881135a1a641c586771f1d0b565278a39077e290a143c3a5014a0b544d687cd050d0eb644680590de61e1c52343a58246292a143c28713e50e465318a47080e2a7a1c0c911080e24621a2c6fb0dfe2772194c41d1bc90c7617c86ff0db90b763888d42846b1e3402c41bd8f160162052c0a500b105161b48f4c814b02940de88d5028a23920f6c381143628ac3c38a26837b07b437981bd11c908761a28391143506f605288d503da) (ReplayFast.packedGroup 6 0x132400e80030c9a06d424c8095057e044c1e282df05ea099462382c18c8e240a15fc3590992007454c80030c9a0f8c018805d01e606dc0da855b070e2d041f28ccb1d6e032416084c5057e0db21f2c64d093e13241fd808321a63aba1c3c051053a000a00ec1b721c6018c1ac80f30006127c26483fb070e00c400e83e51992046c6628fc909a20c5c19e884708df085400543e5803a0e1c001838b053233a467683e4803b0e1c1ac80f30006193400e8b4100a20ca40ca82831f8a336c66f82130cda0f9645681ea803b0e1c0db81b50006126404a83e50f32007414c8f7d193a2872221c647084d0f961ac80f3000619340288329032a0a0c99443879532000c14c92cc814f2d04053435986b206dc001864d093241c4264812f06eb3a6c62980831e110d660db8499025e0d62194c1b7093202541944359836e2a6400190711b320d64789838b21c63c221acd071070e19b454c90711b3206dc001864d0932025400e84431e1e2d04194c3c50982028e19489ca80074394001802d836e0312001c4c9000626c402880a3005a083c54c849907f61d3c3708d871d6e3abc02e835900be3b04104c1fb273500b60798a99005a371c7bf8fc70412093468d8b691fbd00b603180f3036e2a641fd874f24f2355401683751f8a3df410490eb0e0d0dd603180f307f609443dd9069108a0f94126803b1eed028e4d8805120e211d478880a30dc23a6a051d0711e2201446aa836f14e63c3a001c0a30005083e1078ebe814711bc0ca837f036e0dd423e80e106d2028a23ec32f1d5e0b7c7be4375832a0dfc0db847d01c20da456a899306ea1f2a23ec46f06fe000423e81950ab603cc1bf849f07f60cbc757817322163e021f2cdbf07ca0c3a237c19506fe06dc24c809506d211bc07080a395aa0dd4051881a88df0dfc237847d865e3dfa237c369032a03cc14180ad06fe0cbc7be89cb060e427c16385c51f010e3614a8daa800741c4001838d01ea0b7c74d91f71d410e3683884750002156c2378f111d3605cc7898ac5071a211c805446fa3ee4d621c6c0011e223a6c0b9845f1e25000e838847520e211bc01a81b7093e0e3400180f5078a13d48fe920f10460f9c27d80c301c23c4a23acf2523ee3c221c6c46f012a000c14a838c81eb3c3c8fb8f3280070da403182510bee1ef400180f50f5620cc040894f0afa08fc1a8814f0f9e1fbc14a825c88df2a646cc91f71b4111b60ca8adc88cb0324848403b807646ba22cd1c520da15f456c83cb048a04dc0e785a90fc9110e77c8f1304863c3a21cc641029643ca06dc0db21210bbe3cb82ee883f0654079820906d21e4c3ec89ea849b03cc01a828314e607248fe8111049910763dd8831108e3ebc805428380c60a0a203c63917a1100e34f920e803b00d402e83fb14e61b445e8840b20d2193c00e440181f23454459931687ff072432e43fd829629cc6e243e9a46a47421f2c5a500bd0f8e6c380831b7d0996260826487c31a5c02f41eb806a017421a849f09a23c6455c920f03d621146ad865c87af4e6c02f43638992020c1b188a91b7d0e3e261838e87a70f4c73a41bd806a06f2132c5690c920bca108c265042217fc96a43cf8922143422a90c9082a175c008800f079d0f4e3518e78879f2f1c2104287898a0a1a1c8c3911c950f261218e14850f1904353923d050d0f1e1d48e92878738b49468e18877f38ec9468e26876b16dc6b48384876335cc6b49174875f4e143ae43ada5f2394a1d4d2f91ced0e9670883a1a5f238221c7c55f126e125c1c74391a5f2390a1c7c2f306f3125c1bd8378871b3c0c1838f0082e719043538173098a48f21c5c635093e1a7c21893071096218499f8299006a213419e4387a1ca3c221aac29d06a90e1614a815e831b00fc218818d0707127c218803f15710e068728dbe86f71d24764437984be45521b7c74f24f20704016870686cb12643a781c113950d863518e4e86bf1a8c70a435b8d46360a1aac9b100a10d3e24f843124910d262de8ab8868f1c34387841e868b130491f8936867b018c983869f108a3c6483481eb23890cee00891d8866317cc608432f852a01420a3c4912252178428485130cd21d0c0a34015802a1162173c01505cd0ca600a86c2827b005409e408d802a0232191c01511410c7600a8fb6860f005451b4171802a05c2180c0150d110bee00a927c85ef005439642f5802a29da179c015090d0b8631c908885ab0cdc31442d38e9e14b4423900b0d362152156c64121f90aae2ea907521fe47b46c74287802a1a9c24b88a1090647b2141d23304a109b62188267a36647a4983411f863e460408f850f0aa9094e2d2865c848710c424f87910b7a00fc0a5869b157105ce00a86410936228435384c5012a28dc0b984830be61edc5a280e8846b1c547554233905e484422a850d2511061e32086b3098a4ec491e8186843b052c8d3918c83f700cc423884510920f9c3d5840b0812020410b8c4a83e706540ba41ed886a102c249882304b207b48a6868d03e507e64d7840a83eb161c90841f3a0c20b920f7c3d31d8d07b602e9069105e498c5a48e6c83d722441228435062e088c1a88464837b127c21a83fb1152224455c920f062e211c42288490b5616ec44290d1105e1eac43a887b09ce48441a6884110b604d42ac41ad853601220d4c49f086a)) (q (ReplayFast.packedGroup 6 0xd7c1a743c7800610d4707866d053238443598e150b4a1d543508029174a2e742a28619076325ec85843a18762193406380f5036a000c1d083e5030e0f1a1f2c0f5018e000c1f292f91ce50f9600180d50d664be40f48e78876303d400182991cea384407a8003018e0354746812b086a000c74a85a508aa2c8a1cdc1b518423014747427f836a3a5c61c8c04833b10d4001849f0d361abc4548e971cee3a3c42285a5105e115c90881490a1a147c0d0412b81ea031c001812b157a35c2095c12b01ea031c001827f07360a646bf86b3073e35ac01f84310006157c24b83b11b02052c18384091b0613d40ce43b1800606342db83b0873f06d48b1439b807e10c40018d7d053235fc1cd8d6b14e6102427a8003092e360c60185a507fe35ba1cdc003036a2edc6028d8101aa1acc6be8d8303d316940f44383980a35aa095c29901ea04ac06341e98d422cc2095c003157a0a0c6bb40f5852e04ac063829f01ea0d6490684310166035414f816307060b4c62881e88707314478143598862127c3d787b3105e1eac413908522823b448f1834b047e0d442d586ed125103d614b80c7025610c455e8bc5036a02cc6028db9015a00e424f838301aa31446cb8dbb0d4203d20b1c19100ba00e421880b103a640142b281ff08d61e8a0aac163152d04ae14b8155036a04ac97c88eb06b20a9c6db4359892223ac8648bc506b10e0e6da91631b090d662e38dad063b06e4213412b886a00bc095427f957a031a0aac297018e329c0da80031dd63e5c7748fff1ad1019e3578154808f1abc0da827f008e4e4c03342538d42169481342359e4e40a44c38f6882ab0af411a8c048257017424f90c90a1a11542eb85c700b229244b48191153903d606a87550b4a2cdc64f871301d707c405840c7818e04ac07a80031c0a018c71f8253007e10c426483fb092e055434d80eb1ae603bc6288e1903f60c3c02f86a10b4a397472c821d8c820872075c1550d36000c71f8253092e00fc5fe8077086211840b4805f01d61a8470c8e5d0c8202d40288303063a396410ec2f50042087218ec43114e616942048b89023e037a0aac0031c7e018c218849f07f6402c0aa884509ea41a441791c515b2070c28f8d15119e38640fd8d7281eb031c09580f4843f0fec18e40f5800638fc12980f51cba117c0018e3f04a603d472e8097007e01dc218849f20160e0c0aa8845109213d441787ab00be0d646b9879524223b4410f851f02920e3c2a881a115f239648c0847286b310c41ac42538862000c2648e5b01060d3c3fc8e050d360e6c539814b1cb104ae0638297073e04ac75780a905a6014402f8199032e3be479c92fd251a3df40e1825282570e7c14b80c705a603d40288f8100be1a841148199032e04ac77c439f852e0a7c7bf42d388620b4a1c3c431000629cc0a58e908703000c74b437581ea38521b1c431000629cc0a58e8c86b3033c0b48461106e178c592432381063842144c29100a1031e0638288863b202c417866e857f394c14b8f7685133ddc00182971ca503ae075849718ca262c2004283a5f235fa08acc4300a103d63268001050d031e97c80030c1102d624b874f0372400c33040a7949203cc4b481910505000e4d88a99000610d421883808007000c08a80030d52000c0d580b522d60afc06380a720e20fec6c38e9b1d823adc757805d03f60f5a063c0a7000606ac2b2849920e2127c15f80b5063a0c8c75e8e9b1d6e017c2d284cf0aea211c27a93c8816b0afc26480a7041e000c0d58565093241c424f86a906ea3adc2ba84f5115a4912053ca990006029c07a82bf035645ac031907100be02d40638fe10d420a22063c1ab0aca126404a89cb078a35540eb87430316031c10c859d0a7a0802144c3fb1efa3c3c6e28fc503f60d8a05ac2bf01ea02b4001856509320254264841b0afe169426382f30c6602d426a830f0d423f2205ac063093e0fec423884520d220bc05a927715b103d600181ab014e159415f8499063a19b4326816f20e2127c144838701ea22241ac43878356159402f93af093216941878ccb0aea0a440c4c57920061bf4281818886c7402c26a83318b4a3f12144c063108a41a441780b5016e15f40e182a90bce062c43986a70d2106263a18d8f0dba009419840a7800606ac8eb8003035615940b78499057e062410980a706c63f1c6e3803d051206a21b1d0711e21029e0538189857e018c00181ab0aca05bc24c907107f606247888f7f1f8e371c0fd900b051315d427a9247104629cc1444189915a06221accfc50486208c9234189800606ac2b2849f00c613444229069016a070c4338188857f000c0d58eec851313ec121d069105e116200ecedb0512176c40284188007000c00e8243136219342648ea50106314c7a442438486012c49f801d014e090e4d8801d0006025479c82bf1e9e0f1412182671ea5090e63d8077048627dc7a442bf80060074539879121ca3d2200ec9b100063d440db916b1e7200747a78d55065d0076001801d20e23bbc7a881b722d63ce402e83fb21c2017c7a4812f8b4a07ec187401d80062a640db8da322ce36a2001c499036e04bc872801d06b22a64001864d093e13241f18031057e0d8c2ad8113078a0b7c27a8eb708063b021b1c64d09920fec1b19367073d0d8e32683fb1d6e3f249118362857f) (q (ReplayFast.packedGroup 6 0x1a848df4153800600a48bc815302ea10c47294175a36641a442283d682a7000c0148d6b029709e42ea8954827717544f141318052000c8778e5d005243bc09880970c9a0004001838f1cb210d41eb80290baa10d4001849f108e211442483e7105e1eac84292110bce17a428f8523026e0eb401485d500ba10d43268001042600d48fe840b1da2020427a86ed0b8205241a8825905ba2be443881a10aa21f4c85887250e46053c3a18a490dba0414279871b002204ea09bc643252904c601490ed000600a48778d72825f4ce46b7412b885e399485540f591ce4712063c49f0f7620c44238a448077125c2888c59080100c6028803111d6143457c8dc6806336fc7e38c6505220b8c78440298076000c07a8029025e393426080c702560174018839f1c0600d421a855f011e472c72786a30f4e392c040830704b2054a097c00301ea00a4063812b007600c41cf8e03006a0e2c09b4031825e000c01480f5007604ac21a80c70062393435781871c9e21141c886a3115100c6018812f807600a406380f5036a000c8b18e02807700ec0958003005203d472484350296380c53991fd09ea2fd4063812f1c9a04c4725849703122be47158401049a385a098c00301ea00a4097803b0256052c7018bef17e60d840f5412f800603d4014814b1c0639240958131025d052e00180f50052031c0da8bf5180a3934724812b086a00ec01a83fb03e238ac2ad9367026f06a4098c6a11c9d00ee001802901ea392401d8e4d000603d401480c7036a2fd46028e031c8604ac5fa91bb21924bec70b85d70b8e07d47154031800600a407a8e4317de2fcc095843523760e4470b8031067900ee001802901ea3924001802901ea04ac21a83fb1c864bec1c88e2b0ab64d9a014c029018e03d409581370262355424b8033029605d4359843506f603e418f8179043a125c07c8d550afe00cc02e843500060fec7358e27060607ec187819d09ea300c71d80f30076102c2498823042a1e3a01dc3fb007610720cec43523fa208c41482430f9203cc0ca811c82f304c424b80f91aaa00cc0a581750d66017421a800307f60e041c38865187238a4183818923fa102c18189d71c7a07a420e4175800606d48b18e1517d20674709414b826200cc02e843502ea017421a800307f6125c0da916301f238541048dfe826305e4019805d086a000c1fd81cb05323a4c357814b030e47f420587a7108a1bb409841cb836a000c8b18e111c260d3c35183c8831b03548f84179800610d414c803300ba06d48b18e1102eb06340ba89ae826f00a407a80c7026e05e400181b525f20ea46068e79033b1d6c183853120a6054a0bcc137005203d40bc418789820e8a0bcc1b5000605e42488455219214342eb8059082a00440078bc708423b3a0bcc003053239d20bac4350f4e1eac27d9206826f03d40148003026e355497c8a4c826f00a407a81750afe04ac0198003026e3ac421a849f044622a40a48233108904de019805d086a000c24f83fb1816301c09b8e7482eb00a406380f502ea000c0da916317d238241e78e1282eb00a4095843501ea031c00181b522c60e94704869f0c6a4c1c22a88471022413a014c0f5025600a40ba81790006031c0c382991d1a3a3c35786411412125c61080ad0066017421a81891c6e100471180f3033a1e9c41181f8833b00cc02e83fb22fd061e00182991d1a0ed40c641798066017421a849f07f629cc205817920d220bc096818720da47148429211061e07340e5870d048a162c423884910721eac33a80811132096c4044179886a00cc539840b23fa1bb402e83fb0f4e2114098ced101020c3c12d8217083a002c098810909d21e6a0bac0f5000605d4739829925f23a320bac179005204ac06380f5000605d40ce41e981e600ea0bac4970d6602b40da92f90752303432080b5031238c42008e1d045a05d20c4c6b3036a190405a8497034a15940c48c02833b03d40bc8029025600cc02e8435018e06d4001849f033a07a417785a50d46133c73a884525f641a41288e3885df39e461c91bb21924bec71485d70b8e38f40faca4901e64b9c2c841e9886a000c24f88a9108a061c14c8b9d08aa39d20c3d069105e07d48e24179805203d4063800302f2061c7398f370709061e056841b099219b42638003092e1acc33692f91cf216943aa86a1150e2e943ae89df0ac60bca0bcc029025600cc02e843501ea000c24f83fb030e3a3460d8c1f026f4d9c34f93071e324aa4423884505660ac412d9069105e47149088137064e1f9c0e7817908dd061e014812b01ea000c758812f886a127c1fd889111522114834882f20da471490886750b0e162c8f34029874204ac02e8435018e03d40da800307f600a406a81e907360bbc0c38c511c4e04bc13f42ef8006031c07a81e9073604ac21a81b504fe1694187884707ce1fe4749821f985230120f4c12b00ba10d406380f500060fec1af81e901aa314471182091d2107a606386b301ea03540958c5103d200cc02e84350006127c1fd8c391c5207c471e855b01e607ec805821f0f4e208c040840b042e0bba1afc12b086a0a6407a80c701aa017400183fb18a238940fd935e80530e84095805d086a031c07a81b500060fec5f48e0f078e384c357835f1c220dd432085a5016a0c3c0149181060a07ec6ff435f8006) (ReplayFast.packedGroup 6 0x35414d804926fa1cbc154869b1bfa402c178884b0b6e21844f18bd719fa37da036c00b053e00c401493c1098a0af45ef829b009202fc34d80d500d902fe00593c108620a7c01c8031005208a4805884707ce4e346d080bf0161067626483e282ff10c4005802902fe43bc059417f80160b4c018819d1b0e01446e4817f0332065c6cc886f03a106763268001006200a45e591451b0d06260cc8050830f002c014821306b248320c0d0ef005105d60b081a682cb0c4c0d8923882a709e40b481530676348a018c031025f0a7c005412b82d2054c0dc83ed040100c655e8031025600a400584c902ca11ec09781911f8e083c2188039174e0f9c147817682cb00c4000800b005204bc7888ce7016206640ba8048825f00c4014847b1f8e002c26480a9041d00c6014812f04e20594018412f805209e401885d51a96014414d800a8063106c014812b0cda060483980790016061c09781990062002c0cc82d300a104be0978f08830f04ac005802902fe061c01b809f0f5e1ec4834884723663adc3e8842f07ad061e095817f1e11060613880450baa1acc108823082ff002c22f822882572af409541798a2229ea095c8eb02563f1c095802903363f22095c00b025e04c40bb802919ce002c054800102563c440588175913e054e13c804508c205a40bf41318992083c097c00b05a60eaa095c167005103d60e183c2818f125c47d40a5853a381a047cf91037e0c4c9ae406f8e9e06fc18983b907760f341be400b814a023c21a800b0c9a04ac014800300de031c454869b0d463a440c3917910460f4c01a91fe818f002c31c806f014a023c21a81b5025619b40148003108e21144089069105e471456c81c30a3e1c3c53f8c1b18423a4435181bd02f239ca037c0a5011e002c097812b000601bc45486a31c2a4774748406f8016000c09580290c72023c21a81b50cda127c4238845102220bc84285e70e1a01bc5f48be31c2a1a8c0de81791c1101be052812f036a04ac014800323ba01bc61091da814b023c21a800b093e0fec052808f086a002c0da8029025619b400180c717ce2fa45f18e150c721a8c26681bd108e38244088178818f023c005812f025619b400184c501aa401431c80c71292211445486a304fd031e095812f036a000c5f68c04814b031c07a90d0811f04bc55e8003005204ac09780a50262002c6be81750982157c1ad808e814b10bc52890cd014903d607a928f108a41a441791c50b162b62098c18102a604c400580c70006127c1fd8d7721a203d4947865d108a162c65940f58b06160407a4153825e2af409781b50256000c0a94181957a04ba0bacd6b23ba35f20a9cbb70705011e22a8046801704bc09580290426000c1fd818100c605d42188153006a06a434d818906c647f420586ed033a3a34260855f23961e9c4228ed124760c3c20e8351001506760ba843102a600d40c08029042604bc0d4869b025606240018c2718463a542d28151061d062601a84310c82125c88792c9087216dc3a181ec82a704bc0018153157a35fa0bac0030052054c0ba4181825e04ac01482ad025e06d40958003043e3842097c12b000604c40978e53086206040c48e590982157c456808e8313000c0c081311ca604bc4568431018e000c5fd8bf700c6127c1fd900b1e322114834882f238a094456c857d038614842c58245078620e401e8261157106060018e5b02a704ac0a3c19b005104be0988003099204bc326839d1c0904be001802902561324098819b064639d2095c029028e04ac001812f1d2630bc615821322f22af473b8d8102a6384c75981ea82a7000c55e8d8102a6211475988a8828f04bc0a341798a1a13e20a9cc31185a458c0f88e8f1c7618e44a4412f8256106c01480030992054c0da812f02f210bc21a8a51157a42aa0bcc1790d3e127c31a93071096218499f88490f56211442383e7005245e455e818104ce20bc24f9211112217ac2f480290426000c1fd8be31c1200d48fe8ed115720c5c37684e506a204d412e87e9216e1e9411388928017083400580f10212389402791428303000c1338d6a825f05e4098869f093e18d40018abd014a4c1c4258861267e21243d58845105e211c1f383fb22c604bc44892110bd2060499c93671ce6306c275855d006a47f47688ab90dda18ea0c0c003157a029498388490f56211c1f380d5030247f476884f5029249fc49892731c5d060660681f11c6104be55e8bb71afa07c4097417980522af410980031afe04c473a80351d6206a20a9c12b0006054c0bc81311c0a09b472940a58992106c05241798006396a0bad1791ce9054e26480830006394c098d179005104ae0148213000619340008131025630ac6188c2f1c26175424b81470d66060487a91531b023a5c21a81531cee00d40a8830f0b4a097c74741538a1244a20a3c0031cb904ae098864d000200a4109849f0baa125c095843500ba051c0a9907504e61acc87a874921fe0c940ba8179006a06a427d8823236647f43de84f510664b8c45c41798c6600a42ea83250c9a00040018e79055e1a842ef875506f239ca0bac0290426000c7048e15006a1a840d44153826204ac21a8175000638120a3c0290baa1934000805302a609cc3598325028d054e2028003075904ae0148003093e132420d8153030204ac6b58d832366))))) (q (q (q (ReplayFast.packedGroup 6 0x110400d419b867e24ea09ec13d03cd005e0cd8016842321cc1ea86908413066464f41f99f9a16947e741f580a207b614d8e54811b13c404641eb9cfa169473d41e98c360bb2046c08d0a6d076e035844d2189074601a803d007235b20e6cb1916621ddc59b41cb8f0e1dd459e407b80f6072c3c487771679072e59c8773167506f652e88ab103506be0ff851d040d04a628b81288307013c04c80fb21864d4a0c0c33100bd05fe0bf8389160105fe57f8393161901ee58d8b1d0ede2c7a03ac07506fa01d419583cd121e0eea03ac3b9076e0d5c487406d80ae12bc91d87b9016d005e32080170d4e282403a806d23ee05fa03ac017012a0c1c24d8ed3097a190435385f90e69005e00b807500f63dea0b1c3df1d8d01ee03a8017195a01b47cd864d00f61aac68382bb00e501d600b806d03024c3c35384bd0c8217e42088d0700ea0a5c00b8c170d4e12f432085f9082248f40394075858601d48d540e980e242a200bc16300da193400080e9002e39146d8828703064be47c94183a76a04d2002c183000a02ea074c06d052e005c72a806d277a376200bc5f9097a03a4353864108220bec00b91aa8353147c14241a780aa46aa0c3c51f0b1d01ce8d580731686414c392862e83030a5c73d417f865e3de20bbc1771c8a0a6c7c34177852e37620b1ca992332058a0b9c2971d5d058e0368abd029f04d472a41478b4a327a09ac2971ef104c625285a51432496a097c74f0939046614a8f7a80ef16dc206406d80ee47dc036407780ee0ab4036407780da19043558a0900ed03ae0ed938e80ef000c049807701a30a5472340778006042a036c07724d601b2061c49701f101b603680031cad02a624b831f0e0a1d242bd4077815201b400180771cae05cc75d40a980da000c72b80a919b201dc0d58497202102a60018641092e01b472b809505ea3f5c7bd8063015a0fec7a6855b1532370c01986a71412024c20f84011e1901b600186410d4e282404982a1092e000c08c8f7a80631d3c0494029a5fa3d32005c1af22d5000e014917900160a7c018800b00da10d40148003093e02a409790af01d6030c2678fc7048e09cc0688191005e0fcc17282a924c2052498a82011e4a02c40eb92ba825f002c017805d086a00a4109849f07f61ebc3d8882f025a0d1c18d40c3892e02a40008031001601b421a80290006127c857819101d6134434d812f018643d43fd8273092e43d42ea819105560c9426c822c825f01b421a8497006200a402f85d52736441c7e440eb801600bc02e84350052084c24f83fb108a2124834882f025a1eac1a388ae815300c4005806d005e017421a80290426127c05487af0f661ec441787ab108e4844842892d00fe133c28f823f06a204d40758ed71a5a051c12e87f117a607c43d090251eca261c0a740eb8052002c0368031005e02a421a849f0f62211c26787af105e484428f84d1210a01743d987ab125a01fc34d80eb026a0d4411f82590bce084c097825d0fe21e840a781050baa0b543b2412f8052002c0368031005e02a421a849f0f5e20bc908908500ba1ecc3d5892d00fe04d41a8823f0002084c75b812f020a053c3e787ef04b904be0368435093e1ebc41792110a3e2f4c24b800b0f62211c26784d10d36421402e87b30f5624b412c85e7005e00c4014812f04a6175431586290a8a300c11a412f812e1a6c32084c5247a44ca075c0eb1dae2f4c95d40eb8e9e3dca054c031000602a407582470062002c0c0829b1d8903ae054806d001642bc018802901863b5c41a8d2d01d63c92061d3a9005102a6036800b215e00c40548eb700a2065c0cc8f4910de3c22054c06d001642bc0c88031086a127c05487ab1092134434d90e71f8d02a6036800b215e064401884350052000c4de865f1e120a440584031825e01b421a800b026202b4059800b026202a40c880ad00da00bc21a80310006127c26480ef018601b40bf800b037a05dc005806d086a0f9c8f1813102fe02a40de8191005e00a4147816307c105fe005802f0052084c0d4416389ea002c09880a9032201b4017805d0052084c0d48f110d36044493287a71bb61fec6a9413180da10d400580290426127c098818702fe1ea441891411da248448428351047e02cc09a80d504ba058c0d3417f80da002c0178029042606a40bf81ad037b01b421a800b07ce0d2c2db869b092e47b49a441a786121fc20bfc00b00da00bc014821302fe4f040d4869b034e20b43d6914104b2204a0d3c06d030e0644005802f0052084c0d4869b05a64f04000843506964e342db830d01aa0fcc39781631262080c174826318ce0f6a0bfc00b05a6051e264820e80db01b4018814702fd068613986af07e60b920a3c14700da00c40058029033b4ea414d8dcc82ff04bc6ef414780da00c46df406d8062002c03680ad028e4f040ce817f1b921a7c6e3417fa01646d40bf419d801601b40568147278210c4018866d02fe1a6c6e3865507fa0d2a0bfc00b007210c40148213093e402c90782f1108a1bb4834882f20da15f4122829f10d5051e005806d015a10c4059806d0062051c02f817f0d4237220bfc64d001600e421880290426127c805920f05e221143769069105e41b42be8245236621aa05fc04f218d01b6005803102fe067414f81b500da37ec005829f006200a49e082730c7a) (ReplayFast.packedGroup 6 0x15478681c301621b347e640cf854a3f6201dc02901b6005c0a3814302760c840b4826108c2381424b869b1c7e00ec01f8e1902d2483c27a80df180606440678e2c8277050c0a3802901b605a40fa827902762a3a0fac0510d3600ec0b982272496213c649414780a2050c21881471caa05a40358a8f052a38fa0a3c14301b610c40b48147008a07540fa4147807200a402f801700a21a6c01d8249237209dc25282971efa051c77c42779d823a6c75e84a3028f06640a34249886204d20a1c3ab1cad036e06d8281005205a40a18e5b049238fc130c0450555092670284a50d3649220a1c16900a2318c02281d5054e098206dc281086200a406d80311ca9036e14081690862318c02281d51075033e00184d11caa21148dc8a191cb101962518ec0800b156c0e4800480b700c40144041819e0104014835302d201942308476808305a401483530372092410383ed106e118413b81430fa900c68cc86b8805300a48398286805300a4143805f23720002014c28720e60a1c02f8001008200a406d80031caa35541d54029850e010402f80011f863f34143915d002e3f6c1ae8ebb00c612ac06d8e57016e1eec3d8920d005200c47b940418082000c54c814e8083010402d42bd852e3dea020c2870082169a156c4a50942383a143ca99050e0ab49a2800303b63f42156c4ed053e011414381690557075412d428f88c601140b481d500063ae2143ca9905033f6414f8e5684ef05a416b883684db12948354029832e06640148f0c82530c54094426780063a02131c02b1f3109860018fd084bf41a441791c505c2325a12dc0031ca9094e38a842a849b078c6924245806a0dda121c343149108fe0018e0a84332de45ba858516f9075613c844e81fb07541b880fc811b00940464205889617e4317862704b216dc10f41db808a09e40ed41cd80364bd425f8c2483370fbc0cd86c4835f4be40004187806a10dc55c4171892e00e490681910cc6466c9654119812a125c504874f038211e416881710cc503462698069897e01c43aa84a10b4a21140c38593107a0aa42f390630b2a10b2000c069000207347eb400180d2000406886a90522046472c800101a221bc00b91770522046403483d90522057c0d284971fc23c3c350819916fa27bc5bc87430ef208645b64119892e45c2068c069002e000406881af02be046435081cd1cb23d3c06484cb036e11b478741cd80d2034400081af02be47dc877936e82333f848fb8e8e81a301a40d7829b02bd01a60348001035e024c0e68119012647dc87780d0839b01a40e64065819e20dc0b4828107e2019410241199cae03248488118846b03548848bdc830f12fc03886a10b4a12b43aa884b108a164c430883d0bce2f5c2168467030d08b642284cc8397000c7e0406983961a842d28755002e01a2032c06507ed072e0d781cb065e005c8fb822d052a39aa116c213002e451a0e5c001035e005c0e58f81075608b20e5c001002e47dc0e58001002e43bc8a3422d88ca39720e5d0ef1c9900061168001039606d40158f7b045e0cba119c30316c908b60e58001036a00ac02dcf7b052e395a000c1cb0c9a0004015822d00b608bc0af82951ef9016e3268001005608b411781cb00a2016c14a8eae80b7072c3268001005608b402d822f00a22a6435084a10b4a134c4229069052a424c6d5422f836e126c7fa405b845a1934000802b0396005c54c85a51f923b047c08dc91a22070c0e4805b251a3d4a116c64d000200ac0e5822d1efa0a5c72c40b583721d3c24b8fbf016908b600b81cb0c9a0004015822d0eaa1a842d28068845b3e0414b8e5c842f06e410b405b894216941fc843700ae016c0fd8f12839747dc0da802b035e072c9ad81cb035e08b41178385002e06d40158233157a06bc01d87550d42169401f81af046a133442383e70812102c27a85b707622e9211ac4371aea35b41818ba5075e2e2a119c5a51b22384c1198abd1b0108ce1fc84371a22016c02b81c3039207ec1df422f835e2932116c017039636440da802b1c8639242d28abd17de2fcc7018d71006a10dc0a8805a839706bc0e5810a839b06bc08541cb836a00ac0e593b5039a0a5c55e8db4839b005c0d781b5005616940e686a10eaa01a624b8069174907369da801726ee2af400b82a11bad072e0d781b500563ba20d7c4970e9e06e48cd857882ff1b44431922080f74554684402b9f16052c01580ef1ee61d3c03d814583660c140b08311035d01ee888802b00be17547b9874f0e86125c01580ef002e25ec88b86650c8601ec499802722a6072c3e6822f04ee0fdc1e8921f004e03bc10986250c1e240c0c587fb03ee08cc356822d03f2043c0018145161d01ee03d8711066e240c0e68c030d5a427c0bf423395d62b34593830b160d062e295842481fb068c0c5402b9ee6005c2ea82730eca0c948a98233126606cc027802b01f908ce2ea874f092e09cc8f6876505ca149438d81b30a1615d2118c1d1241d01b612c806c845b0b1c0ac8ca915cd08a62358d56844714a411141cb8452072c59c8771167508a659b8b330ede2cc20dec7390379089e14b8ef883cf40fc0f34223898623ba046c0110119048e38b8122843f10dc249419b866a066a10ec49706f504de2e68136842f112c2144215892e44f20f3c1bf0681061634f81848037)) (q (ReplayFast.packedGroup 6 0x2e400192f91fa102e60f184ed012e06d405c81cd1fbe0f840bb8fe500be01a452d40b99a8a11045c385fd058a0f742a3401ba1ca006a03dc28500bd006e004801b00f6132400b8003260a3f4203dd30522f2000c3528e5480370024001801b1d72381486c8eaf054a4be475f401ba2f2006c004807b017201ec97c933a817300241d68e5a80f70a7c00181b51caa050c72c401b801245e400d405da2223f42024c1b91441006e00181b5003601245b081348093157c72a8bfd1cb612ec0f5401b80060a7c5b08e54801326c4004801b1aee012414b819d1b5d012685a8d768013439400d800900ba012488880031af20a5c6d8405d80060a7c6bc4049800637a2004d3b7036a006c00480490505016e31e81528093110486c8cb10ba64bd489686b302da146400680130452092403d400980360a7c86c9394800f0abc34f8635094a4c1c78c8847108a001c3fa906900120a4c0bd80b8808302f449f401b9362006a019c50d092234bc82f83b2803700cc00d81b5008201242648017000617c2024c4bd0d5e17e4225818b084a077403982bb082224d424086490c8e270c39186270df6048c2b940418066006c0da812b0a1a124400184c9002e0a7c69e8cb705362e1402485cf063900ce00d80330082006c0198e09036a000c73784bd0992005c73a80f70bf24c442258e31084a39cc73c855b0a3e07243518284806700cc13d800300b645e4722405b8992005c00182991cfd00ce0da813b006608fc97d8003182a39f471991bb1c3e03cc2c8819104d501162b083b2806714342488a210372000c7319179052a391200dc1b50036016c0198003008a132402e829f202e1acc000901a80bb052c02e40898536051a02ec0d517ba0cb4038911b097e000c126824703720db2022cb6300ba0a6c7f54033899200cc3599163008901ae35983f3037235a43a791090776079c487405d83720fcc0c640339cee39d434f80d5181a458c73981f11c62156c019842f086a39bc8b6926f107e0aa473c85e70a3e1d542d2867e8067458c739855b1cee017473783fb0066061202ed1631ce6035473b8bdd22da112c1fa8725259e39e43aa808880b713240da801b00ba000c0358d3120320b3c42986b300b501ae02e84c9029e1acc14b81e90d66125c035827321ea1754192837883d30004131414f80ba053c14f8ed6829f017400184c9053e34b480b82cf204a18f442c82af0f82218481685d117ad04360a782ce80d701ac65382ce80bb000c7378e090992017460686b3059e011202ece771cea000c7378c0d059e39cc42c9069108a15bc019c5a51cf1006e086801b00664be48bc8003196d00ce97c81b503d200cc8bc8e4c80673a0402e849f07f63a4c019916323764bec7478e2721aa38ea0f4c1b522f207a40fac0031cfd07a625180d5092218d434f850d219211542db85c70bae016452489690ae606e439e865910fe20bc0fa84352422147c2a7854d03ee184c0f441f59bb2391200dc10d036a006a0bbc4a32099006e0f18097039a006a08fc4a30d42327a060c83f085e4dac060401b88822e1c2fa85fd097e025c0f1801b23a637e486c849100e22f7488d83f504fa192c17b849d0af2047c3e2410d821a05dc0fa8003047107d614f823f02ef07d40bb917900064be47cf4177800639fc8888f3702ed07d614f800300ae3a0434f82af05323c649788e44821b2d8408641eb892244b497a800f0a260bca086c10d03d60a7c00181f504734be476e41f583d607d497d800309224be47b585af17c23caa0fac0032072444414b8f9c83d707d411f84c900063a0473e92fb1c661b4483488450ade07ac74141f580064be473f410d836a07d414f81b504da10fc5288e03021a4674006850d092208e41518e0684db10fc528814304c30a647244143a33a0034086843f1bf2143424892fb0472050c7358e2703e638ea0a1c10d092214348ce800d087e4bec12485b70c6a1a7c00d85730e7a196443f85a120d2212c0a185a50add094e3aa8ac884931c5c1294239837208e211aceb11d2507d60fa8234847301642138ddb188107d60dc850d233a10fc08681f5093908d697c8049092208d419c8c60846b0a5486c8e4a80f71d0c03d42298ba64bd422093c70452077428942119842169461c41f580b2376c0068c4126e1076e22a8d8d082507563aa805e82d339740348e5880cb12940324167800635e20a9c2af17ad053e38a92b682971acc11a4147899206bc43241439d221b4471e413b836a04ae25e843f03ba1abc2fc8239082201ca07bd311097a036c06fc44b03b9036e35785f9097a46ac039801905760844208869109022cfa035c0031f25016e000902e808b000473c404180064c3c7374039a75641d435985d504e62daa018c8eb0053010401c8fc3006201140018fc1199600a41a98216808b00e40228fc101ee00e40228fc100d605a45478856808b00e40018fc2806300e47e18029000600c47e0403b893e490201cca99007600e4022802906a605a4230814b08ee000c10b814e808b00e472b814b057900e602280030072016c72a4039808a00ec001846102d211dc01483530072036c54781670256076c0a980551e16070c058826d051d036e02d80cf9ef20a947e8404580763aec72b803919b200a41a9816908c2033c7bd8045151e059c095815303aa) (q (ReplayFast.packedGroup 6 0x3f840528f1300be00042d2869b193e085c0c440a580360134264801700d23f8472e801d001200d421b8405036621bc7a9805f0002169434d8c9f0113483c0c3819709ea16dc05240698036132400b804d003a002401a84370112017c350939b241e061c034884702d213d42db8f0f0f6248346498191014b4e6402840898036132400b804d003a002401a8437080a06cc437805f00021a849cd920f030e01a4423816909ea16dc7a787b1241a43740cb8114809b006c004804d0992005c0018035086e06d41e282df09ea019402f920f0d4233bc1678fd2809b157c24b84c9002e000c00d8009086e35540288089009a39747898fd3033226dc27a85730e86263c1758dea809b157c24b80030036002421b80a5009a39549a4805f108e4e6a026c4a31aaa0144026829b1c09029600d8d5500a2000c264854703da130c00b8d4507ba0b1412a92908113355402884970992005c21b83bd25fa13d48fe805f104e21249cd8e5d1ea6065c4db404d88be0132035c4bb01be1b1a02ec4c9094a1284089401d894612847f0401b803a1b0400e8009036a006c02e814b014a000c06a84c9080a1acc87780011a8201ac04440a58992017420280a381aa1acc87780011c9e30e403590a480bb132400b8097071d006e00e8009036a017405180a500360fe403380b9000640e469e903d1e5607c47b5863d01d102e60338157086e0fe47468c291d2607c471c855b046a3a5431e8b5c8037028c14f806704ce02e400d82730992019c434829f01aa10dc1fc8119023740140d281d308d6080c1f9917082331a7c31a80d5023206e41f9937d126204e415a82b902d6056c74c8211049d046608c829d1c5d0466264855b030a0a7435640b9803609cc14f80d518420a748b2815e814b06cc06a80b90a22058418290a31bb60b74188819a8147028c05240e98942156c8a48d1c814b01c406a8bdd22360cb405280bd0359029606a916d05522f7419680e900e2446c74982350c7a029205ec1b9097e078c1b640b981aa3142052cd9103c62f74937844b02b61c942f385550cf613d482b888681470a7c21b836b00e20fe4051869f01aa45b415485b526fd028e85486391c763a3c84c80b904fd006e001829f003501761cf801d9362002421b80b3003a00240da80a3080a029470884c900b9029670780a51c2610dc1fc80031c1618e407b8e011c2a426405cc6a30459029670782ad0d3e18d45f48035086e0fe40018299260e483c7058e03108a13d499c8e01034a112c2bb87fb06864dc405240a3803a00240da80a30992005c20286b300023a5c26484050d66000401584a91c9d028e001801d055a002401a8437017a02e40fa8c13181e39f474186a30146133205cc009036a02e46158e93185e3a5c35180d1844a061a05ec4370cda033c0fa8e8d08963a543aa85a502fe2e7c6888e3922464d5200ec009086e02cc0da80d10006007426481b5017a0304740801703e902f60018009006a10dc05e8c13181e12a40a8939b1d0502f62af81b50179040e2528035086e0914011884d030e483c1a886ed04ba24a43f486bf027d00760da801d053e03460018e0b17d20b3a00ec01d0426002401a84a500ae000c068829f0abe10dc1fc81b502321a8c74184bb023624dc2db85c90bb2102c10f810310460d44834812d2136498c0e1823d0b36167c12e85350fd21b7409f8759185d046e139869b064a0b3a08cc2130012129402b800301a20a7c2bf843707f213441228023109a3c644238845047a0d44154906904ba426c3f4813307961f841e0813f039e304c617816f21a212ec35785f9034206f40bd8b92803b002414f8035086e046434d86a31c9e1fe41f3801d053a444a08cc035094a10dc2688187109a16f45f9815081a3002414f8035086e128c34f800305324c1c0c388490b6e1eac0678e0b1c063fdc88f40cf8c6a1a7c2518437260e212c430933f108a41a414c8057048a008c4268f19213604cc1a882b305621e72060c55f017b12ec49b82ce817317e425e86af089608140ee818b0e464c9403940a38532054202ec6b300023852026c035086e483c01184f502924e8200ec0570f521eec91d828d24c5006e14c8e448013002400d8dbf003a0134001919d1b810076004801b000637046df90d90012006c6b982971b55006e004801b00063f0402e930f0036002402e801d03963adc25284c9002e3f1c66581b5059e46ac456818109a6211466a90691952426a03dc499012a12f40db80a30789017600e805d00f6012c4a0407b803600240e5800900363ddc02e801d00f63f1c370832e80f746a47e284c9023612fc7e480c90d5225140608f490386147c2ad807a80bb0074004801b039601747e380b91f163dda05cc05d1f8e332c0da80b90d36046419740b980ba3f1c4658fc51d6e015c7e481590c7a07542ef405d853200b47bb401d8012006c00e84c900a7005c32f401d8012006c0e5801d1f92128c8d48fc500be060435080d0803b006c0048fc91ca600bc0e584c901de00742778fc70946017c35081b519960b3c10b8145030201441048f08803b002415f801ba1ca006c004805d0172014c13d84c50922025c0da800319a6007205cc4c900ba005c004801b04f602e400180ce817309ec12d405d801202e405e80031caa0a7c02e40bda1b202e600d800909da) (ReplayFast.packedGroup 6 0x6e3a786b302e1004e1ee8650801708ac021800a80131964345840e8007000c00484c90052039c00180090992295c014400b81ce0fcc0fe81b102ba0784134801902a900264758002800f003499940058366428c288816118a2013c1f5812703fe414401283d10279000e00589b1000e0014005801306e6000c6bc829f1bd1001e00589b1000a002c0098009036a001c07b836b0522006c44f802b1ad636046bf805d0d3e009c3b18d83055e16943aa801c8057227c264829f0096364c6fd80270ec637f415785a50eaa1a8400ecb83155a0b6459b401b85220dac0d183f9016600ac5db83211b0235fc853869f26ce155c07f80fd030609bc0e88231157213d42db9364800f0014005801300120fe426481b500aa001c00b801d003601746b78d6b1afe00ec013401b8992005c14f8d931b52006c01391ab0392006400684952286368200ec4c9036a0024009800b000a001c00b8055016635bc6b584a5003a009c2ad931f0099007600981b50012002c0029311000f0fe41b98007003a01746b78d811afe009c2ad931f0a290076003842f00aa0dcc14f8d931b5237ec08680270ab6072424a8da10a2205846fe854f0d4206a2003c05506e602cc00e8d6b1b02001c6bf405581aa00fe25f807122da2f9415a80bc807718e48d5805517a100ae0598faa8047467c549401b802e00ea002c00b002600240da801b000a26c4011803f053601a2011c405092e45c4264802b0045009e6be829f1bed001600589b10036002c0098005004e00fa002c01b0016004c00484c9053635bc6be836900ca35ac0028d81002e01a2002c55b094218f415784e10f861f74002406580ca01a614e8d7e80cb101426480a28057132410586b30055006e00d800b1362002c0098009036a35d48b180031b9e02cc217810c8037002c4d8801b053e004c0da8167053e2edc167405d880a1324217810d2155006e00589b10016004c00481b500360a6c6bf401b8186458c02e80c1253a006a02ec295053635c2026cd7f07f216b2025c29f01662614110403f85b635d201dd3110441008e3598022804f1acc0a340238002360a00dc003003500760598d6e803702cc6bc400b8026006c00e8b411b56002c6d1829100450076009801b0016368c028801d1b8e02ac913401d8026002c6d1801b035645ac1c6400b802613240da8009003a006c0878bcb00162d046d5821700450076005801d00263714250800900362d046d5803f004e371c4568348804f006c00980090992005c1b7822f1b92209c20b401d8026006c0058b411b560074011c2991b8d007600583650035002e00d8141003606dc028816f0932004c5e5800907f206d406480031b0e3704252800b085e04346e281c9004636640798195010e007488287db1b8e18d43df8dc9034e0942011cbb9060a144420086ff0ff6090c2ba400b8026006c0648d87094a01440058d99032a00746e380231b8a22b492f40238026371c00d80c91b0e12940018dc100120f1403d84f51b921a7c922401d8026000c6e0801b0192361c5e584c9036a005c6e4805f0d4204c41678dc48017004c00d80c91b0e1294028800907f2002c6e3801d1b8a22b42ad84f6803b004c028801b0192000c6e0800b1b8e361c03d80071b91002e009801b00160e3200dc0131ae622540098d73179606d40018dc1042e0eaa009c009080a006c009801d00ba017c2648083086e009c0db803b115a061c26885bd108a41a40268057109a0914011909b1e3208f41a8825d0fd204fc66f8c9b0da2012c8d18c78809b0314757403b836e126401a8437080a13241078fdf0b4a4a3c688884703920f9c7a889d10811009e00484050036004c00e805d086e00ec456818709a216f44229069009a015c42682450046426c78c823d06a2097401387e8809b1324041829f1c0900ee202805d00be10dc2648e5b041e33946708fdf0b4a2b4c9474027827e0a7c5fd401d80121324009801b003a017c041803b0d464c4400180268077000c9888fd0804f3ae401d8cd1199a034200ec55f0036017c26480090026020c01a843700ca009c34b920f09a213d442383c50f62007490681910aee37843f1898e804f132404180031fa23ae40678fd2803b13240418e5d1cb6033c7024013803600240268069086e00d42648017003a101402f80010d36483c27a81870b6e1b6c02884d11096218404a8497000606d40db916b21ba41c404487430e920c7c8ea8013180604940138c1108d2179c7e78b051fa5009e0138ddb042902260db857680d3006c026800900d2132400b801d0c9a10dc20283f90112017c000869b09a2211483480a51c32381402b82452136498c0fd823d0205029621b869b09a221243d5884520d2211c3d881870b6e00d490784f5015e48340c890dd1886014414b8c9318ae22bc74d40898992005c00e8437080a041402f80010d36134442290690112396470286d101ea426a044c43709a221243d5884520d2211c3d881870b6e00d490784f5092e02bc90689cf00a20a5c0cb8c031d4a31e4457406980360134001800900d23954264801700063f4c00e8035086e0224785805f03f21a8408f920f032202c427a823a8113132400b80031fa6007401a8437036621bc7a5805f03f21a84044811e80d3078c00d84c9002e013400e8009006a10140da80691cba)))) (q (q (ReplayFast.packedGroup 6 0x11e0538047040a06d40208abd02aa066c2868491054e02ae04981b9093a1d1c4b4856103b5029e023804102f223ac0a940478082022c9b68dbf08a2010402385051b7e29441528daa808f14146e34041808a010414f804726da05e2023c0ad0082011c05940a18d6a3592023c42f008206d4022810526da1acc0cd9275016a06b40554041808e0104043c0b103320a22020c047040a010425883f9241a1ebc31e829b101601442ab81a6808f2254022cabd00c101060208abd01160812020c405001602b409681cf1b9100c610d8886804b0a5405140218016114c00b8021004a061c0f091790015009600586bb002e00840b78041002e008408c800b008e00948dd816a804b05e42d790e5030d008614f8087008a002c0c680a1006202b40778065080a00840124045808a021e872800a808b02840188041001602b40bf815901de01140028138808b00c40c086d10f761f5c0c6806501e607cc0438093032212743a3804512d1028600580a1014e1abc1a2810102f60086248850d231a00cc0108264814f002c050812b0082028422a850d25de46ec8648059027205fc0ac80e90bae171c0534041a5f6002a00cc1c3103d002e020800b23560064006914281ef0a7c00b815280c3022c018400b80c2084407b800b053e05a207bc00b015a2af402180bf853e08840594043853e054a005c211008603dc0348041154e02fc0058017030e07dc051400b817e028c0328017030e01ec0da80410086141c2608161001606c409481d1138601ac35780e91aa610cc99640bf8082010c032804f02c206cc3ad851122860fa400c82b70bf5010e0209071008600c402080ad01de0012021c04100862a9c03d404380822a9c1fc8017008202fc02181d100ae05fc00b8187080e0562021c15902fe156c25780170086039c89780e903da018c3dd8250817f019400b81870082058c0e8816501f605640b083050a224a348a180bf088e070c0518555178610bc0fd416581f6005c0c3816102ca07aa0b1c19f02c2039c12b820681ef2f0402040eb83ea061a04ac3f9080d010602080618422005a020c04100c208440a9406180820844030829f00f501864d8816680830844020806101d601e40569311044202540c380b302d102565c08197012903ae02080ad00c201e4075818702de05ac2d7811902d22e0405980f7044103ae02080db936205a2039c29502ed010614f821100e6010403080692622036c06881850129036e21984c1006a157c1e291cb266d01ce10881b50d5e010403089b10eb6019403980e9086601940da84c1006a036c10181490f4e208c91d840b0ff209642db80a303ea06e41f982e5061a03ac10040db898210cc1a682030f4d010614f821102c6036c09c80f5008204d206dc163036a0fe403080db00d204940ad80df093212f40de80570411036e06d89b102b1036e4d883f901d212f403284af0d5e17e422580db00e6062c0bf84110c72072432391050322092a0b1c21100c2058c4d8812507f2015c1048499086612ac01a83f903dd058e030806902b2058c31c8433095600d41fc805717a205fc0f7cc0309ea102412f882282c718e4238846b0d5e0564219803507f2015c34a8bd11aa605fc3d38823034a253c204814909ea15dc0f78163040106f60fe92830c920b02030c20f00c208440de420f841e084625b892e841f01841078180812b12640db832908860252107c061019f26c40674061803a122c22e80608417344c9054095812a126417a4209880e0432023c0470061081601880ce8407472c2408d5283ff0fe45e841fd8132159417941fb887a1fe20fcc099159507de151809283eb0a7404941eda642061a0f5c299014507a614f8fc683c30a5c0bb41d5854e024a0e8c1bd0301073e059842f0a09036e98880da835f15fc0d7408d8ace088a00fc01f011901ce3578072839b4d2441841cb852e0322078c0f101e6486c09141bd853e05e20d6c2a1012506a603181a920d906ae14a8092804f009c2cd41a98bbe1ef43a98833251616620d3c1b90e9e4da2001c00306b9068e00183968217000c08541a18006353a0cec003208d066e0018bda832f000c6a440938006024a0c6c003182d06260018e88830f000c7434185800634da0c1c0031a9906060018d7a82ff000c71a417b80063a2a0bcc0031be105de0018fa482e3000c819416f800641020b6c003209105ae0018f2e82d3000c7ec416780063f0a0aec0031fb5056e0018cd882b3000c7424157800641120aac0031bb9054e001901e82a3000c809414f800640720a5c0032045051e0018ed4828b000c79141438006349a0a0c0031a5104fe0018f2c827b000c798413b8006367a09cc0031c4104d60018f0c8267000c81041318006410a096c0031be5049e001904a824b000c7eb412380063d8a08fc0031de504660018f6c822b000c7b7411380063d02086c0031e99040e001903481eb000c79440e9800639ea06fc0031f9903460018d38819f000c6e140c980063e52062c0031f4502f60018f7a8173000c7d440ab800636ca052c0031dfd028e0018e468113000c7d3407b800639c2034c0031cad01960018c1880bb000c76f405580063832026c0031dc1012e0018ee28077000c75d402b8af225ec5cf402984e205e2013c7e30b310096001902321163a2a00ecabd0061) (ReplayFast.packedGroup 6 0x12c403c83e723c613d46014079805e015c00187a90f76316a037c03900de006a036c01b00da01be05685ca80db0eac020800300da3194777406d8036010400186b500da32340f38ef480db006c35a8037005e0284094903b085e0aa403640398082006c00180391e92320c77886b503ce0a6c7ab4039800601bc03c817500723c2203cc01b0122000c14b8efc80df000c8d280478122006a020c04107564db400d404180364db400d8041145a20d40378041106a006c001845b008e3c42037c03700ae005400186351e1e07fc7844041813601046328608808f06e43a7817d19f1010600182268037000c04d80ad00de006c0778c510269006e037801b0216000c0528c6500f1006e023803700821b443dd83e70f6201bc1508093003604bc03c401b800601e400d8c65028901060378041052e044a037c047008200dc02b8015000601bc08f829f02d618f488881ff028901be020851100fa0a7c037811880fb14440238037005e015c36887bd0f560a6c0498ff3029201f412c808e80df042c24b81bf00de1d3c18c4047800604fc14f804702dd01e614f81e0808301640208003034501660d28565231e0c145dc86f1074e21b201bc037053e05e4001813b008f0a6c6328092806f011c01b80ad00b200146e04059808e0a7c05685ed000a371a023c29f006e000c6d08d9d088a02846cc403780064db46cc803726da371c00a936d07f612c431a8dc5008e20e43f540478ab602446d14037806e4db463283aa806f000c9b68d98802b008401b8511002a0a7c0ce804395f2042a00ac48b004200dc0488511008606cc1f58ddb002a0a6c14b829f1f023f940378050808702b4002c0ed000900de0018f13027a31bc635829f05363cd478f86b5016900ae35b80d2801f12d42af893708a2003a00cc21d22a9002e34e8bd6800700ac00c8093053e000c22a8297025e002a00cc02b06fe042a005ca5102ed000e00180370086011c0158021001601e404d80ad0032016407786b900be05a434e82a7024a024c2d78755021a2cec44f876280b300dc00180430032112c02384b10056008400580ad053e06d40cb816d02de16bc3aa8119034a15942b680ff00b21eec3e087b110c2324c04983f3113e34048298297055e18f402d81770d021a6c5cb85e705ca18ac16685c9168e14ec1054059801644640234043853e02b40058079005602fc0b44037800600ac0214003800600ac01b80418522042a01bc047001602c407d4019808e12c400589851bd602c400c40038006011c0158021001604140a1814102a2125c167814f0b5e048c02081a50aca0a444f78479012625ec0a5819901321d5406480a90465000e0158021001602b420d80370afe16bc26380410866000a020c1430282048c24b81a5180607f428186430495000e02384b10056002c05680b30006010201bc0470962002c01b87bd211a0abc023403787f619340058057006e1eac3e3882700fe02741a684332282478c0a68109022201643c9409d8056008401b81430282053c091849705220de40eb8c03012603c427a81990132047418180c880ff00ac010800b00fe10cc0a18141029e125c1bc81cb013300ac04c407f806e002c02b83fb01e61e4c0c987ab0c9a00ac010923b00fe053402c8141029e125c14b814306f2032404cd0f502cd016621d89b70dda0832023c02b0042002c02b8037013a06840c1829f033a011c3d787b320d2419c41787ab00b202c408a85af01e64b040e28131038e026409983f90182040c255906d069a10cc8a082fd04820534893843a813300ac010829f25f2067202cc02b00420a7c0ce92f90056008414f819d00b213d4412405980560084099829f033a011c3d98827001600dc2048433020626140ae86b30002049a023c02b002e011c0498c93054204cc8888088808f3554015800b052204bc058920d024616bc0a74033891a33e435885d5222900ae22d809b26da011c01584b5133a157c49b800f273a14fa007c99d06a6122c25a850d146a463400782f7006500ae22d80990a1a0164590936d0056122c0da92f90b8e3f7c18e82a702bd0266023936d00563f12023c047091634fc043829f26da00ac2f68fde810f0d4c0604047853e4db401580210016011c7e8939d1f9d011e2558433008e04840204047886619c2015c02b0916011c60185030aca069407f92fb08b6026c9b68087161233e432f40878056011c97d802126da3f240d2848b13de15fc04c86b11d9a021c4bd805f09b608643aa8b6f0f1a2dea04cc04725f600ac9b681e88057122c02381a50aca15fc010845b0016026421993490f7620c45e18c970b1a161c0154099808e15940d280ff0916300c281857f08b6026429b936d004203f40e1921f2246029c0c740fd895e002c40f80a7810e20ea04cd36d0916300c281850f0aca069407f89ef0516026404d84b303f217b469d81dd05ce16cc07e85b1084a14ec31682370c11011e058800b0b5e008422d8047014e03ee898920c814f116c00585af053e14147a892f91e91011e2828f52808300dc84684dd0f761ec41f38c4d2419002e053808b0082002c053804707561ad408340418082029c9b68dbe8017029c02080fb0016011c05681011b7e04a607686b5243904069b682c681f7011c05385d325ee1ac488b40a7803a011c02092f902a9)) (q (ReplayFast.packedGroup 6 0x77c4d0808d012e157c4dc849100760c04003403b8986025c2af850d0842021437d81168037055c246801b09720364790403988a247e201bc29f02dd00d625c85a28067276c012d2f31362002200ac01508b600542828024805f078c068402d853601a2013c29f002100760b3804302a60754016804302a618d401380d50066048c00e8155005e050c1f99163029e12b42ad81b9006a02c48518144806b027c45d9148806705040f88026805b03dc0994003800605ca014c0031d7d009e0018146804b000c70240218006017200dc0031dcd005600180548023000c026400f8006012a004c0030075001625c81df25d21b3c58988a51b4e0b1413a85412429000e0028009001e000c979812480130024016800f00220a6405e401180062d0401e400f9362000a004c04100070014001801100d239640048e55010e4c22004c003002201a40028e59001e394c25a855f091600b4004863501a61a6c00a8d7308660abc0d4401580060044045806880230044001801500f6001400181590abe25a40dc809322f2009200ac02d002207d4004800300220abc0108abd030203a40028159003612c401681b907e605ec34e8015038608040a480b70f720d3200ac433006a00b42af8009096202ec00a87bb0f7a1d4c1f38833081242b427a851f1bb61662010c011000600140ac802d237206046f581c3131e1d4c00486350962426c3e0886108964adc2f380390cf100460028003006e00449c38e7c802300140018037005a00447398a2d04c1004601b8009000a000c22d86b7274a00cc6be40098042000c0048e5d000600840028e8f006e0622004c005004200240ae80271fc1002606e80e100420d9c62781ab0111001600480030022001402891bb00f500160148011001215fc0108003015a01140028188808b00440048003008a014402c817e80a34db40144045808a00b2014c0110052015c004802d0042000c0348e5d25d6024431a8e5303fe38b2014c011001200a42bf8003015a022c0028d72808b156c1fc82cb0f860abc8b040298012000c0c0802900d10046838800980124bcc008403d80a2024a008c009002226c48728166802300240228057002200b401083f9007a0574490810c80a30a7401640459532033a008c009002200f64d880088023081402f803d234600449bc8bc2807b00b4010815d0d3a1f04430805a801300b4010800300a2062400480398d3a05ea004c051000601ac0048abd030100260288003007201b497d807b005a0fe401081890c6a12bc0308009008a203443082af0cf900260288003007201b40d292fb00f600f4004809300c200842bf806312f62dec1ca8399173224cc5c64063800600b4010817b0e822ea4891927b243d0116001802d00c2015c01081890b060112030c003004206243aa817a8013000c034800300c2060402b92fb00f6002401680210006062415785b70b7a028c139903702f6070c34e8062801300b4010800303120abc97d807b034a18d40bd869d17ae01bc443882b10220022030d0b900c101be00180210312218402d817a80db000c032818d00de01ec28684910156000c0bf806d03e60602037c00302fe01b40c08057012a00b2036c1c9005a008400181890c6a12bc03090b911d6024c03d819507f24412031c75500290146028936d00c6000c157806124b212bc01680b70f822184005805e80c7000c0108e5c80a34db401080031cba0184984869b005a000c31a8d7300be015c1294045855e005201cc003008a00e401689b116820a6477c4039800600e40498e1b01ba014201cc0030072011670c800326da04e201cc039008a018c09a8d0d0149018e27180e51df1011624c804509c64db477c40458c7e029201cc2a3005b00e4979802c807300b49b680031cb600b422d802d014200b40458021000639746b986b108b64be42f68e531caa00ce01c91b2805b00b40018033030e000c034800302f601140ac80478d6606ba022cd550355006e001805700c6006a019c02d01b600cc24d8213052a024c3a781bb052215e42b18075189100ce0e081aa805b01140198003008e00b40c3406b800601a2023cf8b000601a47c5800300ca00840c6817b2222125c87a86b306f20002022c03309c6011201cc7bd1066018c25584330846325c2f3851f006a1eec3de83e70f56253c040814900710116001802326da396a020c021004f157c24784b501c61b3c0db83c5139614e40134033800600cc051817723ee02f2019c03300064db471f4033936200cc7bf40398a9e096427a80770c5500ce0718ecc8047116c019400b8c6a002a00dc181237203a200ac4b1004602ea001c039008a00549ce8003007201140618014800700e40228003015a04ec00d804101ea0bfc97c81448083006c0228003007200540568b61028a0a5c059929d014900e614f8045002a000c056803902d205ac0bc80412376054a020cb8105fe01ac0b84039853e011400a8003091603e4788936d02d500de25a93888053039c0148c508037000c09a4015853e006c01c8015008200dc0488f50806f02b401b801500da0bfc020801b008e4e1c7b54047808e00e2036c01b00724bac00a804101223d9201cc0150036000c14f936d1e21005697c803900de01b4023806d003600dc00a848d000601e421985ed1e1501e60018c57015e) (q (ReplayFast.packedGroup 5 0x448c00f8291031e06640494007800e0024005803725f2001a005c0070012439400882a522f2006a003c007007200d4005800f053e00aa005c0430069001e01a800b0591000e00980211bf241c4001803f0039000e0d9800d0026000c01d8305177214442fa87fb05f2001a000c0010125004e009907123de00740d98013009e001420d803f0a2205845dc914311ee1fec6ed82dd000e007c89581368027106c8dd802d007e125c0d980050a2205841828d1518ca15d400991811a8d00b6838801d80f6144400e4003805e000a000c0010059001e003821480874e2c0014041a2ee000a01fc0030002020a01ed31d000500ee9378002807300047e34037800205a201ac00102cd00c6000815c8057000472940298002056a013c0010269009600081248047000408640218002037a00dc0010179006606b8002802b074c001401383b2000a008c00100d1003e0668002801b12fc001400b8972000a004c003091200e2000d36d0006003c005810b0006035400081b5007d000600180050026002400690ef0022000405c401180163cdc085400d80060024009801101aa002c0bb82730e5e042a004c0030026004400680d50016002434d86b3023206740b8817702da156c139863d158a221c5eb82a926fa042a006c00d0016001401b4013852e002a006c0050d660034000801a801b000c00290ef001a0312008c29f0015003e0da80668017000c8e080110016003c0094011801e061c0f5800b801e343407580030022343403281b5002a002c0748bdd0a5e0c3200ad1e10005002e001800f1a1a06240c3800902fe00140ac855b01aa09cc9be82a902f600c40054011800600440658367001e0044009c0030196313c049835500e50046001800f030e035414c80a304e61cbc0fa400f806605ec01986b3000a06bc0ac40098006035408d4007812e000e001936d0011000e001800900524bcc0034003804a0054004802300050026002800900220084023800e802300940138014801b3cdc0d54007853e0052002c005000e009400a4007853e00140068007091600ac014400da73a001e002829f002235540854005873e003406b8b13000e077c01a8013000900362a38713000e130c04b803d0abe474c399875f03ca0034248855f0986025c8e9803b011a14348c6801908320124529403d807a077c2618945073e01a201ec547000e077c01e807103ca1d7c2b48de0807b0104003915d0abe2f4c28f839f02ba037c0b38083021e00f2020c03b22c6081201ec497039a42b201dc00706661b643af8546806b001c0ef84c3114a149a003d1dd03be130c04b8307006a25140418053036a) (ReplayFast.packedGroup 2 0x804300320006000800700660044001802701624834003803f0002008c0028025002e00c41fc844880030024003803f092e00340fe86450c8600cc01481b51206031c0004009800e00fc0198011002e000c0138005002a010401e81a5004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35799 : (runProg 6 (evenMask 217) (s35799,get4 s35799 0) p35799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7709,(R u1 Z3 1)⟩,⟨(R (R u80 Z826 80) u112 112),Z4502,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6058,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2674 116),Z6885,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3811,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1035 116),(R Z4652 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1901 101),Z6252,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,Z7007,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,(R Z4827 u8 8),Z1307,Z1307⟩,⟨(R (R Z2143 u44 44) u46 46),Z6497,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),Z7210,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4274,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R Z5568 u112 112),Z1501,Z1501⟩,⟨Z2383,Z6729,Z2383,Z2383⟩,⟨Z3278,(R Z7510 u24 24),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7746,(R u65 Z29 65)⟩,⟨(R u22 Z901 22),Z4534,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1787,Z6084,Z1787,Z1787⟩,⟨(R u116 Z2691 116),Z6909,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨(R u22 Z1112 22),Z4688,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z1960 37),Z6358,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2867,Z7050,Z2867,Z2867⟩⟩,⟨⟨Z501,Z4110,Z501,Z501⟩,⟨(R u27 Z1362 27),(R Z4859 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2181,(R Z6531 u128 128),Z2181,Z2181⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7247 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z699 80),Z4310,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1527,Z5787,Z1527,Z1527⟩,⟨(R Z2433 u112 112),Z6761,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3337,(R Z7538 u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7809,(R u65 Z62 65)⟩,⟨(R u27 Z947 27),Z4574,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u116 Z1847 116),Z6114,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 Z2729 101),Z6948,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z348,(R Z3984 u8 8),Z348,Z348⟩,⟨Z1194,Z4726,Z1194,Z1194⟩,⟨(R u101 Z1998 101),(R Z6451 u24 24),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2924 57),(R Z7116 u24 24),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4162 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z4908,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),(R Z6600 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3173,Z7312,Z3173,Z3173⟩⟩,⟨⟨(R u110 Z717 110),Z4416,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u27 Z1558 27),Z5973,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u52 52),(R Z6820 u24 24),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3388,(R Z7643 u24 24),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4610,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6221,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2800,Z6982,Z2800,Z2800⟩⟩,⟨⟨(R u80 Z393 80),(R Z4020 u8 8),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1247,(R Z4766 u8 8),Z1247,Z1247⟩,⟨(R Z2062 u112 112),(R Z6481 u24 24),(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u57 Z2947 57),Z7149,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4224,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1427 91),(R Z5120 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6705 u128 128),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3260 u128 128),(R Z7352 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z760 80),Z4456,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1606,Z6021,Z1606,Z1606⟩,⟨Z2586,Z6846,Z2586,Z2586⟩,⟨Z3460,(R Z7680 u24 24),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7725,(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4510,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1734 u38 38),Z6062,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2679 116),Z6891,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z188,Z3822,Z188,Z188⟩,⟨(R u22 (R u21 Z1046 21) 22),(R Z4660 u112 112),(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u101 Z1932 101),Z6262,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2847,Z7014,Z2847,Z2847⟩⟩,⟨⟨Z463,Z4074,Z463,Z463⟩,⟨Z1330,(R Z4835 u8 8),Z1330,Z1330⟩,⟨(R u110 Z2148 110),Z6504,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7228 u24 24),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4284,Z666,Z666⟩,⟨(R u22 Z1505 22),(R Z5610 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2392,Z6737,Z2392,Z2392⟩,⟨Z3282,Z7514,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R Z7762 u128 128),(R u65 Z33 65)⟩,⟨Z924,Z4542,Z924,Z924⟩,⟨Z1814,Z6092,Z1814,Z1814⟩,⟨(R u116 Z2695 116),(R Z6916 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z297 u86 86),Z3866,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6366,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2888,Z7058,Z2888,Z2888⟩⟩,⟨⟨Z508,Z4118,Z508,Z508⟩,⟨(R u91 Z1378 91),(R (R Z4876 u8 8) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),Z6540,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),Z7257,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u110 Z704 110),Z4380,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1536,(R Z5852 u112 112),Z1536,Z1536⟩,⟨Z2488,Z6776,Z2488,Z2488⟩,⟨Z3352,(R Z7545 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z7816 u128 128),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z4582,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,Z6125,Z1851,Z1851⟩,⟨(R u101 Z2740 101),Z6954,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 Z381 80),(R Z3996 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1198 u85 85),(R Z4733 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2011,(R Z6455 u24 24),Z2011,Z2011⟩,⟨(R u121 Z2930 121),Z7120,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z4178,Z565,Z565⟩,⟨(R u27 Z1398 27),Z4915,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),Z6620,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u110 Z3201 110),(R Z7333 u24 24),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z739,Z4424,Z739,Z739⟩,⟨(R u27 Z1566 27),(R Z5982 u24 24),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),(R Z6827 u24 24),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3417,(R Z7650 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z4620,Z1021,Z1021⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6225,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2804 u86 86),Z6989,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4028 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1251 u86 86),(R Z4776 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u57 Z2074 57),(R Z6485 u24 24),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),Z7170,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4238,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u21 Z1455 21),Z5129,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2316 101),(R Z6709 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3266,(R Z7361 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u80 Z804 80),Z4464,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6032,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2606,Z6853,Z2606,Z2606⟩,⟨Z3508,(R (R Z7687 u24 24) u128 128),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7732 u128 128),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z4518,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1752,Z6066,Z1752,Z1752⟩,⟨(R u116 Z2683 116),Z6898,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z192,Z3826,Z192,Z192⟩,⟨(R u21 Z1057 21),(R Z4668 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6284,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2854,(R Z7030 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,⟨Z1347,(R (R Z4842 u8 8) u112 112),Z1347,Z1347⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6516,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7235 u24 24),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨(R u22 Z1509 22),Z5671,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2404,Z6743,Z2404,Z2404⟩,⟨Z3319,(R Z7521 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7771,(R u1 Z37 1)⟩,⟨(R Z932 u86 86),Z4550,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1819,Z6096,Z1819,Z1819⟩,⟨(R u116 Z2699 116),Z6922,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z320,(R Z3895 u8 8),Z320,Z320⟩,⟨Z1167,Z4710,Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z6389,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 Z2897 116),Z7084,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u27 Z515 27),Z4134,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1382 91),(R (R Z4885 u8 8) u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2203 108),Z6564,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3138 121),Z7270,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4394 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1545,Z5943,Z1545,Z1545⟩,⟨(R u121 Z2519 121),Z6797,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3373,(R Z7565 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z977 91),Z4590,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1855 108),Z6178,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u22 Z2757 22),(R Z6971 u24 24),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z385,(R Z4004 u8 8),Z385,Z385⟩,⟨Z1233,(R Z4752 u8 8),Z1233,Z1233⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6459 u24 24),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R Z7127 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4188,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z5065,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6628 u128 128),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R Z3206 u128 128),(R Z7340 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z751 80),Z4431,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1585 91),Z5988,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),Z6831,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3437,(R Z7657 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z4630,Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z6238,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2810,Z6993,Z2810,Z2810⟩⟩,⟨⟨Z406,(R Z4036 u8 8),Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4783 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6489 u24 24) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),Z7178,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z619,Z4248,Z619,Z619⟩,⟨Z1476,Z5156,Z1476,Z1476⟩,⟨(R u110 Z2374 110),Z6717,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3270,Z7395,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z809 80),Z4472,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1644 80),Z6046,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2619 u52 52),Z6860,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3514,Z7694,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7739,(R u65 Z25 65)⟩,⟨(R u22 Z888 22),(R Z4526 u112 112),(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1763,Z6072,Z1763,Z1763⟩,⟨(R u116 Z2687 116),(R Z6905 u24 24),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3835,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4678,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6354 u24 24),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2858,Z7039,Z2858,Z2858⟩⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,⟨Z1355,(R (R Z4852 u8 8) u112 112),Z1355,Z1355⟩,⟨(R u110 Z2160 110),Z6524,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3052,Z7239,Z3052,Z3052⟩⟩,⟨⟨Z688,Z4302,Z688,Z688⟩,⟨(R u22 Z1517 22),(R Z5737 u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2429 u112 112),(R Z6752 u24 24),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3328,(R Z7530 u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7788,(R u1 Z42 1)⟩,⟨Z936,(R Z4564 u112 112),Z936,Z936⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6100 u128 128),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6929,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z3978 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,Z4718,Z1182,Z1182⟩,⟨(R u101 Z1988 101),Z6393,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2909 u128 128),(R Z7109 u24 24),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4148,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z4898 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2251 108),Z6572,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3149 121),(R Z7308 u24 24),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u110 (R u80 Z713 80) 110),Z4406,(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨(R Z1551 u86 86),Z5961,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2547,Z6804,Z2547,Z2547⟩,⟨Z3382,(R Z7638 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z4600,Z989,Z989⟩,⟨(R u116 Z1860 116),Z6189,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2774 u38 38),(R Z6977 u24 24),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z389,(R Z4012 u8 8),Z389,Z389⟩,⟨Z1237,(R Z4759 u8 8),Z1237,Z1237⟩,⟨(R Z2058 u112 112),(R Z6464 u24 24),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2941 121),(R Z7136 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4206,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1422 91),Z5115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2290 37),(R Z6688 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3251,Z7344,Z3251,Z3251⟩⟩,⟨⟨(R u80 Z755 80),(R Z4444 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2582 116),(R Z6838 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3445,(R Z7664 u24 24),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R u116 Z1031 116),Z4644,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1896 101),(R Z6247 u24 24),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,(R Z7000 u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),(R Z4044 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4813 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2137,Z6493,Z2137,Z2137⟩,⟨(R u121 Z2976 121),(R Z7203 u24 24),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z631,Z4264,Z631,Z631⟩,⟨Z1496,(R Z5174 u112 112),Z1496,Z1496⟩,⟨(R (R u110 Z2379 110) u112 112),Z6722,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3274,(R Z7503 u24 24),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z817 80),(R Z4488 u112 112),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6054 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2626 116),Z6876,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3524,Z7700,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7710,(R u1 Z5 1)⟩,⟨(R (R u80 Z827 80) u112 112),Z4504,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6059,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2675 116),Z6887,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3813,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1036,(R Z4654 u112 112),Z1036,Z1036⟩,⟨(R u101 Z1902 101),Z6256,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2837,(R Z7008 u128 128),Z2837,Z2837⟩⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,⟨Z1324,(R Z4828 u8 8),Z1324,Z1324⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6498,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2981 121),Z7212,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4276,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u22 Z1502 22),(R Z5571 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2386,(R Z6730 u128 128),Z2386,Z2386⟩,⟨Z3279,(R (R Z7511 u24 24) u128 128),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7747 u128 128),(R u65 Z30 65)⟩,⟨Z911,Z4536,Z911,Z911⟩,⟨Z1788,Z6089,Z1788,Z1788⟩,⟨(R u116 Z2692 116),Z6912,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3862,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1113 22),Z4690,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1961 37),Z6359,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2873,Z7054,Z2873,Z2873⟩⟩,⟨⟨Z504,Z4112,Z504,Z504⟩,⟨(R u27 Z1363 27),(R (R Z4861 u8 8) u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,(R Z6532 u128 128),Z2188,Z2188⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7249,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z700 80),Z4312,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1530,Z5788,Z1530,Z1530⟩,⟨Z2434,(R Z6767 u24 24),Z2434,Z2434⟩,⟨Z3339,Z7541,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7810,(R u65 Z63 65)⟩,⟨(R u27 Z953 27),Z4576,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1848,Z6116,Z1848,Z1848⟩,⟨(R u101 Z2732 101),Z6949,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z349,(R Z3986 u8 8),Z349,Z349⟩,⟨(R Z1195 u85 85),Z4728,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1999 101),(R Z6452 u24 24),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),(R (R Z7117 u24 24) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4164 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z4909,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z6617,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u110 Z3192 110),Z7317,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5974,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2565 u52 52),(R Z6821 u24 24),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3390,(R Z7644 u24 24),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3757,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z4612,Z1016,Z1016⟩,⟨(R u37 Z1878 37),Z6222,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2801 u86 86),Z6983,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4022 u8 8) u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1248 u86 86),(R Z4767 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2063 u112 112),(R Z6482 u24 24),(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u57 Z2948 57),(R Z7151 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,(R Z4226 u112 112),Z605,Z605⟩,⟨(R u91 Z1428 91),Z5124,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6706 u128 128),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3262 u128 128),Z7354,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z765,Z4458,Z765,Z765⟩,⟨(R (R Z1627 u16 16) u24 24),Z6029,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2587,(R Z6847 u128 128),Z2587,Z2587⟩,⟨Z3462,(R (R Z7681 u24 24) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R Z7726 u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4512,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1735 u38 38),Z6063,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2680 116),Z6892,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨(R u22 (R u21 Z1047 21) 22),(R Z4662 u112 112),(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6264,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2850,(R Z7015 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z466,Z4078,Z466,Z466⟩,⟨Z1331,(R Z4837 u8 8),Z1331,Z1331⟩,⟨(R u110 Z2150 110),Z6513,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7229 u24 24),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,(R Z4286 u112 112),Z668,Z668⟩,⟨Z1506,(R Z5634 u112 112),Z1506,Z1506⟩,⟨Z2395,Z6738,Z2395,Z2395⟩,⟨Z3283,Z7517,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7766,(R u65 Z34 65)⟩,⟨Z929,Z4544,Z929,Z929⟩,⟨Z1815,Z6093,Z1815,Z1815⟩,⟨(R u116 Z2696 116),Z6918,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z298 u86 86),Z3868,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u21 Z1160 21),Z4704,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1971 37),Z6370,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2889,Z7060,Z2889,Z2889⟩⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,⟨(R u91 Z1379 91),(R Z4880 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z6558,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3132 121),Z7262,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u110 Z706 110),Z4382,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1538,Z5887,Z1538,Z1538⟩,⟨(R u57 Z2490 57),(R Z6794 u24 24),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,Z7558,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z7817 u128 128),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z4584,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6158,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2748 u85 85),Z6956,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z382,(R Z3998 u8 8),Z382,Z382⟩,⟨Z1199,(R Z4738 u8 8),Z1199,Z1199⟩,⟨Z2028,(R Z6456 u24 24),Z2028,Z2028⟩,⟨(R u121 Z2931 121),Z7123,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z567,Z4180,Z567,Z567⟩,⟨(R u27 Z1399 27),Z4918,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2269 108),Z6621,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3202,(R Z7334 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z742,Z4426,Z742,Z742⟩,⟨(R u27 Z1570 27),(R Z5984 u24 24),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,(R (R Z6828 u24 24) u128 128),Z2573,Z2573⟩,⟨Z3432,(R (R Z7651 u24 24) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1022 116),(R Z4622 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1889 101),Z6226,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2805 u86 86),Z6990,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z398,(R Z4030 u8 8),Z398,Z398⟩,⟨Z1252,(R (R Z4777 u8 8) u112 112),Z1252,Z1252⟩,⟨(R u57 Z2076 57),(R Z6486 u24 24),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),(R Z7171 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4240,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u21 Z1461 21),Z5138,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2317 101),Z6713,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3267,Z7367,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z805 80),Z4466,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨Z2613,Z6854,Z2613,Z2613⟩,⟨Z3509,Z7688,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7733,(R u65 Z22 65)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨Z1759,Z6067,Z1759,Z1759⟩,⟨(R u116 Z2684 116),Z6899,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z193,Z3830,Z193,Z193⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4670 u112 112),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1937 101),Z6285,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,Z7034,Z2855,Z2855⟩⟩,⟨⟨Z475,(R Z4094 u112 112),Z475,Z475⟩,⟨Z1350,(R Z4843 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2157 108),Z6521,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7236 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z676,Z4294,Z676,Z676⟩,⟨(R u22 Z1511 22),Z5698,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2406,Z6745,Z2406,Z2406⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7773,(R u1 Z38 1)⟩,⟨Z933,Z4552,Z933,Z933⟩,⟨Z1822,(R Z6097 u128 128),Z1822,Z1822⟩,⟨Z2700,Z6923,Z2700,Z2700⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3907,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1168,Z4712,Z1168,Z1168⟩,⟨(R u101 Z1985 101),Z6390,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u116 Z2898 116),Z7092,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4138,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),(R (R Z4886 u8 8) u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),(R Z6566 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3142 121),Z7284,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u110 (R u80 Z710 80) 110),(R Z4396 u112 112),(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨(R Z1547 u86 86),Z5946,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2525 121),Z6798,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3375,(R Z7633 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),(R Z4594 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1856 116),(R Z6185 u24 24),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2764,(R Z6972 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z386,(R Z4006 u8 8),Z386,Z386⟩,⟨Z1234,(R Z4755 u8 8),Z1234,Z1234⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6460 u24 24),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z7128,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4192,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R Z5066 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6678,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3211,(R Z7341 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z752 80),Z4432,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),Z5990,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),Z6834,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3439,(R Z7658 u24 24),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1028 116),Z4634,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1893 101),Z6240,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2813,Z6996,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z411 1),(R Z4038 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4787 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,(R (R Z6490 u24 24) u128 128),Z2112,Z2112⟩,⟨(R u121 Z2973 121),Z7180,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨Z1483,(R Z5165 u112 112),Z1483,Z1483⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6719 u24 24),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3271,(R Z7396 u128 128),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z811 80),Z4476,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1646 80),Z6047,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2621 116),Z6861,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3515,Z7695,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7740 u128 128),(R u65 Z26 65)⟩,⟨(R u22 Z894 22),(R Z4528 u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1765,Z6081,Z1765,Z1765⟩,⟨(R u116 Z2688 116),Z6906,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u22 (R u21 Z1103 21) 22),Z4680,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u101 Z1941 101),(R Z6355 u24 24),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2859,(R Z7041 u24 24),Z2859,Z2859⟩⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,⟨Z1356,(R Z4855 u8 8),Z1356,Z1356⟩,⟨(R u110 Z2161 110),Z6525,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7243,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4304,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u22 Z1518 22),Z5751,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2430 u112 112),Z6753,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3331,Z7531,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7789,(R u1 Z43 1)⟩,⟨(R u27 Z938 27),Z4566,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6102,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 Z2714 37),Z6930,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z326 u5 5),(R Z3979 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,Z4720,Z1183,Z1183⟩,⟨(R u101 Z1995 101),(R Z6400 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2917 57),(R Z7110 u24 24),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4150,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R Z4900 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),Z6590,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,Z7309,Z3155,Z3155⟩⟩,⟨⟨Z714,Z4408,Z714,Z714⟩,⟨(R Z1552 u86 86),Z5962,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2558,(R Z6805 u128 128),Z2558,Z2558⟩,⟨Z3384,(R Z7640 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z4602,Z1003,Z1003⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6190,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2781,(R Z6979 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z390 80),(R Z4014 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1244,(R (R Z4761 u8 8) u112 112),Z1244,Z1244⟩,⟨(R Z2059 u112 112),(R Z6473 u24 24),(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z2943 121),Z7137,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4210,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z6701,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3257,Z7348,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z757 80),Z4446,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),Z6000,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2583 116),Z6839,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3446,(R Z7665 u24 24),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,⟨Z1032,Z4646,Z1032,Z1032⟩,⟨(R u101 Z1897 101),(R Z6248 u24 24),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2829,Z7001,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z437 65),(R Z4046 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4814 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6494,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),Z7204,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,Z4266,Z634,Z634⟩,⟨(R Z1498 u85 85),(R Z5177 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2380 110),Z6723,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3275,(R Z7504 u24 24),Z3275,Z3275⟩⟩,⟨⟨(R u80 Z820 80),Z4492,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6055 u24 24),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),Z6881,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3525,Z7702,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7711 u128 128),(R u1 Z9 1)⟩,⟨(R (R u80 Z828 80) u112 112),Z4506,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u116 Z2677 116),(R Z6889 u24 24),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3816,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 (R u21 Z1043 21) 22),(R Z4656 u112 112),(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u101 Z1903 101),Z6258,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,Z7011,Z2839,Z2839⟩⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,⟨Z1328,(R Z4829 u8 8),Z1328,Z1328⟩,⟨(R u108 Z2145 108),Z6500,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),(R Z7214 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,Z4278,Z647,Z647⟩,⟨Z1503,Z5587,Z1503,Z1503⟩,⟨Z2388,Z6734,Z2388,Z2388⟩,⟨Z3280,Z7512,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7760,(R u65 Z31 65)⟩,⟨Z918,Z4538,Z918,Z918⟩,⟨Z1812,Z6090,Z1812,Z1812⟩,⟨(R u116 Z2693 116),Z6914,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R u22 Z1114 22),Z4692,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z1962 37),Z6362,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7056 u24 24),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z506,Z4114,Z506,Z506⟩,⟨(R u27 Z1368 27),(R Z4864 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2191 u44 44),Z6536,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7254,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u110 (R u80 Z701 80) 110),Z4376,(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1532,(R Z5849 u112 112),Z1532,Z1532⟩,⟨Z2443,Z6768,Z2443,Z2443⟩,⟨Z3341,Z7543,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R Z7811 u128 128),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4578,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1849 108),(R Z6122 u24 24),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2734 101),Z6950,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z350,(R Z3988 u8 8),Z350,Z350⟩,⟨(R Z1196 u85 85),Z4730,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2000 101),(R Z6453 u24 24),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2927 57),Z7118,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4174,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z4911,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),Z6618,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3193,(R Z7319 u128 128),Z3193,Z3193⟩⟩,⟨⟨Z735,Z4420,Z735,Z735⟩,⟨(R u27 Z1564 27),Z5976,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2568 116),(R Z6824 u24 24),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3413,(R Z7647 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z6223,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2802 u86 86),Z6984,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z395,(R (R Z4024 u8 8) u112 112),Z395,Z395⟩,⟨(R Z1249 u86 86),(R Z4768 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u57 Z2067 57),(R Z6483 u24 24),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),Z7164,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4228 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1446,Z5126,Z1446,Z1446⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6707 u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3263,Z7359,Z3263,Z3263⟩⟩,⟨⟨Z770,Z4460,Z770,Z770⟩,⟨(R (R Z1630 u16 16) u24 24),Z6030,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2592,Z6848,Z2592,Z2592⟩,⟨Z3463,(R Z7685 u24 24),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7730,(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4514,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1736,Z6064,Z1736,Z1736⟩,⟨(R u116 Z2681 116),Z6893,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z190,Z3824,Z190,Z190⟩,⟨(R u22 (R u21 Z1049 21) 22),(R Z4664 u112 112),(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u101 Z1934 101),Z6276,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2852,Z7028,Z2852,Z2852⟩⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,⟨Z1344,(R Z4838 u8 8),Z1344,Z1344⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6514,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7230 u24 24),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,(R Z4288 u112 112),Z669,Z669⟩,⟨Z1507,(R Z5637 u112 112),Z1507,Z1507⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3284,Z7519,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7767 u128 128),Z35⟩,⟨(R Z930 u86 86),Z4546,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1817,Z6094,Z1817,Z1817⟩,⟨(R u116 Z2697 116),(R Z6920 u24 24),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u21 Z1162 21),Z4706,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1972 37),Z6372,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u116 Z2891 116),Z7065,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨(R u91 Z1380 91),(R Z4881 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),Z6560,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3136 121),Z7267,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u110 Z707 110),Z4384,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1539,(R Z5906 u24 24),Z1539,Z1539⟩,⟨(R u57 Z2497 57),Z6795,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3359,(R Z7560 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7846,(R u65 Z68 65)⟩,⟨(R u91 Z971 91),Z4586,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1853 108),Z6160,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,Z6957,Z2753,Z2753⟩⟩,⟨⟨Z383,(R Z4000 u8 8),Z383,Z383⟩,⟨(R Z1200 u85 85),(R (R Z4744 u8 8) u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2032 u38 38),(R Z6457 u24 24),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2932 121),Z7125,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,Z4184,Z579,Z579⟩,⟨(R u27 Z1400 27),Z4981,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2270 108) u112 112),Z6622,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u110 Z3203 110),(R Z7335 u24 24),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z744,Z4428,Z744,Z744⟩,⟨(R u91 Z1580 91),Z5985,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6829,Z2574,Z2574⟩,⟨Z3433,(R Z7652 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1025 116),(R Z4624 u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1890 101),Z6227,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,(R Z6991 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z399 80),(R Z4032 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1253 u86 86),(R Z4781 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u121 Z2093 121),(R Z6487 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),Z7174,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4242,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1467 21),Z5144,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2320 101),Z6714,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3268,Z7374,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z806 80),Z4468,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1635 80),Z6040,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2616 u52 52),(R Z6855 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3510,Z7689,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7736,(R u65 Z23 65)⟩,⟨(R u22 Z884 22),Z4522,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1760,Z6068,Z1760,Z1760⟩,⟨(R u116 Z2685 116),(R Z6900 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3832,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 (R u21 Z1100 21) 22),(R Z4672 u112 112),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u101 Z1938 101),(R Z6292 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,(R Z7035 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z478,(R Z4096 u112 112),Z478,Z478⟩,⟨Z1352,(R Z4846 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2158 108),Z6522,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7237 u24 24) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z677,Z4298,Z677,Z677⟩,⟨(R u22 Z1514 22),Z5716,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2407,Z6748,Z2407,Z2407⟩,⟨Z3326,Z7523,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7774,(R u1 Z39 1)⟩,⟨(R Z934 u86 86),Z4558,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1825,(R Z6098 u128 128),Z1825,Z1825⟩,⟨(R u37 Z2703 37),Z6924,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z3974 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,Z4714,Z1180,Z1180⟩,⟨(R u101 Z1986 101),Z6391,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2901,(R Z7107 u24 24),Z2901,Z2901⟩⟩,⟨⟨(R u27 Z522 27),Z4142,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R (R Z4887 u8 8) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,(R Z6568 u128 128),Z2207,Z2207⟩,⟨(R u121 Z3143 121),Z7290,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4398,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1548 u86 86),Z5954,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2537,Z6801,Z2537,Z2537⟩,⟨Z3378,(R Z7634 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨(R u91 Z980 91),(R Z4596 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6186 u24 24),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u22 Z2766 22),(R Z6973 u24 24),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4008 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1235,(R Z4756 u8 8),Z1235,Z1235⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6461 u24 24),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7129,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4198,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6681,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3219,(R (R Z7342 u24 24) u128 128),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z753 80),Z4436,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),Z5993,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2580 116),Z6836,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3441,(R (R Z7659 u24 24) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z4640,Z1029,Z1029⟩,⟨(R u101 Z1894 101),(R Z6245 u24 24),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2819,Z6998,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z417 1),(R Z4040 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4791 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,(R (R Z6491 u24 24) u128 128),Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z7183,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z622,Z4258,Z622,Z622⟩,⟨(R Z1494 u85 85),Z5168,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u110 Z2377 110) u112 112),Z6720,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3272,(R Z7501 u24 24),Z3272,Z3272⟩⟩,⟨⟨(R u80 Z814 80),Z4480,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u80 Z1649 80),Z6048,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2623 116),(R Z6862 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3519,(R Z7696 u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7743,(R u65 Z27 65)⟩,⟨(R u22 Z896 22),Z4530,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1773,Z6082,Z1773,Z1773⟩,⟨(R u116 Z2689 116),Z6907,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u22 Z264 22),Z3859,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z4682,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z1958,(R Z6356 u24 24),Z1958,Z1958⟩,⟨Z2861,Z7042,Z2861,Z2861⟩⟩,⟨⟨Z484,Z4106,Z484,Z484⟩,⟨Z1357,(R Z4856 u8 8),Z1357,Z1357⟩,⟨(R u110 Z2162 110),(R Z6529 u128 128),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R Z3074 u52 52),Z7245,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4306,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1519,(R Z5770 u112 112),Z1519,Z1519⟩,⟨(R Z2431 u112 112),Z6755,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7794,(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z4568,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1845,Z6108,Z1845,Z1845⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6931 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z333,(R Z3980 u8 8),Z333,Z333⟩,⟨Z1184,Z4722,Z1184,Z1184⟩,⟨(R u101 Z1996 101),(R Z6449 u24 24),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2918 57),(R Z7113 u24 24),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4152,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z4902 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),Z6592,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,Z7310,Z3158,Z3158⟩⟩,⟨⟨(R u110 Z715 110),Z4410,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨Z2560,(R Z6818 u24 24),Z2560,Z2560⟩,⟨Z3385,(R Z7641 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4606,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u108 Z1862 108),Z6197,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2784,(R Z6980 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z391,(R Z4016 u8 8),Z391,Z391⟩,⟨Z1245,(R Z4764 u8 8),Z1245,Z1245⟩,⟨Z2060,(R Z6474 u24 24),Z2060,Z2060⟩,⟨(R u121 Z2945 121),Z7142,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4214,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1424 91),Z5117,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),Z6702,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3258 u128 128),Z7350,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4448,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1597 91),Z6018,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,Z6840,Z2584,Z2584⟩,⟨Z3449,(R (R Z7666 u24 24) u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3792,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1033 116),Z4648,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1898 101),Z6249,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2830,Z7004,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z441 65),(R Z4048 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4822 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6495,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),Z7205,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4270,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),Z5189,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u110 Z2381 110) u112 112),Z6726,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3276,(R Z7507 u24 24),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z824 80),Z4498,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6056 u24 24),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2630 116),(R Z6882 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3563,Z7703,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,Z7724,(R u1 Z10 1)⟩,⟨(R (R u80 Z829 80) u112 112),Z4508,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1726,Z6061,Z1726,Z1726⟩,⟨(R u116 Z2678 116),Z6890,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z185,Z3820,Z185,Z185⟩,⟨(R u22 (R u21 Z1044 21) 22),(R Z4658 u112 112),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1904 101),Z6260,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2841,Z7013,Z2841,Z2841⟩⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,⟨Z1329,(R (R Z4831 u8 8) u112 112),Z1329,Z1329⟩,⟨(R u108 Z2147 108),Z6502,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2999,(R Z7227 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z665,Z4282,Z665,Z665⟩,⟨Z1504,(R Z5601 u112 112),Z1504,Z1504⟩,⟨Z2389,(R Z6736 u24 24),Z2389,Z2389⟩,⟨Z3281,Z7513,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7761,(R u65 Z32 65)⟩,⟨Z923,Z4540,Z923,Z923⟩,⟨Z1813,Z6091,Z1813,Z1813⟩,⟨(R u116 Z2694 116),Z6915,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z296 u86 86),Z3864,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1115 22),Z4694,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z1969 37),Z6364,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2886 116),Z7057,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,⟨(R u27 Z1377 27),(R (R Z4869 u8 8) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6538,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3105,(R Z7256 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z703,Z4378,Z703,Z703⟩,⟨Z1533,(R Z5851 u112 112),Z1533,Z1533⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6771,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3351,Z7544,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7815,(R u65 Z65 65)⟩,⟨(R u91 Z964 91),Z4580,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 Z1850 116),(R Z6124 u24 24),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u101 Z2738 101),Z6951,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,(R Z3994 u8 8),Z352,Z352⟩,⟨(R Z1197 u85 85),Z4732,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2009,(R Z6454 u24 24),Z2009,Z2009⟩,⟨(R u57 Z2929 57),Z7119,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z4176,Z560,Z560⟩,⟨(R u27 Z1397 27),Z4912,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),Z6619,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u110 Z3194 110),(R Z7332 u24 24),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z738,Z4422,Z738,Z738⟩,⟨(R u27 Z1565 27),(R Z5981 u24 24),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2570 116),(R Z6826 u24 24),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3415,(R Z7649 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1019 116),Z4618,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1885 37),Z6224,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2803 u86 86),Z6987,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4026 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1250 u86 86),(R Z4770 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u57 Z2070 57),(R Z6484 u24 24),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2950 57),(R Z7166 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4232,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1450,Z5127,Z1450,Z1450⟩,⟨(R u101 Z2313 101),(R Z6708 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3265,Z7360,Z3265,Z3265⟩⟩,⟨⟨Z776,Z4462,Z776,Z776⟩,⟨(R (R Z1631 u16 16) u24 24),Z6031,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2594,Z6851,Z2594,Z2594⟩,⟨Z3465,(R (R Z7686 u24 24) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7731 u128 128),(R u65 Z20 65)⟩,⟨(R u65 Z859 65),Z4516,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),Z6065,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2682 116),Z6896,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z191,Z3825,Z191,Z191⟩,⟨(R u21 Z1055 21),(R Z4666 u112 112),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1935 101),Z6282,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2853,Z7029,Z2853,Z2853⟩⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,⟨Z1345,(R Z4839 u8 8),Z1345,Z1345⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6515,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7233 u24 24),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,Z4290,Z670,Z670⟩,⟨(R u22 Z1508 22),Z5655,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2403,Z6740,Z2403,Z2403⟩,⟨Z3317,Z7520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7768 u128 128),(R u1 Z36 1)⟩,⟨(R Z931 u86 86),Z4548,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1818,Z6095,Z1818,Z1818⟩,⟨(R u116 Z2698 116),Z6921,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z317,Z3881,Z317,Z317⟩,⟨(R u21 Z1164 21),Z4708,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z6384,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u116 Z2892 116),(R Z7083 u24 24),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z511,Z4126,Z511,Z511⟩,⟨(R u91 Z1381 91),(R Z4882 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),Z6561,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3137 121),Z7269,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4390,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1542,(R Z5907 u24 24),Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z6796,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7847 u128 128),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z4588,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1854 116),Z6177,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,(R Z6958 u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z384 80),(R Z4002 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1232,(R Z4751 u8 8),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6458 u24 24),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z7126,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4186,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z5060,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6623,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u110 Z3204 110),(R Z7338 u24 24),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z747 u16 16),Z4430,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1584 91),Z5986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z6830,Z2577,Z2577⟩,⟨Z3436,(R Z7655 u24 24),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z4626,Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z6228,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2807,Z6992,Z2807,Z2807⟩⟩,⟨⟨Z402,(R Z4034 u8 8),Z402,Z402⟩,⟨Z1254,(R Z4782 u8 8),Z1254,Z1254⟩,⟨(R u121 Z2100 121),(R Z6488 u24 24),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),(R Z7176 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨(R u101 Z2322 101),Z6715,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3269,Z7375,Z3269,Z3269⟩⟩,⟨⟨(R u80 Z808 80),Z4470,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1640 80),Z6045,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2618 u52 52),Z6858,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3512,Z7692,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7738,(R u65 Z24 65)⟩,⟨Z887,Z4524,Z887,Z887⟩,⟨Z1761,Z6070,Z1761,Z1761⟩,⟨(R u116 Z2686 116),Z6903,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3833,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z4674,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6353 u24 24),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2857,(R Z7036 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z479,Z4098,Z479,Z479⟩,⟨Z1354,(R Z4847 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2159 108),Z6523,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7238,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z679,Z4300,Z679,Z679⟩,⟨(R u22 Z1515 22),(R Z5735 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2427,Z6750,Z2427,Z2427⟩,⟨Z3327,Z7528,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7775 u128 128),(R u1 Z40 1)⟩,⟨(R Z935 u86 86),(R Z4562 u112 112),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1831,(R Z6099 u128 128),Z1831,Z1831⟩,⟨(R u37 Z2708 37),Z6927,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z3976 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,Z4716,Z1181,Z1181⟩,⟨(R u101 Z1987 101),Z6392,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2904 116),(R Z7108 u24 24),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u27 Z531 27),Z4146,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R (R Z4888 u8 8) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,Z6570,Z2222,Z2222⟩,⟨(R u121 Z3144 121),(R Z7291 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u110 (R u80 Z712 80) 110),Z4402,(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨(R Z1550 u86 86),Z5956,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,Z6803,Z2541,Z2541⟩,⟨Z3380,(R Z7635 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z4598,Z985,Z985⟩,⟨(R u108 Z1859 108),(R Z6187 u24 24),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u22 Z2771 22),(R Z6974 u24 24),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4010 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1236,(R Z4758 u8 8),Z1236,Z1236⟩,⟨Z2056,(R Z6462 u24 24),Z2056,Z2056⟩,⟨(R u121 Z2940 121),Z7134,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,Z4200,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5103,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,Z6682,Z2276,Z2276⟩,⟨Z3221,Z7343,Z3221,Z3221⟩⟩,⟨⟨(R u80 Z754 80),(R Z4442 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),Z5994,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2581 116),Z6837,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3443,(R Z7662 u24 24),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z139,Z3787,Z139,Z139⟩,⟨(R u116 Z1030 116),Z4642,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1895 101),(R Z6246 u24 24),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z6999,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z424 1),(R Z4042 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4792 u8 8) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,(R (R Z6492 u24 24) u128 128),Z2126,Z2126⟩,⟨(R u121 Z2975 121),Z7185,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z624,Z4262,Z624,Z624⟩,⟨(R Z1495 u85 85),Z5171,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u110 Z2378 110) u112 112),Z6721,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3273,(R Z7502 u24 24),Z3273,Z3273⟩⟩,⟨⟨(R u80 Z815 80),(R Z4486 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1654 u128 128),(R Z6053 u24 24),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2624 116),Z6875,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3521,Z7697,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7745,(R u65 Z28 65)⟩,⟨Z898,Z4532,Z898,Z898⟩,⟨Z1786,Z6083,Z1786,Z1786⟩,⟨(R u116 Z2690 116),Z6908,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3860,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z4684,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u37 Z1959 37),Z6357,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2862,Z7045,Z2862,Z2862⟩⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,⟨Z1358,(R Z4858 u8 8),Z1358,Z1358⟩,⟨Z2170,(R Z6530 u128 128),Z2170,Z2170⟩,⟨(R (R Z3076 u44 44) u52 52),Z7246,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z698 80),Z4308,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u22 Z1520 22),(R Z5773 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2432 u112 112),Z6756,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R Z7795 u128 128),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z4572,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1846 108),Z6113,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6947 u24 24),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z347,(R Z3982 u8 8),Z347,Z347⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R Z6450 u24 24),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2920 57),(R Z7115 u24 24),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4158,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z4905,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),Z6593,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3169,Z7311,Z3169,Z3169⟩⟩,⟨⟨(R u110 Z716 110),Z4412,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1554 27),Z5968,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u52 52),(R Z6819 u24 24),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3386,(R (R Z7642 u24 24) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u52 52),Z4608,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1863 116),Z6198,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2790,(R (R Z6981 u24 24) u128 128),Z2790,Z2790⟩⟩,⟨⟨Z392,(R Z4018 u8 8),Z392,Z392⟩,⟨Z1246,(R Z4765 u8 8),Z1246,Z1246⟩,⟨(R Z2061 u112 112),(R Z6475 u24 24),(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z603 80),Z4220,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1425 91),Z5118,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6704,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R Z3259 u128 128),Z7351,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4454,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1598 91),Z6020,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z6845,Z2585,Z2585⟩,⟨Z3456,(R Z7679 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3810,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1034 116),(R Z4650 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1899 101),Z6250,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2831,Z7006,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4826 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6496,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),Z7207,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4272,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,Z5276,Z1500,Z1500⟩,⟨Z2382,Z6728,Z2382,Z2382⟩,⟨Z3277,(R Z7509 u24 24),Z3277,Z3277⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z4500,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6057,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z6884,Z2646,Z2646⟩,⟨Z3564,(R Z7704 u128 128),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35799 ok35799)
