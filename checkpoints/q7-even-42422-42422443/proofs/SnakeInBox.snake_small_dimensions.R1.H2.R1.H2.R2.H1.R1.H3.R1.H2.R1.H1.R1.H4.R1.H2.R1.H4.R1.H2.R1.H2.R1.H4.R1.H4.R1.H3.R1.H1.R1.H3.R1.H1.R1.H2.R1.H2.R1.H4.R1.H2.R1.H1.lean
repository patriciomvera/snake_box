import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s34441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686305) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 1080971124496269356) (lf 11342766215) (lf 11342766215)) (node (lf 44535120453701) (lf 9150620980841263448104) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584145509) (lf 130851816718356) (lf 7584145509) (lf 7584145509))) (node (node (lf 7600842271574514024582) (lf 3424565) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719405) (lf 963880284506996808) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 9372062977818008420398) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574823) (lf 140752387571806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 828750302635278484) (lf 3228009) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 7896107267041817853976) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 9150611997831264501844) (lf 6241869907) (lf 6241869907)) (node (lf 2023603) (lf 990888681219326000) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140077751713934) (lf 963877533110681628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 9371954881531346681884) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 16577691740) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17249050875))) (node (node (node (lf 1204363) (lf 3326211) (lf 1204363) (lf 1204363)) (node (lf 101716705222821) (lf 1035935128356700206) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 9371810775139363586092) (lf 876635) (lf 876635)) (node (lf 8121098313) (lf 108862389141536) (lf 8121098313) (lf 8121098313))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191848) (lf 1117009265149542484) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327672045637) (lf 9298276008120105762874) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773452463) (lf 8781442890692871716878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 3359091) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 8855464099248444571744) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 130849266335812) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910169) (lf 878307491057238046) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806208975238511067168) (lf 8855337962174994251806) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332555735073) (lf 1112518860265586708) (lf 53332555735073) (lf 53332555735073)) (lf 115457138711704186634747966))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 1116999922052169780) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478226382986) (lf 9150593961442522431532) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040960235) (lf 11811717168) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3162443) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564863656) (lf 1080987065200279648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 118211661586583) (lf 9372062987713613070400) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084202545) (lf 8117459186528457113620) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14832378013) (lf 878287699444989976) (lf 14832378013) (lf 14832378013)) (node (lf 16845856923) (lf 8855211860285916020764) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 9298276032309361573990) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 9445732885811436437596) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 878300894658461736) (lf 11208532131) (lf 11208532131)) (node (lf 17248559281) (lf 8412499016312405999656) (lf 17248559281) (lf 17248559281)) (node (lf 106993846205060452603936802) (lf 135804584968260) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70927023841393))) (node (node (node (lf 92369178378372) (lf 3227941) (lf 92369178378372) (lf 92369178378372)) (node (lf 97318524477583) (lf 900827140743299136) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 9371810776238875213870) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873125) (lf 120959567364166) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10671546515) (lf 3178845) (lf 10671546515) (lf 10671546515)) (node (lf 16443154597) (lf 1144040762276560998) (lf 16443154597) (lf 16443154597)) (node (lf 8120885273) (lf 8855464086054305038408) (lf 8120885273) (lf 8120885273)) (node (lf 140753663541484) (lf 999887084515360800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88521357582479) (lf 1135014318682636312) (lf 88521357582479) (lf 88521357582479)) (node (lf 12148121757) (lf 8412616103305648078876) (lf 12148121757) (lf 12148121757)) (node (lf 69825364418591) (lf 16577232932) (lf 69825364418591) (lf 69825364418591)) (lf 8523833403)) (node (node (lf 125905692598437) (lf 1135014319756378152) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943860034904130) (lf 7896161319033439420456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099008066820260004) (lf 9530114062) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926621089857)))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1135014320024813612) (lf 11745419399) (lf 11745419399)) (node (lf 5436416071) (lf 9298275998224501112872) (lf 5436416071) (lf 5436416071)) (node (lf 8121098343) (lf 96767358402586) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436219425) (lf 3359031) (lf 5436219425) (lf 5436219425)) (node (lf 62125695688745) (lf 1035937878545055816) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 7822320309438543102010) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 8117234003248553295886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404368998033204142098) (lf 3244397) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023575) (lf 7896161310237346398232) (lf 2023575) (lf 2023575)) (node (lf 8255168603) (lf 9298194957620464107604) (lf 8255168603) (lf 8255168603)) (node (lf 1859795) (lf 1153018270220582960) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749213) (lf 1116978478823964700) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 9298185919634883772444) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 16577822828) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719069))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 828759099802173604) (lf 1116999921649516590) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794253) (lf 8486403088396713525292) (lf 1794253) (lf 1794253)) (node (lf 13282196226605658701896) (lf 129753110380576) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 1144030866671910996) (lf 106114751783081) (lf 106114751783081)) (node (lf 134155184283858) (lf 8265096213702441074752) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762365821102) (lf 8781713106670514438158) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1279039888305635348) (lf 3449251) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 9150666047623862812768) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 1153051255569743940) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863938201) (lf 1008893187278503966) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 8412724190796216795166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657838113) (lf 135800692441124) (lf 8657838113) (lf 8657838113)) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 878307492936286266) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 9298194935630231552044) (lf 7315529805) (lf 7315529805)) (node (lf 16846282987) (lf 122057602613296) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309074) (lf 3293515) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1532083) (lf 1135030260728823904) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 8486457146985404858440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7584194609) (lf 8781442897289941483546) (lf 7584194609) (lf 7584194609))) (node (node (lf 18144022454287) (lf 878297595049787416) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953542813) (lf 7822203199355556839452) (lf 12953542813) (lf 12953542813)) (node (lf 8265136760400524181660) (lf 9372081032898448162936) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2039929)) (node (node (lf 1351717) (lf 900827139132686376) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 7822257249148155150376) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772475619) (lf 120958292295760) (lf 15772475619) (lf 15772475619)) (lf 70927023808609))) (node (node (node (lf 109962438312070) (lf 3457321) (lf 109962438312070) (lf 109962438312070)) (node (lf 131403519221903) (lf 1008913531800387648) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 8265096203806836424750) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 140750776959046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3293533) (lf 14429642887) (lf 14429642887)) (node (lf 466967) (lf 1135039060579942512) (lf 466967) (lf 466967)) (node (lf 8120868889) (lf 9371981927318366765128) (lf 8120868889) (lf 8120868889)) (node (lf 140753663541424) (lf 9445732852826087604256) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 122608365609119) (lf 756690508633669660) (lf 122608365609119) (lf 122608365609119)) (node (lf 864793395117523100) (lf 9298059818845317169180) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 105785658228184424395685918) (lf 16577331248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17114816747)) (node (node (lf 6641602578041397330052) (lf 878300894926897196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 9150539916047970631720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134156258156708) (lf 130851414065166) (lf 134156258156708) (lf 134156258156708)) (lf 141304359002353)))) (node (node (node (node (lf 1138821) (lf 9482770506747171569856) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 864786795295408174) (lf 1384489) (lf 1384489)) (node (lf 598085) (lf 8264925065921484406828) (lf 598085) (lf 598085)) (node (lf 8121016361) (lf 120956614574106) (lf 8121016361) (lf 8121016361))) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 1144024269602144328) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 8265096210403906191418) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332299202606) (lf 8117288046444081840142) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 102814874558611) (lf 3162479) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 9150548914451132366872) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 9372062998708729348180) (lf 14967087323) (lf 14967087323)) (node (lf 2007157) (lf 999895880608383024) (lf 2007157) (lf 2007157))) (node (node (lf 35736342732825) (lf 1144021518205829148) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 9150666010240467468316) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 17181892736) (lf 6510338081) (lf 6510338081)) (lf 17249050845))) (node (node (node (lf 4630683653) (lf 3440913) (lf 4630683653) (lf 4630683653)) (node (lf 1342104577880981538) (lf 878307492533633076) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794255) (lf 8855392013067104190508) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 11006410788) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3293509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 1035945575126450262) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364884) (lf 9150593972437638709312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584211053) (lf 738671707312914452) (lf 7584211053) (lf 7584211053))) (node (node (lf 88521223397525) (lf 3391869) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 9372063005305799114848) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 1071965570347958342) (lf 16443547861) (lf 16443547861))) (node (node (lf 1008894837821505688) (lf 1116979578335592478) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17248559295) (lf 9371954882630858309662) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490593) (lf 135801497747504) (lf 141302345490593) (lf 141302345490593)) (lf 140203773386943))) (node (node (node (lf 13355901063) (lf 3293467) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1008913531397734458) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 9298276000423524368428) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930661) (lf 13288128580) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1237015) (lf 3244369) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 1035953271707844708) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167561) (lf 8486466154184659615816) (lf 5839167561) (lf 5839167561)) (node (lf 8657969233) (lf 792721500716531744) (lf 8657969233) (lf 8657969233))) (node (node (lf 52228882882575) (lf 954870333587488792) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980074669) (lf 7822257242551085383708) (lf 16980074669) (lf 16980074669)) (node (lf 9298167940976408625308) (lf 16577101844) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140754200477940)) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 8855301938875533361192) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 135805658841168) (lf 7315693637) (lf 7315693637)) (lf 70927023611969))) (node (node (node (lf 1171471) (lf 3260715) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 1080971125838446656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 8855446057362144362542) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 15972810832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797333) (lf 3277151) (lf 2214797333) (lf 2214797333)) (node (lf 1564857) (lf 1144050654123114616) (lf 1564857) (lf 1564857)) (node (lf 8120770585) (lf 8265105231896812109908) (lf 8120770585) (lf 8120770585)) (node (lf 2023669) (lf 891802890871013412) (lf 2023669) (lf 2023669))) (node (node (lf 122606218076303) (lf 783712106397941788) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135009372759752860) (lf 9150539909450900865052) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 140202699612375) (lf 16577511494) (lf 140202699612375) (lf 140202699612375)) (lf 9372081034554964132026)) (node (node (lf 8412526040113556504708) (lf 900827139401121836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 9150548923247225389096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 90169885884436) (lf 7449927719) (lf 7449927719)) (lf 141304358969569)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218145828) (lf 963877534318641198) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 745549) (lf 8265006130714777223212) (lf 745549) (lf 745549)) (node (lf 7584129065) (lf 140747824168986) (lf 7584129065) (lf 7584129065))) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 1026937276360065108) (lf 7583703085) (lf 7583703085)) (node (lf 6241820741) (lf 9298113878533520130106) (lf 6241820741) (lf 6241820741)) (node (lf 132507192058031) (lf 7305703364793423233038) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539944263818) (lf 3285391) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 8412426952121298173980) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 9150621006130030886998) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8781713125362212110384) (lf 8389566549) (lf 8389566549))) (node (node (lf 6509830169) (lf 878297595452440606) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 6420223629252828135454) (lf 17114325167) (lf 17114325167)) (node (lf 6510321745) (lf 1112485874916261908) (lf 6510321745) (lf 6510321745)) (lf 16980484317))) (node (node (node (lf 11074183301) (lf 3195157) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966965370914) (lf 1008913530995081268) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 9371909854331165917228) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 122056797306916) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371656237060) (lf 3227975) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320616) (lf 1144031962425442390) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054855) (lf 9150666030031676768320) (lf 6376054855) (lf 6376054855)) (node (lf 8657969263) (lf 8117360107336654782484) (lf 8657969263) (lf 8657969263))) (node (node (lf 121506572230805) (lf 3383707) (lf 121506572230805) (lf 121506572230805)) (node (lf 8254873627) (lf 7379472334386467536924) (lf 8254873627) (lf 8254873627)) (node (lf 105181121517887267174711324) (lf 9150666049822886068324) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 991351) (lf 1153042459476590672) (lf 991351) (lf 991351))) (node (node (lf 1008911880453062808) (lf 1144001176099864606) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953526449) (lf 9297933724652820332584) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214564941984) (lf 1112519961656279088) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881518900173848766))) (node (node (node (lf 11342651525) (lf 3359007) (lf 11342651525) (lf 11342651525)) (node (lf 61026184060943) (lf 1116994971498381370) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005711) (lf 7822284274044454305838) (lf 6376005711) (lf 6376005711)) (node (lf 110016824881924623630630988) (lf 15838576708) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 12416622741) (lf 1144039662764933220) (lf 12416622741) (lf 12416622741)) (node (lf 8120967255) (lf 8855446071655795523656) (lf 8120967255) (lf 8120967255)) (node (lf 141303419363565) (lf 8781442900588476366880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521357615255) (lf 1035935126880305176) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123829) (lf 8855301932278463594524) (lf 16980123829) (lf 16980123829)) (node (lf 69825498701911) (lf 16577200160) (lf 69825498701911) (lf 69825498701911)) (lf 140754200477880)) (node (node (lf 99517145063587) (lf 1080956278874701864) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630403) (lf 8412616109902717845544) (lf 1630403) (lf 1630403)) (node (lf 59930162274341) (lf 90169483231246) (lf 59930162274341) (lf 59930162274341)) (lf 70926889525345))) (node (node (node (lf 783713206178758790) (lf 3440943) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 1135014321366990912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 9150666020136072118318) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 130856648556636) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805780631) (lf 3162467) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 8264843990133075312664) (lf 1564851) (lf 1564851)) (node (lf 12691900407449786056728) (lf 8412724220483030745172) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2007219) (lf 8117459195324550135844) (lf 2007219) (lf 2007219))) (node (node (lf 8191075032088930599054) (lf 864776899690758172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 8412724189696705167388) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 2023504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889492573)) (node (node (lf 6912548903) (lf 1008913530458210348) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 8486529186987256873000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 9932767252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141304358772929))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 1116987274916986924) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 9298194933431208296488) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 140747421515796) (lf 8121016421) (lf 8121016421))) (node (node (lf 3288604687) (lf 3473717) (lf 3288604687) (lf 3288604687)) (node (lf 62125695688749) (lf 1008916280780783688) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298487368) (lf 9372080992216517935150) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856897071) (lf 130857722298476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 8265042148516679974936) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 9298185950421209350228) (lf 8255152219) (lf 8255152219)) (node (lf 2056419) (lf 999895880608284720) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 1008892087766876188) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 8486529180390187106332) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 14899634270) (lf 1843297) (lf 1843297)) (lf 139105067180253))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 1080959577409585198) (lf 11879653541) (lf 11879653541)) (node (lf 12175328519692063703106) (lf 7822320301741961707564) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 8121098281) (lf 10738073632) (lf 8121098281) (lf 8121098281))) (node (node (lf 1220629) (lf 3473729) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 1117009268907638868) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995510293) (lf 7822320312737077985344) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762366017742) (lf 891790796243107854) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521691) (lf 3391859) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 7084306414808068325404) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 9150612004428334268512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 1062970465587003460) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954585) (lf 900827138461597726) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705568816) (lf 9150485867354883948574) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010313249) (lf 98416626008090) (lf 70925010313249) (lf 70925010313249)) (lf 115457101795695841518534718))) (node (node (node (lf 1171591) (lf 3408153) (lf 1171591) (lf 1171591)) (node (lf 59926672416805) (lf 1135006071473012788) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 9298167914032467279916) (lf 1679437) (lf 1679437)) (node (lf 15906726115) (lf 108863462883376) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 1080987068958376032) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 9372081002112122585152) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856716849) (lf 8707854076080038838292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832345237) (lf 711652313336627224) (lf 14832345237) (lf 14832345237)) (node (lf 1126004372998078618) (lf 9150359765465805717532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 9298276037806919712880) (lf 139103322218653) (lf 139103322218653)) (lf 2089207)) (node (node (lf 15235063971) (lf 878304193193394216) (lf 15235063971) (lf 15235063971)) (node (lf 17248559265) (lf 9150368779262130241576) (lf 17248559265) (lf 17248559265)) (node (lf 15504023779) (lf 135805524607044) (lf 15504023779) (lf 15504023779)) (lf 70927023841377))) (node (node (node (lf 109961364422788) (lf 3309861) (lf 109961364422788) (lf 109961364422788)) (node (lf 131403519221927) (lf 954870336271843392) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 8265042160611307880494) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 122059079008326) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 3195229) (lf 14429642899) (lf 14429642899)) (node (lf 16443154581) (lf 1117024658312331376) (lf 16443154581) (lf 16443154581)) (node (lf 8120967253) (lf 9150611991234194735176) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837104) (lf 1153009474127659040) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122606352326807) (lf 1144021517937393688) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980025517) (lf 8486403079600620503068) (lf 16980025517) (lf 16980025517)) (node (lf 105785658228184424664186958) (lf 11811577904) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114833147)) (node (node (lf 125906229469349) (lf 1144021519011135528) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 8265096200508301541416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757741858980) (lf 120955809267726) (lf 129757741858980) (lf 129757741858980)) (lf 70926620958785)))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1144021519279570988) (lf 15503581351) (lf 15503581351)) (node (lf 598087) (lf 9372080988917983051816) (lf 598087) (lf 598087)) (node (lf 7584145481) (lf 10335322138) (lf 7584145481) (lf 7584145481))) (node (node (lf 149536802865166) (lf 3408183) (lf 149536802865166) (lf 149536802865166)) (node (lf 4362477615) (lf 1080973874818842696) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 8486403096093294919738) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 6493947546356924235790) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10404369013426366930962) (lf 3260781) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 8265096191712208519192) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 9150666041026793046100) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 891809488611885104) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 1116999920441557020) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 8855473069064303984668) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051105) (lf 15973376110) (lf 53332690051105) (lf 53332690051105)) (lf 17249050869))) (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 3959808045) (lf 1135002772938129454) (lf 3959808045) (lf 3959808045)) (node (lf 1925325) (lf 8855337969871575646252) (lf 1925325) (lf 1925325)) (node (lf 13282160192310947151912) (lf 130852622024736) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 1008923973604081750) (lf 132503030849705) (lf 132503030849705)) (node (lf 120960574963860) (lf 8412670166292385923136) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762097385646) (lf 693635711039127572) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10478164982626875818004) (lf 3187075) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549861) (lf 990900775847329862) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454621) (lf 1026927928028200990) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664302850080) (lf 8855446048566051340318) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010214945) (lf 96761587064880) (lf 70925010214945) (lf 70925010214945)) (lf 141304358887615))) (node (node (node (lf 10134610055) (lf 3195163) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 954870335869190202) (lf 15906250925) (lf 15906250925)) (node (lf 6241755205) (lf 9150666019036560490540) (lf 6241755205) (lf 6241755205)) (node (lf 1126030764565946594) (lf 129754184122416) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230218758660702340) (lf 3342667) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 8855392028460266979400) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084186193) (lf 990876586591420442) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 52229017165851) (lf 878300893584719896) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123835) (lf 8855220867485170778140) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811344028) (lf 12013649934) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 991349)) (node (node (lf 29140078370853) (lf 954855489308098600) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197630113) (lf 8264979106917989695528) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 122057803939920) (lf 15504007331) (lf 15504007331)) (lf 70927023808577))) (node (node (node (lf 109962438312068) (lf 3162411) (lf 109962438312068) (lf 109962438312068)) (node (lf 131403384938639) (lf 1026927930309902400) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 8855392014166615818286) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091597) (lf 14764703824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 1144046259834699888) (lf 516119) (lf 516119)) (node (lf 8120967241) (lf 9150666034429723279432) (lf 8120967241) (lf 8120967241)) (node (lf 140753663525040) (lf 8781713116566119088160) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671697354924) (lf 8265096193911231774748) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140202833862871) (lf 1466436) (lf 140202833862871) (lf 140202833862871)) (lf 17114816731)) (node (node (lf 8412526040113757855906) (lf 878304193461829676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9298113868637915480104) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 140747018862606) (lf 1892455) (lf 1892455)) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 9482770506746634698944) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 878307492130979886) (lf 2751782949) (lf 2751782949)) (node (lf 663625) (lf 8855220876281263800364) (lf 663625) (lf 663625)) (node (lf 6912811049) (lf 122056126218266) (lf 6912811049) (lf 6912811049))) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 963886881576763476) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 8412670162993851039802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735787) (lf 8707583856803861233678) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120407194820755) (lf 3211631) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639449) (lf 9150593950447406153752) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 9150593984532266614870) (lf 14832853203) (lf 14832853203)) (node (lf 8389599349) (lf 1071953475720052784) (lf 8389599349) (lf 8389599349))) (node (node (lf 4362346525) (lf 774706006654812190) (lf 4362346525) (lf 4362346525)) (node (lf 12819325087) (lf 9298275991627431346204) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 98415820800014) (lf 70925010329681) (lf 70925010329681)) (lf 139104664527069))) (node (node (node (lf 4630814725) (lf 3457297) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966160048162) (lf 900827139937992756) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 9150539918246993887276) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 108862657576996) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 1080981571400237142) (lf 132504104607917) (lf 132504104607917)) (node (lf 134155184283796) (lf 9298167925027583557696) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926084202605) (lf 8117306064141126238228) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405299277976) (lf 9297915703657241051164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715726983244) (lf 9372081019704308629600) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443547829) (lf 8781650087062056714310) (lf 16443547829) (lf 16443547829))) (node (node (lf 8265006124671624773784) (lf 1116999920575774750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 7822194198753371848744) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474209) (lf 98418102501424) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099734106334))) (node (node (node (lf 13356032135) (lf 3326235) (lf 13356032135) (lf 13356032135)) (node (lf 3288719375) (lf 1026927929907249210) (lf 3288719375) (lf 3288719375)) (node (lf 15839494349) (lf 9372062976718496792620) (lf 15839494349) (lf 15839494349)) (node (lf 62129722662957) (lf 655428) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2080579607) (lf 3260753) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530148) (lf 1080989267981631588) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885333) (lf 8855401035659521736776) (lf 8120885333) (lf 8120885333)) (node (lf 8657969201) (lf 8117360113933724549152) (lf 8657969201) (lf 8657969201))) (node (node (lf 52231030431759) (lf 1008889888743620632) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980074653) (lf 8855274910680699322396) (lf 16980074653) (lf 16980074653)) (node (lf 1826911) (lf 12013748250) (lf 1826911) (lf 1826911)) (lf 1153058410315284664)) (node (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 9150449844055423057960) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 81373390077966) (lf 7315693605) (lf 7315693605)) (lf 70926889590897))) (node (node (node (lf 3154370575) (lf 3309867) (lf 3154370575) (lf 3154370575)) (node (lf 1071953480082833550) (lf 1116998270033264704) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 9150593962542034059310) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368016167116) (lf 17180917840) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825475609) (lf 3318163) (lf 3825475609) (lf 3825475609)) (node (lf 1515687) (lf 1144050657881211000) (lf 1515687) (lf 1515687)) (node (lf 12691900407449786155080) (lf 8855401042256591503444) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2056437) (lf 990882084149559332) (lf 2056437) (lf 2056437))) (node (node (lf 122606218043535) (lf 878297595318222876) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671294636188) (lf 9298113862040845713436) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 122610245099679) (lf 655411) (lf 122610245099679) (lf 122610245099679)) (lf 2072701)) (node (node (lf 8412526040113757855876) (lf 954857688331354156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 8855446054063609479208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 96766955749396) (lf 131407143526599) (lf 131407143526599)) (lf 141304358969537)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 1008901983371526190) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 8855301941074556616748) (lf 876621) (lf 876621)) (node (lf 8121000009) (lf 90170691190816) (lf 8121000009) (lf 8121000009))) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 4362477609) (lf 1035944471856726100) (lf 4362477609) (lf 4362477609)) (node (lf 6241820693) (lf 8855446063959214129210) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735759) (lf 792711605111881742) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043618171440365453450) (lf 3309935) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 9150296715071022415900) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 9372026971011221946454) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 108857020432452) (lf 8389566517) (lf 8389566517))) (node (node (lf 6510092321) (lf 810734803673841694) (lf 6510092321) (lf 6510092321)) (node (lf 17114325151) (lf 7895981169550786134046) (lf 17114325151) (lf 17114325151)) (node (lf 8657838173) (lf 98416223354900) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3227925) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1026927929504596020) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8412724198492798189612) (lf 1925339) (lf 1925339)) (node (lf 909419) (lf 129753378816036) (lf 909419) (lf 909419))) (node (node (lf 99516071190675) (lf 3260743) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328744) (lf 1144031966183538774) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641470535) (lf 9298239982621621616704) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584211025) (lf 891794094777991188) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751532957909018) (lf 7822194192156302082076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715324264476) (lf 9150666050922397696102) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1040503) (lf 1071978764487606352) (lf 1040503) (lf 1040503))) (node (node (lf 1335331) (lf 774711504212951080) (lf 1335331) (lf 1335331)) (node (lf 12953526433) (lf 6862972514117985091624) (lf 12953526433) (lf 12953526433)) (node (lf 1153045214564941984) (lf 135802974158916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9408965512754617893054))) (node (node (node (lf 13490135173) (lf 3440927) (lf 13490135173) (lf 13490135173)) (node (lf 7449600047) (lf 1116999922454822970) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8265006131814288850990) (lf 7449747535) (lf 7449747535)) (node (lf 110016382146554406048989228) (lf 15972810820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671562903) (lf 3211609) (lf 10671562903) (lf 10671562903)) (node (lf 16443187381) (lf 1080990367493259366) (lf 16443187381) (lf 16443187381)) (node (lf 6510272537) (lf 9150593976835685220424) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107185) (lf 891800691847757856) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88521357615247) (lf 1080971123154092056) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953428125) (lf 9150449837458353291292) (lf 12953428125) (lf 12953428125)) (node (lf 53332690001951) (lf 11006271524) (lf 53332690001951) (lf 53332690001951)) (lf 8523849851)) (node (node (lf 125905424130211) (lf 1080971124227833896) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 8486403086197690269736) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 96766553096206) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525313))) (node (node (node (lf 927828394254614662) (lf 3309873) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 1144019867797536832) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 9298239972726016966702) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 140752253354076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780629) (lf 3309923) (lf 10805780629) (lf 10805780629)) (node (lf 1466535) (lf 8855139800492854706200) (lf 1466535) (lf 1466535)) (node (lf 12691900407449651839000) (lf 8855446078252865290324) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056439) (lf 8781641061171104284708) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104918) (lf 878307490923020316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 8855446047466539712540) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 14764703795) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14020102025499227619436)) (node (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 8855464068462118993960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108012517094375590) (lf 120956211920916) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 141304224751857))))) (node (node (node (node (node (lf 286725) (lf 141304224555201) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 1116999921515298860) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 9150666016837537234984) (lf 4899528773) (lf 4899528773)) (node (lf 6913040457) (lf 87971265249306) (lf 6913040457) (lf 6913040457))) (node (node (lf 5436088335) (lf 3506485) (lf 5436088335) (lf 5436088335)) (node (lf 35737416622121) (lf 1026930672914726979) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 8265042163909842763828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574767) (lf 140753327095916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3178861) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 8486403077401597247512) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 8855473099850629562452) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 1062946276330995760) (lf 2056403) (lf 2056403))) (node (node (lf 18144022470681) (lf 1008913529384468508) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 8855464061865049227292) (lf 4228243487) (lf 4228243487)) (node (lf 6510338141) (lf 16577708126) (lf 6510338141) (lf 6510338141)) (lf 16980599021))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1080971124630487086) (lf 12416524453) (lf 12416524453)) (node (lf 1695949) (lf 8265042159511796252716) (lf 1695949) (lf 1695949)) (node (lf 7583899689) (lf 120957017227296) (lf 7583899689) (lf 7583899689))) (node (node (lf 29139004465171) (lf 3522881) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 1135023663659057236) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785941) (lf 8265042170506912530496) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017710) (lf 1071934784022282254) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129237069845) (lf 3424627) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9298185957018279116896) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 1071978764487606340) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454623) (lf 954870333990141982) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705568800) (lf 8265096195010743402526) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8657838161) (lf 98416626106394) (lf 8657838161) (lf 8657838161)) (lf 141304358985967))) (node (node (node (lf 1237127) (lf 3424537) (lf 1237127) (lf 1237127)) (node (lf 1351139265060642852) (lf 1135014320561684532) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 5436448837) (lf 9371954890327439704108) (lf 5436448837) (lf 5436448837)) (node (lf 16846266603) (lf 11811815472) (lf 16846266603) (lf 16846266603))) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 483379) (lf 1117015862219309152) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 8265096218100487585864) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657969261) (lf 792718202181648410) (lf 8657969261) (lf 8657969261))) (node (node (lf 990879889489084564) (lf 878294296514854936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953542837) (lf 9297933718055750565916) (lf 12953542837) (lf 12953542837)) (node (lf 139103053717661) (lf 9372063014101892137072) (lf 139103053717661) (lf 139103053717661)) (lf 2023655)) (node (node (lf 15235080355) (lf 864783496760524840) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 9297942731852075089960) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 135805658841156) (lf 15772459235) (lf 15772459235)) (lf 70927023841345))) (node (node (node (lf 109962438164612) (lf 3326245) (lf 109962438164612) (lf 109962438164612)) (node (lf 105015240155279) (lf 963877535526600768) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 8412616113201252728878) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 129755660517446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3244381) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 1117024662070427760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256153) (lf 8855473093253559795784) (lf 6510256153) (lf 6510256153)) (node (lf 132507124990128) (lf 8191345248612301635616) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 105014166282383) (lf 711654512359882780) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980025501) (lf 8855337961075482624028) (lf 16980025501) (lf 16980025501)) (node (lf 105784551419033653416149022) (lf 12013928496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980599019)) (node (node (lf 125905424130181) (lf 783720902490964012) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 8486457129393218813992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788370084) (lf 122055320911886) (lf 134155788370084) (lf 134155788370084)) (lf 70926084087873)))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506747171700960) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 837765197531136046) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 7084333445201925619756) (lf 5436416069) (lf 5436416069)) (node (lf 7584145449) (lf 108861986488346) (lf 7584145449) (lf 7584145449))) (node (node (lf 149538950479904) (lf 3424567) (lf 149538950479904) (lf 149538950479904)) (node (lf 7583703087) (lf 1117002671837872200) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 9298059835337991585850) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 8781343811501069385742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426501148690) (lf 3309933) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 9150539907251877609496) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 9298239993616737894484) (lf 6107586587) (lf 6107586587)) (node (lf 1728691) (lf 8117459201921619902512) (lf 1728691) (lf 1728691))) (node (node (lf 4362346527) (lf 1134992877333479452) (lf 4362346527) (lf 4362346527)) (node (lf 12953575583) (lf 9150620974244193681436) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 16577839214) (lf 6510338129) (lf 6510338129)) (lf 141304224653533))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181131821) (lf 1135014320159031342) (lf 7181131821) (lf 7181131821)) (node (lf 1679499) (lf 8265096202707324796972) (lf 1679499) (lf 1679499)) (node (lf 13282196226605658472488) (lf 140748226822176) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 1008923977362178134) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 8412724209487914467392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372022478413690945710) (lf 8117261028144852451348) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1279072873855819802) (lf 3219847) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12416524441) (lf 8486258964412544385052) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 9372026976508780085344) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549845) (lf 999907975236288582) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454617) (lf 1035935127282958366) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575601) (lf 9150593953745941037086) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490653) (lf 98418102403120) (lf 141302345490653) (lf 141302345490653)) (lf 141304358756543))) (node (node (node (lf 11208351879) (lf 3244315) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 963877535123947578) (lf 15906218149) (lf 15906218149)) (node (lf 7315497029) (lf 9298239971626505338924) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 1144037459983581280) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 9371900862525073948744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186161) (lf 9445723842328297963546) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 52229017165839) (lf 878304192119652376) (lf 52229017165839) (lf 52229017165839)) (node (lf 12550840477) (lf 9150368772665060474908) (lf 12550840477) (lf 12550840477)) (node (lf 9298167940976811278492) (lf 16577052686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1056889)) (node (node (lf 55528357437477) (lf 954870334661230632) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933327044768) (lf 9297996775047603634216) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8634112179769926238370) (lf 129754385449040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023743073))) (node (node (node (lf 1171595) (lf 3195179) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 1035935129564659776) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 9150539919346505515054) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091565) (lf 14898937936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 3162463) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1135043454868357240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510157849) (lf 9298239987019668127816) (lf 6510157849) (lf 6510157849)) (node (lf 1007733) (lf 792723698934480932) (lf 1007733) (lf 1007733))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135012671697354908) (lf 8412670146501176623132) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123710025162911) (lf 2023492) (lf 123710025162911) (lf 123710025162911)) (lf 17114816699)) (node (node (lf 8412490009117514285188) (lf 864785695783780396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 9371900844932887904296) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927779) (lf 84672327663636) (lf 7449927779) (lf 7449927779)) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 9482770504547611443392) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 900827139535339566) (lf 3288670245) (lf 3288670245)) (node (lf 1646790) (lf 9150368781461153497132) (lf 1646790) (lf 1646790)) (node (lf 8121098341) (lf 129752707727386) (lf 8121098341) (lf 8121098341))) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 1008922874092453972) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8855392020763685584954) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 8117306060842591354894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6862900449933387776138) (lf 3244399) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 9371954879332323426328) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 9298167937122211463254) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8191345257408394657840) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830173) (lf 878296495940796446) (lf 6509830173) (lf 6509830173)) (node (lf 17114325179) (lf 9372062967922403770396) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 806234503185203220) (lf 53332689952801) (lf 53332689952801)) (lf 16980549869))) (node (node (node (lf 1220741) (lf 3490065) (lf 1220741) (lf 1220741)) (node (lf 1342130966965370924) (lf 954870335466537012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9298113870836938735660) (lf 1695883) (lf 1695883)) (node (lf 893035) (lf 11006509092) (lf 893035) (lf 893035))) (node (node (lf 83418980840616371656237074) (lf 3162439) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132504104607913) (lf 1117010368419266646) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 9371954901322555981888) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 8707601874500905631764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506840682651) (lf 3539325) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 9371702679952213475356) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 8855473108646722584676) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16443416757) (lf 999920069864292432) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008911880453079196) (lf 1134993976845107230) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744817) (lf 8264916056523206393896) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 135801497845808) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099734106302))) (node (node (node (lf 11342651527) (lf 3391773) (lf 11342651527) (lf 11342651527)) (node (lf 7449485359) (lf 1035935129162006586) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 14764703812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838675991) (lf 3293521) (lf 5838675991) (lf 5838675991)) (node (lf 11363716797751741530132) (lf 1117018065000661092) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5839167513) (lf 9150548940839411433544) (lf 5839167513) (lf 5839167513)) (node (lf 7583965233) (lf 8191147090228696973344) (lf 7583965233) (lf 7583965233))) (node (node (lf 86441664369572614550798358) (lf 1008913529116033048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953493677) (lf 9150422815860589019164) (lf 12953493677) (lf 12953493677)) (node (lf 53332690034775) (lf 16577151002) (lf 53332690034775) (lf 53332690034775)) (lf 1153058410315284664)) (node (node (lf 88255274414891845003001860) (lf 1026927928699289640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9371810772940340330536) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 84671925010446) (lf 7852564549) (lf 7852564549)) (lf 70926889590881))) (node (node (node (lf 9961593105864873598982) (lf 3326251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410574) (lf 1116999922857476160) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 9298167915131978907694) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167084) (lf 122060555403356) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330428900450345598996) (lf 3342687) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 1144052853146370172) (lf 1515671) (lf 1515671)) (node (lf 12691792315561036808216) (lf 9150548947436481200212) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2007267) (lf 1062939679261229092) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 1466448) (lf 140202699579551) (lf 140202699579551)) (lf 70926889607277)) (node (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9150593959243499175976) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 9932668948) (lf 131407143297191) (lf 131407143297191)) (lf 141304358904033)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1008913530592428078) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 9150449846254446313516) (lf 745551) (lf 745551)) (node (lf 8120999977) (lf 96767761055776) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 1035944475614822484) (lf 7583703081) (lf 7583703081)) (node (lf 7852433477) (lf 9298167921729048674362) (lf 7852433477) (lf 7852433477)) (node (lf 140203907735727) (lf 8117360104038119899150) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618172539877081226) (lf 3342703) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 6346436651858344083484) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 9372081014206750490710) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 1153030364848504900) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357631641) (lf 878300893987373086) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 6510321697) (lf 135799618699284) (lf 6510321697) (lf 6510321697)) (lf 2089087))) (node (node (node (lf 4764852231) (lf 3277077) (lf 4764852231) (lf 4764852231)) (node (lf 3288703013) (lf 1035935128759353396) (lf 3288703013) (lf 3288703013)) (node (lf 1794187) (lf 8486511174787770613804) (lf 1794187) (lf 1794187)) (node (lf 876643) (lf 130852890460196) (lf 876643) (lf 876643))) (node (node (lf 117110136283283) (lf 3293511) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080969475564880044) (lf 1026943873429831776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038389123694614) (lf 9372026958916594040896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584210993) (lf 990873288056537108) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805813397) (lf 3539327) (lf 10805813397) (lf 10805813397)) (node (lf 12819325083) (lf 8264916049926136627228) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928845) (lf 9298240003512342544486) (lf 123709890928845) (lf 123709890928845)) (node (lf 974951) (lf 1153043558988234832) (lf 974951) (lf 974951))) (node (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 7822203205952626606120) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668512) (lf 12013142084) (lf 140752589668512) (lf 140752589668512)) (lf 2105473))) (node (node (node (lf 13490266245) (lf 3490079) (lf 13490266245) (lf 13490266245)) (node (lf 7449468943) (lf 1135009370007896122) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 8855301942174068244526) (lf 5436465167) (lf 5436465167)) (node (lf 110016824881924623630434348) (lf 17180917828) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893319) (lf 3227993) (lf 10268893319) (lf 10268893319)) (node (lf 101716973625493) (lf 1117019164512288870) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885321) (lf 9298167929425630068808) (lf 8120885321) (lf 8120885321)) (node (lf 141303419363505) (lf 1062937480237973536) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014166282395) (lf 1116999920173121560) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123821) (lf 7822320292945868685340) (lf 16980123821) (lf 16980123821)) (node (lf 69825498701855) (lf 12013830180) (lf 69825498701855) (lf 69825498701855)) (lf 8389615707)) (node (node (lf 125906229436579) (lf 1116985075893731368) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 8855337967672552390696) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 9530015758) (lf 134706081079461) (lf 134706081079461)) (lf 70926889394241))) (node (node (node (lf 927837190347636870) (lf 3375413) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941189365801) (lf 1144021520621748288) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223433) (lf 9372026949020989390894) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007367613317292) (lf 129757271130206) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393365) (lf 3178857) (lf 12416393365) (lf 12416393365)) (node (lf 1466519) (lf 8264916047727113371672) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 2023651) (lf 891809487940780080) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104910) (lf 954848892238331932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 9150593952646429409308) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 14765416540) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 14020102025499227619420)) (node (node (lf 11342766243) (lf 1035935128222482476) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 9150611973642008690728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 122055723565076) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 141304224751841))))) (node (node (node (node (node (lf 548869) (lf 141303956250817) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 1135001673426501676) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 9298239969427482083368) (lf 5436416071) (lf 5436416071)) (node (lf 6913040425) (lf 90170288537626) (lf 6913040425) (lf 6913040425))) (node (node (lf 5436219407) (lf 3522869) (lf 5436219407) (lf 5436219407)) (node (lf 3288719401) (lf 1026930679290298440) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 8412670159695316156468) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324327) (lf 140753461313646) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023591) (lf 9150485864056349065240) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 9150621005030519259220) (lf 6376087635) (lf 6376087635)) (node (lf 2056371) (lf 1071953475719954480) (lf 2056371) (lf 2056371))) (node (node (lf 2214846493) (lf 1080971123422527516) (lf 2214846493) (lf 2214846493)) (node (lf 8523341871) (lf 9150611967044938924060) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 15839158380) (lf 53332690051153) (lf 53332690051153)) (lf 16980599005))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 1116988374428614702) (lf 12416589993) (lf 12416589993)) (node (lf 1679555) (lf 8412616112101741101100) (lf 1679555) (lf 1679555)) (node (lf 8120770601) (lf 122056528871456) (lf 8120770601) (lf 8120770601))) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 1135023667417153620) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206549) (lf 8412616123096857378880) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855513644349823500462) (lf 891790796914212878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129505521685) (lf 3252619) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526441) (lf 7822176177757792567324) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057755) (lf 8855473106447699329120) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 1071986461069115460) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 963857191004717086) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705503264) (lf 8412670147600688250910) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6510223393) (lf 98417028759584) (lf 6510223393) (lf 6510223393)) (lf 141304358985951))) (node (node (node (lf 1368199) (lf 3490073) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 1144021519816441908) (lf 11879686309) (lf 11879686309)) (node (lf 6241787981) (lf 8855464070661142249516) (lf 6241787981) (lf 6241787981)) (node (lf 16040943843) (lf 120958090969136) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482931) (lf 1117015865977405536) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 8412670170690432434248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7584194641) (lf 8117360110635189665818) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302559) (lf 878296495538143256) (lf 1302559) (lf 1302559)) (node (lf 12953542829) (lf 9371720694350722990108) (lf 12953542829) (lf 12953542829)) (node (lf 9298167940976811344076) (lf 9372081028500401651824) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2023639)) (node (node (lf 1017911383462019235) (lf 878307491728326696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 9371729708147047514152) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 108863664291910) (lf 15369789603) (lf 15369789603)) (lf 70927023808625))) (node (node (node (lf 900812294652477572) (lf 3424553) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 131404458762415) (lf 1008911878976176192) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 8486403089496225153070) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823949) (lf 130855172161606) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429708439) (lf 3277149) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 1135039056821846128) (lf 516153) (lf 516153)) (node (lf 8120868937) (lf 9150620998433449492552) (lf 8120868937) (lf 8120868937)) (node (lf 1153054011731837104) (lf 9445723845626832846880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122606352326799) (lf 878288799225069596) (lf 122606352326799) (lf 122606352326799)) (node (lf 16979959965) (lf 9150485866255372320796) (lf 16979959965) (lf 16979959965)) (node (lf 105785658228184424664121374) (lf 11812134960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980598971)) (node (node (lf 125906229436549) (lf 878297596391964716) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 8855392010868080934952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260004) (lf 129751902421006) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 116061638510494949099438144)))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 878304193596047406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 7822203208151649861676) (lf 5436416069) (lf 5436416069)) (node (lf 8121016393) (lf 10335420442) (lf 8121016393) (lf 8121016393))) (node (node (lf 1204243) (lf 3506487) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 1135017070347386952) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 7896161328929044070458) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 6051252710184853962766) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 8265105198911463276568) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 9298276022413756923988) (lf 8255135771) (lf 8255135771)) (node (lf 9224480056518695862450) (lf 990888681219424304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830105) (lf 1135014318951071772) (lf 2214830105) (lf 2214830105)) (node (lf 17114341567) (lf 9298194926834138529820) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 17181335680) (lf 8657838175) (lf 8657838175)) (lf 17249050861))) (node (node (node (lf 2483200005) (lf 3375377) (lf 2483200005) (lf 2483200005)) (node (lf 7181131811) (lf 1144021519413788718) (lf 7181131811) (lf 7181131811)) (node (lf 1695939) (lf 8486457131592242069548) (lf 1695939) (lf 1695939)) (node (lf 13282196226605524254760) (lf 96768029491236) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 46732801187861) (lf 3260741) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 1026938375871692886) (lf 106114751766697) (lf 106114751766697)) (node (lf 134154714497172) (lf 8855446067257749012544) (lf 134154714497172) (lf 134154714497172)) (node (lf 1974385) (lf 8117288049742616723476) (lf 1974385) (lf 1974385))) (node (node (lf 1279072873855819796) (lf 3375485) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 16711622825) (lf 8855193845887406506012) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 1062958370958999622) (lf 16980549813) (lf 16980549813))) (node (node (lf 864779649745649816) (lf 1080971123556745246) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575585) (lf 9298167906335885885470) (lf 12953575585) (lf 12953575585)) (node (lf 123710025212065) (lf 96765009756208) (lf 123710025212065) (lf 123710025212065)) (lf 140204578824415))) (node (node (node (lf 13355835527) (lf 3277083) (lf 13355835527) (lf 13355835527)) (node (lf 129754184655012) (lf 1008908580441292858) (lf 129754184655012) (lf 129754184655012)) (node (lf 7315628109) (lf 9372026947921477763116) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478821) (lf 140749300564016) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 8265105225299742343240) (lf 6510272597) (lf 6510272597)) (node (lf 62129722499121) (lf 7305703374689027883040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980074677) (lf 7379535384781250838556) (lf 16980074677) (lf 16980074677)) (node (lf 9298154428528259072156) (lf 12013699092) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 991289)) (node (node (lf 55528894308389) (lf 963877533915988008) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8265006128515753967656) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 135805524607056) (lf 1876069) (lf 1876069)) (lf 70927023743041))) (node (node (node (lf 1269899) (lf 3244331) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 1080969473014235200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 9298113871936450363438) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590605) (lf 15838576720) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797335) (lf 3211615) (lf 2214797335) (lf 2214797335)) (node (lf 1515699) (lf 1135043458626453624) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 9372026963314640552008) (lf 8120967193) (lf 8120967193)) (node (lf 111830139851395718072385586) (lf 8117360116132747804708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 878296495806578716) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671697289372) (lf 8855392004271011168284) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 140202833862815) (lf 13289021510) (lf 140202833862815) (lf 140202833862815)) (lf 16846119099)) (node (node (lf 8412526037914533249156) (lf 878307491996762156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 8265105207707556298792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 87970862596116) (lf 7449927751) (lf 7449927751)) (lf 141304358969585)))) (node (node (node (node (lf 1597573) (lf 9482761497348356702400) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 954870335063883822) (lf 3825541157) (lf 3825541157)) (node (lf 647245) (lf 9297942734051098345516) (lf 647245) (lf 647245)) (node (lf 7584129097) (lf 130852219371546) (lf 7584129097) (lf 7584129097))) (node (node (lf 10403094675) (lf 3506491) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1008922877850550356) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 9150539925943575281722) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735783) (lf 792711604306575374) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043492070650799079562) (lf 3260783) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 9150611964845915668504) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 9150611998930776129622) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 8781641067768174051376) (lf 8389566565) (lf 8389566565))) (node (node (lf 4362346521) (lf 783713205909569566) (lf 4362346521) (lf 4362346521)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329633) (lf 1112479277846396948) (lf 70925010329633) (lf 70925010329633)) (lf 16980549853))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 1342130966965354530) (lf 1008905281906409524) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 8265105209906579554348) (lf 1794243) (lf 1794243)) (node (lf 7449960547) (lf 120957285662756) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980840614172431630340) (lf 3211591) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864788446912544936) (lf 1135024766928781398) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376054867) (lf 9150611986836148224064) (lf 6376054867) (lf 6376054867)) (node (lf 62129856946225) (lf 792714902841458708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (node (lf 4228341787) (lf 6420241642551826022428) (lf 4228341787) (lf 4228341787)) (node (lf 105181121531399715726917660) (lf 9150621013826612281444) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9298276040562678857908) (lf 1071977664975962192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008911880453079192) (lf 1135014319085289502) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 9150359772062875484200) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709958095008) (lf 1112510066051481648) (lf 123709958095008) (lf 123709958095008)) (lf 9445881521099733975230))) (node (node (node (lf 13490135175) (lf 3490077) (lf 13490135175) (lf 13490135175)) (node (lf 26941189316623) (lf 1080971125435793466) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 9150422825756193669166) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429613) (lf 14898937924) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 3277139) (lf 5838725143) (lf 5838725143)) (node (lf 12416622757) (lf 1135032463510175844) (lf 12416622757) (lf 12416622757)) (node (lf 6510272585) (lf 8412724213885960978504) (lf 6510272585) (lf 6510272585)) (node (lf 70926083956785) (lf 8707655924293503942688) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 86441664369572614550765582) (lf 1026927927625547800) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953493661) (lf 8265006121918684200988) (lf 12953493661) (lf 12953493661)) (node (lf 69825498701915) (lf 12013797408) (lf 69825498701915) (lf 69825498701915)) (lf 136905708437688)) (node (node (lf 88255274414894044026257412) (lf 1035935127954047016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 811075) (lf 7822320299542938452008) (lf 811075) (lf 811075)) (node (lf 6778560549) (lf 87970459942926) (lf 6778560549) (lf 6778560549)) (lf 70926889590849))) (node (node (node (lf 113811198828687) (lf 3506477) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 1135012668542779456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998018190) (lf 9298194936729743179822) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855504637150434525356) (lf 129757136912476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893333) (lf 3514795) (lf 10268893333) (lf 10268893333)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 12691900401952093700120) (lf 9371909876321398472788) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2007251) (lf 891802891542118436) (lf 2007251) (lf 2007251))) (node (node (lf 7010483411371519295630) (lf 878304192388087836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 8855401011470265925660) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 974928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889558125)) (node (node (lf 3154452519) (lf 1008900883859898412) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 9298167911833444024360) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 108861583835156) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 141304358904001)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1026927929101942830) (lf 11879653543) (lf 11879653543)) (node (lf 876623) (lf 9298023798844391161900) (lf 876623) (lf 876623)) (node (lf 6778593321) (lf 10737975328) (lf 6778593321) (lf 6778593321))) (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (node (lf 7583834161) (lf 1080980471888609364) (lf 7583834161) (lf 7583834161)) (node (lf 5704818709) (lf 9298239979323086733370) (lf 5704818709) (lf 5704818709)) (node (lf 140203773485231) (lf 8191147080333092323342) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 6420223628153316507676) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 8486529217773582450784) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 129749620490308) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863954589) (lf 837756401438113822) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862469153) (lf 9371720695450234617886) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313297) (lf 1062947928283119636) (lf 70925010313297) (lf 70925010313297)) (lf 70927023726687))) (node (node (node (lf 4764917767) (lf 3293461) (lf 4764917767) (lf 4764917767)) (node (lf 7315267629) (lf 1080971125033140276) (lf 7315267629) (lf 7315267629)) (node (lf 1925259) (lf 8855446056262632734764) (lf 1925259) (lf 1925259)) (node (lf 1007723) (lf 140748495257636) (lf 1007723) (lf 1007723))) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880040) (lf 1035951072684589152) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122609976631495) (lf 9298276011418640646208) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202577) (lf 1062930883168206868) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506840682645) (lf 3309953) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845889723) (lf 8486276978811053899804) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218709) (lf 9372026979807314968678) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 1071986461069115472) (lf 974935) (lf 974935))) (node (node (lf 811043) (lf 783718703467708456) (lf 811043) (lf 811043)) (node (lf 12953460897) (lf 8264925063722461151272) (lf 12953460897) (lf 12953460897)) (node (lf 140752589652128) (lf 16576544836) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841401))) (node (node (node (lf 13490266265) (lf 3178789) (lf 13490266265) (lf 13490266265)) (node (lf 91277957943850287122137102) (lf 1144021520219095098) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989319) (lf 9298023799943902789678) (lf 6375989319) (lf 6375989319)) (node (lf 110016824868412175078228012) (lf 13288210502) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429659287) (lf 3277145) (lf 14429659287) (lf 14429659287)) (node (lf 12148056213) (lf 1135033563021803622) (lf 12148056213) (lf 12148056213)) (node (lf 5839069209) (lf 8486529204579442917448) (lf 5839069209) (lf 5839069209)) (node (lf 141303419347121) (lf 990879885126402080) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122606352326811) (lf 1134990678310223896) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123805) (lf 8265042150715703230492) (lf 16980123805) (lf 16980123805)) (node (lf 69825364451415) (lf 11006828580) (lf 69825364451415) (lf 69825364451415)) (lf 8389615675)) (node (node (lf 99517413531813) (lf 1116999921246863400) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 9150485872852442087464) (lf 55531042054213) (lf 55531042054213)) (node (lf 134156258156770) (lf 108861181181966) (lf 134156258156770) (lf 134156258156770)) (lf 70926621089889))) (node (node (node (lf 927837191354310794) (lf 3391797) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 35737416622125) (lf 954873085252239432) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965257) (lf 9298276001523035996206) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 130856782774366) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3211625) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 8265006119719660945432) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 9298167936022699835476) (lf 6376104027) (lf 6376104027)) (node (lf 2023635) (lf 96762392510512) (lf 2023635) (lf 2023635))) (node (node (lf 8191210140627843072142) (lf 954870333855924252) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 9298167905236374257692) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 14764925020) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224768221)) (node (node (lf 11745435815) (lf 1080958477897957420) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 8855473075661373751336) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 129752305074196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304224751809))))))
set_option maxRecDepth 524288 in
private def p34441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264c53b87bf14f5264e3e587d715e925c65738a7315da1f6c5714965a0223f547dc8ac492bf1c1437984ae92a70bd41788180928716bc2a648cb9196108a443c8ab119d1d5680a8011003201b43aa81ad00c2376c44381ab034a25940d6806f002200847048953018a37cc0928e470b5e39240a7899b1285254e1a2835512a601cc0828a0c92a7264c4cb488780da3fda3aac99f12e2393c80a843d085a221c3a0895f0a9a254c07d8df30eaa1c9c4da49538e82004400c8952936b39147238e410b3e128c54a495f910e1d044b89015002200640d389539f3e0182443c9711c9e40545138fe11fba221c7ec895314ba28ac1158a0706b60d544af81a11369257e521898d002200844af80c514b1254e4b88e4f144e3f847ee8fd9110e405400880210faa293c805835b06aa3f7c7eb9027034203144a98a59815237ca513c9711c9e10f42168aed158a1f0c3ec8af115c6221c7ec8a59144e3f9c2a68fdf205314bc723502780de01b43ea8fe11352221c7ec8a4f143604140398e8a9fcf0d6c1158a029fbf3f9c4c448db8e82236a4dac06d1bb601bc704843d086a26d40a780731c9228ac7ef857c8eb31d043ac4971878640524b2c96500e625c2812c26f04161a8a811c4950a8d405680a8e1c933f004400c8329064e01824c9c9930456267a80ec43d086a15f480e8576a04324b4483501f9f960b527b8c3311ee14076037806d071a039c0bb501b871e1fdc1e6433b858a041419d5019858a0cea80bc1e1049d24de49c8936a02b01b46ed9013810a3912808cfd514e51d4e3a0832f0ea5403e285814f0211403618083cca017286c11589f6a013024c08448ab925a22aa803c48709913f660368fd8914b22944538934910324a44405005815a0b52448c9391121400e0ff826f05e208a2800c39704dd3ffe10185fa9ffb227c1d04ffb820a37b27fbc38b1fed3fe61b386769fef07fc154826e9feb1d043a94ff38e823dc27f8c72b0cca1e6a7f7c3990d3a07fc13c4fdb8e820cbc7b84fc387321a9a537cfc315822b8c3f18a6e9f873f0c7ed87df14cd3f6e3f087e315811a4e7ed86929fc70de41d04fdb9fb63f8a7f3c9830faa2632443c3951fcd2096412888685ab0b0c16a4fed8e861d8c3d94feb9c42387c2008e22933702a44cd4ae795ce1f5c3e98a6e95cf2b9c3f08a7690d3247c4344fe98ade05e27f3c06f1fcb0b243b683429fc729ec3f18acc9fc33f8456687bf15913f863ea87c915e93f7e03682ad1fb13f767ee8ac10faa2b9a7eec7d30fbe2b227edc7c90f96299a7ecc69d04e53f5e51b87d514853f567ea8ac90fae299a7eac7d50fc629da0bec9f70faa281a0bcc179060205f27e9c1251c093f4639586650bbe1c0c3cd4fcf904a2292422c929108924863a08729064a1d4a413c82712421bba7e6c5c30bf53a261768e8907413f2e44f887f926621fa7e4c76d0f6d2226413888905d9219e450892910cd1c1e383830a9f8f1d8c3874fc58e660b927e1ca730fca2b12423c0eb0615208e41188469f830b243a1876d0e1d0b9616382e49f7f38bc7dec2411c953eee5768af10f8a29ca7dcc7dd15d909d63b187b484e709cc17f82749f6f04fc0dc4fb59f6202ca7d9c1c1041d3ec6457883d923220f27d7c487095d3eb628b81169f531d1c06f8487098d3d863a08725161927763a08fa8939727444ee84e313953a267b0889c97df1d045f745e98e8a081c2e585f88bc7178c37a85e897ab126424f8e8897a72f545e787c917a53eae3c688170a8e3ea619787270ead3e9e65a8d2d0fc234c265cccb91a861f146a24fa58e62177a7d1c7f9071e1eda1e3c3c7076a0c2a481c8b10c56207e40f890292132424456c9271159236e195875890f322ac49688da84bf097c1768879125222321fcc3d907f13e863a08f9f865e1d62349caf1158a1f4453945718ba21b1469c44b38e8e1a4c220848d0ae21dac26383010f6d12ae25586f709653e76379870509513e6e16680e11ead3e6610185fc961b0cbc3ab4b0b96162c3458884cf16253e5e06184ae97e30cc43ac4bef86621d5a5f0cbe117e22fd42678be897c32f845f784d317c52f8626c84e317c12c2e5848b0f09a62c2a584c4d909c62c227cac06d00f93e4e10585c30bf13e4639287509f1f039c2ba839b098e1c143db4f8d80da01ec03e806500c6039c1cb832d1ead3e2e3648f869f1324ac4354f87889a174432d4f859232239a7c1c3d10bb20f927c0c3d1089a176401983e49eff081c10286a690e7207c4394f7d8c8211027bdc03307a20f940eb8f799162218e47988629eef1464387486d925a21b27bac51d08813dce31d825504653dc639187549edf00cc10a85d703a53db619682289ed70ca41e64f699266248a45ac92b11693d9e00e801500c93d9631a865a9ec70bb443e8f61927222227afc22300c93d661cd87631eb120a649588289ebb03e41854f5b92562122415c84b125a20aa430c92710c10bae2e9865a85d30ba417583a49eb31d0c2b787eb0f6d3d5e3a2820306153d5623a808083cb076c0f2802c9ea71d0c3508f51841617fa7a7cf4f1a7618646004f4f8c02181c6024f4d8c0218146754f4b840617e27a4c30f058607441694d279a4e347c3048d209a4f18543018d269e8f037c2634d198e7a1cfc68c4c5786ee0de462b4f4580a20ff27a1c30f0745) (ReplayFast.packedGroup 6 0x3d7458450ad89fe14d27aec0ff1eb942ae26180eaa11b13fc84650a9a14e0f8a852c5d7080a4292853c8b5115142961f285ef115222d41f950a38aca428647888ba8c5b18b40e68628a12b425484d509f8f5215da84ec57f1039426e04981250211426607080e50059425e257854ea12b212483c50938036018a848c1bd0465423e4548505111942362c285349eeb11c47ba508b809200b2844c88d1209421e1288078919713fc4658232a10b416c03048cb90ea232a841c1311e8542061ff8064a0ff0974119507d89320f8a83dc1c10059226644c893c926704c44994fb38bea3eca493c51d124d41e625183e8a0ef1ea4409505f81f224b2825c91b0d1940be7ad85050212002c4464fdd8a0a024c0854fd78bde0fca7dec3f30d1a3eae48d88bc9f2f01247a6c0371e993e3611182c09e9b088c0304f43812e045a799c0fb20953cb61348f949613417c0304af188da0fda49fc47500fd24e6237804f010124ce04b80c6926318cc12c868e925b087c113830a925711bc027807a925311447d5490387a2240a34dc0431f1912ce34d84b2924f11c4578492588e240ba491c23d1f79247e39a8f96923313bc58443e387a20f8a1f3c3d107cd0fa61e883e887c30f441f043e587a20f9225ec73f09791e8e39d87a28f431cec3d043ef87a60fba1f9c3d307e524463018f4c85a70b0c16943f187a60fc2480c3771e8523ee0988fd691ef3cb4453c4571e65226e2388fdc9133229c44c46ef92521bba40dc9291035208644d882090eb226c43a486591362192429c89b10a5210644d8840905b226c41648c1925a2302006c92d0019215e47b8856906b23dc41a4833923e20ca47cc933124523ce4998930912724cc44948559266215242cc93910b1170647985c091db23cc49f44859232121246fc91911bd2376493890091af249c46e48b9924e22e2462c92b11892236495888c903324ac40c48c992562442463c92b11d91bbe49286ee8b8323ec2e048c591f21702242c8d70909108e46384229187231421148c19186108a447c8c908452236460842285db223c176481b911a0bb2006c81b00192086410800c903b207400648199032003283ac06f00da05e2445c44d11153dc63a08f709fff201c46d499f870e267a7e6c7451ffd281e2478a0684eb1d0c13a4fb98e8a3f327d1c7431f453eb60378fac9f1f1d0c7c74f918e823e42586c74116193e4e3a28f929f331d147cc411980de046208ac06f0229046e037811a823b01bc08e43fd87b20ff203cc06d00f13d560368f54810301b40404f4587b23d123d9c7430f650d0e16483428f771d0c3dd47b58e861ed208bc06f022d124e1ed84928eaf1d043ab47518e821d423dcc7430f71028616680a08bf71d142fd4f518e8a3d422ffc7450bfd17de3a285f69e931c7c7a44f4b8e8a3d2a2fcc7450bf117f63a285fc87f70f641fd43f787b20fda2e6c3dd0b99071e16581c680f701b403d4f478e8e3d1a262c747098913363a384cc898f1d1c26344cb8e8e132a03ec47500f91c063808fb8a0e71fec7ed4d198e723462838c68f122f159c48b88f1923223c2837c5f5041d41b62368440a0a31454828506b844e087c0ae8159061541a607f822700c1418607d904d044e087c5069061035d3f5e0368fd6a0cf12e421183f1118624b445b506584c20c2a48dc8f31235418e3cf868ea0c3283403683b305520c2c02580789ed303ec7b4505f878a416e022905aa0bb0ecc13382bea0b7011c1854f699ed2031a82cc6330d1d415e2f786289ed3006c030488b87ca01ae484865a80d301a4007806a83e70bb43778f69111507ae0f9801503d501f6036804d04d601f282ac31f06520312829c16b06154146289870e9e5b3cb422f84611e7521464398850909724b4425504f87b6110281bca6914fa1f2453a48e791ce24644574fd782b63f5a605c76b0f6d30266048bf70f92302a435d03710d54136021904b806a01825f8c74117e14126387864707ba1102264c7470991411e1948060a08b089407e80609247248c3775043803a07b2820c01d03d1217647b885ca07f167429a503d81b6289a81dc53511c6233a483c907125a233a41cc92d107140e60ff82709077249c41d4849909240de49588a8a06b010c7ca49438a22250a819c6470881401e3a390068c8f1924323870e80ff01b403f4f3185ba0c2a796cf331e6211947964f3388b61164799503180521102578c5b115e140be3d8857ca05b00dc07f822500d540ae3d486a8a04f0f7438750159f122412808c0fd0615402e07d806291c724b44714fe7842201827f0c5110af93f7628887a91fb93f7e2888fdd8b5a15f27ecc06f1faf025c7d64fd580da010c03d4fc98e8e1d0c2c04fbb8e8e1d0c2bb4fb985f61c2c2fc490392060f927cfc1410371213e48c884e95e31ea42be4aed8b32378a3c0c7810f161c3a573c03700c12b8e12382b694f704f40634a77876e0f241854a73884e10b452ec2cd059600b2486c8f3121a197252cc5991ce9293e40b869d102121ee479887a94871ea44064a2b9456290c2c685991e81290e5158f390b0a3cf2515c58f0b4a166c79a4a2780ca018c1968100941b05840b2830a8aff23cc486457b8afe10c42bd4a0781c6131a4dac743072a3f223dbc7430f6d267e3ad873b0f821a143d0499b85b203f406249939f76)) (q (ReplayFast.packedGroup 6 0x8da87fc05121fd47b606d8578a3d714442358576802b009c00a80caa0db0f6483651e9809e11bc1fb51e781be13228f2c46b0b7940c6818811aa3c7003c88351e1a20e01821f8c46307e1477e3cc87970bbd47760a180c8980314fc396879a8e7315bc1cd87b8863b1ce418e80d310352f7e263891897b730045ef860917b5476e1249174a3b311342228e6ea39b0b2416391cca36f46dc72151d782820dba8eac0db03012c460618b1081b3037406c802ca3a735340438d78a3a305048e7c7910a9547360a083c30f220db28e5c21517f5234e8e18d64909f213c46951c9889a174420783e4a38f021c6ec51c58db245d28e1cd75010e352a8e0ce53010e3772689c8611099333e071802c962717cc1fe4b118e6a0b92587cdd3010e37e2583ce4b1bce021c7374b0381c200b2580c7890e62152a276c4ed16022c3c58184d9160d2c3e27084db19b52c062768ccf160213bc66a44ed962613b458784eb162113b627884ed1a252c4e26b84dd09be2c4a8dfc03d08c601d27a2c5f31e8946ee22c858d090546e6018919e926b46ec8dc4825904a24d25c5c611171546f6448892e9803188c3068ce68c4b182c3108625180133d63a287430d452c2e01c80c492332c2c48c8cf509b6135467e4cf599ea1394689491989d224642708cf0a37746ec8de86250c2e2ff28ded1bb180a187c69c51bb8c42189c30d8bfaa37346e48dd8ce10c3a33aa8ddc6190c46338a8dccbdd17be18545ec51b7897239228dac63308b622322b4c147096a15a28d9c1470af146c62828536a35f13fc22c88c08aa300f41f9454b8a9610a42a840e581ca036c0314f6d80c601940ff8f6ca35b3e1429d51ab8f3e159a11ac873046946a61df82bca34f05a40b1892ca34b04d47d6509b89720fc601e83f0a11b141484d48eb89364232429c85311d5468e1f188e70a69468689d88cea33f11141f1519d882a01a28cdc635046d4666031806501b624b28cbc4751f2944f629c913d11c1465623a90349e5b010c7965193924207a233ec7b90f660bc43798ff48ceb19d4215867ca3231a6410585f8a31f07fc114518d8a3a04627d1c56b1f461c147a34205805a2974102830a870f0e1c3d0518b84da059403f518984aa08d28c3c81510261c8c58651858ec61fac3cd51838ec24062864c04f219146063ad87a0a2ff1fa41cc869d04e945f637986f70ad6131c18087b6a2f71a5c3dc51798de21bfc2575177a2ee2f7c5ed860317b145de8bb861d0c22337a8bbcce70c0e338a8bac6410cf145ce3b187b6a2e314442388440a2df161c241516d8b3e1afc24145278906149c32c516b8926437a897d12f1e8545562889154a2d310ec33b509f8b5a11c484f51678262057c7a1516584920b028b1c47302ce01ea8b0c78d0b66153421d8672801b06f4006515f87960b02487c88d11992196432890ea2bb1e342a3515b837a074a8acc48322af22e4468515588e615e28a9c505118145464688482a15f059c857503387b240ca7bcc0330bae3dbc7bc83e491170f442e886c91115453e28e817e9f0711347c1514d8c821aa28a5c9130d19223e825888ea24f3de40e9437f847e449a12fc37f04bd434623090d0a29341948a3c17300f5422631a823f2112196a8a2c5c7228708140e3514188e601ea89fc0330bb20fa289ec635111944ee31a88c0a273190436c87a90d4540ce2369032846718d411f8232a26f18d4119469b88de012434d51358896128c85e88e7215944ce2e8888a906f024c01891031f6220dc20c8f5b02111d962a685490e5a1d94387510f8126443a898c76d072a1ed2897c393023542f601890bca25b23cc3bd44239f0a108a81ed03d00c540fe24c903ea253010c832892d225144ae185912981fa413243cc3e310f213d2893c6351f154496285912388ca223234dc3f70d360fe2832c07b20ca3e52890c41522313ec624f91031f620f8a420c84111d509ae135826d0615447e25290dea23b010c7a6511b82e605d41855065872e419288cc03700863d7a88bc48f099142b62c590aca22b04e404b811aa22712fc249511183ba00b2887c14b0a160422886c63b0465442e23a807a9faf11847eb505382de414a884c0fd20b5441e00e81eea1f7126c87d51058982124a87bc3d921ed440e24f90faa20300dc03150ff80a60c2a87ec093016543ee07880b2a1f311443c984a70a9d3dd6320806f1ee90ce61c88276866f0cdc19c81f2a1ef190483650f58972438a879c4b90bde3342878c327045143be0ec802ca1db031439a80c6a1d7059c2398fd4a1d311d403e8a0d1fa9439e2d9854ca1cb12d42f583fc9e5b11d479650e388c217bc1f750e18cca19c416050df8c8a190c38750dd8dbe1e3433c50db804e023c0f490d9859e02da86bc81f0c5d435625c83f0a0ff18ec0de907ea1a7414438786450881434631d88c0a19f118485240cf804e07b2064c0cf00260322827c51f0e1d1e0e3c9878320a2413c38750cd82b6420a865c63b111942f622590bca19311bc7ca50c7893e0f8a862c405217d421e0a39086a187010c0ce816502c224b403050c18f1a19ca85fc5d707c942f625183e29613092458450bb902e20543b187baa1730e543b687baa16f170c2fc50b5884a10cc33b50b380f6012c18550b1890e131a857c4730af92c2601b86db04460aec82e82c104c6) (ReplayFast.packedGroup 6 0x4324132892b08de3cb40218227160601741fc83f70e02039c7ab4b03844e43241328261125611bc1ec8f2d008601b452e869b25ce0ff43a285e916054c96021803526471054032532184964952886c1bd2219434e22890d2a5af109496b531f88b61aec241531d8c76449298dc4592633142c446512389fe18ec891531784424bd28a4c4730086452298ac2c705920dc2989c2cd0592046a070c0e101b62c2a7a0c5950b563d02988c07b02d64192987c473261b05c403d50238b06408a985c13502b63eb400d807aa61308940305307812e04dc01c82df0199413e290904ea60b010c805530388524c0621d867aa5ff1d3427d52fd802e00ac0f452fb8992160297cc47301014bde3cc836ea5eb0b5c0f552f3812e0472978c425086619ea977c36b02660d0a976c6f30e061792975c04f12564ba697383fca167283485952e78e8e039c18552e586d6043c1b952e38f1e45ca4a1c4510f3205044a152e191922332831c46520c54b7e2f78d3f8d721e7c69f4b03808601b4496805d16054b7639585e4a57f127c8dc52a781ee413293ec0db0201491e16f81eaa36b038c95f51278066449a841c1312105429601990a4a12b00c484a4fb180623ec28b0cfed24f922963eb88a4a20711248da50cf88a24582862c033219d42ae0189102906f048441b49318d6e24c284dc44d254d263608f898c97b716c4923499b88c6426a312c62517b5231601a899a8b8300cc862405180a242aa1ebc3d70b8112161eb88c487ab0f542425079806241e2905c0352415483601b920c8aa3118c2a84b1388da2c4a7a2c46d1e8947462d991d0a27f113489f51838706460a8c5c4752315249e0af89269fbb04947ee406b889a01ac1f252db8ffa3dc2588c3231621401e06f9006940f1d1c50352d98e4a1d4a96bc4330cf149562289254a5ab0efc16052d387b21102968c4051fad4b3e44383e4a59b036c0bf52cb8a2e04d42a652c983464692963c38b04ed4b163cc92b6a58705640d752c18a52196295fc0df0982410a95ec7330bbd24ce01a80fb12653f0e7e186a2a4db00dc93652bb82ba0ecc0da52b98b863d2a908c03924213f6609c8fd8a56f145c09d854ea56b111422d86bb218a4ace4438482a26b049c89a52b182660cf40ae8114a0bf4ac4031905f00c94ac602380451eba24b403452af82be1474956c133022d4aae2c884b908be1592805c03520154aa607d8f4c9ebf00dc7af52a7893e44fa952c39704e14a8e1988ff4a54322ac489529f8bde240a94ed21306154a6e282903f889640fa94cc49b0a694a5e2358440a52b10c403d52939ede2184437529188ca223a947c4510a914a3605d802ca517038c1fe4f31a0f63cc23bec827125e1df2813c3db204d443e090910ea1fb048487e52898e4e1d42943c56f0f6d459e28e9166a24f449c1f25285890e1312899c3d122654a0e2048fd68d5718cc358865a8d4b1aac21986a4a503025c08a507b87b2014c83d50d588be435293fc0df020149f63dc89b5071e0dba812c71f05a910d621f843500da4094139527b81ce060293cc39104dd2076431881ca4ef1c6c16a48a586361c4c3af83a5114a1dea93ac7ff06563fca939c5430b7d49c61208e28a13b18d40de909d0cb549be0a0925ca4db088c0f6526b9d0a090471f52698ebe4062933c3990f7149961c88342a4c724847d081eea4c3227492fc9370f41265e0a78996a34f469c030417d86aa0d640be525d8f2215328edc6db23b5496e190873303c60b9292cc729064a1d5a0bec17d14052a5621f842d049219e24c6c98d159214c454a52578dbe1e3c33c52558f3219e2929c3bf0f32475a4c6c98d0a5a14bc552498d92fa14ac4c65251915a230a4d3c5590aba269a927c3d907b6479a926c39700c60194072903d01fa07fc185524b8e4e2fba924c20b04ed491e3d681690af9403e5f88fa100d123d641688f49057053c807882b237d49161828270a4870cb418552419f4248fe5f88060a47b1054031523b806e0b5c11281e89ee706f47b952398f2e1c3a91bc5190aed48d6027802ca4672fbc0dc46478e1e191c1ee9170a46310e435651898c764622917c46f009e24ac1fb922d828e12d42b24edd81123b72903c04f11aa481c48d84210d1546be22391aea45700f47eb5229888e166424152278b4e120a912c49b09e9488e21c802c921f243c241522187260c2a841c0972106147c7d69043a1da12a4063400f801e410a90fc01d0bd20fe25d8c79f17612476346887590ea247290ec04907f1486e2e185f6a43303b42c181b6a42f010c113821f141a01e290ac3bf1f3d484e04d8159022d484616f81e8a41f04f41e18372a41b08740e081e8a417025407b80caa41317742ed870ea0e301ec7ca814704a241c2903c46f11aa233448d88c70ace158c0a384b501020ff412885eb0d2148160cf892aa4070f0c1df86e89e4b116c22c8f24a2d310a48b4516d88b6111485e888722d940c60378521068240c2900c1ed03d6070c170870e9f0700cc7c188b110e615fc2ec844d037a090431a8f7b2336197c16783350ee60dc28ffc505024604228fec9070cb546ce25a91b28cc7114421d86630a9d47ee1c58270a3f3039c26351f782b624aa8fac51d097e027c24951f391ca47c645683e0a3df1e3c33a515d87720884160425f8a2216b48ae423784be))) (q (q (ReplayFast.packedGroup 6 0x10c9848037247a01841ec846f266e24ac10e934502ca42ca984c03701fe4c221bfd0eb1cc6115c1bf504b9b0a360c5064a4f9c724e8c73f437fa1d636146fe8e631b0600c4874904b1cfd05ce07790eb088a39f40b98e3b0066293c73b849906fe467a527c1731c7603bc8758e7d088a293c62dc8cf11564da2527c58d23761b5c361828d053e0a747428e83078647442d9879118b62f3c4ee8a4e82e703bc36a90eb1cfa361c6c48445277646ec0b98dfea77700dc021932d01f60874112923d141a24aa9dcc09500594ede0138b0aa76b18cc230888ca1fb127c87e53b3871e1ee29d7c6b50c6617649d3c24100d5191e3bf87890c8d4e164399385219146b625c93aaa32b42f42518127235a22ba6e8c14b0a16159a6e7c5f507f9193e21088ab11c60f8432785329b6b1ebc3b848658ada16f2077c86501de4e9c6e791951ba24ebc6da51959b6a46546e753a781de35640448d6881df03bc9d38e44a7633e04458887308e64e1481a53ad87b210528cad3792329001636480049ecb3d9471a53a781de4e9c43293ad1ce24ebe35b82550009465e07e9196a75b4e9c021886508ea4de47ca53ab81e24e3a7d8c09302423ec2825c5ef20954ea61b081eea097174435b8633089a0f940358903116209f482551ff80063d6c8ff53798d924de29d3c0ef1cdd4e960a58836a6bf4d7c24153a38c664e529d0c4ab123149161809244a73b16349ce539fa5663e029cec4b9271d4e6e3d485ad10294d2e2ec934aa26f06ec89b5399808648f29cbc09b00594e5601985d9048601aa9c9c2c7059607ba9c8c5d115a54e3e018849f10f14e362f78f8aa6d300cc85f40ef81de4da29c5c03501ee0254063538981fa0b648ee5387844a087418552278d6a489a9c2c25126d54e0e3d48e48a70304dc08d537f847601aa9bbc28f04fe2efa968c0db0615465e16e8b0a81df03bc222886526ee390c70e84570d8e465c7178f81115a23449135197a6ee1b1c0778e4308ae3874432919704a24dfc72686330bde1a344898915115622e4968537f806e3594021847500f64df620a924ca32f010c9be91971c994df636384451f2a11cc724934d119e233445588b525a3472400092d09faf22d47eb537b81ee025407553778d9e2194044937726f30944002537780862194367800504aa465c71553759f0222c4439936b8c6a0904848416fa5660f82002c5d10c6a08fc0b7800500d503be9b480ef10ca4dac70e8e2f1f0222b446888b10afe111436385a70906107c4918f86a6d72194077808926d54dc64438f80a6d7111470d8f659f0200cc2ec8f6511614d2e319806aa08b233c4558d67a57e3e046f84d6382e646ea24ec505024640fa1bfc6d50467221c8dd416f86fe405411940f3a6d622c2077c8652696392c70e816f208a392472686b508b611142d38483119e22ac95f8df311a2235c46a891b10da408446686331ace358c01b846f00860f4488184fd26e2382428685051c8e4dd449c82510d1a1a3c2f5879d07fa3f7c25a8e4f0e9a47242f685f109e613e4002849d01e603bc19b8238a6eb0f649a281750ba24dd49b9c49507c141169a58e4b02de3934319845b0d6a38741ec9345006e111443283d100da4d3446788cd263238249b98df3012e41ec8d78e47208a3f629b9c4451c3a4db635a934d02e7233c45592be82df4d2c70e8e4b10ca4dcc6f9816f26da0f649a2892b00fa05ca9bac6351f0e08ec16f814324160324906901082df38749b98df30ba21b1c1ec9345006e11141e88e4908b24d3431a88cf119a4c648d788ab1c12391c1f0849502dd4dce36384450062472445688d1269a3924495814702e220dc704534d88b21654241534ba69a4d2a9b8c06d02e2025c08e893920f64dbe1c8827082e700dc021817326dd411601b8043208a414a7c5c63b1f154d369b588b1239200141bf89051f124d34119535b806e08949ad536fa08a0c2a9b6c1751e6309b449c416f80da04e47ec8097019a05ac0b78f30a6d715fc1bf533788de4cda7b2c2430afe18d49b5823f1ec93cbe2018f2ea0130484804536b90e6218c8ad828921214d8e2829362a6d338a40448e4a90cb21946ba8d6526cf02246ab536584aa1a3a9b1c1230a694d8606d809b1f593d5613681751ea94c36239804326194d66121863526b14d7e88188cca6b34d649a7535d8a2e153a9adc2dd03d14d6680a9090a6af052c2858564a6a7049c9a95355812e04dc5855353894642b29a8c51702314bce28e92f2a69f1764121865aa54b24ac95290c8a69b0944864534b811238a29a4c0891c354d1e09d81189f170954346486590ca3dbe20784051cbd21969a3840f1cde391412081bd0c6a3e2c4328f6ea68f0ffc207869b006e38d288ac51722294d160368043006e29729a1c26500fe4d061c682bca223079c88840cf8026033a99fc2c7059607c27c9c06d07b2013c49590c908823e4c2b983fca28f012c8a3533d877e0dca99dc429087619e299cc04f1256058483253378e8a1d1c02783fca66b056c08c466388a219d4331867aa667121c254533188b61afc2d28482a65f09940b28078909342f4424908ca65b03ec826532b84961e6433a4ee98b0e167c77453298bae4c9e0de912696070174864826504c224ac23783d9008601b401a92a7209a297407e912925ce1c063a283fc80bb) (ReplayFast.packedGroup 6 0x1c1aa3dc04300f20afc06d8329020151e609e82df06d151de2528099018d2f763128ceb19ca18445ee54758e6212a4a39c7090bc951c610d80cea8df3e9438484aea29f453c08d546d86c2032aa35c5a525fd51a6108862ea80f00f4862422183d6033ca03421b8442086c1855219a17a22bc7c2883d09462124049930b028e48640595467a1aa429c863546582820efc125879906e64cac92d92d4a8c73e248485461840a0824185545d85e65172a2fc4e909ca3102a2ec2f104f1516e1838278a8b304f41df81b8a8af1e342d98812a8ab092c8f754538ce6514621d854ea89f0944848544d812e04c4062544b8a321602a24c78f101d4fde07d803500d24fdc030544781ee4212a22c79908a219eaa21c6ff095146ae234850b029e46aa331c7990cc5442601a8065221201a2a20c9211fea1c940f7543f871e1aa2a16c26328594eee16693baa87b0ee493e52b38b4a4acaa1dc1371e8550e637c8ff4a86f0f041605435882a50ce88e892b2192036c132810124760b5c1dc93170b8e177c379872b25ca50c61a1836aa64b2c0c992542f858e0b2c0f4542d84ce0c2aa15c79f20e150a67f98ff50e4e153a899c2c722654ffe01c82df27fe484401381c31f4a03327d6c2470276033c7d6542782763eb2a12c2512219508e1e082b8a8430f0415e541f844600dc99150bb856e0f2c3704b0d826606ba3ddd0bb230e2c3437987ba80d718cc2e886b100d55076435910ca83717bc94853a3a2324e8c20a80f9277d2b8e1df8ae2a8334cc4a0bc887218d50562c984829ffb21fc7fe541388ce2232a08c14106d9503e457883d01710fee02483faa11f423c85e540da1fe130c1fe46b38c661acc32c540b8c661ac432c540989fe14caa02c2df2809501e1a7811a9ed300d47b45405a76e48427b4c13f1ed1500e462905aa80316943658482a7ff091c92353e3877e4f8a9fec8ad11a24cc29fdc7410e8620529fccb1126794fde02484149f67098c7d953f5859e0daa9f9c5b324294fc63b9879d10254fbe31986b50cb54fb6827811c9d4f10342018ea6a7d710942bc51378b9e44dc0f74fb781f63eda9f4cf5d21094f9e35a8482a7cb099c3d586a4a7c7091c16053558a2e04ec2a643d785be4d520dfc1bf07ad4d7609c935ca7c3084499453dfa6d24f76443931ea1b7004c86d53db925605849df53d9827a4e2a9ebc8b521c54f560218f16a77f010c984803721d60f6499b9345277d3f862d78fe0a7a7010c98490e8a39f050c8e74f878c661ac47c353d1827e152a9e3c14700f14cd609a85172669117e22f93189ef306f47bc53bb858e032a284c6390a1222329cac72b0bcd4a4622d93c6a31305042a55133863e0c2a893c5d7224d4256363913291f7141484a42358a164a420b9c04f08de0fe40b3d0c904164a92077c41127a2059c0b980ef23b239bc7228e0f1ce218cc35b93951c6a056c6bc8d7507a208fc12a82351cd64eec11f88b1115221cc89191891cda0cd4099918c846b23ec09a85171bf24cd48638335046a22c29e8c16702e603bc70793cb88ea3d960ad8fd482cf05cc7228e6f23b203bc7b28e710c661adc9ca8e3502ce24ac72f93cb21d639b29e5c4610c6635e46ba83d12795059e0b98e6f1c8a3d9473886330d6e4e5471a8d791aea476407783d102ce39b423293cba63222a49ddd0c7277637e2863c031218d3d960b98e451cde47647b2847527963f529e7c09909514f362d7851112494f2e0b98e6f23b203bc0b281671cda142c73683d10c6a4f2c01d804f1cbe117c83353cb9af235d423a807d261242ca865c44b0a0a0f4485e90cb11514f26021807890a74c2c429908ca78f18cc346534b8d6a4d2a9e2cf9d06854f0e85e88e726154de60a3892aa64f18d498d530b8a0a128c0928534a343221c8cf516f84a24dd2822d1a106fd3c5e20a900a9e1b3c342f78f169acf1114677c5d7047a4c9a0b9c40d02e5293e460891282e705cc72580ef21d639245278e470d8e193a527c17301de43ac72484591c9635946b48445149e393435a8633237633bc4678e2f11564eec95f8df299df392c01985d9124601aa527d0eb1c92010c6b28d6907a211d4874930b2612382471786350a1649447c0464f8932166422283d12376233c32791ae86ff11648b742758fda09d20b9c0ef008643ac0b986cf149e0dfc6778d67201610549bc90c89acf11146b3823320894f0646891ba86ff03bc9d180fb06fd41162228e751bfa1664559d2b32179293e0778a4f027e4cb407d80352746411455982cd058e0312822c2f7060e08a2559c0ef149e03ec9d1804320164cb4077813f082a432449581ff141a0b6419380c9037214fc1278372949f05cc36780ef21d6010c2228ab3149e11d47ca82511ace22b446891bb26b238e2527c6cf088a293c82291ba99df1b3c20f8459272a38e25d0c5a51d010dfe07790eb274603b45d0817306fe1c3437c870b268a353c25785df093e174454c4cd38f22205a559c0ef21d64e8c0768ba101f2010c98481730d9e0dfc38686f9239a4d1426384af0eae1bac5598a9f09a62b925d0c445266e35c46a8939d1b090dfe07793a301f2010c984803702e61b3c87590e90dca4efc265841506fe0194669821d270e283403c8ba10732158467753bf80da0f6423790c912560594506820504164ef650383fca747)) (q (ReplayFast.packedGroup 6 0x5ac11d80431e5a1154237847308f6527499288cb044638f471a8e1b1c72142422286bb269a1b7c15588d5119a01e448d88c7028e30aa465c47b264a0844021949d08e611bc22a816b04763cb40e485090d5e1b7c1558079028e245c01990f31ce2397c435c5d7253d1426992821f044e010c036842f006a29749dc8265268201e223dc46f1ede11ec11188cb0a1221ac71a48cb88de3cb423d8f9908e611540b5823b00861114a0b8e711cbe17bc46586af0dbe0aac9e38916919739b473892d70f1a39cc7f68d3e8a1300cc23d821108de3dbc239816b04763cb42848e711cbe096c2eb85ef12061abc35c92d70f1a39ca284c03308de3dbc239845502d608ec79688cb216a4b5c28485cf284e0f943c688ad11a2528a465c46f1ede11cc22a86af0dbe43ca284c03308de3dbc239845502d608ec85a92d70b9e0f9445488ad11a214243c692d28a130f44465447b88f6142495ac4451f2638d2284c46f1ede11cca3d847b08de3dbc2398f931be238cc2848e1a88f73cb42378f6f08e611ec2228df9214a39c223dc46f1ede11cc23d947aa1e7316ca4d447b82d608ec237847308f63cb413085fd21e5232e95a9123119543ce7b78455082a4da445688d121e61abc36f949aa1e752045ee447b82d608ec23d4c2b9c66386c71c8e3f0bde16543cf8c2a922f106420d84451c4639c472f8e6d1ce617bc3cf8597122e1a2a615c68b0842159a23dc46f082a50f20b5c16b21e640d4021807b293a00d45819325082a088c15182ab01ca529c61594a9037a11ec9fa5129a06a09947968d8d1b1644a2a54d03504ca35e46ba9128a94f40d41328d611aba44a29f0c06d14ba025c829802d0dfa071a879c16b293a4f84879549d96063dba9f0c04300da09841329325265300d42178a5d0446089c15182ab277143ce021807902d600d45818f2d264a1054108822301ca43cc71e8e71088a4ca2879c47309963cb47cc8223082a525c9f08e3321e638e2a4bc415088a39b48798e5e82d710440b553d7881a39c20b5cf9302d54e962d085871c4d4ad60198e271cea398c2d092b4919700cc71293a51cc1096e7118df91cda44d4735416b82d6505c0218f2d04b640d403d8251119652640b893d69197051ca0b8033119605c4a4e88b110e6529ca4b549d87c6431ca3fc4991bf5232ea0b94271196116c2328e6ca84f38ac7008e79226a39fa465c3d128fe37ec6fe81bd0c76232a12dc16b282e11cc12d93d6a82f11142258e6aa7af386c6f88e37226a38e212dcf2d08de11cca3d825b26d222c4439942508e611bca3d9369115a2344796825b08aa5084969c6bb293545de080806082d705ac7c9c24922321054864826104ca3e4a0b5c16b083611146fc8e3522ee40d4128909110de22b4018849f0bae0f9a8bbc16b088a38d47968e711bf211bc23990a59cbe39b42eb84ed8062127c25c93d707cd05ae27680431e5a05ac70d8e3d1be238d4435807b02e238e42ca8a27a82e4c7a435cdf11c3611bc2398e330a13527471c416b89da145c22880431e5a01b40b5903500f609440b885088c634da435d88ad11a24d32284d369116221cc88690911ce2096c31892d284b721ac71541bf837a0f446b98df91ce235dc72f8e6d0c7642949b485d7265217bc109803f116222a47bd8217037e21cc284888d05a24434283825b03e505ae23781bd09da010c20a816b22ee004c04d8a26a2ef01dca13416b808601e40b593f522ed51eea548e22a2ef1054796943d00d20404198947b05e619a42fe917690a338ac4288deea95337e472f8e6d0b2246b2435ce011cfe52747334851a83238b2276c04309da01ec0a388511c36381c41b8df090a3010c03d8147206a09444358419083611147078e231bf24024428909090d73cb481a8251008601ec435814726d222c443994a7a21a527c71554a588b6116473f54a3a93652863688e8690d721aca4b549f906e3802a4ec5a72359526e241949b269a16ac740549b9c5a505471353a58b2a4ad2276c47308de10549d28445293206f4276830105e2040403493f58422449a276c473274a1114a4c846f037a105421984ed04961e649909445055a173c9768f7b06864fd2276c04300f205ec06d80e700d250847d085bd09d9526670d8e071f6237c29d2ce0f1c4637e49d28e6ca92f443470b54958cf219d432185e4a9270dcc9728144a5434a84831549180864cbc88e8037285e3d72a47c6d128292c360ad8b0c85b7092c99b846f26720f141ec806d240a16d43cc91d7267a0d0c16d87050e06434aa45c04300f2068415f5435879616cc0dc52a7847650d2895d2a722553e4e1118037285e447420a8f9329154c5e58184149f2711cc8a3911d1e5a1054080931722ba19843338f92a9174cdc49580db02f6522c185548d8f321444228841507b2110432186450bf20d0c1fe856d097e151c25786f90e6a4b9c1dc836aa77310bc85a92d70e56179437e85c727720c2aa45d31705ae4574194866525c921ae4359368a90f092ca43542184961b7ca105489808601e40d082b6a90f1b7ca1b548581ee018aa0ed41d26d150f60218079264a01a4a1e82b6a90712e466853d7a7ae22a29aac79926a95206160927525ad51fe886886b218d48e62b684c68f0f1e1c91c536182764d82a3ec34b02353d062d08f409e6b168c79a47078df6) (q (ReplayFast.packedGroup 6 0x3cb4a4c911d044647242e8806b020222c4456823b06620ca42bf891b11a20b04a05905909061b843b9879d0b062042072c6b508b64afc45688d101c906fe03b91d904b606fc0838043006e386c6f8936d1c724c3ca4c425b80ee47647378dff04b638a2276c40f1e5d11ee239914688bf169c9ef41bf8086432403c84152079041e08381bf1e5a39c49eb8f2d21d639fc03b8e83089a0f440218f81115245bc03c815b264e385a0dfcf2d020e39c42068f2d020e38ac03b8e83089a3e0445688d10d8e4d349d88e7e820f01dc8ec81bf020e00cc085c24100d5041e08390eb00ee39bc73e810b26d10b6e2f786b1120508b671486311cf9087e019934a82d700cc9d7410780ee06fc0838473206a09449b488ad11a24dd47378e290b4e4c7a083c1bf00ee4da4458857f020e39bc1208f86820f4da445688d100ee3cb4a52816b020e37bc6fe8dff0d624d320b5d0c904a205ac2c6931e837f01dc2068df91cde426c20188b1270a397a083d2bf020e22b473e8e2711a2489a0b5d3751cf9041e95f88ad11a216348dd86b51c5246b473240e5a376120c2d38e2680ef010c03680e5265e01dc0b592a9265a35846ae8227043e041a0b5c0e500ee06fc0b58445045906fe7968e3d1b1a06fa116ce351af206fe88e822304925244130948882d701dc07290eb08224e8c6f88e391c6a4afc085c58d27b901de02180e500ee2c0c78b4107a42e4ca485940778392010c072932f21d60f4479680770422089c10f805d1ede041c0b58e011ce236346c58e7f1c2e024c22292171eba28349b4850b055222a40de81af1eb64c6c893811f045a042a0b5c0e5039201dc083805d21d606fc0b54107843e089c021932f02b601ec03c82a30556041c85a92d7059a026c395830b046b1bf42f241bf9ede11148528df882d701dc02e804301ca4cbc8758f2d1ede4da445688d1115223dc1e8845f0c7606fc0b586bb26362e8424141bf8dbe0f2c3dd8583263d01de07280771faa056c0a3903504c2010c99790eb1e5a10440df8e011ce236346c58e7f1c2e024c4248445294a3d7428593691cf222a44568f5b11a20424a47811f286a3a1a0dfc41101ca01dc7ea815b206a0984021932f21d606fc22294171bf235e46ba8e6d0bae3d742768e5f290e0b6c90a41bf87a24da445481bf1cda4c7470741bfa6d222a41e881bf0c764494a4382351bf9041e218810688bf3dbc1e88e5f1cda383c31d845f11524da222acd551aa60c2a03bc46f01ca43ac7968f6f082a01a407680771c0239c473f8e67088a4e7203bc46f01ca1054034807704c2092ca44407788de010c072932321d6105403480f90996004c7b784311e5a17f4a4b8077020f056c956407788de3dbc9b488b110e6246c45480e5082a01a407f8455008643ac1e881bd00ee01e4128863b290e08e4446875921e6041c2858ba30e9a3a020dfd48702d501de2378f6f26d222a4072841500d203fc22a90eb07a23cb403b904b2916522436f823b037e18ec98d816a846b0f4495f941911524494740416b9c3250646f640e581ca05ac581847b206a09441e880431e5a142411182271c7a35846ae8e331c6a4c448a4863b0bde111435d8e07046a38e2072c16b160611ec81a85090422089c155841501c921461ee8427087219e496e867681cb527401981c9006a2c0c81a8261008601ec1e880e5295244a431d844508b6175c9b486bb120622a454585ef111a4f8470688510a16398a284d32502d705ac2848a2787fe44642068e348a1305ac51392b50a11289e0b58f2d1f2638f2465c037285d14260b58f931be238d470d825b8b4e289a0b5c04308f601ec81a826502d63cb4019825b228e05c420b84110a12089c02e88510bae30ac10888cb088a35e46ba892c985736346c5892c919717bc48186bb0d7239ca284c509088a010c23d807b04b605c40a38e231bf220dc70748519ae235bc8a44509808611ec03d825b02e214247118df91f62383a284c04308f601ec12d8171028e3cb428488cb1c55142623d903510a21abc0b5826504b6010c03d8171082e051c796845b0a11214623d825b228e05ac11d80431e5a0b044288d8d1b160ee4832485182d611ec81a826504b6010c03d8171082e051c796845b0d7614269b48851115a142446885ab0905105e0e4823b0dbe521c154929e84b711ec0218f2d04b6105c20c841b088a30ac69f825b088a4a8269fc25b088a106c20c8417008611ec79694871857388c7388e6d1ce6165c35c942a84b7096c02e8f6f04b60174615847b206a099413082511e5a4b4c3dc8d3f1c56380473f8e871cce165c8d652d384b630ac950c47b206a0aac1548227039209940b5823b008635e46ba92d284b710446158f2d1ce211ec81a82651e5a521c3dc8c2b04c209440b5823b25420b0469f847b206a09941308f2d1aea096c99583b9216e4baa69fd2a10bfa34fa950c6af1cda39cc9b4863b254143ce70c8e130d72418a69fce6d1cbe4b7c7394c2b839211ec81a826502d608ec0218f2d1a7e089c15482ab081e30ac8798d8d1b164b4e988929ea1e73cb423d90351a7e103c61582ab05520994879529fa8aa1e3c92d92ed286143ce20793690f7622b42c188d1263d34fe7969487081a30aea528c2b18b6528a615c6bb21e5245e42588ef0acd232ea4f8e168a13380c41b8e1888f7) (ReplayFast.packedGroup 6 0x1114674807111a6322c6ae80331b1635f41df8f931fae047c0998d4f081e48646a94fd7827a3e4e16482c7077e092c1b44d8b8496362a7c4c2fb05f20bbc17e82c909fe142c6be933508a93e1e238902a9e7b1e648c44f2f842a33ba165c2cb058e00e40f74f2d80da0b2c16683d924693c5e320845122e13bde07d84ae9de301740774cd385920b1c1258cd29db709e415b4d8b85920b1c3cc814106e1039616482cd01c9355e02c8055005934fe288854e99d34d9c6748d4b010a355a674c05d1ac9319e0a18c6699a71e3c1b54c8b8492232e11188ca98cf1e6498a4c2b88a243da614c2cb059a0f648454ba38df21c342544ba18276145c9894b15812e0d049c04b058e661c3a2c5cf390b163cf2581c1271ca92be63988fae882f113420b49178b9e4dca482c06b1f0e00047eb890491e33e6490d85e903d92376218854e9193111c8d788cf06fd22eea0783e2909705c4040468b888a16849ee90bc84cb1b7c132464b8782334a2e2c45126a909963c6867483a7052c887850b122d06fe0b892f282d7025c9c040778b8a192a02ec1d300ee4e8c02e407780ee387c0df816b00ba01dc132416b82d60172132cf931cb106fe03b8265037e2c0c72841bf84ca2e8c224864d00ba44641ff8223006e447403b8e511256432493e82510646169c98f88cf037e4084436913727dd106686f944484cb0fac890805d80ba01dc6b64261848218d42e986c723fa120a0e9c0771e5a396a02ecf2d00ee396c03b8d6b00b903960ad807b0862047202ec05d01ca2c0c03b8e5081cb017401a8b0300863cb407280790bde102c99284151f32466463383930736322c674822b0d0a1a2a072c0351606010c1308265225624b420a948480bb01dc6fa81d300ba2e8c35d80e50832106c224844708b643ac03b80431cae394472c8e5508de163499c9071078a1e743cf8e5d0dbe515a072c05d03a62e8c03b80e500864cbc12882611eba1aec87580771cae394431d892b082646ec0a3815b119e2354705884b123642348318e5527e63972116c3bf04964bda0e9c05d21d601dc021822d0832106c2f784611cae394c35d858d0972074c45e88bb123623c434690870ac9105e2248e52845b017403b90eb1cae1554729405d80ee38c403b88c900ba03968648e5080bb01dc70f826504c2094403b88c91ca61aec22d80e5047608b40218f2d00da01742399147261e452403d892d1ca237d472c84171c1618ec20985a701e23974090874d0c5a17ac1fc83fd15f252342b6806109563954198849b19f918b6346862d11ba245257cc3f907fa523402d856d028a2be202ec26500ee394c1168f2d160a01746fa8e591cae169c07894871cba16f43dc874d0f3e34c45f88b14960b01dc72888c99192010c03c81471f2a11cc5d18461160a389c2aa81d30972163420c90a2960b010c03c8f9508e62e8c03b81471cae10245d048c9845a039413282511746102435d85ef08c22c14714863b0d1a245445c88dd03a618b4713874d08e6451c4648e2c960b0fac79682610bfa2e8c20486bb0bde01dc6fa8e59082a03c45828ce50dbe2fc472e874d19cd2e865d0855490c340bc470468b80ca3e6467282b11851155620486bb0aaa074a318c06105e649f20e9c40b21e9039603b8e3100ee03940218ba308b618c423790c91bea387ca1286bb037a21bc615886111ae17ac1fc83fd07fe12d42d380f109f2180c30881d28c632e8c22d80770086387c72886bb081217bc6158f9500f211cc0a38e57174201dc0218f9508e6395c72885ef08120f4c35d8e1f08b618c446788d5119a246c45a90e30c7643442af868a98570944a12886d0c76452a48ec63b123a44325d1c0771ca52e8620c84b92556428487144338866109486e48c9925a521a2aac8b9278108b603b822d0a130904718422d80ee394c1168e31089218cc2e993ef120a3e24284422d80ee394c35a84490aaa11cc81a82511c62174c9f789051f122324a0d822c8aab11242aa93ef144f174c71845558d6a112422d89050afe22d446a8e570c623b6c1e9840922064c7c2f7855507dd18c69a684091ca118ae4f481cf13f514a606f84ca8a13513c86442db8b7a34b2116d10d1de103966fa802f1c6101de072807702d74c5c88c41078a520f8203bc0e5293a3cb40838d8b1b1a01dc7418e3d01ca00d4021916f00f205ac7968107008638f403b8e8322de3e542398e7f1ce23e0445688d1089a38ac363934c82d7430c8304107820e039458193d4820f01dc8ec80e5293a2c0c9928211020e38d473785d11cbe00cc16d410781ca4c94113821100ee4764a4e8b03020e1ad40b58d611aba38cc70d91490bde174471c862b269a2374468416b81ca52740b5410781ca4c94113807723b2527471d8d871b12452411640e58a12088c01b911d020e289c07280431e5a39c43188e2b01f24efc9914631820e289c0728f2d1c0200c403b8e83239222b446886c7089a010c9a68e7f261e3ec470b45099e5a041c51380e51c79096e20784051ded039607293a301ca041c6f88e3521d638e403b8e3b089a1ad46b140e5820e01dc12d80e51c6a37e488c8031254e01aa072c25b00ee4764083845b0d6a03946f78df12232169c24188cf204210547c381bf847650ca072c043020e01dc8ec825b037e0944072930f08e6451c01886b508b6))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc91847158e2a1c645c94ab9964a2ae258dcb1b00e62d3266fcb7d16f2187459449119222337a46ec42511b92ebe5d7852d0a5e340a5d7ccf90a6234925d2c187032a2e942988baea64b3b4c748cedf010e3a42979d29f1cd5345667f8d2f09a634525f1cbe30a622fda766c74d1d99442e21284290af9373e137910b04e108261c58209226526260d092f292fb25f44c4405380a611b46e74fd788d60ff24bec97d09c6260a267c97f249e260426984cf13163f5c4c2531d80ba4bca98bcde9262b02147155313838207b2988c427086e1522985c0bb02014be62c085bca5ef201c4904c05885651425ffc92d22110fee1fd83f708da17a25eec7410e8620325aecb5d16d214ac5af4625980a2f74312860f0c4e2ffa2fcd07b0bf12e365c68b8b165a18245974b8b8c462e2a5c6cb31172218345c6516b8cf24cec8b552f3871a339a592cb250c1e189c59652eb841a01242fd4b25964a18445b152df89261dc438752dd8cca177a953c743071e44ca69dc38b0e8a082c8994c0597ba189469d86131809339e08a817695732d9c59886131719244648892a719ce185467246198b9e2ae430c52d38646040295fc0851bb94ad67378d37810a379a69ac1c124d9337e66f92b51a6a188469b52b58c1e182c69c4cdf99c6337c3048ce0a54f185c30d8d3aa29f2e343038b30822b453c08a4f4f840e4a9a55cc61d0c2a276a30cc9df15ca186456a4aab95563d3c69c8ab91a6d4aae298852f152d4a9e106928c9b7f10442098dbea5432c3c6f9529f9c8e021c6f15299a3823902790cf211e0e1ad477f4f218d9e1adc7904b45841e17d49914b3d967a2d142958b3aa51b030494641fd840207f294bc75f0706460449d823f22594a56224935e99a30fac2f784b9081617f42948cd0903b20748ad529187a244ea93fc69d04e1490e3248440a46b112c61c522f8ea23e443918672a44f11d4021807d00c601946c380dd2485489611193f683fb07f401651f38b8e00b28dec7690f65455e0a186629efb0f4422591229a8f07fc13b4cbd80da11d47be4c39824a455a61bc7ad072e15f25fec99b214e3e025fdc25d1f552fe62e381c68a7712648f9853a973f1c2437a84a8973b036c5cdc56f02f52ae63068bfc95572aac55c8bfb0c062ffa55cc61d0c2234d2555c6230c1218545fc45cb840e172c0e34a23882242c24ffd0a707cd2766201899a9373122c244811a87571d7c3bd91bd20310e9e163832106150b9e1d582e7074d26a63f79124934f02f47e2455b8ab62b3455585611351156e4d38ab90ab626e2144c28913fe26fc14189d893ff0a4c13e8a22851327fc4dd828913c915762ae8c37173a1584622455d8aba2e6c2ac8b9e8abb156c2ae8c38997332ec65c8d471979214e225885299771e7465d50dd8f96437283bc45120ed241620289049ac710346b1521788964f0a1bfc44706fd3ba62d08ee8a2bb091c8ae48a586ee229234dcf2d0d3523ee22588fa926311a44984f73847a3dca0e1c5db038544be04b912e99a70f0466952078dbe5152900c169279947fe022937aa22f103495f5079889641e2460c0e71181038e07191169b4f33a46d34dcd81ca373219bc2c5066d24a69fd8928a3fb119490351cda72648023b2c43b0ec947160a491b38b3a12642258505207e468c8ff88e0a35f025c8978ba2a35b052441b51a5888e166494c50cd8086056c94a90cca33303b4a1a518f8b0a48928c4c6b5252145c61e993b48b9b06f440c41c3838617cc2e6516f8dbe1e3499d9076a16308542258cee918315b485841078ba218cc22683d1204222ac46081072815455e0189218a127004c8494f2981f604f40d74f099e123ca43698f049e131b243628f08a26f24840624faba4563eac89b514b885210948df91b307e145268db83f0a28f17441f051378d6217bc31984610d1944a69d481eca24b1a741cc87b4a243361c138511da20e395488cc49b1be9441e24f947ea1eb0aac81c50f39a8e32e4873cd4721cd32ee8798cb91a8e32ea879c7c70f9e1f0465f50e78fb635226a3c7e10f96351a65dc7c70f7e32ea6a3c7d71a8d438e3e18cb0a1bb1efc3e48cb2a1a3394401e8ddca18742945138e58a14b17442eb8e3aa1470aac8c750a188964d4a58ac51702721522290c5211629422e86a90a12555421e8ab899aa0ef1e3487350718a3a01bc1ec9296a0cb057c8d250618b6241da825c78f2389097e228825ea07b010c97c5035840e172c2fd502f88ce12e485183f09faf20247fa4f93835a0ca493f4ba38956025c8cb806f1f122e8c7ce803720b63e4c06180f706164e1c0e081ef005a1cc48134f9387ae12aa7c4c6f12885362e6c58f8919621f3c6984d63888a358a7c4c7cd0fca33026c5c7e10fbe1f1c65a4c1180720b7c0f840dd81b6037403d4bbf98222ed41408bbe98230a1c1488c108b9b190c2e64d879f2a0e5c03d4d83806e441c0334d6f806e07b4190938720b64e5a6a9c4510f1a47126a5c48f01c60282645c7271fe91c36027846f07f1039667486f90e1a0b1c16680e51a9e03ec01a93bb018a04fc25440e581ca35f46b58c8b1a9633a48758d8300ba359422291cd1b1e1b5c6b1840f1ad503966b5803119d2322c6a590eb1b063e2422c804301ca354c2228587024a128c98591a311c20ffc20088c7245e35ba645cd871ad6) (ReplayFast.packedGroup 6 0x2ede13d8e5501de4bca5b0cbc117721edc8c680a11d9a2efc73d8bb70faa2d825dbcbb7050e30525e0cf2b05020a445df8b1f0a5e2f125dccd35177e39ec38e8b6197720a1c60b471d8faa1f0c629407984f6340c294835506ae0d141ac8323079a017c02b8375071a0e3c1c5807916c20fe61408291178e2ef45cc8b1f178a2f045dd8bc30e3a1efc32b83f896c32d842df8d35967a3bbc5df4b6196c23a42681c52900fe0c8c1e18101018202ec02f80571a0634d2795ce77048638da69ac35506ae0b7c1d883c107860d6469a8ec71e723b34795823f1c753ce670e859d1f7e2cf4616853118853cae7668291048638a42ce8be397c62ca2766cb3d131a3b34777c52f186b14b461a4ecd977e27e41024ec79c8e3a7671280891cd534d63a28b2b1b022ebc692cd890ba63582681c323078604041d883c10ff2202c3b88aaa85131d5421a82888ee30b8c05d80c106aa0d141ac82c70e8a34ec89982071a0634543b890271e9e347e14487549a2b10fc9114d03887a10dc0164663871a198c0bb4cf187160812662ce35010a37625c4d2711c35237611f8fbe8a5333140d68323261614a2331c05d079914a6191835906ae33140d68b5f16ba198c3a3924f1f260b7c0608d0324b201fc46e8b890a5216f4024880b076200b4899820715552e260d685ad0dd633c455583f508292376191835906ae33140d68b5f16ba198c3a3924f1f260b7c0608d0324b23e8c46e8c0500fe0b1c1e083ad2266416c7a782050d5a1b84555466386b20d5c66281ad16be23741a286630e86347c2148b8900ba34544c4858097130c8c66281ad0e820c1c18187451711347e1918359198a06b45af83570cc61d0418383030e8a153c2888d1517132e2408082df04522aaa68ac1ad078216f2331ccc5035a198c1c7835706461fe41e682c7125a4a9c1ac8b5f16ba237419182c720b60404884841507b23d3c1fe4663998a06b4191866305c60402678c3cd0dd60bfc11489348cc70d641ab8cc5035a2d7c5ae88dd180a0d541a28323058e33c433182e5018234241c683b125f214442de4d0987ba0b1c899905b038a00b2681c1fd22660eb41144b5d885a340a331c70307ba1c2401b91cd16ba198c681c43d0a9d33c682892de998b0d5c1ac854b16220d5401b8cc519bb08749894cc586ae0d642a580c3058e33141d791791eb933161ab835916be152a5aec427085a198e01b805521dd02c616f81c7251901fe163835906ae0d540588b5d0cea01fc4058b5f0cc616fa5afc3230186040258dc2df020101fe1ab82c706460d641aa80b1254e2d745af838d07160ec41d68cc501860b7c8ab892104b628ac978807f04522c6c66f4cc5864602c4163835906aa2d740804c9d806e003c0324b5fa2662d7c5b1cd591ad202246bc4b5f80ba35646a680851af12d7697883bf03420ebc7ae8fd50403474c6b440b186aa02c469a80b100ba0d541ab8b110cc60d141ac867525ee0efc1e0820116ce2d7c5ae80bb1e9e26242df8b2b16372c6c5b18b3096bb0c8c05883bf02012cc67128e6b010a378a58dce55174a387a026c04d16b90fe608283aa816308041aa80b11622070401b81ec81630d641aa867525ee0d5c19182ff171208041a280ed059e198c1fc807d0db219041e6867b034203ec2148119253202c458d8b311706127c24c8eac970733f46198be91a1e0a448144b318e9a386258dcb1b193a3b3258dcb3117262d0c5b88b7d052214ac76340b18cea1b645c180b116fa28ac58d869d04b502c65c192990162327659e849916d62dcc59387d50522393a058cb831bf600c404980b1107a22bc88b874d1e712e0e979812525412de673d81251c052d9e216843f0cf52d7617f830716b90fe61aa82ff06460c1c16383590cea080490183f9221204021fcc2ff06460c1c163905b00b60fe25afc427087219ea1fcc35504024c4c1ff832306b219d4901901b06ae198c97b82ff17120c1c97883450202105405d83d907f226245aec06d040a3e521fcd2f107f2096c940929916ba2d7c5b193a519bd2d8e5d78ba50bae386a5afce231c1e37845d291c496bb4c945b08e468afb2f8c68a8531185a33c414891b687f3013403d425ba5e2442c980857c84030164100821d162108061ac83550cea0ad497882ff03fe08047ca835706462e24101866304b62d7410e805f07f22d7c1e686d91caa4c940ca8b611e1a3bbc2eb8d1e96c3020c6f14b5f843a0d641aa835706460d140d080fb05ca1bdc5af8429170604640504b5f8cea19ec320920296bb017c12d82ff040608041ac835525e20fe433a92f706ae198c19182b517124a645ae8b5f16ce2d8c3018b6096bf11f42028f2a96bb2df45bc861b16bd096e1aa835706460d6433a82ff056a2e240ff820304024bc402f8f9507f2096c5ae4b89835a202c1e64b5d96ba3dbc94c425b8402080c1ac835525e2017c1fc81ff1f2a19d497b821d056a0bfc1918c9d079a202c5d792990bae096c5c48cdd0a62331264ec355068a0d640d68c99993a14bc2968c99186a08ac6374c9d993a32446168cf9845631a264ec531193a310c1158c74971314bc2968d0f0c0634225c3cb8916da14ac5bc4b83885a109c0fe433b87020cea58dcb7117262d3458d8b310a560a1c74e4b2b9656453c5c34b2b97062cac3018b2c9707184430e8b82964b)) (q (ReplayFast.packedGroup 6 0x16c92d80bb01820c8c1d882c71eae178426780b10a621c541e081ad16be0d541028a9b153a30bc0fe82990af908161aa805b24b602ec060805f03c60ec416385e1099e02c429887150ff2202c3de81ad16be4964399834506b208148998b0303fa182455042058a621d1c10287710512323c64484dd192d1dc66888cf709ba3332144c3830d02460c44c9180840b048c6ac40b1876206b45af805b06b208145528aa705122fac92d80c1017607f489986fd00aa02c2144c359035a2d7c10292591a1e188c38a42058e2a49641a28359040a3284144862317990a261ac8345040a4964650805f09ce3232102c7f9076206b492c83590512352410291330e8e134c68e420586460404183835915ea2bdc1aa8c550646030405d82050456320a144c715099e17843fc880b07620f043de81ad07061d8459087a11276224c8c181230ee23564899828903fe2cb2144c35906aa202c3fc83b107820a240d68323060e040416f80bb01821fe440581ad16be016c399835506b20c8c1638b03040a2cb63528e2a8ee31fe440583b1078206b419182c70e8a3d5c3b84b21a4b20d643428681164208445b08c7f1a763502590c35506b20c8c5908c77180607fc8998c49053235a2590c2c71a763d5c5e24715899e178440581ad16be49641ac87151a8614c46854715899e178440583b1035a2d7c1aa834506b21c545908b2d0a622f9c02f81ff199644cc3a384dd19e52cb64058d0d180e017c2738cec96432c842988c4d18f608ac64f4b21986231ac1158c948e2b06b45af880b099e17843fc83b107820c8c10881010c4e184438a853119962d74682471584221fe440583b1078206b45b044cf901606b45af925906aa0d5c1a28b21099e2d0438a822b16951c561ab880b24b206b45af84cf17222dbc69d8b8b165e017c2738b64899f0d5c1aa9259035a2d7c2678b3b1686188c58e805f09ce2ce2267c4cf06b20d141ab9259035a2d7c3de880b16421c545c98b73166a2ccc02f84e716d11c563af86550ef61c543898b70899f0d141ab835524b206b45af880b1642133c1088b2d0c4608ac5a68d3b17192cd610887f910160ec41e081ad24b20d5c1ac8b6117252cb63118b42899f24bc49b82c706460d641a2835706aa49640d68b5f0f7a0ec440587f916422cb42678b47163a0e0c8c08f570d022cfa596cb33172e3d5c1c187610f421a045c744cf925e24dc1a2835724b206b45af87bd10161fe459084cf166a2db41c191811a761a0459644cf86460d641ab81ad16be0f0402d873303c6496c06080bb099e0a643aa81fd17f2355a590cb5316a22d543118b2100be139c5a74b6d84562c7a3b8d133041a1dc40804b6186b20c8c31186270c2233b469e810116bb015c3b845e1835a0c8c0808b6105be202c1d881ad16be016c399835506ae0d6460292550bc21bf42f345e186b20d5c5ae82df0176030402d8733064634242f04b6196c206b474e4b03a49e2c0a5b0c3c11c8d2cf671b823d1c8d15762a98b190ab92c9e5938e3696330e3c3db4205871608241024b0387ba109c8b585e693130e3c3f983cc8ed7387c5818df48def2cf47088dfb02423892295c76b1eed14a67058e55024a37d2256d16304e5016e1aa805b162201fc06187350a5214ac25691328a57016c0618323075e0402256c6ff095901fe01b8cdc80b7016c29582df00fe0b1c4c486f71a4a2c6477892b50bb2331258cce53011239041d68bfe93132c6429582df00fe262437b4b1981f614aa4c4ce291c3e176470d46f786b20d5c5c386f7035a14ac060805b05be02ec1a2832316c226249408b191c3e381424c8b6d174e04146494b19974a12647058ddd0246052458c4ba596da061c5d34b878a5614a403f8e5501f62e1a026d28102d626248298431086e01325c3cef1166114ae191852b02012cf659e8fd31bdd2cf609381231bd914ae295835506ae0d640d683bf170e2cf25ccc1251c112e1e1fc86f7047e17447204b3d877e14ac2948b3d047e391a59ec3c3035a016c29483551caa24848838b3d184514ae294807f06aa0d5c1ac92d3035a14ac1fc8e768a570ebc1df835706b2362473b8e591bfe392c89984a305220a0429581ff0e3a2d225bfc38d07164f225b0c06d00ba010c0328f6d04523e5421781fc967b30b42758c3280b7496402d4b27848239da38ec71d18ea14b4637471d8a6214bc634407981de2c1a02dc05b1a0614a41aa835706b201e438e83f880f301e41ff835506ae14a403f83231c8e39dc1df810105be38dc7c18e5480b7340c03c8b2700b614a472385291a0601e4593805b077e01745984b278a521c760d685be80b701fc1ab834506b20c8c02d810101760b7c02f852b1f7e01744c486f7039a49ac70d8e3b0ef2168c5d28b7e8def2ebc5c3405b877e01fc02f805b1f7e0ebc1df8355262615f66b4913287f32cf41fc8c3518850fe6298852f185901e603c83af034206b413d8d030a520d541ab834506b2017c02d80570afa4c4c6e792a717720a0414883f917320e045dd457d86aa01e407d805700b6017c1d781a1035a340c294807f06ae0d141ac832305ca1bc437b86f316c234ec2be8f2b052214ae38e8be30a5e14ac593471d97d62fdc2968b328afb03ec02b805b00be09ec5db8ecd167a028408c918d08623d1c605855d07fa3a042be871d1869) (q (ReplayFast.packedGroup 6 0x2fa62988eac97cf02bc055894a97cb37d470f81211c152f8e3a2820b06152f86351820b0d512f4e81a85fb07ba00b25e6c4a5094e41225e4cf230ba63bca5e3c0330c6a090484a4b8b8066456a491c0331115237646e89231c75241670589051c2d2e1e5c58b86978b1e3c16f824d241d2f0e0ff8a9a9783093433a43e988222c8c1f442838f320a0a20cc24d08310a0e92a843b05052ef628a854e977734a469587d7195d2ee62d9925c976f1c9c9194bb38d2e20425d7c791174f0f0c8304ba58806431a435c21510d52e5e6988d330fae32d25cac6db22e92e4e38286f30ede425a5c7c2f505e205fa16ac0af05a92e360d49272821f0bc417a819f021e05ea5c5cb8b183e1efc60e4b8b8f961f146284b8798aa30843eb8c52970751b40634b818826166498f4b7f96da19e25bac6350482196a5b9c017003e01925b8c24d18212dbe39684a896db1e143ca90269117175c8ad485d8c6a08fc44545738ae647e20aac3812032055442e889696d70e340bf4b6986860db25b2c51124dd149e319852696c303c427d4b5f888e161c27f890e96bb3f64897817e96ab1e743544b538ebe0cea5a8c0871d252d3e24783fc969b0c9c1024b478822431a5a1cb43172a1f445be4b438f961f8c5c0443b887643e488f4b418e9a33aa59fcd8702f5217e20d946310bd2cee223903b09052ce62f7825512392cde10a840f1acd2cd622b84b90b1a159206cc0d902012cce45688d10d8e120a597c3c1101d149e22d86b50a4e440a596c6410db64c82593c74d1647435c4584b21a49a01ea58fc7850e1d2c767d483fc9637026ca384b038c8216dc2df8af588e21b64815404b9f2a012c15d934304352ae655c829d05362d6255ccb2f053e2c8a552c32b1fe92a86195880919152a6e1cb92d094071c6c16948438e4e4a8a394c51b0aed0ba618c8843113e0ba407a42e58e520c9417240e981d2333a4f9c0d90099272e3938fae933f46f47f68678931b108420d8585093214ca465c45d08b637a244cc3cb20c1224e29f84a88ee3179485a466391a25002165c3b10cc635746ba80e50c6a193412082ca8cc7198c1d84715997643cc661470b834a01ea2adc55b052737343858293047e3592385c55b0cc6357414982411b991c0e0728dc68cc7091c46545e1807a4a0a2e3cbd318121f143eb87dd1a61170e3df87c318e515f62f78a888abb0d9c0dc43b191a636cc072864d07610a4e2ad8dcd052615744698d750c6a0b2e38586f91ad6177c2079095006200cc6a78d5d04460b2a2aec05d07610a4e14991c28ab71934267c0e51ae90fe63078ad4876303bc6d64385880e120a149cef11ad50a261298d92846b15d41cd80e70f6e1c14266417d870a034c44440b18d4e1ed202dccf919210136058805b06ae0d6419182c7009a0ebc07d8fc502fa152c11a917920b508d62a58733095e0f6c289848b0a9a10b4888417d809a03ec25582c706460d141ab804d03420ebc07d805b1f8a07740f3925901620efc1e1835502fa0a2492d8359052608d47238e4f0b360eac6f9849b0e9a2e0a1d5cb6b16ea134c5be4293858e0c8c1a28357009a06841d780fb00b63f140ee81e724b202c41df83c302fa0a2492d8be085131d1c927905b005a281c8c68d4a846b0c8c026835507860efc058835706b20b1c14e829107f239ec6c092f31cd643a42d286e9187d05f692d835706b21d54255897d13962634148817d1cf501361918b1b009902ee11f8e40809b01341d883c10162496402d873306aa0d5c1ac8323058e3f1458891cf01820a2405d823520b50a264be898d167a27cc4fb84e3140503061ee85e481770c8c02d8fc50176030401685c70e661792143c0851bb501361918b1b0099045608a8b1d05022c7a08ac28705222cda02cc3db084e1534258405780ba2dfc1e640559bde374c0428df8809b016c39985e5068a0d5402d832300b208141ab8fc5017603045888055016249641ac82c70dfa1c241ee87030b86171c026866305120e3c1d6829300ae01248f3857b1572152c08a8c9916790a4e1ab83590162152c92c802d12fa263480e8f470ab639d2144c2c72266416c10741158a960fe42ae8e7480b30c8c02d8fc501760b1c1ac83550e66496405880551622030402c828900ae0aec8a287331a2a17941a283ad06ae017408a83590a960d5416386fd0e063424a1687b5085a25f480e8679052628ac4fb4289875a3f141638289060e2ffa144c4cf226501661e682ff0716347c02c8057009207f67dc862480b30bfc144405580b61ccc1aa83590646078c92d81fd01760154a4a85e280ab015402c842d084e00b42e385e485130c0c5818bf9005907f615a83cd05fe08a2058c0b1035a2d7c02d835706b20eac14481fc82d714740b543ab835a0c8c1d58100899f1d1431243ab86aa0d641ab805b035a2d7c16f83ab016216fa1d5cc0524aa178a149cb271712048c70382411c290a262df85bd0cce34fa141cc0524a908161c582ad079907f60d6805b0646040416f85e2816307f42f084cf016214c438a87f907821ef40d68b5f24b20d541a282050caa0a0c14982891792188c64b428987561c4c68882892306341c4498d3b1276267c63643ab87560e0c688862317d90a4e0918e1c85070a4c1418be917da2f245de87131a764a5c3408be4840b2ecc3118c3283fb) (ReplayFast.packedGroup 6 0xf647ab85f69f070f741ec8ad11f9a27527abc3dd07b23f3434b89df13c21efc4f149a987ba0f644d485fb05e61d62558c9e10f8a278a4d4c7410ab62db413682a315be26a457087c511b629b24d4c26d15be21445bf801f085e2ac45368aa50de626a47ab4ab185460f6c1ec87dd157e2fc49448959153a13545588f6d8ad61312748cadd0c2a2b42428cb7f05463a441518dbb04da2dfc1ee8017003e0f6456d8fcd0bf60bec17982ff1b8e18644288a71079a2db469f81ad00c109b61518b7f04da3a4636986d11dfd18360f0822884db0a8c1368f6d0c1a1d345724dbb887210bc67a8dba9a1b34347488ae48c1b371c6d6832b14e218344e34f6d84da10e4213922f04da2144301860115c921461ce8b7f05463ce44284dad865e371a428c3db15ca347c56a86d31a4a19c46d68db110a13ce63a682a29d9b1d0c3b190268c2729d43018a6a84db09b41ec8613082a0fe2519cecd1466280e1878a029d9b2b5c3028a8e9b8b281430189fa983b10e42178c49064e081435643f9983a0fe45434c1d8c0a3712309cfa104da0f6430986071d99184e00b801f13aa180c91f89de84db2dfc151801f085e19a4332826d1dde184c4f089df0f7e278c37492990d3a3e52309c3d9082a184a5a6c0ad1d61184e3088613151909b61368f3925b219943348b7f003e10bc7ab869d1c820a8c00f842f183a2bbc5028af323820a543e1807b14ea2b1c0d28b4c983b0a8c00f842f044a3db45048af723820a543e4807b14f22b2c0d28c1c9edb0a8c00f842f0f7e1f5c3ea8acf14fa47043858c1c84db0f742f2873325da2dfc79c86650cd217ac136869d16fe007c2178f579f2a4a62136c439003e10bc356900303fe428c136832706d60d0c9728dce9e9f2a3454787bf15213ce65bf86e89e5730cc5094f2387b23c1c2f78efc9e3b363c4f04eef87ba00ac00b91930e4a1792766c613082a2a1a6e2c603151936ee1ec83dd0bee36ec6e285ef0d722b6a756c02b002e0b32752d2d903d13a761158a289d272b743e38ae09d2318444ed4dc78872109c7f98ff50e4a19ca6d9c2ef2871359620a8a8a96ff0a8c21c842f16fe35946e286db19e935961ec8dbb0e861d041848745086e10bc01485ef15ba2b843df87cb0f3e2b7c5368dc1077e0d2c1af931d1f912dfe00f842f16fe1abc36d8d651b660aac7ca8e911b8d359e6b38ade9b8f0f647288e5b1b8e3772748c3d91d2136ce00b801f210236ca748ce510812394a6d9c24b0872109c5bf855b16da19ec1ee85e50e4a0f6436d85f7082a36ca6f6ca0513fa18444de4dc7a1a218ec12e85ef18a136ce4e48a8d0c222a226c7c9c70fae277a6b3cadd0fae29b26b2c3d9082a007c7af4d5d94c22a343eb8a8e96ff09ec1658b7e9aaf3d740304d498ec6349268fcd1f15d22b943eb8a70854b007c21782a51f2934fe69f8ac715961f4c5614d41931e261c3e9898a9a7f34fc57487df15dd34fe3ec87d515c934f63b18d2515d61f2c5724d3b941628043e38a048b47168c5344d259a4a1f3c3f08af29a6b1f1c5174d2594fa1f1c53a4d1f9a3e29e43e98a749a3f1f843ed8aee9a3b1f84563485190a21d8c9044d15864e307226bcd1509d6135c55a4d15951a13645404d11884e0f741ed8787256d343e21b842f249e1602686c6090c1a277a684c2030bfd0a8e1518d079ce634166818deb00ba393c0448e2c9a0702147164cef8a8202fc2554ced95a627543118ad49613251c4b780a913d10a8e72e83d91ce611146778ced1c9e005c00f9323044638fc9b482a3178e3a12151cced1c9e39cc1ec8e69115222d45848e870db60a8a584c5e116110a8e6768e4f05462c2602e8dea854722a445a83d91cd236447398cef19da0b2c7278439002e007c21785e10aa23a1c2f586a726462c241514b7f8872109c1258b7e99f31cd425742a38546214267bc03d0806519a679c0871bd533be1ec840d080e3c72676cced1cb9213e427837e99db005c1ec801f264639cc108801f085e111420780871b22363c6f5807b1b0e05849c38cef1c7d337654b84ef1545333e00b801f248113be1ed83d909de13644a891e71525333639585de998b005c1ed802901f6410a2acc55913213286239806d0a36490a64fc02d18aa44440e34c99809201142644c9785ea4032598ce6b1c4a2cc4044805d1c8d325684391ba9927383c6fc81251cd5323e0378517185532362828125234932262d78fb6990704cc0af918c98ff03249e780c4859b4b648c9409f859a027c9044c7788b2505263ac459291d31ce3688e4e98df112c8ca4c5397c23ee43514c4b8a324822622c51b241131066258c53188a1f1c6204c6d9e0e094c7524c538f9a1f7c6294c4b9896313c3e48c3e98d31d342d48cda98ab0f748f945c98bf617f42e487b108e21aa2628c4611f792f0e1968bc297332e647234c4d815a2faa624c327056a406a603c27f061e3d247e58c0698871c942ef4c358e6251ba619ca2d0fae28a2618d35b004e465a191c225006e01a47b3832303d1230e8f888c2985f0ca41c58a9b0616037c2c04c23904603d2610d01f05cd307e069837b111130761c582a90799305e0739238982b116c94a4c098e3e0b4a1d4c28b06f20ea2603c3790745300e96c867497ff14442a6412ba4d204ac42b889697db43fc1fe4155820a05525f5c31324ed)))) (q (q (ReplayFast.packedGroup 6 0x271c0e781cd13c12b2e32b81cf13c327bc1b08a30932b2654151826d0ee602c468f8a750f7e29f47df8a6d0c223c7411186ea932b09b41ee8c430056005c7d0912884ef09dc151826d1cb21de472a494787b60f647b64509802e007c91f42778a6e02c413682a30056005c284827706ca0d9c4a381f10e563f4469e879a928f09b41b382a3003e10bc6a08a050fc61f2c3f089f9141628047ac918522fe2654040872d13ce27d427489470352470a13bc5090a6e02c4151827712162b2c12389e105363902565caef07ba0f640f08fcd15ae180c6b3490b84da28244858223017526de1cc869d21e9242e13683dd0056005c86b81ec84ef09b413b85b99a82282213bc2a315de1f2c57b901d159602c468f801f085e0a9415885b907321a740ff873900f609da2dcc2a30162347c15282b115de1f2c57b901d1596007c2178c330b72067c7ca89b705163f2a2dcc9e9238626dc2b785b8854b0a8c57787cb15ee407456580b11a3e09b44858961035227a41528c33238626dc1cd80db0ade05fa152c2a7054927a600f842f00f63e5434e8738921703b432ec017003e0182284c5370a1219741b088e91f42242a4c7c0ad07da3aea485ca4504da1c7c56b89e1039e2fc41ed890b121b1c9c254490b92c2005c0148aa717062d3238fc3dd0e3d23a613683dd188600ac00b92628cbb00ac00b865d1d5a24840f8471f8e4a179a32ec509141209b46a045098a6e09b4151802b002e1c8c3cd876706ca0d9c474890d03e2142432e8d4113f519761b283670056005c391890d03e219746a089e88cbb1f3c1b283670056005c391890d03e20c3c38f8e591a8228044f59073137a18ac77982d3089e18d443e865d1122242c8c18f852361142629b826d06ca0d9c01580170e4624340f8879b0ec6282c523850915b2194c5f2490d87ba177a284c72304da1e6c3b1853706ce282c01580170a1123a6391826d0f3600ac1b387630546005c3f287d1141614265758e5920e6464c2844537816209b4151897b229e46344c585370fba1f444c789910e461d8c3cd4537a31a262c29b892112e914de4c2918d1316453c058897b04da0a8c21c8427002e0f6c2178029059e473c4a080c523a6263c39184b10f3646144bf90310ece264405683690f9e3afc75e8eab0476113c282853711d218d448651d3859e46344c5914f016225ec13682a307ba0f6c3b987c513220db472c8fc10ef21c9c75e80ad12fd473e8c68bf113154636058897b0546007c21787d70fc61f2c3f0898f130a26444c3917f1eb202044b9918d12cd470e0c680731bad46360398ddca29f02c44bd82a307ba0f6c8a7918d13161f2c4c891958e86456a8c6c0b112f6453c8b5c3dd07b61d048adc55b0f0d453e1518437084e005c1ed8029131e153c3eb898b108624843939145818a12ba87ccae515d61efc57450f38f922b9202cc4370e4e01626cdcd9b0f0d02ee05d8e589a7f0a8c00b8029018a03340d688431a7d43be21c842f216b0e2ca1f4dbb802e007c0314d0f9a1e16f25f2c1d11de91b9e32889fa8c3b28143e98a00854b1a7437340b184da02c472c88db0056005c15282b3056a43bc0f68509140a26f430e89fa854b09b437580b184da0a8c21b83dd07b600a46dd82a501620d2c1af811b17ca28044c38d6b1cb2382c3c380bb1caa0efc0918e1e816309b415190f308720a9446d826d05460f7400f842f07b22ba457290f9216a1efc2ef90ef00f62bac3798fcd1fee0e3c05850b58546236c69f82a504da0f745748ae521f21efc2ef8aeb0de642d2899c56f136943e687c8a009fd328046a0c5091cb12f9613690f305450a9646d826d054610dc1ee801700520d541ad834706ba046c69f8d4117ca028c06280cd065206b47d282a51e120abc30c42a5854634fc51f8ae915ca295c56987bf062a4094575887d071e22441e68b53054a3fa44d74be597ca0efc3859298a1f32ba456986571cb13efe1ee83d91f7d43ce36286d11e3d187e4f08a8f0c3e2b5a676cad30cae2ba230cc61919d943be1ee802b002e178c86bc5df05c207a285ac56f1631425e84b90b5159e1efc56550b58f921f5457b509795de2bcc3e18ac68e17007c217870aa12b0ca4033508789d22a7a824caa3153e1f1c5545043842240ee00b801f07b24c8a815c3dd07b21a647a8462b8c56072c0e68a3aa05340a457b87d1159540a63ee87c5159d407e1ca8fe4a03b1f743f18aee90a3214457787e315952ab62698aaca037224c54f501980e2055a449c72d1125403657987c515dd400e15188510fae1f1439c8af298db31b412e82551d2d3f4e509829f14493f2e0398e969f27276c3e38f57a4ea277a777d2d91ddd2dfe2698a6293531f5453448518fae1f74563462792ba1f5c4a7426d96fe09b442889a90c4e19b43328f5707ba00ac00b83d915ba2b5450285f71f9a1a644ef81ed1452073413e8eec9eaf2144313855b04da2dfc7c9861d1eae1d0c5b64fbf8d2e17da7abc6650cda156c1518fbd0f963e8c7ab89d71f7e2c943744fbf864e00ac00b835903e2428a7dec3dd07b22b847e689e29f470f741ec8a6d1f9a271a7c9c6650ab62b447abc74516d9189e42883d907ba09b44d48f570c4e17dc34c85fb042200ac00b801f1689189e1ec8add0c4e10545444f579352214413682a31eae1d3456e4f5787ba) (ReplayFast.packedGroup 6 0x150c30f836312160b1c3978ecc8c3f0a8c2a180b107b2347c7df8d670c1e184e20a8d5c8c23150c01481cd023e10dc152811b016209b415183dd14ea184468f8a791cb23efc3ba87790faa359c5348ead13420e6c2b787b70de6177c3094611816229d42a1855b1d9a1cbc5e4436386c62f222a1c029039a047c21b82a5023602c4151854314ea29f43df8a790c22187c62185288c3f02c42a18611146229d41518a7d0f7e29e44d481cd023e005c014853f019a263a308c2a30162150c53a8a7d0f7e29e41b18d488a870a8c6d485430f96156c30883dd07b61e1c8ef874515b2180c57046118c22310c48546118052073408f8437054a046c1b185288a870a8c6d480b1135200a40e6811f086e0a9408d826d0ab614dc13b85430a5109de1ed8b6f04ed14de0e6811f07ba005c1ed80290c2214fc3c38a41019a2a8c0578d9c854b073408f80b104da0a8c00b80290ed634944d482a51b521d9c1a78c01019a242c5518a4115ca02bc30f8536854b0a8c058876b135234940e6811f04da005c0148a7514e229f43df8a790ece0d3c6008a31019a298c4c780af1fe20d444f08a6b054a27ba4d4cb4d206d1dae05882a307ba0f6c7e089b51d761dac4288a75135229e23b5c1cd023e10dc213801700520d3c39680cd0a9214a4957876a9d77073408f8ea5203d3ab6524811f086e109c1ed810506763b2c44b836d0a9e215c0968185123e253a755c3dd07b60b8c7e04ea5886e00a408d9133022d36a680687d70f962bda6cdc11f086e109c1ed85291b1f33e42a74d498052073408f8437069e046c308852886c709b405882a306c60b7c6a48d410f9627ba6a4c2c70e5e3b341b182df1a82282a5e4c1cd023e02c4151801700520f645e480cd018a1cb48038c430a7e35245a68d6b8e861d8c2ad90269a93299426c8a689887073408f801700520334619c72d07b612a25e4c0b1121628c44c784ab14c613a4269894f249e29924c7c2a3016207342ad898f14fa1f24534853f14c602bc30f498f8e86263a485c2a307b61f2c485872d095d242e0e6890b1bea195c557c76b039a047c21b80290a52046c95789b4921707341ee83db0c3e465432bcaa9015e291a30fc3dd07b636746cd4611858e0f741ed8d6d0f0d150e1b182df0a8509de08f80170052033413b4537954609b40e6811f0056005c014879b1fe21cbc56a8a41019a02bc13b835103e22814152c1d11d6109de08f84370052046c29441ef823e10dc213801700522d3456387430ec6156c813872d0e5e15240668aa3148214b40578ebc839b195c30f82a50392073413b8537016209b415183dd03de177c379872b1a3e18445208aef201a0c3c5018fbf224a220c6b38c3310d2242c78e81e1140a08ac52d839502760d0a485c1fb050a0862308c26d0546187c05881ef07ba177c3958d1f039a0a943eb87cb12162bdc0f08fbf1e3a18446b341ef8cae0a94015801703e214dc1b382a5002e195c01581ef0c3e07c4058826d0546347c15886ea8caf0a9429b826d0056005c32b912907ba4af232bc26d0546187c29b81cd06ca396415281e303be242c3eb8ad50cae2812474c3dd18851c7e55787e50f9e2b3a30fc8e9054916e601580171d4a07c2152c2770a6e0a942dc814305c916e615281cd0a6e09b4151861f0fae0d941b085b88c3f0a9429b826d06c2150e6a08a04854b02c413682a30e3e187c2a18d1f1cb20a945778a410cae28145e48d8f039e38c2152c61f0e3e173c2a1853704ee0a8c0e688510a821cdc0588d1f04da0f741ed87d70f962bdc7e0836b17920a9268ecd3d1a3a2b0a69ec7e50fc62b922a1c2a3039a187c29b82770a862d345f2c74307ba0f6c8ad4b4d969a2b3c3e58ac6969b1f8c3e88af2939f274c3f189de8c3f273c30f4aaf95d61f4456149cf8e8209dc1ee83db0f0e0bbc7f9498f87ba0f6c3c3461f8e3e173c4c793ad1f42187a4c7d043131d26561088b72931f073415187dd04ee14dc7d089d3156215049d68947139a272426889ce8e3f073413b853704da0a8c1ee801700520f645a6899517ca1c7c56b8a3b13aa1f743e28abd15b23f342a093ad128e2b445f88a99150e2abc4ab80cb131d2f962f18ad70fae2b525a6c3dd0a8645ac9ca8acb957a1f8c56a4995932a4eb45438211002e007c840499584da178a0e6c26d132a178c13b853701620a8c1ee83db14d607342ad8acb14f2150c5348b4d138e41cc53a87c914fa1d0c3c34b4d816229ac5658a7904da39642ad899504ee14dc1ee83db06ce2d343c3862b1b512b2e13681cd1cb2265429b80b10cae27bc5f28acb138d2f964ca826d17930ac41274acb9cb22b2c71841cd932a09dc29b80b104da0a8c5388bc914f2347c3288ef51f4207325e4c3dd07b6150c53487cd14fa1d0c6b58786932b14dc0158995002e44a40588a6b04da39645a689e11f4229d25a6c36506c229e432b89ee93c329ac1ee802b002e0f640f78fcd0c0629b24cac26d132a091c37580b104da3c2453849958a6e09dc09d80b104da0f744ca89e105c2177a4f0ca79054600ac00b836b03d24b6453a87bf203e29f24cac3dd23bd09de29b80b104da0a8c015801704ee265453c836506ce27840f481f10e563f4496c879b1a9229c24f0c0b1132a29e413683671a8227ba4cac0b104da0a8c4ca85e314d62f243bc8e58839b)) (q (ReplayFast.packedGroup 6 0x95c3df8a750f3a0a9487c9097063e0554102834505461efc52d8a2906aa08ac502415585461efc0c181a5035a06ac4d9895d1316034c0aa834514b505563ad83db07b205542a98561098a2ad2176c3db123d095e151826d0f3a0f641768aa715de005c00f93ad1e9e095c0314325882a2a3a176c2a304da1e741ec84151e9e09b42738aee854b1f1c3e08aee84db236c3ce80c301620a8c53c861f0f82062c5388a6301a207ee9d68a6b07be2982061c39d199e030c9d68aef054635741ec81fb09ce2a9c12bd00709ba2ada0fdcaef0546357427889608317005c1ed802910861c9c645818b064a45120f7ca9115b20f7c55440d183de3bba061c0c301a23e84061850901a107be33488e883170f6c2a0890c8313287c1ef8a16825726ac1ef89a482070f741ec8a891f9a2722068c2a30fae0e7400f842f1316347c6d480d11366040c52d876d224a02041ce8f2b1b520e543b683430266470a081c0d1054636a41ce8d1f0fae040c313812b062e0c3c78e8a4106c228144db822b1e5504ae151818b058a0e744d98d1f031204ac50282a7003e10bc0c8c07b04e504ae1518da910a2499c2b58ab501ae0e741ec83dd1ea6359c095837b1a3e26dc78e81f9051e206c450818d0741062642881a913660e7400f842f0311062e42881a9136636a41ce8d1f003e10bc34e81899e5602048e14103858a0e7415187d710a236a409580d113660dec68f831901a6040c40d815782ae1a5c34e8d6703f63caa0abc1f50546347c1ee83d90bfe359c0fd81f91e563c741cc90f482570a8c68f83dd07b21cf439f8d67156a1a5c2ff856b05fe1ee2081c2a30fae03444d980d303160c641bd8da9073a347c42d88a1074209ec081869d24ce09cc2a9901882070e741458f2a81a30a8c6d48851073a347c3eb83d90736067c80191330ade08d48bd869d14b62ad46b38d191e56315c16281fb01a2257418c80d510362254934810313d205e2068c2a3073a347c4288da90ade0e6c06d89e902fd030e15187d7073a005c014811f01a2028c1768d1f10a236a406180c512ba43b40638eab0322296c1bb812b13660e6c2b7917b03dd04ae1ed81050256149425440c3823e0a8c17688511b523a941ce8d1f01461f5c1ec826d136606241b1837b0186401c52082a5156a0b0c187927714b61cfc06b887d10fe1db44da888910b2227c892855302ae0e8412b8f2a86c70624051811f002e00a40668aa31d5614c452d8377020a04aa176c11f002e00a4176884312420332176c11f002e00a489b41ef9ace07bc39e811f054621446d48ea5073a347c05187d707ba0f6c29284a71f82296c1628377054a030c4ae8319032204ac08289b32006230434e8ab51e5603540fd8c2305d90a96051811f002e00a452080c5061e49dc43e889116a626cc136c39b03462e720f7c73d054636a4428839d1a3e1f5c1ed84a91f3a1cd48be912514822ad479582c3061e49dc1bc81fb10fa222406b89b307364a1a068c11f05461f5c1ce80b1086e109c1ec81ef199e03442a78aa30a623b04202861281a30a8c3eb84ab01a20a9452040d1823e0a8c4288da91d4a0e7468f87d707ba0f6c1ec82c3061e49dc43e83630c4e401c55a84af0e7e1bcc398912515aa3cac1bc826d1e3a3f341968d6701a207ec4444363861e49dc442882305461f5c4288da907b60644257917d156a035407a41ef83de248415187d701620a941b1849f15450d8e1ed873509610a9608f8437084e0f6c6c741ef823e0a8c3eb839d016210dc21383dd07b60f640f7854d0a9e0d8c68f8da914823a94161830f0152189c8038ab5095e1cfc3798731224a2b54795837904da3c747e6832d1ace07ec068888910fa175c50140d181a2035c08081a3136509b61bc873f061e0b0c0e781f7050a280c43e887f1112227c06880d7074226cc0c1839b173507be15181ef095609b213bca39015e2a5a136cbf1039907be3eb8a41015e12ac55141cd97ce28d4054895082532a7c0578a3e81630a8c13681cd023e07bc15282770a6e150c1b18e5901622bdc3bc8ebd0956195a058c26d03de0a8c2a180b111d2073408f853706c609dc3e28a4515ae0c3c3b58961032202a4812888510ae14a408181288ed709b40f782a3054a150c05888e915ae09dc5228537039a00ac00b833110862a9c7d09441015e2ac40e78eb08163073408f81ef0a8614dc1b18277016209b41518a79146239643bc8ebd015202bc4a7884314c5187e8148a7d14f21f0c53446118e3e29f43e68a708a87150c0f78741039a047c21b842707ba0f6ca1482ef0f0d150e0f787230a6e073408f826d0872109c217879b206214a229bc27703de073408f80170052033442180c4854b0a940f781cd023e09b421b84270e461d8c766879b05de50a2152c1ef039a047c21b8427002e00a413b85371086153c06682a48a6f073408f81ef04ee005c01480c5054a0d8e21b842707b6153c39384ae854b2abc0e64277924207be0e6811f016209b4151843700520a9408d85430c220d8c52d82c506ee07bc68f885115de39647df87791ace1cf413b8d9b014627a40c9812b020a26cc1cd87390ade47540c0869d0c4e0344795831903f60a2c7444277823e0db20f7c611039a0a941b18a5b0a8600a408f843702360a8c0f78f59136604146d18ecd0a6e1cbc13b43638c22) (q (ReplayFast.packedGroup 6 0x175c4ac8a9d147a02b475a460580b21ef44ab8a9914d628ec38c85ff832e0c642ff45b98ac240ec21c84270b722b94297867315a617442eb82231c7514be21c842707ba030439281e10a5d16e61ec83dd20763f3456d860f0c062a2c56982230c0915861ec83dd20763f34111856115b616e4572860f0c062a2c569860580be17944ad8731210d16e61ec83dd20763f342b08adb15d2088c05887bd04f6005c01480c115a6181438b8a8b00be27744ad8a9f0b720abc5c18a7105ca065c18c8a3f0bff02b461045b98872109c3398fe88ae7179439884e91539158681d83d907ba3f3411182110a6e4eb4298454389022afa29bc60b0c42185c56e80c11f0514c654486090c022a340608a868a5f19e42ef452b8a5628243738a008a5733b432a865315ad13c606d8b6a89df1a0c57044ed8ca23cfa060c72501810b0e17e82c289cf0e6493f44e18b06184226ac7f513d112b627184ee87f72e84688438382822ee21c0c44717010dee2078bc685ab1c8416a43618dba22621adc24b24ad0d562d68b64868f1d0c295433b80920fea136c7cf04d9062e206818a825b03c4096432b8656262218fc48d0ae509d61c7827480b31dcc02c431d858e35ba18ac12524310c4e120909c8623112c84742ed806222ea130c44904c10b1622591a285870bd4a0642a588561d9213bc45122dd09b635790e684af048c8e24235824646ca0fbc12721f507d6207868a8357104ca35418b888a50620c3c44d269d0616226935882fb1034327412d806243f2069c3dd07b23f32054ca51025a27e202cd3ad01a602a402c80d70546005c00f817d030a0e3c0c383cd064e42520c3c0d302fa061c5728a8d015202c41518439084e0f644ca89df055e187433c865509d9061e0be82a30fa62a2c05883d91edd061657987d315d505f606980a900b2035c151843707b610bc1ec8b73064e0ad46248c97079a2bcc7a7838d25f6133426e8aba82af18ac4ea89c103a226f2096c22b1439034e46d80a9999e0a8c061805914ea1f5453485bd01860a8c53a87d514d2035c53e856b14ca034c52480a902ad034e0618a750546347c06b8a7d07ba0f6c7e091310d2e359c30184d314d61cc453140a98186035c53e82a314ea1f54534856b14ca15bc0548cef16fd02a619a80c3134229d44bd81870259016606180a900b2034c5348bf1129e4a242728a6281a7016406180a90316035c53e894714ca2fc453184d5129d01660548437084e005c014832b00b2062c0d581ad0a9e031c0be943901a505f6213818b086e153c06b8921155226445238531015e37ea069c3af035600a40c581ad086e069408b832b0e82007c4a380eb061607d47f2817d1242034a0bec18b129a292c26a8a4c81a700a400b80c7086e045c069899d129625d451a810501562fa2069c2c50052005c0638185039a37ec2988951134a2a4c18980d317d60e040be4185858a25fc4b3894113020e0418980d3189a05f639f8f6280b301647ff80a880b30efc05480590546061421c84270cf205f446e418593f21f645004059815210dc213835b06aa153469f8059065602c41518aa51b8e1c940c287d9130e04a456992ab0ba23b0a0c2cac3130a09dc55e92ab0ca23b0a0bec9210b7102a679c80a882af13844a7412d81862684524875f12f60cec0828895112e220442b812d0a4a14c45318157129e0bb451884ab062a028c93b415787020b1406b80c314fa0a8c68f81570639055608280731ba902a606b80c30872109c53a8af3015205541aa8a05068a296c0be8ae50cf2195414c8e4a82fb007c1158a290d3a12b4933415581860efc53a40a9818629d41df80c314ea29040be871b02aa06144ae831317d6401416980a301522a8c0e4898b0872109c1ed835b0282281425888dd0e6219ea0c2cac7018629d406b8af3086e109c01481a1034e26cc08b898b0a9a14bc0c28a5b020a38420c2c38f1fc905560618a7501ae2bcc1c78437005221f4448815512ba06840d389b3022e262c5a98fe514b5055606b8af307b2055406980d5136608d455a4155910a208c5208313030603d405180ad01522a8c4c581410955035e06182a30f3a09b484b82a521f2095c3df8a7502aa290406b817d830606940d681ab136625744c580d3062602a493b8c231109035e15187bf148206140be80d6830b1c6c13d82b3055a0ad45028a2913be07dc18881cb05a6220c434821882fb0e24520802b002e00a41e6834706920c9c1948a051316277c0f4895d018a072c0548df081af0a8c3df8a410eb61cec21b83dd003e10bc01483d914b60e0c18f836106b6262c08d80d713be0c9c7e68c1d040a0f3456e8a29071a1a244d98081020a3b241298e8c81af325c38d82c307b20c442738a2903ee05f41e6838d13660cec08288951c0a220440d818505aa035c4ae8aa3200e2ad20bec2c305e20ca44ae80a924ee21f40be837b1111139e18882c3071640ac1028add065207e44ae80a924ee21f4448888906760dee06a89b3156a15b40bd436185461efc52d831f192e29041c1871b05861d6c39d83db07b228141bd8a29071640ac1028add05e60c34193832906c209c44ef895d10fa19fc0fc89370f4622242a980d5099a2ad21bdc2a30f7e0de650283638456296a1b0c30d064e0b4c0e589de863f0acc1568e9d1409055613680c30546) (ReplayFast.packedGroup 6 0x10e43548aeb159e1344517411d8186035c081842f08721aa41f680c1084e203c08e8673072a15f45758ae1145e2b6414686018d0617fa2bec42f003e3e542be8a251442287c1e186810ca23aa478c80831dd515f62be8adb15a20a3434285ff8ca23c622bec3cf09bf2b9426bc60315a50f3e300860915a90e565748adf070f180456b411d820610bc21c80c30d520fb408e8ae915be065e3048aee823b030c08180c10f7a10bc21c86a907da17fc21784390d520fb408e8adb15ca2bac389875b0d120e1c49d88f30ef619347268281202e280208ec3ed051a137c1468ae10d0a3932061c197071e030c26b87f10b061eb43d58395005210dc1cd811d085e007c7ca8103018213742be83cf142628945168a291332283c0c686c711490f3e1ec88a707da00a421b811d079e31b4222860500e63a7c7508e991d1618ec200814b0a16243c34186b515be29b456e88a514a918161f689af135a18244d9457d89ba10bc00f8f951d8a3c4c74d8f11029e150c4cc44d7832e0e3c06187ab07da040c06093ad09ba11f426b8f12832f040c21c83dd085e0f642b9819688fb15f4561847d151515f623f848115050c960418e22832f0fb4081832500b2065c3fc87f30afa17fe5128a290c1228822bec3ed00b210bc00f8f950182139429b857d0bfe021c04283c31c3917fe08180c115b610bc00f8f9507b209542f78e988afb10bc00f8f950a87097412a8e9a8a6f39c42758ea101120f0c6eb44eb810e3932272c42f003e3e54060828d09a22afc26fc6831c99134614684811e26097474d43ed87ba0f646844197885e007c7ca810301820f6426e84d109be065c2728dd71d9e01cc4d084eb1daa0fb425c8a6489d729c42b78ed1090229a2272c0c107b2150c27293ad14c1065e26f810309ba1344060842f003e3e541ec857d032e13ac272c537010a13920cbc57d032e10bc00f8f95087217fc74d80d30d4e097478945ff885e007c7ca8439010a034c3538ea10bfe017c5458683151117fe4ad868312b115f6217801f1f2a10e41ee83d91bae097476c85739f9a1a9a2a1cecf09d73a640428f0a89bf040c26e84d1085e007c7ca80c107b2284c2758ecf031a066c26f89990ade2872275c103144a137406093ad142a11fc272c4031dfd137e0cb818d12924b344cc44dd9fa60a2c1468a7089a3040c1928059085e007c7ca80c107b60f6426e84df0b0616c42d984c509ca4a642008ddb1c9246dc94f84ff09a113961ec8e4289bf0304081842f003e3e5419284dd08720f6406986a71c86040c02c881701a613940608439084e14bc33984de89cb150c56d44df8bde3c8c78c86c72721137621c842f07b23c2c74d80d30d4e3c4c12e85ef1441135e1ec8f0b1dfe104420a857c89a32864039902e864b040c0608ae9064a28b4574828d087210bc06986a709a22b7a192c3d908fe0c92268c6831e25040e9d68103151e135c55b84df09ba13444b08aef24962a9a26bc017003e493c03144ad99ba12b427484e5158d12b64aa84ad12b90fe60ff91fa87db0f6c1ec80e70999040e1ec841502050cb600f842f0e0e06040ff8f948207135c1f6879d00b20f741ec8fcd0422030400b801f02060bdc18387410452204403183f903c607845b181a906e506465908f948207156c1f682110182007c21784eb02060cb433f8689142a36ec5e18190865b005c00f806307da135c06083dd07b23f342758a6106fa01643de9181127621fc3ce8439085e0cb42b985ff0d5a39322ffc93d1f9e01643de855b1786268c0c682e68ae708440818295051627c450a90a3039207840ef8a3289d7102c20883d908263c6a26bd3ad002e007c06080630ab610bc26b8ff700f606845b18bc289af4eb400f80c107da1e741ee83d91f9a084421c842f1f2a1ab437292990822193402c88070eb61ef40818a8d142a1c4c1c3912d12750fe61fc8f831512186c56e43878d120e1a1f6c05907b20fb4403880b0fee2bcc567841509d62a421f6c57307b2084426b8fbd082a030400b801f07b22a44031924f08222aec1f68efd1d46021c78d44d787b210547f780590fea1fbc1ee83d91f9a030400b801f00c6135c2ff8add09d62afa2ffc5ff14ea13ac53445ff8c1e2b1c514847d051616e62088efe89af0f645468a8309c629fc80384d68ae7156c060801f085e3e540ff93ad09ce10bc00f807b1f2a005c54880631b7e2f0a0ccc573032e06645344573929e066c4aa4561a24209ca29bce9708023a6a298d1211f29030681d82230181030e061805914f1035e02c80d715ed030681d853105620ad41ec93ad018214dc2f186df054602c47b78d5c8a6f10e42138536818310e421380c10a6f19ec1ec90c3150e27ec7b78d408a6340ec10883dd07b23f342dc8561044614dc298805f0bfe3a4456e857312b117fe13d8439084e0f74304860115de257456a80590bc617943de86790e221cc439982af154629042ff8a748ac340ec1118439084e40ec29786730b7215841ec83dd1f9a007c217860b0a5618141548f950d4e3a0c8528de704ba287a302d03b0a5e15842dc8439084e19cc305852b002e0f641ee8fcd042214dc298805f13ba09ec01490a515ae255c5358605032e0b9453d8e288c170f641ee8fcd042214dc298805f13ba09ec157801700522e0c172860b0c0a2b5a305c6010ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d4108843707ba00ac1ed834b06ba046c0f48157039606b415a86f70ab635843c3432d87ba0f6c6ca8d970f0d0ad613a829d03960ca44c3897712de081411589728397084432e4157842200ac00b81e907ba055c39585e70cca28fc0e58a00855f1e1c37b40d387ba0f6c06986190e8a030c3958fc6855313a44b184d3249e2aea14ec30704ea0a7435782cb042201641548ecd0e561862154c30704ea1abc10882a901870f741ec80c30bed0aa635780d284eb10e41ee842f07b213443de84dd056a09d415782a90ae50abe877832700b210dc00f8029079a0d7c1a5811b055e07fc7fb8dcf22c605841968b1901850abe217843907ba0f642b942758f7a016413a83ed06c60abc1fc852b09de1ef41b182af0e92016413a853706ba34ea29bc2811c990abe3a4805904ea0abc1548d3b069614ac1158a570f8e297a295cd3514490d8e02c84950a560abc1548561069614dc3a08363145114de15782a904f60b2c29b44ef8afa13bc575457d8d0a1a2456d45619fb6281229bc43707ba005c1ed802906b20efc1af8787019a046c37b89730a5f25dc115896e8a570fe402c835d06960c1c1bcc37914510c1e93a8058856b016426e9073056a0f741ec8fcd0ab613443de849507b6007c2958ecd060e307459283af03fe3fdc6e791630e1605840d08bde860f016426884dd056a0c9c3de802b002e14dc297835906ba0c1c0f882288a6f1994371452f89a213743de82b50ab601645b686e28a570164397872b0de241cc15a83dd07b23f342ad802b002e0d745b681f111ba137e6e289fc89bb01641ee83db09be278c3a187630a56274c2ad870f0e461372295c05909be278c1c784d10f7a1d0c1ee801707b6007c03081ad020616fc13d84e585961e1a26fc4d100b23e4c26887bd00b213944e984df13be1e7429581ad09d22512295c059002e007c01484ed00c22e341a58d0f071a036c67344ed8ab602c402c801f085e3e541568b6316da03ba26fc0b101a24eb426f89d489cb1f247ab44df87be272226ec4e313bd1366149878089a30a8c23ec3d907ba016440187ed018617dc3ff83cf070f1cac3c785de83c3136453241979e1617bc789411d80f23c12087c2e70326262a081c1ad1ed5035e0778e4081a734344eb8adb0c462b72061c439002e009400f842f00520f645f08bd30d45030606089db053629c2060c29d053e271a02cd03b018210e42178103018607fc06b8059023a0e1c1c5810f03c211f406987f3032d11f61ee83d9065711f47e6832a88fb0f741ec8ae5072b3f341ca410f81860e1c1c5811d021e193406b81ff0206030421c83dd085e0f64295852f08fa134457285df1f4a314c37886f9153e4e1c96384e901ba256a268c439085e0f6436486c70d62314c789447d8a5601641ee83d91ea61fe432683dd1f4a134432a847d13f913465618ae509c62a7a1c3c10f01ae0164061810307ba0f641c3852b0a5e203c7a984d10caa2b9456d84d78c1e3592268c9fd140211f63048a04870f047406181ff0206030421c842f03c2034c1fd86a30206030c06b810f09ca01643f88399070e19340ff80c1002e0fec13780ef275a11f46de922687f7007c217856086430e647ae411d8206043c32680c1049e178c295410f8186040c06b805909ae10e4213810f0ce614bc407839907ba205c1c3811d03fe03041ed801f04de373c81c856f0f4a0c84268836d1f820d0c39883fb02b616da268c3dd07b60b1c58243218ade08a40cf82f502f604ec2db410f89ae047426e832109a2043c1b944d18182093a087c10301ae016426b84dd065e203c40b83210182007c217836b09a215bc08744dd818607fc060811d0451135e08e80c303fe0304878411d818607fc08180c10872109c08e81e10cf2135c19384df160d135e2138103087204740f0867901ae016406181ff01820e1c583822509ad047608180d700b213741c38439084e19cc06181ff018210bc08e84e501a60cbc7e184d704dd139602c83dd07b2203c7a983ce870f1d043a1880e823b0f741ec8f5103fe09cc07784d71e4e3c7c08e832f070d0476361811c89bb10e408184270ce6030c0ff80c1064e137496384df81de370c26b44dd864e10e408184270ce6030c0ff80c1085e33d47fb84d79b9a007c217807b01de28347828edd1e3d134603d8b06879f0cac1c343958656135c56d438789be2b6a195c3cf1d21065e351827081af040c57483d907ba030c1ca8f5315be030406b8387053e29e40cb8327085e10e467a87f3065636b41518db321d21b3458343958186040c217843901ae07fc1ee83d90bf61a8a1c3c0c102062ba49d68a8f08fe16e208ec0ef1e423c1206bc0c307ba0f647a88adf02062ba406b852f032d035e06183dd07b23d4456f8103070e2ba2061c103087210bc06186a907da047429783950872040c213811d0a5e19cc21780c30d520fb406080d709ba13445758ae1145e180456c44d18206030c21784390d520fb408e852f01ae13742138673018213442728adb15a61a2478385d11e3113960608103085e10e406186a907da047429784270ce6035c26e84d10d0a3c643638f1289a328945108a1f0d0217fa06bc439084e19cc06b842f0d52007c7ca80c1101213442728a25143a288450f8681090213b2272c42f003e3e5406084e515b61a2429b44d1885e) (ReplayFast.packedGroup 6 0x556065855b00b21cbc76680a901560414094c2a3124226a2082c3dd07b21b743fd85df0bee2b1c55e8603157d032e055827b015201641ee83db059602ec15193fb0f0102ee0548059055e08140d040ab8152041415180ab27f601641ee83db0f1e1362055c10505460554055805907ba0f6c2ad87fb0fd20ab415a82c705aa032c502813d0f1e1e0409480bb1b6e36642518aa28197032c61984ac819702fc06542d5830601641a982d5052a0a2c5028a0b13d6279c3b081ff06360e941fd889d0cfe497a16ac37d06ee297a163c05901560d9408282b5054601643fd855b0056005c0f482a307ba0f6c3c7878111ba1d146f642b580b20d9c05542ad80b202ac1b38105054601641ee815725ba02a44f78105054602ac02c802b002e0d943c781f111b9041605580a900b200ac00b87bd020a26a43b183650342156c1b38ff11d9a07c415a82ad13dd0ad602c80a91352156c76682b50fc60ab450242b580b227e4156c79511b9068668e8a6914ea1f7c53841058f7a02ac05480590872109c391810520e64b6415787631ff21e6a082c0590e461ef400b801f020a01820aac1a102aa01643de82ad0152156c76689a900b241cc28442ad815201641568ecd055f138438f8a68855b0ec46748da71b920e7c2d1415582aa02a402c83dd07b60a8c3c782ad27f61362156c0590ab61fec15682ae839b0a5414f8a0082ab068402c8155054607346d382af87ba0f6c6ac878082ab1d240aa41cd80b202ac0548199017e1d2406541a180b21c8c0d081cd055b02a453a819b158d07360d080590e5a1c8c05480cb0331068602c87230e5a055c0d081cb895a032e66e924f0195068605482a31352016453a8ac71a7a45fc514828b0b363b4a0abc78b00b1032e2718aac815702ac05480cb033206e46d3805916c60f741ed8780815702a406581990372369c02c82a3015629a40ab81551d9a1c7c83989d3053638720abc0590e5a1c8c397815681570a8c05480cb0372066402c8017005202ac0e580c7039a1c8c39781a1135107363e880a90206369c02c8ecd055a2644554865703990ab621c842707ba0f6c21782c71d9a1c3c81886f7132102ae05480cb0372066402c8c33129e25ec00b8029018e298c29680ab1d5d07362968eae819702a402c80cb0e5a1e2c391872f054626a40ab81a1035b298c2718a748343005c01480cd1a7a1f8c8bf8aa313162904514852d015e0a2c75c4157815226a402c8a69130a2a5c5638a3903260c6c3f082d5158621fc8bf889f143a0a2c7f140cb80b2032c0ab805907ba0f6c3c782930f021d143a08abf158e180c2ef8abc820b02a402c82a3020a3dc402c40cb80b2032c0abc2a31ee205560548059020b35ac4d441038e821d0c4d440cb80b20f741ed878f05261e047668437085e3eec0548b63036a08040ad830306121d1c6628ef1019637042ac8980819706047788528815b03bc72940a981960e341c4801f085e361c17c8303015206b4056805907ba0f6c1ae87870209032e05481ad00b210dc1ee83db00520d2c1ae811b020611f41e682f705de0ab406587870dee25ba081c05906ba0d2c1ac80a9035a02b41ed801f085e0f0c0818157034201ec0e6810596de00a421b811b12fe269452589f502aa041450b8e091fee0a444e641cd82ae01640d68437084e0f6c3cb8ef70a91055e1e180b100b20d741ac80a9002e06b405683dd07b600a406281570e5a12c43cc81cd11ba179c58489fb065a17646d08d9f0f0d073602c80ad035a005c054835906ba00ac0ab872d005203141ed84b10f320f742ef81f082af00a400b80c512fe27d40e68d511be6353c11f8b6d1bfd040e01484370236005c08181a502ae03144bf89a5149607347fd42ad802e00a482a41578e5a005c1ed8029020614fc06284b081970d741ac82f7064e2db497e88dc81530f0413d80590596055c3968ecd055e0acc156834b0152282c517822b14bd02a6054805905461f2493a8059055e0acc156834b06f102a602c82af05660ab41a580cb01510abe06582a3055e0c1c15a87cd0f8e2b1a15ad0f315850abe065827b059601640ab872d1d9a0a8c5678aeb0fbe49d45794157819609ec16582a3015a016454b8157153e1f343ef8aa9154608163918ecc819709ec1658017035a02b402c83dd07b600a410280cb053a2aa44bf87431d4a0d6406683bf055d0a7602c827587b6224a102c05907b6224c0abc05905660ab41a580ad149627d41158a1681971e7413d82cb0546005c0d680ad00b210dc1ee83db0052055c1ac834b077e046c13a8787040a2a8496d897f01961bda102c3db040909d63ce8439085e1d143a08cf51d261a046c6420596de41220e5cc3300b1055e056805907b6406a05fc0bf02531cb41ed8545096102b602c835902ae125402c8437002e00a40d69311019a04a40e58275015a51f437b40ad900625d40568941065208144b9834b06ba14ba13ac1cb0252005c24a8029035a033402c880309da01520e5c1cb02ae04a400b827504220f6c00f83d900c203e47ff84c9155a2b1a0e5c0590252200c00b8495035a055c9888275042210dc1ed801f085e0f6403081a101f213242bc8a2a8253005c24a8029035a03340ab9311053a261c0948ac30a5a37ea0d6c35f00b1055e02c835f00b20d6400b84950052033402c8805053a)) (q (ReplayFast.packedGroup 6 0x37bc01891c9115a198a102c205242109d670f864d1de2375c5fd8e2a83fb387c0fdc37b1c3507be224940083c309e4182804d2419029e32680be814b3ba477340019c3e38a4000824b014a11443cc8b9503fa387c00080a5049611443cc8b951c5607bc70d40a58002387c2228feb08ae38940528e1b044607eca438def1c5a42f42cf88ad0da24542052ce2500ba375c01e824b088a35641e98ce9006607bc71586db0c82078424085d726d21b4445888a9115e38b44318829116a3e14903878f2842521c1f892d704a2099c108892d020612d435191bf0f52051c0de8e2723fe20640ea84ff1bde029c052853483c300cc0f040019fd609d470d8001006e356467481cf040f105491340019c3a387c222845707a638ac361820708a21e642f782550c763e2c628888f1226246c00084fd115623548cf9023263d0a4e04e9208840f387471586c31c3e111422b83d31c4a073c02185ef04aa18ec5af888f1c4e141410342759c3a387c11bc4451e5d083645688d118ed081e9878e04840b10547b3420384ba18ec62841fd888a01746eb8249006e100471588f10bc217bc35d88b911a24cc468186df082a33920fdc223049235642008ce91c4a07ec36d82bb04ce105488441fb80ba375c22b8e2b0bc21aec45c88d1245107be02e8dd7007a111486241e188ae074624c91a12451073e70e80871bad073622486c705d5072e1e086dd058106b619a816a83434e1c842418584a606120cdc401242d06662518534831300cc4354187893216641624157919e21b47b9415589224822095d3a51c4904a62238e24821f144484f4105837a090431a823726d5040e1018fb881a7123424790f70bf1034678180ef1d3d032e0658f01093e3ae2065c49909363ada061c40d090502e62a0853f06e502d625d83d4800702e400180b48183145c94740bf9c46387c70e80871de2375a05dc017040e083401640b183fa24d2057c3d309fe419a055c14f0b1e40ba054cbb3102d01ce61e8c3b0c0e2ed202cc3c3102d00ae0198df080531c6c50188250ef5009613f8ffd1e91007e89f8909030d005e015802500b24eb400b801f25b6018a012c0af015202ac05882a3275a00a401281ef0f9602ec551402580b22f94012402980520162012c0af275a02ac0588059004a2a8c05d80298e5600a2012c0af015202ac15187cb004a0aa45544025815e4eb4012855b015600ac02c87631eb245fc26a8ecd22fa3fc405f80af015602c41ec812b018201cc75340c1815e02ac0c480b0817f29fc2698a8081772a341ef8ad4815302a402c80bb0e5a298c05580b10e5607ea05dd3ad015200a453580ab016200ac02c8a6107be09d45314029804a01641ee92dc804b02a405f8a7100b202ec05f8ae5018602ac15180a9002e009400f802907b21f2c5758ecd05de0bec1658bd304f603040e6860d079d030e1ee83d90df21cac1ca80d2817f02ec05582a3015201641ee83d90da634941658ecd01a61cac19540bb8156333a057c29d005502ae05580af0056016440083d909ae02ac30480ae815702bc055802b00b21fac3fe88010f7a2b94579829f0d020df405d8a41017e296c3b09261120102fe055802b00b21ff405d87eb15e602bc4008ae50d020a7c21784390bd61a8c1a8876705922904187837d0f7a10e421383dd07b628141d188a1113a220449b8f490f422b54376872b05a61c3c0e48db906b6179a05dc02b00b21fac3fe8af3015e2004572868101560a7c3de80bb069e296a05dc37d0ec21e8449e8fcf06ca043a057c02b00b21fac3fe8801015e030c56e40af805601643f58801015e030c56d40af80b20f7430a8623070e3e0a055c059005620040548a710ffa29d431186091f4500ae0548059015602ec151802b0ff602fc53a402b80b200ac05d82a30efe1e2405780a907ba0f6c9fd82930e1d02fe05480ab01760a8c02c802b0efe1e2453483dd07b6156c387874703c102ee054802b00b20f741ed810322b502be015879900b102ae05580a9020600ac02c83dd07b602bc1cf84e4815f02bc05580a9020600ac02c83dd07b61e1c01581411b4d02be2ad8059005610dc21385490e5a02a405587bd002e007c76680bb135241cc4218060815700ac02c8791054500ae82180cb0156005c00f83d900564c8c2ad80591d9a02a41ee83d905620aac8398fcd13520a8c36f85df0446137c5928d41214a2b645688a1f0d1239c4741837b1c7900ae05f80a900b21cb439181ad00b21cbc391872d017e00ac51a84e3148100ae05f819b00b21cbc391872b0e5a1c4406580ab04f600ac00b802901a2033408282b103e2055c15187e315962814551898b03a202bc6f84105861e27344b589cf015e3082068c05906a60164391872b017e032c05580d11386294c52d82b105561f8c4f58c07141d034605f80590e461cb406889df09c62732068c30f06ee02fc0cd80ab04f60e84450888100b21c8c39586f10196156c1ee83db05621e0415187e315963d2450240bf819602a402c8a6901a206640c98985017e016408287fb1ee1034606580ab00b204a451c80d10e5a1c8c082c1cb158d03460548a69061e156c13d80591d9a2b3c1be83a1114222040aa8105054626a483980d113a62af40e78c0882ab19b433289f91e922af2094c0cb0ab602ac05480590e5e3b340aa86df0251) (ReplayFast.packedGroup 6 0xfac055865127aa43ac20480b51c5e175408486d51ac638e205ac0b5046e042605583eb00fa4f542ea864d01ca11d47ea8161028e43ac9e5918b00e2382c2598d6d01261b548598f5d0776042422883df055e397428984cd082a403c30241099c16142c2948e55109e042205ac3eb01564f54055847500863e5412890eb279619443208e41088a00cc6f98e09074602d411d8b3d24aa354c72486af1c9e083418d40b5812600cc22281bd08ae0f4c2eb831b224e3dec45888a9115e084c10b82d110e622d440c909104620cac01f84210c7a0cdc72484970169194e7298e3508aa182a2eacdf51be217542228f788ca301740554627877e092c903878f25da4bbc99e44559ede394a055c45501561b6c1f5864126420fbc09e826701f600d413d82cb082a424c82f80c79f12031a169c2d30615173682d809d00591156055827b05961b6c32084552642092c1df83ef25aa089c6f084091a9a374c6ee8de309ae30e46ea847d826611f222ac0ab04f60b2c36d86412642092c1df83ef25aa09441338263044e1154099847d0de21bf43b88cf488fb098c23e44558b9a14a4a0b8c930802194c22a8e07024a38da2e6c65109ae102432985cd1c0e38c461c8e368b9b135c01e846307a611547058e550126003441588cf1cae18ac2578e5c88ab00bc01e83d3063622a44598829116a46fc1f88147096a189c22a804501f217340754627805e0f4c04986268ca700f41e98df11aa237d40199369037a416c4548829116a20648df83f1011e051c25a84268ca337e47078e531cd61014a0b8c388c930f0c2da44c5a50a1314289854e895f1b643c78ba6815702ac22b9299080212bc94f86491bb2376c019864f8daa0742324c401088a115c1f580871c5e00cc18d88a9115a22d446883f10aa246dc31585eb08e244e4727462b8b3e1b442414627837a2082257c401088a250c2578dd90c433cbc6ed44af880211141f580871c5e00cc18d88a9116a4522055c0ab07d612bc94c44cb882a424a257ce4525e638d47b790b0815712bc4a1814125321b641f584150822403c05585172426132c7398e6d0c0b1d3431040ab9bc2102c05544af88a20fac32092550f32050411d8673095e03ec20a900b00d2424c02388c5045112be2e792990c0a12bc29f460587a639146f08e351bf2383c01e8033037a085430246218972335230fc24d25e918762288517055d10de6ed8de10112000218ac401088a4bcc6e98dd500620c540cd83c3086d186e2cc9216826300dc07d89330262420c0ae8ba28747111420083a28c33393c49391b68c2f00d4a23461393fe266a192c3251c8902ae7368e0f1ce6142c05545cd811e1732308cd751af24f4c6f08e6d13b2394a2fcc59d0bf1183e25a91fe8c1b1f7c5ad460b8066085423a80431f2a094411e888b10be3cba257c73128e612ba304c24d0ae6009c608460782d2249218ec37d06391816049881c8c072e1c1478cbf21c63302300c06f012e00b22ffc6a71f8609ba2dcc5b9181517e624c82c48bef124405045e79be637d48588df085ab0abc16a8c4a8bab08f46f845b985fe3ee47e145a39cde10e47394347868e15ea2cac22315c515f612393fe8ae70b7c09e8b0a8ac303ec8ce4531808614c22a2d3d30df615122acc13d16e20b7c07d93b68a932d0c5ab4545a7a611d415790eb0dfe3d9429145418f322f0229fc451258914de253911e8a6b1e640a1824d05be0e261b8837307120d0a297c24d288914b624c91468a57190436c86a28a131b4474244ef849a10e2250c5d509420f82276c6db04464f8a1b1c4510db20d8a272cde51b0a4f4a271cde71b124f4a270c4470b0e502226fcd811afa4f4c6f1434182660d0408c44dda1760aea26cc5a51cf5135e22284471ca913560c58dfc89a7358c6f944d18c764d92264c0311bf902ee05d8bd28977126c5b041f38e9e1d2c0f944b39bba43ac72b44b18d761b5472644ad80ba37a223ec26706163d749614441a30e457a21cc6d923dd10de2cf8dea885f1ad435f8e84884f3d7442343fb80ba3a521fcc3bf19110fbe12591a887db3d8440b43df8b663e7a1eec50d0ddd05960b293c887b7190457a43d98f322e521d0c3a107c10f562f78202879f02749c3400d805e00321d2c00f26450e8e0cd8c390b3e0f0c72743a1a04218d4960913a873f10a421287b102d216021bec47106f90e56239884a870f09349234209803a011410481e886fb146c32481cc861307049b7430386120c0c0bb8fc886f306f4120919a86ef381c7ec8df086cf16ac2ca8e8086c71904860435d81b201821a9c51108e607321a8c87520c50d3e2b3900116a90cb6021819086571cf439f83ee865334541e6838d127d0c762388cf51eee073218dc40f217d00060008e2085d71b6c175430781da06aa17bc247286d080e01e820285df091ca1142eb84961e148ba4017802e327a16ac01719410b4e00b90988593005ca3042c7802e27ca074c01701d1036600b80d8856b005c67842af802e32f2156c0171ee90aa600b831c8547005c78b429d802e444213cc017268909d600b90d2840b005c52e41fd802e12ca0f2c01703c9073600b8440805b005c01641cb8c6a4dac80a81cc814f1ea42db400180023fac05381fd048e088c13a8205039638b2102c0011c3e3fac05381fd0446091c2248457040a))) (q (q (ReplayFast.packedGroup 6 0x662084c229046e01240848451191e250c3cc8b2d06c64a640a080491aea37846bc8e351c8a39cc7078e6d0066175c10a84110e9a1b4c233858f0a16053c31788ff11fa22ac46383e70aca125424f84b50a9e37e4589905101f60b8c8ee4109845208dc1a782bd0212505c71a8e451cd639cc2eb82150da6104424c874d16460f82084c23704520d3c15e846d0c8209ec36d824b07de4b541658cf50212098c113892d1eba083418a82f4857b11b432086d919ea0af471a8e45144639aa15eccd305790d3e1148e52857b1b6412592d5057a04244964229846e0124114834f12860d8c1eccdd91bba37946f583a38066175c222840f259e31d21a7c229165a0d3c94c43638f3205044a18c8f06c61b642d983c31602204c40b85e517de1eac589927b03650d3e2068b2d0f3205041a783630db216cc1e18b0103722fbc40b434f8656111422e80871c5e393c01992b306350cde029830a86571b5463942298656135c114929907b210341d18ddb1bd6175c9b482150daa2c9a114c32b09ae08dc25783c3066e4a641ec840d006608a46f28ddb1bc61164327422988ba10340249369010e22a47238e491c12231c2cc84ff242e053c2b28df3096a3ccc794805312a608a219bc78f078612bc36c832b046e11b4024864102660cdc94c83d9081a135c310840d08ba00cc26b846d26d2021c45488af1c8e392406588c711be07442cc84ff037a10dc31184fb09e603b425a81af00a6051c1a74437a6d222c443185d70066449c0ea823b07d70b3c1b943d986b637621d1c40d08ba4da404388ad1c8e393c468862a873f021c6f2435b810e38ba19bc035126618045cf81c79efe071a195c64d01ca08dc23686410db633d412583ef25aa04241318227125a3d7410683150db6092c08492d5057a0bd218ac46d0c8233d41618163098617cc35080510b020084214933b0f2a0c7217acfa1077e16d4a2c81b7095649ec48c42c586c237aa15ec6db0496042496a84390c4e51d49ec925a846f02ac0c886db0c824c840558d7104f60b2c05584151cbe1b6c12583ef25aa0424113905f006a08347288e611bee3834207861a841b0efc23e41a19f721a920c8ce5f1bbe021c721404b99ea012a055c20d034211d405583eb006e017413c804316c60642106c1a108ea010c03d81471b0e083411b807d00da02ac5b182bd08a2187415182af02f613f417a82fd0452185c7118e451c1e38d47298df92012085411e8d1312450af61f58e451c6a2cc47298455216108de0d084750086361c03d820d01560fac00080890c9a039403e806d16c638bc72084450b8222a47ad82370c3a0a8c7048e4902f6443c17a8df30452185a11bc0ab07d6000410680891c8238bc22285c111523d6c20481a1008611d403d8147166208dc01a85e7226a4234724930d1c1108de055820d07d606840218b6308ea19340728191882a0642117c0431b0e0bd406e82292109083602e81a181560fac106822f03421b6c124822305760b046bc8209844600dc104422f841a02ac01b83eb0002021421b8d4d0db6092411182bb05820826104941e841b02ac1f5822f041a06820a6c03d029a422a117c0ab07d600040428437041b2cb41068de107d602ac10681a10db638d43208e53282e10149b488a9105222d42a885eb045e388c11b842508521a9c12891bf028e0524a1d8e0e846f02ac729840504961b6c1f5864106b619dc7398e23082a16fc7c88c68845f02ac1068e351ca600cc1e98405282e4da4454803d07d6068445a85510bd606f440c88af1f0a20a436d864100aa024c7118b311c1e42847368471055a1a9c35182510f5216fc8a5420d81560fac000820d010a10da106c0ab07d60004042864d01ca115c32086db0496135c2048ddd166237646a693690b4222a445688c711a218ac6f592070f1e521ca1092d7044e040c351942d0f3a1ea46f2913509fe159c2b18055028e183a0d0c325086d042613383b3057902ae0558109034209e46bc93d2834302ac1068b2d11a64a64100845102120fac3208de108aa06846fc8031128614bc3cc81411cda173c2ed85dd20a2153c24a8612834302ac0848de1041a2cb47228253007a118c46982010342383c4a18e6d0c22053c45f882d00e9083605584ed11a64a6410081091bc24bcc1068df901f60b7c09e85730c12032404c85dd09510836084803d08c60fac22a83d3217a00c445488b31eb622d41068e0f01260c447ee822f104108361f580ab021211541f884b5006e266c73682ad255e0e7c00d809b0419042605586410c9a0394084807108ea43ac7ea93d3028e1d143a18cf50a561abc11b8451055e13f4203864d01ca115c2728d6d1b22164c2228483119a231c59a423788ea193407293d30c8233d47ea814700e2101c9e585450cce35b46aa84df109215646a84213910e31d2084c64d01ca115c055864108120934084845107b214bc3cc814124aa080494c85cf0bb61774357844520a215342a78583092a05ba084c0ab07d613b408480fb099615ca084d299253e135c2048213010e042418a421388ae0fac6ed8df3217a0e8c45488ad1c1222d446883f10c5618620d0c13f01f600dc28b8097242644bc8cb81a0841b4e1c99141098daa4a6494f840908ae04c4587803103a102d62518031058902ae0558651016a0fac3298e44816b) (ReplayFast.packedGroup 6 0x304c1458c1a851b0a7c1468c0c850f3cb49e94195832a073e0e78089050d11f6973927b0aea2f8221ccbe104de1aa20efc1d903be00b42168676886f10d435443df88da0e5c3d8821a872f0e6c1cb86a887b7413c08b43d984921b6c1604363a66603aa197c7a90b62205216ecd8b1f4e34a43e58cae843711b435183f50b0100e601c801b004e025410d81e905ba0c2ca16906e862b0c2c8da91fe84db32ec38a8cb904da1f4c66042318db6099c1184015802a482c80842a1812e00e48d780cc846345341c782b8814b3d04052422f847a2e2a106c5d7041908a63ca870e833316947274193866a320a0c7d04f21ed061e2ba83fc82f712d42b14109832608a4084806d054618740c38183266e05ec6ba81991bf200d4021805d08ea01f4117818e83331874707806d054639b40a58c2b1ca613f4804884d107604b20c9c2a1030e05ec71a8e6b0066064c0cc8e0e832705ec71a810900ba391411e8109008605ec32680ab0452061c15094171c6a39ac0c98df905c606ec01a805d1c8a085419741938bae049c83c84a3115e3e148568192830f05ec1188e23045204240bd8d75030d08c60bd8e3502f60424118831505410cbe89383ff0d350c5623a8e231cd6182c2eb93cb1faa0ffc7078147260a23ec6fc42a182f6394a118c05d1c8908a60bd80ab1cbd05ee0bd8109038e08a4118864d01ca4d240c3c06d0c3a4cdc0218475030d08c60bd82290212071c718864d04621b5471b8e07269214146ad8d5f081e11141e8933701ca010c23a90eb1faa43a47ca8e39028e11642c3837f10a62d7c46788cd1be218f431f88e31156231c79984a10aca159c1978327096a12dc3ce898d16260ff44138773232224bc65c877a84634f2c9a44229815605ec71941c780ba38ba0c3d18b1faa43a40c38f94831f2cfc03d41879856145418f8343054105ee0e3810900ba01b40c38183031e05ec1518b31081a11149b488af1f0a022424e8e0882f7063c0c381090452071c222864d01ca103c9b4808911523d6c0c193370086017423a8e091c92443c6f9807d00f6361c01a822f02f5063e18a818782120174036818f21d60a8c20981871c3d063e11481c702120174118818f06c62cdc70e4363a66e1934072805d08ea3f54874807d02c203fc59b84450c9a03947248e47081e4da445688d118ea393c53b83de831f14940c793370c9a039423a8fd521d2051c59b844500ba382472485d7081e4da428284590b0e23ec45488ad1be6231c468932d0ace0dfc19783270f3a1abca24832a8463193407282311c3e4cdc021847500da462c7ea90e91f2a058472a8c2b0a2a144c1a184c7054330ac28984510c822c4c1fe82750f064644339873307765042118c3251c3e4cdc32680e508ea43a411e8e0b037a085436a80431f2a094407f807109661494209837f119e2354471886d10f6323411882a11bea0cd41ce813d05b200d463f879506d90c9602e8e40845302ac0848e51088a01747218f6f1e5d071e084930d064a071c084861d0c9a03941148033088a175c18d88af115a3e14468808900ba391c2d0840f266e11149e5804300ba11d472490a1269a179c35782e300fa01ec6c3912b0b962fe482985b7065e349c6914229838e08a4084434f8112390a192c1c7062b042402e80891c8108a6055808900ba390a0e3c1090c3a4f2c70f818f80ba103c0c3ce2521623872094c74d1ce504260c3812902122cb40ca4187825239ac0c78315030e04a471a8e0f006606662828123069d064e2089369115e237c41e8033069e1404281859d0bae0c9429d418f845204a40c38e6b062a38d4019941708da012420884990b3a064c0c7812710f237e425a819905c5064e18a8109045204a471a9417032a061c735819308224da44578f8511be20f42ce855304961b6c2eb806f08da012405586410c9a40fc29d85030a021dcc33a83251bf200d404b81c705c50c962ce841121564eac25d8091097a1d343a5912d11b106561928de0832704a40848229062a38d42eb818708da012432086db06c606540c981271bf20b8c29085b71efe172c5fc8cad0d46481c58c4363806639b427f834f882217e218ac1291ca50836225820c830f04247118129862a11140c381291bb2103c7978b2d1bb50c566ee8187825204240428087165a3872094c1291bc60c54114834f09320d8c2d084451bb210349b488af1f0a4d8c6ea88ad11a2237c2eb8033009204240448ddb030e063c09388790356015425a8deb05c62c4c8a183da830f092c36d8445030e14ec20e87730c5619d46f587a9078204aa1b1c1290212375a1a7c109045204a418a8dd7088a11b402486411bb2378c6f283d9081e00cc18d85a10db244d445780551f0a022401a8ddb09324d8c6ea806f012e0b8c90381c798aa071a18acddd0253021409442f58b960b8e01a860083ab4da471c41998b960ff2094c10902520b8c712845d039e103c70d86db006607443688e2d0782481c3c787a90257521c7b0880e8253042471281091c360b8c08480330252073c20785d70636389c095824b116222bc45684ff10c63e144688c751c5a0f04903948728421e3c976821104ce06f40ea8437059e047c1b58199068604dc02a42e38212387a15ec0ab032108de0428dde845304240558e5f1bbe02140004227881a061a106d07911ce)) (q (ReplayFast.packedGroup 6 0x12424b828709da093400a904b0c8200a433c80d90f0a0be43db8438805304241268015209628ac2ee80391fea0724326866503ce078c0ed836b136a12841498a6715922b343ad8028852743dc3b7815483cf1994084824d002a412c51585dd00723fd427681c3006e063c02480e903fa128472781e706020a4c14bc2df0bcd0a4e515836b04370e445df41e789da09348258e4f006e11b40248497050e070c2ee818f01be0b7c2f3830504de2efa074c9f714ce2744008857681bf09340f4836b00460d0c3b790f681b304241268015209628ac2ee846d00723fd42768049092e190433c8785241203640ed8155158227dc5338a6f052e393a06cc0150c82042412686790f0a1dcc8258a2b0bba11b401c8ff5006e012424b828709da173c06c8a6f05ba43dc0aa9173136a122424681dd073251e41b483f7023e0ffc94c828b282e14ec0658f0f065633ea06cc2991c9d00e67c88094802b04242ee846d0092125c01b8641085a10a4333866f14e600e400a80d9160616fc3d48be101be1d5c05390b5078230bc074821b2236400206fc039002a042421684290cce19bc01b804914e603642df85dd077a17cc05340d98bba11b40248497006e09340e1864101b242d42d081a500c6018410d81e5270e1ebc14940d988da012424b803701b2078c0f2836b06e606a40cf806304360f7c1e78fc081b311b40248497006e019403083df03463d7410d856b00a5025611282d7077603fc1994015807219bc33381090bba11b432080d9002a1d5c04a90b501be290c1e640df8c82199c01c810901b2005401b804914e610a4126822303cd02560848037009229cc3378667085210b42ee846d092e09340e1864103ce078c0f2836b01be026404a8337a4120cfc9c341e788da012424b803700ca01841ef811102020c2c0e092108223130c8f64015821200e406c8037009229cc33785dd08da125c12681c305e60bc4112923b05ae411c1b5837301be005409b93c481bf0dcc1b584ab2926051488591f51f81036601b804914e610a4216846d092e12bc27686070b163e443d79209097e014c2bc8f5d03ce058c9c3830b07760cca01cc111007219242db4039821217742c387570c8211b43338111216a00dc0248a730cde10a421684970c2a00e41e6880d066e1e9401381c103b6482418584c10926185c25540398c2a161c320846d0cce044485a8109006e012453985dd092e093402e822301b20b7c01c9211241a0c2c00a80f706c60f5c0bc40d98212161c08883c11456017430a85dd0eae00dc0248a73085210b42368497038612ac30c84f101b2040401380df0bee045c37b83aa8c333e5c0844615821217742c387570c8211b43338111216a00dc0248a73085a125c12685a115ce07949c38a07012a4e822d0c0f9009a48347ae4587822204240248037044a411a14fcd290b4234aa088c109006e0124539866f0cce10a421685dd08da125c30c8757022216d42db880f178a0cdc3d287ab0956009c0e09209220a0c2a088c1090bba18643ab8037009229cc3378667085a11b424b824d0c82205c2c3829f0446078c10e81e506d60dcc08889b5028a1aa404a826b24f10a7e08485dd0c321d5c333866f102e28ac290824d0c3a393c30d8e4f053e185230ec1090cce45922c3c1090bba18643ab86670cde205c5158521085a0124236864109da393c14c81e5140e0fdc1fe805f0b0e06da14cc24d0c360a6414f8c188c3301240848619261216da30cc1090cde00dc33385dd0c3217cc40b461b995e30fc1478bf28c33042430c824d0cde0b5c1b5822505e2199c2368049092e00dc32089b51f2210e4199828701fa524c49546198212199c8ae461599622f3c3118cae8c270d3425146118c8233d433a8795163d15de1478e4e8a330e5c3d88580830f11b425f85190af241b42bb8019030d0b5699b82d48c1b146462242d3864e187a0f3c2d703ba079c169458b8cce10a4236864117c2442c35490af200104562e38114814b02942c58ee2859b165c2c48ede8023004401182cd12c916ae2d58ee90b263b92305c60d0c15183e96c82c08c1b18345c887e316b118363f2860c8c172df45bd87e116ad182666d861519b1180e958929c8b8f2de470c448f970e12842e3848f0c060a3c86e87d51985123e24785890b3e3c42247cf150b263c3a19bc7a50f56482487f802d013a123c19b4605945614822fccd2d1a561f1465745f7828a0d249f645f397de01247b0806082ab11b40248497006e30a4016815521ed179e14e85f721ed03a62368049092e00dc0338af103b603a49c345d5806e31fa2e5c07d0329029e40b80a7101d063e2368049092e01bc614818e8b83130407545a18f7e34b20c7c06f031d0cee02f8f47067501f6236807b1b0e01f20fec04908da1a5c0fe83fc8b0f0e5c7cd45659a9600b22a8c59f0b2639d2295c46d072e3cc2290cbbb0a4234bc3f08cb28a431f6c3ec87d3196113ce3e087d91969139623684970ab606bc265834509461c3a26fcbcb179e2fd44528bf6899b012423686971f1e0ff2265c46d097e14641fe86970b0100a651b8029159112a66798e4e8947146c6da418788da1a5c0c344a1972e437469787c5196112764958194892f1d1c380428d9b0e065203ec55b08da432403e869925d10a2e1458299052a0a0462e428b851a) (q (ReplayFast.packedGroup 6 0x15641d784ef11b6042401b846d00fe4cfc25585b50092125c7ae8919009211b424b810900fe00dc99f8f5d00c612ac51585b5050e13b432083f50d5a26d494c8029220e016a012c109002213bc2da802480e70b843ca8736804b04240e1846d0092125c008801500e615642778a2b004901ce01b824d267e01bc099807305c2076482782a9067a057408c4073826600dc126933f03e20dcc1b480270f2a0cf41ed8159270d00960398015021200dc2368049049a004427780cb0b8e00940ec80d3005a352c1fb805f2741034e5b3836513050096084801109de093406584ed00e6005401b846d0092125c1438183267e01fc0e186410c9a07c401184ab01d2017c7ae833b243a2bc41ba80d3004a19ac06f84130b45009608484ef049a193433a869901b20092074c04908da06dc031900112320fd47c786ac81bf182466b40d98b46103c72e40cb80e60054084801109de093406580df00be06dc0dc836501b1037e0ec8049006e11b4320921d15e2352c01681df0d2e1a4a065c073002a042401b846d0092125c14384ed049a060c008933f00fe070c0f8802301be017c7ae921d15e20cec1ba80cb01a619ac16e8399004a4a64145840d1c89037e0848037002209340f88023004e01cc00a822508da012424b8287267e13bc0e181b7095603643ca87850e1e037c33590f7091a246206fc64122d20e5c23e849281b319d426684a0819719d434b84a080e7042400a801109de3e8201ccc5f0f863182012ccd7190a3294631830f004a309200ac109006e11b40248497049a004499f807f002a0ebc6ab402995fa517c6164015821200441c3803709de28ac2da824d03da008c0f5892105c211b4024849709da4cfc0e18641002a19dc33d818f21ee07f43c283650e1e12341fe86990052045472740298a922efc5cc8df2802b0424008824d019e187c01b933f00fe11b40248497085200540998602802b042400884ef0b6a09340f5846d0c820054014866b06ca0e5c0da4029802a110c0848011070e00dc2778a2b0b6a09340f5892108da012424b828709da060c3268675007226d434b8399243a0ff41ff84b500e600a40769299177e4e3c6f94039945616d44908183091e393c2e38cdf069a137c148829b18310056084824d00220052014c4ab00524ddc0658cff19fa22946484029996232a42748afe802b0124084803708da125c03f933f1aad00462368049092e042401b824d0386177400a904b031e00a401c8f910b7e0044111810901b20b540ca4011849a1904a17860d20da008c0f492110dee00441ab84ab12f900e60148109002a0934825803901be088c11280e90799037e014803901be0eb4074c38d1e620652052c0a50b560b3479a8ee081bf04241268037002a412c01c80290092037c82383cc81bf04241268015209600dca178a2b0bba00e455280290b76070c0c7846d0092125c32086db00ba0ee417591db02f22c641af8be1062a1bdc5948b7b0c462df201cc109049a005401480390446078c0ed80df01d20554036819481d31e1419f836a81bf0424126822303b6412c2dd846d0c8228ac06f87850cca4b8c21b815481bf0424126904b25b2076c0f1822306d626d4149899314ce27dc14a8e4e81b309e446940398212093400a904b005211b43208f91007208c406c86650a56065206cc46d0212093400a80292096070c2ee8037031e3e4401c8231060228ac2dd804922ea03a40fe848f01b20a5c1b540d988da04241268231002a412c7278a2b005216ec10d40398212070c2ee8037031e00e4126942f08da012424b864101b21e1433292e324122f84354830b013a0d0c1608439086a0abc14e848906d2482c0a240d98212070c2ee8037031e00e4126904b145616ec02491db01be03a416f81dd06b900e601b824d05e20b5c19980df01fa1e141a1814506d100a608485dd002a0934825864d00723fd40148187075e0364267846d0092125c32085a10c1a4e1c83681630042014206cc3af01b1061e08484ed0386177401b818f08da012424b864d030e079c267821d006e11b40248497050e1904306906d0042067c3c28665241212fc28c84270ade10e20cfc64108da012424b860d20da00840f1824d22ea0dcc1b581a9033e0144265833683cf09348258641285e18348368021004607a490884ab222648243c284a30f5e0d344c98e4f0b8e25a44b6828f12f1061e084824d0386177401b818f08da012424b86410022078c10e81e70ab619940c3860d06d648243038fc10e52130c38341e7821200dc2368049092e070c2ee818f049a00440ed821d050e13b482586410cf21e140aa843d14de181c727826f05150046126904b0c8250bc306906d004607a490884ab03ce19940c380112412171c251834d12f9079e33c8a6f06ca171c4be40298212093400a904b0bba00e47fa80290b6a042423684ed006e012424b8287075e0d8c332824d2096079c51583490d3a07f44fb87550502286a1a4c109049a412c51581db03c611b40248497075e13b401b828706c6156c2d086650c820d241b88ff7027a1ab403184ab07ea24621a4c1c30bba00dc0c7824d20960d2414985d515922b1456689830f7e171a1b1c24d0c8219e4971843883cf0ebc08480d9806e11b40248497049a50bc2d08060805304241268015209616d4084803708da) (ReplayFast.packedGroup 6 0x13ca06ec4450635036612081ca81a711ac16140cb84f24f4a055c6dd27c9029633f8cd0813b011c5a2407b82860a0a02dc6bd1671015e35a8c1480970f44188402985fe1722010c319183d004632680ab00221c0c014878f0c9a02ac008870300521e6402b864d01560044381802902120084036804b00f6016c069407b8212193405580110e0600a402b802100960274052866b00f615141938328814b11d432090b519ea4f4c065407b8cda01ea04ec6650cde0372025c4750c821b6c12482690095008605580110042064202dc6410bb61774332866f0639008602d847100ae193405580110e0600a408486410db6092467a8037044600841ac86a7206a07a202dc0ab0022064402b864d01560044381802902120924111805b00f70d640f5405b8212088c01b82490db6015c32680ab00221c0c014809d22e60d640f490350d4a35c401040578c9a02ac008870300521e6402b80d90c9a02ac00887030052042402d8037014a01b4875804300f63d54075847b16c64e1a075c0eb0cda19ac0f580cf055a0e1c1b280bb0dee2caa075caab206a03a612681ec814b02ac008805b032101ee7f98fdb0c3d016e06c801102121b6c124822324da07ac81a89211555015e02b80ab0022193438187990051015e07484750c9a02ac00887030052042432080570b7615149e9866b19e9015e074804300ae042411280370c9a02ac008870300521e1402d8e6900da3f6c052866b055e1514081807b005a1244291809b022624fc6b8826a80f7193405580110e06010c084803708ea190481a86ad00f62d8c9be40a588ea193405580110e0604243208cf527a6029408182dc81d302ac008819100b7015c111810880af042406c864d01560044381802900ae19b402d405781b2193405580110e0600a4084864100ae03a40754103a2e60e6c1cc893e81d70934297838722d207ac73485bb06ca088437b860a81d3042432680ab00221c0c014861f1fe5036e01b89211fe6478c198806080af193405580110e060424320805708ea33d49e9405780ae0f6408440d98c9a02ac00887030052042432085db0bba199433780db08e20c7403680d902061a9c0ff82230bfd0366320864d0156004438180290cca19bc08485db0bba036c18e806d01b2064206fc0732411036e008864d01561c0c014866501b619bc0c880dd8c8211d415785b918a5036e32680ab00221c0c0148665021219c47c640d980221934055870321c200a2069c04321d63d54065c2d30799027617f838f0716068203ed05b264501ce01b822503b617349c34065806e0194191905a80bf248420a8fa117e2360a014c109006e004405580291ae2081a02dc037074900a6014805780220af2026c037060a0bcc10e920d009a4212014c0110212190436d824925ae19d467a85db006e088c16080210d4e40d42fd92eb03d20c1420a804d2201008608482490022082200acaa50c1d0046008879900220054151806d08a204248ed81950022250c00ac109006e0044647864d002a008417e82f905f6039416582791852372c6d28d93051206041378996804300443cc8015004211b402484970212004422881c30c8214bc2ee9051055e0652010c10908da012424b80110052190402b8c2b004200dc228824d0a5e05041d7854f0a9a16840d2857300c22be4075938680af0424008846d0092125c28a8513241219042974051895239ca014c01508da012424b8109002211440e18641049a14bc3cc904b24aa17748288c2b055e06542368f91009205048eb83730a9e26d416f81e31f5e264c1fe8e4f0d3200a402889bb04fe26fa028c28f050a2792014c9ed138a09f45084015965a004608481c308da190412680370092125c00884ef267e005401485bf00a20b4c02b8223079a0e3c1c690b500b6096c265822880af093432081eb070e033c1ac834509564c0c25191132399014608484ef0b7e00dc126933f08da012424b81c300a21ec402d80570e1e12fc91b4057849a0b843ca836b0726096a028c10909de16fc0288225044600dc126933f00fe11b40248497061611ec0ca4051821200dc126933f08da01240e1861f03d60e1c1708061020249f42618347022100a600a8109002213bc2dd80a500520b4c02b805104460652028c4ef049a07ac1c380cf12420d641a283572606046c039402982120054236804900520144111828c80a300a41788301002a00440248109006e0e1c8bb40298052042400884ef002a02942dd8037049a4cfc2368049092e070c3208051044608949c380cb07ee017c06987950f0a4b8c387809d0b8241d403e906d0cd60b74683407d8a3e45a403e817881a7172c33a40cb81ce1272028c029021200442778015014a16ec01b824d267e01fc2368049092e070c30f81eb070e033c18582e100c2036c06e805106ca0f6c039c6f719bd014633a86db032900a6084824d002213bc0124015821200dc1268011267e01fc277846d0092125c0e186410ab200542558025012a01cc0658f5d061600a40b18051004e02740f8861106b20d5c27240cb88da1ec40b4805b0e1e12fca25405b8c821e1419f84a2805300dc126933f00fe11b40248497038619047ae830b02c60144013809d03e21c3c0d787850c2500964908fa103d500560128015021200dc2368049092e0a1c0088ff7049a))))) (q (q (q (ReplayFast.packedGroup 6 0x144008824b02ca05ec3cf8e7082f71ef40cb8d2d073a3fb4933852118060ae20b2c0510d72055a0adc01500a2388a03ec7bd0b79019e019810280a3014400a80110112019a03ac43b0399019e36b84590b2600040338e1f00ea38aa033c27b039d014600a805100ce1ef40088e4d1c3a1e7c0ad406780ba014403e801500cd056e2de85930f7a037a033c7bd0b26004498b879f00cd02866ee80851c3d01f62c980150f7a00442dd805101420c9402e807d02b6393203ec01100fa3b620adc79f01bf34b40cb87b9073606345d540a18b261ef498b879f030d014600a80110d7e014435f931680fb11642c9800100eb030c237804f0f3e11642c988cd02f647f446382510bd624e42b483fc80cf1144008824b133e0b6a026c03500cd005603a8e6d00ea004400a80a10c9a039403e87991cae361473f8e49088a1afc12a804d01be398c200818b266237f4467807b10da09348868e3881bf1ef40b28e7f0d7e4a9417981a50eb2169414f404d808636143cc806d047608f414a829124aa4b5c33a8e390c8a04446c380df009a2f42050c0751cda005405080750022395c73a8e7f02b645b48668dfc82b7056c200892b1cc5028603a8e6d00ea00440b18e751c26529472b8e7f0b3e141435f80a082b3066c42993791cc502861e8863b081a243a03ac7bd01421e7c232818102b21b040cf80110282095403a8e35049a15048b085dd0ea204a46a241a984aa01d20cfc159030202840b18e6b1ca613fc1e8819e8343082c9b7419f8d82119431d8255033d05660c081591c89067e52790628303067c222818101421afc3cf840d18ee235448d846509a105ee237804f0d7e164c232879f11aa23348fe891b118e17ac83183fd084205ea0cfc0150f7a00440b2819f030209ec05086bf0b261e7c00a80111a5a11443cc8141034a394426284b91a35060605081a10352067c01986bf08a211143cc8141081a31dc46788ab07ca06048cf41a58f7a24ac95281a505e61d6413641a982b239020d0c0a1002a00440e386bf0c9a1e7c03881830f7a093402181a10f723fb496b8d868343313c122808b106a21da0b2c7b924ce05920cfc0a10d7e164c3cf87bd002216d40c3c1971a5a0e747f6867d0a4102860ab801101420e8c72d40db8066040c73c40a181421b5c0088e5b01b638f46c6824d00f6358c70040db8022005405085930dae396c32680e500da1ef471e8e791b1a09342da8c3f0932358c148829519f638045f98caf1f3a036c2ac415980ba0052050c0150022014602e8e4c802b028473680a1002a05643cf8465030e1b04028854300eb18ec03a8f7280a31ef471a8d7500a1061e00a80a11c8905660508157802239c2050c01501420e7c72440a1802a00440508159030e021c0ab8ddc832f34b49d98cae82af111420681572661061e0ac8015074639020c0c4950b9e514a0acc7bd0c9a03940288dd9002a1ef432680e500a20d6a050c4eb1bd10056008801500fb1ef43cc93210282092c1df933d237a2484136407590ea1a3a039c40f0426037200ac7bd04f60b2c00883bf07de499c00a403988d2053c8d588f500e900560c0824b002a3f6c96a401580a2004400a803901424ecc2da801100fa0a7c1398072814316d4302403980a2005446d80110cfa01f401c85b50bf101ce2a881870a8631ec2e18c7c807301f41398551030e150c63d87dd00710056008824b077e19d497687b304da1c9400a4051814201cc02840db875e037a039c0730f3201cc06d80a1002209cc7f68a2b0b6a06041a58011049a310403e8c710456326a06dc1591fb6036a0acc0370ce24b647f9892102b101f6195807c81430044124803701423e320c7c133023102861d982230142516c15d40a187660f1405041879e6e162479d4181945616d416e4163a82e135c7294159a0824c22050c223031d01f635c86d31e2501ce0398159040101ce0b1824d0cea177403e92550282301421f90df2512105405083af00e60192050c24d0cea1054008921b06e6078c312407d80fa0ebc1268163006e0eec82d85a1247901f612681590cea1774008807d0ea6078c10e836b226209b419c818080fb09340b18159006e004447b86750bba173c03e830105e209cc7fa8095030209b44b890b90f66267c8b0836b0e0a110c09981dd014200b401d819125320a2c6f9841100620f9445488ad116a23441f9819702aa3c3204ac13d01f6501203ec163006e061c04a807c830f093401b86750bba3fd491d801d2645058e0b1824d25ae012424b4163849a19d42ee933b0022058c22892550282301403d899f087e437c322854d09164a24a328273030e0eec1d781a5255a43fc1a1829d06e1061e13681818516393a0b1c24d0cea17742ed92d70022058c21f90df030e0eec1d790ff030200dc0c7c5a12109061e0ac801102c646f412686750bba437c21f85db25ae1d4451585b504da393c024829903033d2c5a781e482c7093433a85db25ae004433c842d02c60eec1d790ff0b422b9c7a581e525164e1a0b1c159049a19e421686750bba176c96b80110ea228ac2da85211c9e012414c8f4b277a07920acc24d077e3e320aac4470c550516227852c822b167425d41138d7a4e32088c05d0a6104262038c94818711140614103881a074203dcc6700f5016e11e805a804b3e4401240eb8fb6) (ReplayFast.packedGroup 6 0x4bc6fc84ab00b2383c20890ca825f04f401a80fb24b203243938c7e803f007c7224059826609cc2a18b48803f02bc8758e6f1bc239cc2d88059023e04bc73886b70c66054c23581350a222f6c1e1879123a20d54409849508861e743d38e531262007c4898e35115605945a38df882a743ac6f086330d6e047c2d88e5f026a14441e1879123a20d540ef8813092a110c7298bdb0f3a1e9c00f89311c6a244c0b288ab174a37e209ac5b1078603340b08c92825f01645d78927023e324c1e1803501f60cbc8309259025d01662d890eb1bc239bc0cf804908d606c473886b704b20f0c0a985110f2247440a0805917b6204c5a581352492272c1fe4153878643ac2d880cd031e378473882590d6e054a0d8c1b11bf239bc729803103b506c673786c901f6394c2e883c3027a0cbc8308b8524b21e443c585d50bc5067e2d890eb1bc239bc72f81b11ce21adc12c81b307860584707819f0a22077c0a08bdb1696351c55c419f8c66118c1e98e6b033e063c282915322e2244c470893127e214e20d9c5b1078603320d8ce6f21d6378472f846307a616c44938e0f0786418406687730f22063c735819f0a0a44f20b2c3c322ce0b7c5b4416182be04cc0da413581f604f40d98afb16f615d40e540e38b62057c832813502c2038c0da87ed0af50586288815f20ca4b2c07193ea819b03ec0f240b58062040a03ece871c0239e4733858d082612e424d86d5088e13fc1bf8b3b0212234403e8de911ae0f0c0f88b0c815f02bc00880b51c9e39147208e4d1c92104c22284b10b1a4c7c6b188cf1be622ac9b48bc51c5d02d60578011016a058436a8e5d253206942098e570b1a396ca5281631caa033488e855509fe394459d846f1eca14a20b0c0b5015e00440d881f302c206947404161881a11140b086d51d0e46ec2aa88cf1cd222ac9ed93691c7d058620684450b6605840e186c31ac646ec0b288cf082a22ac9ed93691be107cea5281f31d0239fc73a80cd0d8607f6264810283e752940f99305019a105436a8e7b27b6040c0198e3e83e7103488e84ab03861b0c6b18ccb1bf6105408193db0055070e70086d51ac506c605a80af0022529410081b1073e1034222858d0386233c4559117161e1e342d9813f27a2245c86741c389061b0c0a841b1816a0e7c05780b5002210340a8929f088a1b0c8dd8f7d119905460438de8816b02bc0088e731ce21af40a881a51ca610447368e6b019a13fc24c8585095637e405a8ccb192647dc20a4151802239b40d28e711bc2096472986bd1cd612640a881538956070a0a8c1b1009239ac2c28e53093213fc0b18e711bc21af46b98d771e6608440a88bc51c69054623283d10822175c9b480331186240c45888a90c6e18e42f88687103e231c2b3862f0ac6054c0a884b703e506c60b18e53082239c435e81fd1cbe2f140c48e3482c316cc3c68bdd008601b401a80fb260a413409f8fb7040a105483b90cf03620edc1e4846f063e4ae45f640cd808601b401a80fb260a41341028415266e11bc864892b1b0e07fc0b083a714ee1eec90280c9019a2e7c7a583fc840333cc73941fd9ede39c472f8de11cd637e485e8187a14e48aa057c187015e04720f3c409081e3bf20f1c4110289061e05781e3030e035c0e74187830e078c0578e4f0d8e0f0c72080ef02fa358c7238df30b6605048e88059006a03ec0d984a703cd07c6076918e83cf49643ab944d12a5079609e81b883c702bc72241df884a10c41c1412f8f1631fa05fc13b0a2e077a057c1e3025e02bc04480bf034a39720f1c12f1ca5072e26d8b76825f01e40e580ef039e072c0c380af01de12a40a081830d9e116429285b323a20f0c02c84950e92163420680c31ac62dec65788d1025e235c42a82e909f505962c6816483bf3f6489792cd07ad072e0e581dd81de06520edc41110b907667a1912f271605fa0e5c1cb1ce506362d98fb7031a3cca0e5c1a5015f02bc0e58e5883a702245a841d1889612644ec84032151072e07780af160d071e9b880c2838709cc63541b788062ff2057c0af0d9e06dc20b81870386395472883d309fe11642039044838702bc36781c7030d02be0db8417030e394c0778de11cd6397c233803d080618d405741b7830e06dc36781c3038f03bc0be929e8387022405f86cf25324f6c71882430bc6174c1278c46836f061c20b8e5301de3784979846709fe0f4436485d1211106a6027846f254a059c9de907a834b16cc0a083c300b22edc8e84197a1720db2066ca07032e033202cc5b30f2201620c7ce6b093637e20aec15d067a063a0cfc44f1cd5066e2e991ca832f3ea4062418d808e011453b41879c9239b4043817a8303094406c417b9cae03bc6f24165881a33620adc0f307c1037e7158085095901f673c81251c2d01460288e6d00fa014406f80eb8112392203ec0511cda014403e80df802a0144713407d810a01746f2405181be0054028807d0b890146028815b01be03ac0ab816508ca1e7c1268e451c6a1b040d4416582ae11943cf859702c903ae06f815b00a200543de80110b2e055c3cf85bd01d505966bc8e0f00f6074c6fc40eb88a21ef4125899f0f324cec995817b0a8e34cc39887d301d634c41dc8ff481bf01440ad80150f7a16ec0b2801102ae1e7c2cb80df02ae1b047224165802a1ef42dd815b0b2e)) (q (ReplayFast.packedGroup 6 0x542ad8063264616cc3c6821d082a4e649828111086241dc2a381a7033a45e44ee881106424f22002c005088a007c02f80150ab6018c8e88157092a1b94206808709c617440ad400580be3784129801f002a018c2d991d107861e440ab86e51cde00141ff804d08a9055e008805b88a21e342d9855b049a250c901838323ae42e428a8513260620443a09208803f017c02d91c1003e017c00a815702b22cdc8e341598d5e38d46f081bd047a061473780111ce24a4c83f41578092005487580ef219211bc495801108a2491403181670b661e341fe84c7063e121c2a34131a5263dca079d06325c231da03ec0f31c01007e02f801f2382016e00a80630f220f0c8e881410b66156c8758fb7037245e407f924b162243a40cb8810803f017c00a80630d5e055c02d807d003d016e6f08e351cbe0614231805b0261055e3c883c323a2077c0a085b3008603bc7b28d87037241dc588851516d104d61bd8dd88263055c73740f39ac639fa054ce811ac6380a00fc445010e06446ec801f1bd1029620d8c50809b11b40248af1243a02a492589dd009a272a03ec0150d5e017c00880630b6605048e883c30f223edc0dc8b0f2496021c40887a91ac605ea02fc07d1caa01f405290eb00be005435780f3219211bc4958f6502620044792811d1bea382c092c413024904c6237804300da114c37286990d2a0ff418f906c81e701f4052807102c6017c00a80f30966396c2aa8e5081e7010c038806d02c61abc008847508a639647ca8695039a13f46b684b31ca2032c22c83d32186422203ec0a521d6017c00a86af01de004403e80f3023a37ec6b18e7481e70294077801121d6017c03e8163002a1abc0988e7501e639e2098d3d5014901f605280ef002243ac02f80150d5e529403e93db08de3d9408e81311bfa29640ac8e128263358c0158102823b010c2378d87219240e4996407d814a43ac077801100be52940b180150d5e018c3de8415260a01f40fe80f39ac615546fb407da94a01f473f40a5a3824bcc052805f161e00c404380150d5e103c85e88ad11a20dfc6f280f30022232c08140f380c61b944938dd5078648d2052d2f300be005404380a50366018a052c6af00f23794081817d00662c1c6ec8bc500c5017e00a805f0f7a018e37580110dd1017e7298163002a1abc02f80ef008643ac00884111cd639b4738858508ca13fc0318e35006608542eb9369003e240c4548e5f0bd6231c237892b245a0ff2031d0eb1cda010c01b93db082a4c8c72f8063043a029202fc0151ce639ac6f08499023a03cc098825300be12ac9018273052a316202fc05f002904c6008823f1cdd03ce08e8de11cd61264739801501e61b941298bc5095609341398c0e81e7104473580111cde03cc0a2411d8822058c7978e3480bf2f14372401f880a062200ac05f003e00544a1805f003e0054875811d00221ef40b18135033205947208e471c9a232c1e886bf0316030c31d8df3119e454c0988e0882cb04d402f801f002a43ac08e80111c82391c7178e4d119600cc35f8102826b391408ec05f0022007c00a90eb023a04d413985af0dae021c6f485a504aa31c209ac01f023a017c00a90eb0022058c09a81652382116c36b83d1010e378c2cf840d031618ec6e9890f026214146ea4165826a116c36b90eb0aa6021c25981519bb2019c6f14135a1d6054208ec05f003e00544a1805f003e0054875813502ca150c01b86c100221ef409480af0239059600f81350d821ef40b18e531c6a39ac09485d7042a00cc24c83e8826b055c02f411d84e631e2057cbf112423e847c891e0815b115c1c2407988ba11646f2405f80f2047403c8e41015e02b400f80791de2376c22e840d03de233c46a88ab103e445c6f980fb081a00dc00f86cb0f7a17443a6805f0c5e01247f340af80f202bc72041059d2e36c46d78dab07623c1c874830d020902be056801f0d9601e47788ddb1c5e10342d2845d038d01e60578e5900f202be056801f026a02bc36b87bd0e9a104c02f808727b6377202fc41519d63e4402f40af803e02b409a86d71c621ef42f18a27015d04d60568ef102ca0124224801f0dae1ef420680870b4a1d342e8813526121d642b88d29031e05ec2d7929f0ef212646a18d0b173e33320c7d1bb1ac62354587881f28d23cca09ac74d0f7a178c09a8dd882cb007c20686d70f7a10548078b40815b02b47224153916215fc5ba40ad815a01e478f40ad815a394c1298411000904d62b88fa1033502be3a6819b1f4234e2056c0ad1bc1007e00f80af21d612a40a980af003e04d400890eb253212c44a185b11c8e166424c8cfb036612aa0a9c0af026a004400f90eb010e4a644658de90d8606cc58780310206250c94f4135815e43ac5838153003e02bc8758ddb08ba04d46f98e4f1c8200c4363810302c904962cc849b0a0a049459d4153803e02bc87584a902a6007c05790eb02cb069494f4153815e43ac583801f015e43ac2548525026a12ac00f86cf015e43ac2d8808725322f542cc8cfa826b007c05790eb036612a2097c3f7243e159200fc01f1c8901669c380ce803f007c0578e7300b2047c097851120ed04be3c785b1002239c48758de104b206cc73584ab04e61c7202cc0af003e250c0578e73003e1e3c2d883c3102e39ac0088e7121d637842348e530932) (q (ReplayFast.packedGroup 6 0x35ec2e886590ee609741bd918920b238dc2f6879d26121df440887110ead00be023805d1bc6060c13d802f1cc2088c2ca819d04a23eac73c400d808e01742248d6d1caa02846ee845d077e014c6fa800d033e166488e8e5d0d8e104c241812511a2382c46b813302be0642006c0471caa396c0068e5b0d6a35b40298df500ba377422e80471caa114c13d82cb024a03647058e3102be147483880cb068201da029c27b059600d400d400d9ca20f4c02e90d10d6a0efc6ee845d1ada09ec1658449080e16649148057119e14148108e0b02c2459c95785b11bea023c72e800d0ef21acc71885cf0195011e0e180ff008e022c0d980530092088c02e8f4d01da06740cc8d0500aa445c24f88af11be06aa029c0470366022c111805d000218d42d3823708921b1c2e880d10476014a045c047011604d602e81fb010a04d207fc04701fe06120e1c04703ba011c06b418583ba035e70f81cf0112035a07fc04701be03fc0c2804908d6125c1238223006e011c06981990203088c01b8061037e0402069c301060a034c2f490b703d906fe123822300ba0bcc17883b91db506ce02e80470141061602381848333050c2be418580ba091c11186b50892014e0008237257e014c20a805503033d9c90840ff808e037c023805d01421ad44658449081e038c70d821f0892017435a80a11712038e20780850b4e3764056cc5b0185022e02e80a080a7169c05688871749011e00285af04f60b2c023804908d6125c0459201077e48540a080f901fe3d740da892d285a17d4029820f097e15d40e282a50d5902c6024827b059600dc11193091f664fa2045c005008e0124235849707f209ec16585af0116088c9848f4d077e050457193e3048e06d43708a9b23a230d403f408b808e001413d82cb0115011e02392010b5e14442388fbb000a09ec16580e3006e105482f4047800a038c11180372646011c0c086e1006e105405780b083030014071822304f60b2c2d7851115c6077c1238415186e3eec03240e3800a09ec0c18525005d022e002804908d6125c1fc85af0bc60efc90a814102c203e407f81b502d224b401e86e117e20afc5f18aaa807b05048e8879112be2c445b4402f8d8e0004017803d1c6e00f41bd8e54807b16bc00285e3007a174c1df9215030210542098bf119ae329c67187e306f6397201ec00507f243ac2248df11c62376471980311ede472422e88a9115a22d446883f1090612d40878198805f00048758449005e00f40458e36807b0fe4002402f800243ac0028449005e00f4045ce551cf2378ca038e60807b3bcc77d83fb1df206cc759402f8bc600048758005089216bc0df85d3038610542098ce1184e071c54286e105620acc153802f0f7a038c5ec8ca718ca072c10b83a9120a228c0498833011600f40c241cb9ca201ac73341c79bea3804019806a8387178c002823b242a050420a841319c21b848e8879127f106fe7188e3d1bb238cc6f881b38062472485385e080370efc794813d01f605a400d91a6833f1b741df8361065e067c3c58bee83631b740d2419f833e0efc1b085b10ab9006e00d9402834f166426c419f8dba0f2c3d485b10881067636e82f683371d346f540d18892034432d41758d8e39f2088c043228211cc0ba8f95207218c413840a5807a116c2f780a5022106662d28e3e832f00141a7800083230c1c0d740d984ba03620c7c5990b4e3892074c5e91e9603a20bec8ab088a0f442e886c70741055e0a0824b0f324cf490a8b111e7904ae12581570f1e1b7c095920682cf144423883030b5a043c44d86dd0f52130c25f81770c8e059a079c63b04ba03ca0b3c38d102501d62288517027201d49ae404f8a221144239806d039a190c99b892b009e059c29b817d07f9054e0a98f8082ab1b1c3bc8155083e19620c4c4ab198d061601785d3062506063c8836082fb144425f856d04ea1e4c2a3417b885e3a0a0acc24b078250840ac926506d5059635d94a082b71aec73c4159a4b63f14a2e82b682af42e48b0878f06dd04761b38e270b2638b208cc58d1cf9045e2c68a5882231aec2f0840922b10416223931e81c32324270800b0ee60fac05b40d1920e02b2065c2470a3a057458d92ae80b71dcc3bc82c480b30b7c1269307026e01045d18b9f209e0cf43ca8370809b046408b833d01360162020c2df054100fe16f8c31287644bc90680e10615007e0218171037e0b8c184903c802b100c83e4005800a390401f8011009a43ac00280150d5e007c020811d00b5010600f8445007e004402690eb000a010202dc4d31c9101067248e4d0aaa390a01fc04d1de2001402d8efd21d601c40688eff03ce00543578f05089246ec46688b521aa010401f88cf10da36c4372855501960414776405b800a01347788eff1e0a4f6c86481811dd901360028e41002a018c00286af003e1114026805b081e055c4a18e2f1c92017e119936880b70134008801f002a018c00286af1c8e232c02d801111962f1471780150d5e019a026c01f002a018c00286af0dca0f0c02685b3028247443c88fb7037237cc9258d6327062042026c01f002a018c00286af1bb6392c723845d009a016e05a8df2809b06cc0be8e48803f3914002c01500be007c002804d1ada032c031805b0dc901368e0800580be001407784510022007c9ed8043006e) (ReplayFast.packedGroup 6 0x4472d803d1caa01c41c088d5123618ec12e90631cba0efc09592070f1e04cc09e92ed02b100f60038011007a396c71e8e7f088a00cc03980671d0d00f601e805f00a6011a033c007000a1b7c0d24047800e00142068445008e0974a0e878d0dbe0f2c2d9823b05824cec494405f800e0014206844507a219340728d611c72358c8dd863b1be2233498d93f71c0e41ac1bb4053881a111402f4047881a111474093fd26d100f600380051cae38c40088413007a46ec20d825d037a092c1df81410f320dbc09583351cba0d4411c403d800e0014467886d0c7609740de907f047208ec19a92528027004c22e803d008e014c02dce1b00ce3892029c013007a387a023c013007a144470f844508ba001c0088e1b1c56103404393691c3a22b446884832662160c68286df290e0f04494403d809211ac24b845d000e00140158163007a10341df8053220e011c01983e3115a23442418583034e1b7c02bd2070f1e0fb4a4340479c6e02d46f8403d8056001c002804908d6125c22e80111cb638c472a84132452233c43680531bea049431d825d037a382c0c982388057250c003401380260002013c0070022036c71e4013800e001422e84150826004c222894300ee12ac8838ccb0dbe069c06188cf1156445c01583e28027001c20980111cb60f547284007800e011c778801304f600140e940138026011c77880071a6d004e02b8013000e38a402380070446091c04a8dff00624f8c3578ef11bce11741df8d8901ca040c6b1849f222e39dc73e88af028216bc0b0883d036a485470a816901da024c7ae80b7059e4832009c057007a11fc24084790d5e011c7788445000e36247148de71c760efc019805b1cee12641f188a9115e231c7c2801301f6014c0668f29027a39f42da814703a213fc27085671cca1dcc3ce8049165e3ccc92c89dd0191004e02380071c7600cc222803d08fe015c2408e2900b639dc24c83e3115e3e1445483bf08f20f442558dff242e38540098e7d09fe1384446863f0bc6429465586d105ce227c479877b05a21c4c64382e51a01004e09983bf000e3624072815f0a3a4abc0b081af02ba484c00980270b623d74496817b04c6027202dc6af000e0694284403d80ae001c71480471de2001c6f3845d008e001c71d8033020639dc01e80c3119e22ac06e403d8282001c1df85830b4a04640da81b902c2033474281690079015e00380051dad01562228ab2808f001c72c403f80763d7a006c137007d001e0038ef100ae001c77882cb008a1b1c02d80071de2003403c8449081a011c08b8483119e0034003840d1de201e40be8b30808f001c206805b1de2003403c8449011e163424188cf1156011c11180071de24724018819900a9023e6f280851c4d016e363805a8117417c058841480b7011c11193f7000e1034778800d00f211242e8805b022e441c0b7405b80b6001c206804704463bc40068079089217449f18595048e02542c68483119e22ac1f283e1006212546e98d5123a204243708df704ce02c202dc007081a3bc40068079089205d404588cf0906016c08b408b801a011c1118007089222ac5a38247012a37f202dc00d1b0a011c11185830b4a3a040c683cb0b2a091c0d8814123a248540df81b5186a01fc54d405784f60112023c007214a3bc4006807908921034023811716663e041f084991c6d011e02380071de2011400390a51de2003403c86c7081a112402b80e3089216349cf8e1a80af1034224858d0906233c46a88ab103e3e041f283e1006212546f88f6901f604fc10894350c5e1d3471f4047800e00341bd8e38800f001c020c27b008d001e0068e5700b6395427f844908261b1c8dd88cf1072238c720805d08b2010402480a100ae3d3495480ed1bea44748d2811f077e091c31a913b000e038202dc00d1cae112420986c72376235448d8e4100ba35b402080490596028402b82231e9a4c2407c859527c60944a168e5b0dc246240ef91d10bd62c7202bc00d1cae104c2c6845904c238c2020c00d089239047288e5700ba1b1c0848ddc801b010400680ef0089011e04480051c3d011600281948083003400280d68053099c01480aa805f04dc020400d808e00340178b31031e04d4111840d089217440a288b1115a15fc4688155008a0674682404580ba112406f88cb27cd00be0068047008a11ac024849700a6441c017827b05960174224840d00ae088c2ca93e31e9a4c2435780f9285a232c2cc8483119e22ac8a34057801a1034023804508d6012424b8053220e00bc1e8805d0892429402b88b1115222bc456857f1f0a2344293808b033e069c3638483083a117402d85328117232c71e80330d8e040a022c00d008e011202bcf81237237c2022c40d077e060c13d82cb082a01dc88384ab1946015c01b82230b2a091c9f18f5f1ece32745eb804503d20b842ef808b205a1bf4a16408b862e00dc0e488f10dc233240fc87bd0432219c1734057a14a178c02b4077806a03ec09e80532126031a02bd107031100be006805d008e378c6c0845d00a610346fd9117115a23440f78e7b005e067c73c402f801a011c206805d1bc611746c080531bf6445c45688d103de39ec0178049077e16c40b08e1111520f44881850f0a1a01746f19117115a2344206845d08921ad431981ef1cf622c448d857f1afe)))) (q (q (ReplayFast.packedGroup 6 0x394c41784110062127c12e89431cda050401e8e0f0a2e41dc73981290f3e163c01f802107ce173c2eb8e35044609247a680cf259100862c7879f0d7222c445488af123623b446388df20c61a443f384fb084217c40108566807f145c83b92bb01821ee49448d30807b000401880930a16053c01e884d107622b41f385cf0bae38d411182491e9a07ac07690d8807b024c0868335045900ee0008de10002388c72282cb011a20c47298411000239bc72985d11bf2127c1e884170d6218cc2348d731aee431c46188b10afe207ca05875d007616bc2d98e6d1ce604a428387770c5217b4377403b8002394c6fc8e6f082e431c458891b0c6611a41e8849f0ba2230c27e803100d608ec45481410d6235e433f803b1cda4c647079213257624b426e825120b2418c2af85571ce646649c7403b800237e40a08e6f1ca6174420b90c7116215fca0587730a9618cc23483d1093e230c27e854d084a1d7448d86b11ae635dc12e90590d1a1e742f691eb1fc23ebc0af871107ba383a00cc02b00260064000867f1c46391472f85ef0002105472f840b027e158401a83f901f6402c7cc94771cda3264a414019803200ae13d8022804f09ec00240238002001471140198032003c00980011cbe0004722801f800217bc7b78de11bf248ac24f8031116e22ac1f385cf0bae38d412482651ce61ae41014019801e00042088de11bf2476472f8187218d004e0008e6a801f00047294007800239bc5fd8de0800300040078013011201740028007002238aa009c05d000e0044726400f8002003c00380111bd100060098089003211141e8801304f60014361845b000e00440008023004e10340c78e25263e015446788cd1bde18ec7be91531c4e007c7024027802609ec00280268047001402d4001802609ec00280010046009c0368037000a001c008803b022206a2013c00f1bad008e00c8013004609ec0028001088a001c008817307fe3cbc70d402380321114009827b000a003c2068f2f1d1d00660208013804e0064009802b0b4e008c22283d1001e001c0088e471bb607d41c084991be6233c46688e326c6448c704801f1c9100ae01184450032004c209800f1bb635a42d3931f119e22ac88b8df3000e009c01b8023088a004c00c81830c9a039401d8197082a1554196847301d5009e01184450026104c00c845f1c5d008e72080138032116c01185a702c6004c206931f0d76233c455800700ba003c206816326d200ac1118de3004e12641f085cf070d00ae0078dd880470064009805d001e103422285a7263e233c455911700560f446e9845b000e1aec2d381830c76243c27e931f11a2235c46688b50492088c01e80491e9a03b407b803f0046484201fc05d001e379498d8dd502722d72011c46b0092017400780071a9a114432680e50022008c2f481cd07fa14dc25a825f033613e201ec05d001e377c20a803f250500ae206800f088a01742d3931f119e22ac9b48dd880330064015403b806e01b4003864d01ca004402781a88057001470e4019801e017400980191bae017420686bb08b600ac11193f7004d00ae02e86bb08b6003c0a84027801e374c6f18aed00a9006600c800f00ba375a00cc0070032088c124803927ee01740078dd3031637aa012c3bf1f6d0066003800f00ba10342228dd926d222b4468931f0b06055a009c05d1bba003e04380070022003c7269315001e001c00880191cf2166400982490446396c209845d27ee00e47008e870da2015200cc00f000e00440389317000e004c1248223001e004472d93f7007200ac0b2807c801f021403880450026006422e8025081a003c000803d009212649148f4d008e23440768e2d11ae06aa007c007081a092411184470a4a00e49fb81a7220e041446788d11156235c85e83e11c06173c0d5800f01da3d32012c0070026092411180190a4a387c12e803927ee44742098381004e3974468804911ae0c1c7a6401980e201140098007003200ec2068445009200441118249008e009402b805300be3414713811d0b7a1d343cf8d3124ce4ecc15b405f800e004c0248047002205942068445255202a407984d480af389473d92a9031637ea029c013009211ac0238f4d01da11740158d05007a16943a693310c76097446a88d11236235c34690e509f1011e0098f4d000e0924111807100221b7c15d82c1076a078201dc013003201240038087006e193407280111c3e35b47208e5525524c2411182491e9a114407c802b1cae163401c80251cba16541df81410f32499c1b7899309422e4c1c881a324ca0b2404f8fac80731b7c8af40198026001c01b80710c9a03940088001008a088c12493f7082610549918c9d1ece01a400c803b03d21aec163859527c6521c12886670cc2199401380471286475c23b80a90722073426a80650a2e164c01c8d54808f1aec73081a70149009e35d8e5d1ca216940524013810a004c013803d800e004435d8e2a804f00f40238007000a00440b2815b004e0f2c35d8e3d1cfe00cc27f8227023e04aa023c0070d5e00440d28164804f009c003403d8d76001c00280110d5e1b4474383cb0b62015a013c0110d76396a009c013004e387c2228e1b1c4e11742c6840d0159009e22e803d008e009c08b8163081a120c46788cd115607549b48f7d1c6d011e00380051cae) (ReplayFast.packedGroup 6 0x5fc2538d2301ce3d142ef4021809e01c40a681b70a16010405f8056802f013c2c8805f001e174400b80550b7a00043628d291f22348200bc02f00560b2c00d80710042145c09c8fd903b2005c5c7853d094e1d5c3254021801e017c2e8804f08ce1644208801b005e007c01591d9059601c402b81790a1640bc022846d007223bc9ab8dd1096a1e748ff8635007612540a1879127123014010403980be47649484017806a01bc28b8139012e3f640ec912f171e05fc25384a5259a416c18287572066031405d8415002e2442017c00f0596006c03891d9008e017c078849f0822431c8d688af00ae237c01e8039009e164467b93ab09f6011425a874908da01241fe8001006201843508635005e010411182ee80c31e445974039808e03c424f8411218e22bc46f803d005611c401c842b00ee0154087889b0f5212d40738be109ee0f1c3a4939a807b1b7401e4039808e10448d6805700de431c45788df115222d424f80f1007201141f884b5021e00f603b8054807300ac03b8055021e16b43d484b5097e13dc3238749101900be226813b0a2e176484d8241037a22c42bf886310e6197c0eb919b0ee60b3c19a935102360db404d8b6a803700fc009800300ca003c24c844b0036017c208802f009e119c27f85d10c6a00ea017c25700ae14740f188b110e605ac017833506f20102010d42d0d510076111857c8037003c023805f0822167463790bd0ee61de4457805511be0f0436e81150e92029a00cc37d0a2e01bc5e68b14801b112c1e88423207d000e001801900e20652004c12300ad001ea22853722ad000e00680470006002403880070032016c0078525005609ec165841104ae016402b400d800600241248223001e006402d8071000e049c07880370b3a112c24c867f08222d1c89a93ab05da22a402784b5059e22d40f5920d03d200f485b801d1fae0112004c46900e2001c00c805b0b3a003c24c844b00be18cc01080570006088c01b802b04f60b2c33f84110ba2078c083803b116222dc27e84ff0afe00f402786ab008a08ec02480d3001a0402001c00f00e2006c003804100ea058c24c803308220f8c12b88b11152015c43988b5007a01140248003008e00d430081bb0c7609747be8239035a013a001c0450066126420883e3115e20f445485d70b3a019c030913501e2049c10693ab03ee000c02784210a06140425a800901220b4423584bd07fa23642f5848511f10086091814910c24d8a00cc005003214940438021030601c400784990036013c1248585044600e4000806b0b6a33f401384aa8033060c0388018810f003c8ec83d1030601c4010804f0032017c27f8633282622a40f1402180e2060c010406b806e02ba034cbf1010d0056225801480971184089403b87a2230a013d22500090086013800700360084024852508d2003c0b1800508221264111803b1e9a011c0768b47115e20f446f863b0096015c034805f049200e402a80010b3613ea034c03100d608ec86d92ae80430b2c00d8007004200dc292867f0056003c0028415008a417c24c82230bde0bfc03485fd01f612ac664400b91d6238447291231076002c059401b80b600140038041011a02242ad802b08d219fc01a80fb077e04f400d9459009e16d427f812b00be113c319800f07a21264928913e811b016c0448007008e0104234800f02c60f4420890bd116222a4439825d0c76448c0de82390096013c19a8c8300ad02262928018810f248494480c880fb104441b4007800e004a03bc5a925fd00862058020807b102c9154007800e006200fc1470292007a003c183000e065200fcfd900ad001e03a8023000e01dc1248049006e088c007855b005619fc7a6801f01ee03f403e8085242217a401e408585c63f6488a81c1244101f6124878d0dbe09942198a9505760b042ee85db04ea026415a401f80923d3420881830cfe011c8d6801e80ef003c33f91d900ee01e6111819880ef01247a684110306011c7d8801f80ae4d840804007801e011420a8007003e09241118180800f01140078411000d01d60c1819500ee010400780330bae104401184690ab600ac0c18799049601e4024863b04ba06f403e807b0d5e1b7c00080870bd600f403785c523ca01d201ec0550b5200040a187990ab6008c015818300ae052401e8084810f18ec316891c810b015433f804f0b7a05e48b08bb0807b1144288846b17fe153c1fe92890a6e21944d8803c80fb1e640078047093e0f9c45888af10e620f411c812d066a015c29f813b137233e41b8407984961044011802b008a007c915807b117a1abc36f881f0002415a03bc041001e00cc2eb841100be18cc35893a680e700c424f80931f6a0f9a000c0010251019e0008d7280cb00047384061800235da02fc0011cdd016e0008e2280af00047074055800239ca029c0010119013e0008e6c808f00046fc40458002397a020c0011c6900fe0008e44805700046bc402380023782010cf6f1ca100660008021003239ac00080231c463784015803b1c6900f62358511039900ee02492a8805700047298411005604fc1258277025239cc33f803501f600941fc804920d20efc03081af1cda01443ac82ab0e721e7c12e8c8080570004019810b1cdd008601580190026000401d8de108d235cc6bb8e231c8a37e433f8049011a)) (q (ReplayFast.packedGroup 5 0x3bc422880f100121254021883b11ae04b402b85170b8a160c27a84b50972013c0b88395268e0e44005401587fe011c01884950bae08541f388b110c608ba003c001030600540038001008600d4004805d0006003c015803f00ca3bc400c80411ee606f494940198f32050c12682df00f6006c1b9880b0dd1001e0008043006a0174004823b0022000c015800f1de201ec00d80070dd2202c16f80b88023005400040078022000c22884a5094e01b410290df000e01ec00c801b0b7a202c05c85e505b2269c62a401b88a2129c0368205000e1e640a185c50a9a14548288c55017a0e2200cc06d06a500260008009002b0044778800e8013000402e803f0002003c77880030a7e0004001800f00ba001402d8ef1002a010400c805500c6014401b80090002017400281108033104412f804f0a7e015c0a588370012011a00ac00f00ca06f411e81308027016c02b8121008d002e239806d0a2207348aa85810b5a1a7c00587b48003000401140038002000a006c7090dea176c20c400b8a361da40e6400988a2050c29a87991779000e011805d000a3b1c002800301de003a001c03f00b600240018065008e003c0068057024e4c340238163001e013c078803100150036093812d10824a6a004c05b006a01b4021820502c60194015800f0c76004c02c805700121414208800d046a11940a39141009d004e24c80430b3a01047b9803310de21c44568f85002a0f8c9b1804507fe015c17a870c8007441c88c40018006004400e805f002600640238001000a003c20885d103c6009c00d88b0803300040078411089a431c458800f0062006200ec001000a017c007801d006a03ec09f8025286a51dc1df8055035e305c07d80a3000a09ec0c185d10e9a009c03485e3162e32dc68b805306320354418884501e90076007805f089a104402390c7116200c40008019800a174400c801b8082218c2bf844d26ea09045c58b7504a2084435783bf057d006600785d1000a156c0158037044618d404582670766417415b86af26fd005e03785170399000602d80030022020c80980010007000c0324001803600bc00782cb00e2005c208805f23b2174400086af00f2054c02040018822017c00c801f00aa00040a180690ae200742f1401f88e2043c44d80e702ee0e5c014843f0856059a00cc05f005604e404b8fd902da006402a800100d21b146758571082a178c0249197010900667ec816d012e04e42d6801908563e1c462942c803301bc2388018802f003c208801b005e007c02f8071009e16440108045002e174436e85bd000200e40bc8ba91f222eb201cc51702723f640ec912f00d2) (q (ReplayFast.packedGroup 3 0x16a000c00500ba0002001c0110006001c0238065001e0024022840300162454000805d009600fa004c00d0002003c778805d0022000c0038043001211bc90e91e9090e004c28b85c5182e02040d0934680270004237806500ba00fc023806d0086015c096883f10e63dcc0208037025d00360008183001e3bc402e8011000e011c078855b0056000c036804300120ffc00a8041049a1054237800d00ae004c03e8073028e052c2e78081009e150403f84e71fbe018a006c00d049a00dc22885170276171400b864500320ff42438af9182e013200cc5e901d2027c01640158002003c02e803f000e0054004400b8002) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34441 : (runProg 6 (evenMask 217) (s34441,get4 s34441 0) p34441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h30 h44 h52 h68 h70 h85 h94 h98 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3304,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),Z4356,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1819,Z5409,Z1819,Z1819⟩,⟨(R u52 Z2648 52),(R (R Z6915 u6 6) u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z352,Z3566,Z352,Z352⟩,⟨(R u8 Z1204 8),Z4560,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2031 8),Z5585,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2811,(R (R Z7030 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨(R Z614 u108 108),Z3795,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1388 91),Z5013,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z5804,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2938 121),(R Z7646 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,⟨(R u27 Z1565 27),Z5177,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R (R Z6080 u6 6) u70 70),Z2434,Z2434⟩,(R u94 Z3188 94)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,Z4404,Z1026,Z1026⟩,⟨(R u37 Z1885 37),Z5463,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2664 52),(R (R Z6937 u6 6) u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z455,Z3616,Z455,Z455⟩,⟨Z1223,Z4610,Z1223,Z1223⟩,⟨Z2134,Z5705,Z2134,Z2134⟩,⟨Z2850,Z7116,Z2850,Z2850⟩⟩,⟨⟨Z672,Z3833,Z672,Z672⟩,⟨(R u91 Z1422 91),Z5076,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z5839,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),(R (R Z7746 u98 98) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z809,Z4212,Z809,Z809⟩,⟨(R Z1627 u30 30),Z5273,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2450,Z6224,Z2450,Z2450⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1102 21),Z4460,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1904 101),Z5491,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2729 101),(R (R (R Z6972 u6 6) u70 70) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,Z3661,Z499,Z499⟩,⟨(R Z1253 u72 72),Z4658,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2211,Z5751,Z2211,Z2211⟩,⟨Z2868,Z7259,Z2868,Z2868⟩⟩,⟨⟨(R u94 Z713 94),Z4052,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1483 94),Z5098,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2368,Z5866,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7836,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4264,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1647 94),Z5334,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2511,(R Z6552 u98 98),Z2511,Z2511⟩,Z3266⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3491,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1180,Z4516,Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z5541,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2780,(R (R Z7003 u6 6) u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z550 91),Z3742,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1351 94),Z4708,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u44 Z2233 44),Z5775,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7463 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,⟨(R u94 Z1543 94),Z5151,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2401,(R (R Z6048 u6 6) u70 70),Z2401,Z2401⟩,(R u57 Z3118 57)⟩,⟨⟨Z922,Z4308,Z922,Z922⟩,⟨Z1733,Z5382,Z1733,Z1733⟩,⟨(R Z2589 u116 116),(R (R (R Z6893 u6 6) u70 70) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),Z4364,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1824 52),Z5415,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2652 52),(R (R Z6920 u6 6) u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u8 Z373 8),Z3572,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1208,Z4572,Z1208,Z1208⟩,⟨(R u121 Z2096 121),Z5663,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,Z7047,Z2824,Z2824⟩⟩,⟨⟨(R Z640 u5 5),Z3813,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1392 91),Z5021,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2290 37),Z5809,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2942 121),(R Z7651 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z780,Z4178,Z780,Z780⟩,⟨(R u91 Z1580 91),Z5181,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R (R Z6092 u6 6) u70 70),Z2438,Z2438⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u116 116),Z4412,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1891 101),Z5468,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2668 52),(R (R Z6943 u6 6) u70 70),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z471,Z3632,Z471,Z471⟩,⟨Z1232,Z4620,Z1232,Z1232⟩,⟨(R (R Z2164 u98 98) u108 108),Z5718,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2856,Z7170,Z2856,Z2856⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z3861,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2335,Z5847,Z2335,Z2335⟩,⟨(R u121 Z2976 121),(R Z7767 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z816,Z4226,Z816,Z816⟩,⟨Z1631,Z5292,Z1631,Z1631⟩,⟨(R u44 Z2454 44),(R Z6364 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3245⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z4472,Z1134,Z1134⟩,⟨(R u37 Z1908 37),Z5501,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2740 101),(R (R Z6977 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z508,Z3668,Z508,Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4666,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),Z5756,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u52 Z2872 52),Z7341,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z726,Z4068,Z726,Z726⟩,⟨(R u94 Z1529 94),Z5106,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2377,Z5872,Z2377,Z2377⟩,Z3052⟩,⟨⟨Z883,Z4276,Z883,Z883⟩,⟨Z1651,Z5354,Z1651,Z1651⟩,⟨(R u121 Z2525 121),(R Z6606 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3512,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1184,Z4528,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z5552,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2792,(R (R Z7008 u6 6) u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3747,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),Z4716,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2239 44),Z5782,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7482,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,⟨(R u94 Z1547 94),Z5155,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2407,(R (R Z6056 u6 6) u70 70),Z2407,Z2407⟩,(R u121 Z3142 121)⟩,⟨⟨Z930,Z4320,Z930,Z930⟩,⟨Z1737,Z5387,Z1737,Z1737⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6899 u6 6) u70 70),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3313,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4378,Z989,Z989⟩,⟨(R u52 (R u44 Z1832 44) 52),Z5424,(R u52 (R u44 Z1832 44) 52),(R u52 (R u44 Z1832 44) 52)⟩,⟨(R u52 Z2656 52),(R (R Z6926 u6 6) u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3589,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1213 8),Z4588,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2109 121),Z5673,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2831,Z7076,Z2831,Z2831⟩⟩,⟨⟨Z650,Z3818,Z650,Z650⟩,⟨(R u27 Z1396 27),Z5033,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),Z5815,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2946,(R Z7662 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z789,Z4188,Z789,Z789⟩,⟨(R u91 Z1590 91),Z5187,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2442 44),(R (R Z6100 u6 6) u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4428,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5477,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,(R (R (R Z6949 u6 6) u70 70) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z480,Z3639,Z480,Z480⟩,⟨Z1240,Z4632,Z1240,Z1240⟩,⟨(R Z2168 u98 98),Z5735,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u52 Z2860 52),(R Z7205 u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z698,Z3874,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,Z5851,Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R Z7774 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4242,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u94 Z1636 94),Z5297,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2471,(R Z6456 u98 98),Z2471,Z2471⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z4488,Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5506,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2764,(R (R (R Z6992 u6 6) u70 70) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z512,Z3691,Z512,Z512⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨(R u44 Z2225 44),Z5763,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u52 Z2876 52),(R Z7426 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z742,Z4088,Z742,Z742⟩,⟨(R u94 Z1535 94),Z5129,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2381,(R (R Z6036 u6 6) u70 70),Z2381,Z2381⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z901,Z4286,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5369,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2553 52),(R Z6624 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3274⟩⟩,⟨⟨⟨Z300,Z3522,Z300,Z300⟩,⟨(R Z1196 u85 85),Z4540,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z5568,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u44 Z578 44),Z3754,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1379 91),Z4726,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2243 44),Z5789,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2930 121),(R Z7522 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,⟨(R u94 Z1551 94),Z5162,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2420,(R (R Z6068 u6 6) u70 70),Z2420,Z2420⟩,Z3155⟩,⟨⟨Z934,Z4332,Z934,Z934⟩,⟨Z1787,Z5394,Z1787,Z1787⟩,⟨(R u52 Z2601 52),(R (R Z6903 u6 6) u70 70),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1010 u4 4),Z4392,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1875 37),Z5457,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2660 52),(R (R Z6931 u6 6) u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3596,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1217 8),Z4600,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2128 44),Z5678,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2839,Z7109,Z2839,Z2839⟩⟩,⟨⟨Z668,Z3823,Z668,Z668⟩,⟨(R u27 Z1400 27),Z5067,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),Z5829,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z7685,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4200,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1597 91),Z5194,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2446 44),Z6188,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4444,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5487,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),(R (R Z6954 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z485,Z3645,Z485,Z485⟩,⟨Z1249,Z4646,Z1249,Z1249⟩,⟨(R u44 Z2175 44),Z5747,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u52 Z2864 52),Z7232,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z704,Z3881,Z704,Z704⟩,⟨(R u21 Z1467 21),Z5092,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2354,Z5857,Z2354,Z2354⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7807 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4250,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1643 94),Z5325,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2484 u108 108),Z6488,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3262⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3460,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1158,Z4502,Z1158,Z1158⟩,⟨(R u37 Z1960 37),Z5533,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2774,(R (R (R Z6998 u6 6) u70 70) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1345 94),Z4692,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2229 44),Z5770,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2887,Z7432,Z2887,Z2887⟩⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,⟨(R u94 Z1539 94),Z5144,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2388,(R (R Z6044 u6 6) u70 70),Z2388,Z2388⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z911,Z4298,Z911,Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5376,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2560,(R (R Z6887 u6 6) u70 70),Z2560,Z2560⟩,Z3278⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3539,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1200 u85 85),Z4548,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u8 Z2021 8),Z5581,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2803,(R (R Z7025 u6 6) u70 70),Z2803,Z2803⟩⟩,⟨⟨(R u68 Z596 68),Z3765,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1383 91),Z4914,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2248 44),Z5796,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z2934 121),Z7533,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,⟨(R u27 Z1558 27),Z5172,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2430,Z2430⟩,Z3172⟩,⟨⟨(R u27 Z945 27),Z4344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z5403,Z1814,Z1814⟩,⟨(R Z2642 u116 116),(R (R (R Z6909 u6 6) u70 70) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z4358,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z1820 44),Z5410,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u52 Z2649 52),(R (R Z6916 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3568,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1205,Z4564,Z1205,Z1205⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨Z2813,(R (R Z7034 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5014,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z5805,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2939 121),(R Z7647 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,⟨(R u27 Z1566 27),Z5178,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R (R Z6082 u6 6) u70 70),Z2435,Z2435⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1027 68),Z4406,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5464,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2665 52),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z459,Z3617,Z459,Z459⟩,⟨Z1228,Z4612,Z1228,Z1228⟩,⟨Z2135,Z5708,Z2135,Z2135⟩,⟨Z2853,(R Z7128 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z675,Z3835,Z675,Z675⟩,⟨(R u91 Z1423 91),Z5077,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z5840,Z2325,Z2325⟩,⟨(R u121 Z2973 121),(R Z7756 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z810,Z4216,Z810,Z810⟩,⟨(R Z1628 u30 30),Z5274,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2451,(R Z6254 u98 98),Z2451,Z2451⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3433,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z4462,Z1108,Z1108⟩,⟨Z1905,Z5492,Z1905,Z1905⟩,⟨(R u101 Z2732 101),(R (R Z6973 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3663,Z501,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4660,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨Z2869,Z7280,Z2869,Z2869⟩⟩,⟨⟨(R u94 Z716 94),Z4054,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1499 u85 85),Z5099,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,Z5869,Z2371,Z2371⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z866 65),Z4268,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1648 94),Z5337,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2516 121),(R Z6560 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3495,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1181,Z4520,Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z5544,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2781,(R (R Z7004 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z554 91),Z3743,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1352 94),Z4710,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u44 Z2235 44),Z5776,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2907 u116 116),(R Z7467 u104 104),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z757,Z4120,Z757,Z757⟩,⟨(R u94 Z1544 94),Z5152,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2403,(R (R Z6053 u6 6) u70 70),Z2403,Z2403⟩,(R u121 Z3132 121)⟩,⟨⟨Z924,Z4312,Z924,Z924⟩,⟨Z1734,Z5383,Z1734,Z1734⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6895 u6 6) u70 70),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z4368,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 (R u44 Z1826 44) 52),Z5417,(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,⟨(R u52 Z2653 52),(R (R (R Z6922 u6 6) u70 70) u98 98),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3574,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u8 Z1209 8),Z4576,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2100 121),Z5667,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2827,Z7056,Z2827,Z2827⟩⟩,⟨⟨(R Z643 u5 5),Z3814,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),Z5022,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z5811,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),(R Z7652 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z783,Z4180,Z783,Z783⟩,⟨(R u91 Z1584 91),Z5183,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2439,(R (R Z6094 u6 6) u70 70),Z2439,Z2439⟩,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),Z4414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1892 101),Z5469,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2670 52),(R (R Z6944 u6 6) u70 70),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨Z1234,Z4622,Z1234,Z1234⟩,⟨(R (R Z2165 u98 98) u108 108),Z5719,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2857,(R Z7178 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R Z694 u30 30),Z3866,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,Z5848,Z2341,Z2341⟩,⟨(R u121 Z2977 121),(R Z7770 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z819,Z4232,Z819,Z819⟩,⟨(R Z1632 u30 30),Z5294,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2455,(R Z6453 u98 98),Z2455,Z2455⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z1136 94),Z4480,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1910 37),Z5503,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2748 u85 85),(R (R Z6979 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z509,Z3670,Z509,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4668,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z5757,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2873,(R Z7356 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z728,Z4072,Z728,Z728⟩,⟨(R u94 Z1530 94),Z5111,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2378,(R (R Z6030 u6 6) u70 70),Z2378,Z2378⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨Z894,Z4278,Z894,Z894⟩,⟨Z1652,Z5356,Z1652,Z1652⟩,⟨(R u121 Z2529 121),(R Z6610 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3271⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3517,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1193,Z4532,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z5555,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2793,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,⟨(R u27 Z1372 27),Z4720,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2240 44),Z5783,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7486,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,⟨(R u94 Z1548 94),Z5158,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2414,(R (R (R Z6062 u6 6) u70 70) u98 98),Z2414,Z2414⟩,(R u121 Z3143 121)⟩,⟨⟨Z931,Z4324,Z931,Z931⟩,⟨Z1765,Z5388,Z1765,Z1765⟩,⟨Z2594,(R (R Z6900 u6 6) u70 70),Z2594,Z2594⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z993 52),Z4380,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 (R u44 Z1835 44) 52),Z5427,(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,⟨(R u52 Z2657 52),(R (R Z6927 u6 6) u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3591,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1214,Z4592,Z1214,Z1214⟩,⟨Z2112,Z5674,Z2112,Z2112⟩,⟨Z2834,Z7079,Z2834,Z2834⟩⟩,⟨⟨Z657,Z3820,Z657,Z657⟩,⟨(R u27 Z1397 27),Z5039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),Z5820,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2947 57),(R Z7665 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4194,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1591 91),Z5190,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,(R Z6138 u104 104),Z2443,Z2443⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4432,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5478,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),(R (R Z6950 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3641,Z481,Z481⟩,⟨Z1242,Z4636,Z1242,Z1242⟩,⟨(R (R Z2169 u98 98) u108 108),Z5736,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2861,Z7209,Z2861,Z2861⟩⟩,⟨⟨(R u94 Z700 94),Z3875,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1446,Z5086,Z1446,Z1446⟩,⟨Z2350,Z5852,Z2350,Z2350⟩,⟨(R u121 Z2981 121),Z7789,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z826,Z4244,Z826,Z826⟩,⟨Z1640,Z5318,Z1640,Z1640⟩,⟨Z2477,(R Z6462 u104 104),Z2477,Z2477⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),Z4492,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5507,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2766,(R (R (R (R Z6993 u6 6) u70 70) u98 98) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u27 Z518 27),Z3692,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1329 u30 30),Z4680,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2226 44),Z5764,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u52 Z2877 52),Z7428,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z744,Z4094,Z744,Z744⟩,⟨(R u94 Z1536 94),Z5134,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2382,(R (R Z6038 u6 6) u70 70),Z2382,Z2382⟩,(R Z3100 u116 116)⟩,⟨⟨Z906,Z4288,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5370,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2554 52),(R (R Z6884 u6 6) u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3275⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3524,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1197 u85 85),Z4542,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),Z5569,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2800,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u44 Z584 44),Z3756,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1380 91),Z4728,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2244 44),Z5792,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2931 121),(R Z7525 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,⟨(R u94 Z1552 94),Z5163,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2421,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2421,Z2421⟩,Z3158⟩,⟨⟨Z935,Z4334,Z935,Z935⟩,⟨Z1788,Z5399,Z1788,Z1788⟩,⟨Z2632,(R (R Z6905 u6 6) u70 70),Z2632,Z2632⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z4394,Z1016,Z1016⟩,⟨(R u37 Z1876 37),Z5460,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2661 52),(R (R Z6932 u6 6) u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1218 8),Z4602,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2130 44),Z5689,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2840,(R Z7110 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z669,Z3824,Z669,Z669⟩,⟨(R u27 Z1401 27),Z5070,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z5834,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),(R (R Z7733 u98 98) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4202,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1598 91),Z5214,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2447 44),(R Z6194 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3205⟩⟩,⟨⟨⟨Z88,Z3415,Z88,Z88⟩,⟨Z1095,Z4448,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5488,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6956 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z488,Z3647,Z488,Z488⟩,⟨(R Z1250 u72 72),Z4648,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2181,Z5748,Z2181,Z2181⟩,⟨(R u52 Z2865 52),(R Z7248 u98 98),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u94 Z707 94),Z3882,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1470 u30 30),Z5093,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2355,Z5863,Z2355,Z2355⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7810 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z830,Z4254,Z830,Z830⟩,⟨(R u94 Z1644 94),Z5328,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2485 u104 104),(R Z6536 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3463,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u21 Z1163 21),Z4504,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1961 37),Z5535,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2776,(R (R (R Z6999 u6 6) u70 70) u98 98),Z2776,Z2776⟩⟩,⟨⟨(R u91 Z544 91),Z3726,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1346 94),Z4696,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u44 Z2230 44),Z5771,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2889,(R Z7444 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z752,Z4108,Z752,Z752⟩,⟨(R u94 Z1540 94),Z5145,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2389,(R (R Z6045 u6 6) u70 70),Z2389,Z2389⟩,(R u57 Z3106 57)⟩,⟨⟨Z913,Z4300,Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5377,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,(R (R Z6889 u6 6) u70 70),Z2574,Z2574⟩,Z3279⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3550,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,Z4550,Z1201,Z1201⟩,⟨(R u8 Z2027 8),Z5582,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2804,(R (R Z7026 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u68 Z602 68),Z3773,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1384 91),Z4917,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2249 44),Z5798,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2935 121),Z7555,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,⟨(R u27 Z1559 27),Z5174,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,(R (R Z6077 u6 6) u70 70),Z2431,Z2431⟩,(R Z3180 u30 30)⟩,⟨⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z5404,Z1815,Z1815⟩,⟨(R Z2644 u116 116),(R (R Z6911 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3306,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z973 91),Z4360,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1821 52),Z5412,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2650 52),(R (R Z6917 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u8 Z362 8),Z3569,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1206,Z4567,Z1206,Z1206⟩,⟨Z2086,Z5610,Z2086,Z2086⟩,⟨Z2815,(R (R Z7035 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z621,Z3810,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5016,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z5807,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R Z7649 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,⟨(R u27 Z1570 27),Z5179,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2436 44),(R (R Z6084 u6 6) u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1029 68),Z4408,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1889 101),Z5466,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2666 52),(R (R Z6940 u6 6) u70 70),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z465,Z3619,Z465,Z465⟩,⟨Z1229,Z4614,Z1229,Z1229⟩,⟨Z2150,Z5710,Z2150,Z2150⟩,⟨Z2854,(R Z7135 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z678,Z3837,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R Z7761 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z813,Z4220,Z813,Z813⟩,⟨(R Z1629 u30 30),Z5278,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u44 Z2452 44),(R Z6262 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3239⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3434,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1121 u6 6) u30 30),Z4464,(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u37 Z1906 37),Z5493,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2734 101),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z506,Z3665,Z506,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4662,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z5754,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u52 Z2870 52),(R Z7335 u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z719 u70 70),Z4060,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1527 94),Z5100,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2374,Z5870,Z2374,Z2374⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z872 65),Z4270,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1649,Z5338,Z1649,Z1649⟩,⟨(R u121 Z2519 121),(R Z6564 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3268⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3496,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1182,Z4524,Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z5545,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,(R (R Z7006 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3745,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1357,Z4712,Z1357,Z1357⟩,⟨(R u44 Z2236 44),Z5779,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7474,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,⟨(R u94 Z1545 94),Z5153,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2404,(R (R Z6054 u6 6) u70 70),Z2404,Z2404⟩,(R u121 Z3136 121)⟩,⟨⟨Z925,Z4314,Z925,Z925⟩,⟨Z1735,Z5385,Z1735,Z1735⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6896 u6 6) u70 70),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3311,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),Z4374,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z1829 44),Z5420,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u52 Z2654 52),(R (R Z6923 u6 6) u70 70),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3575,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u8 Z1211 8),Z4580,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2102 121),Z5670,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2829,Z7066,Z2829,Z2829⟩⟩,⟨⟨(R Z644 u5 5),Z3816,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1394,Z5026,Z1394,Z1394⟩,⟨(R u37 Z2294 37),Z5812,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2944 121),Z7654,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4182,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1585 91),Z5184,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2440 44),(R (R Z6096 u6 6) u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1051 21),Z4416,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1893 101),Z5474,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2672 52),(R (R Z6945 u6 6) u70 70),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z475,Z3635,Z475,Z475⟩,⟨Z1236,Z4624,Z1236,Z1236⟩,⟨(R Z2166 u108 108),Z5732,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2858,Z7182,Z2858,Z2858⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z3868,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u91 Z1428 91),Z5083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,Z5849,Z2342,Z2342⟩,⟨(R u121 Z2978 121),(R Z7771 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z822,Z4236,Z822,Z822⟩,⟨(R u94 Z1634 94),Z5295,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2464,(R Z6454 u98 98),Z2464,Z2464⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1139 94),Z4484,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1911 37),Z5504,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2753,(R (R Z6980 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z510,Z3689,Z510,Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4670,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z5760,Z2222,Z2222⟩,⟨Z2874,Z7387,Z2874,Z2874⟩⟩,⟨⟨Z733,Z4076,Z733,Z733⟩,⟨(R u94 Z1532 94),Z5112,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2379,(R (R Z6032 u6 6) u70 70),Z2379,Z2379⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨Z896,Z4280,Z896,Z896⟩,⟨Z1657,Z5361,Z1657,Z1657⟩,⟨Z2537,(R Z6618 u104 104),Z2537,Z2537⟩,Z3272⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3519,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z4536,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z5556,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2794,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z565,Z3750,Z565,Z565⟩,⟨(R u27 Z1377 27),Z4722,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2241 44),Z5784,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2915 57),(R Z7502 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z763,Z4130,Z763,Z763⟩,⟨(R u94 Z1549 94),Z5159,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2415,(R (R (R Z6064 u6 6) u70 70) u98 98),Z2415,Z2415⟩,(R u121 Z3144 121)⟩,⟨⟨Z932,Z4326,Z932,Z932⟩,⟨Z1773,Z5389,Z1773,Z1773⟩,⟨(R u52 Z2595 52),(R (R Z6901 u6 6) u70 70),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3315,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z1002 52),Z4384,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5428,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2658 52),(R (R Z6929 u6 6) u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3593,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1215 8),Z4594,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,Z5676,Z2117,Z2117⟩,⟨Z2836,Z7089,Z2836,Z2836⟩⟩,⟨⟨Z665,Z3821,Z665,Z665⟩,⟨(R u27 Z1398 27),Z5041,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),Z5821,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z7673,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4196,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1592 91),Z5191,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2444,Z6178,Z2444,Z2444⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3397,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4436,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5479,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z482,Z3642,Z482,Z482⟩,⟨Z1245,Z4640,Z1245,Z1245⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨Z2862,Z7212,Z2862,Z2862⟩⟩,⟨⟨Z701,Z3879,Z701,Z701⟩,⟨Z1447,Z5087,Z1447,Z1447⟩,⟨Z2351,Z5853,Z2351,Z2351⟩,⟨(R u121 Z2982 121),(R Z7803 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4246,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1641,Z5320,Z1641,Z1641⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6464 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3259⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3452,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u21 Z1152 21),Z4496,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,Z5508,Z1958,Z1958⟩,⟨Z2768,(R (R (R Z6995 u6 6) u70 70) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u27 Z522 27),Z3694,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1330 u30 30),Z4684,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2227 44),Z5765,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u52 Z2878 52),Z7429,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z747,Z4096,Z747,Z747⟩,⟨(R u94 Z1537 94),Z5135,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2383,(R (R Z6040 u6 6) u70 70),Z2383,Z2383⟩,(R Z3101 u108 108)⟩,⟨⟨Z907,Z4292,Z907,Z907⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5372,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2555 52),(R (R Z6885 u6 6) u70 70),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3276⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3525,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1198 u85 85),Z4544,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),Z5570,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2801,(R (R Z7022 u6 6) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R Z586 u4 4),Z3757,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),Z4730,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2245 44),Z5793,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2932 121),(R Z7528 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,⟨Z1553,Z5165,Z1553,Z1553⟩,⟨Z2427,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2427,Z2427⟩,Z3160⟩,⟨⟨Z936,Z4336,Z936,Z936⟩,⟨Z1799,Z5400,Z1799,Z1799⟩,⟨Z2639,(R (R (R Z6907 u6 6) u70 70) u98 98),Z2639,Z2639⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1018 68),Z4396,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1879 37),Z5461,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2662 52),(R (R Z6934 u6 6) u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1220 8),Z4604,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2131 44),Z5691,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2841,Z7112,Z2841,Z2841⟩⟩,⟨⟨Z670,Z3825,Z670,Z670⟩,⟨(R u27 Z1404 27),Z5073,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z5837,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),(R Z7740 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z804,Z4204,Z804,Z804⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u44 Z2448 44),(R Z6196 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1096 21),Z4452,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1902 101),Z5489,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6957 u6 6) u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z495,Z3649,Z495,Z495⟩,⟨(R Z1251 u72 72),Z4652,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2196,Z5749,Z2196,Z2196⟩,⟨(R u52 Z2866 52),(R Z7251 u98 98),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u94 Z709 94),Z3886,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1476 94),Z5095,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2366,Z5864,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7811 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4256,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1645 94),Z5331,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6538 u98 98) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3264⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3465,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u21 Z1164 21),Z4506,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),Z5538,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2777,(R (R (R Z7000 u6 6) u70 70) u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u91 Z546 91),Z3727,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1347,Z4700,Z1347,Z1347⟩,⟨(R u44 Z2231 44),Z5772,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2894,(R Z7450 u98 98),Z2894,Z2894⟩⟩,⟨⟨Z753,Z4112,Z753,Z753⟩,⟨(R u94 Z1541 94),Z5148,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2392,(R (R Z6046 u6 6) u70 70),Z2392,Z2392⟩,(R u57 Z3111 57)⟩,⟨⟨Z918,Z4302,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5378,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,(R (R (R Z6891 u6 6) u70 70) u98 98),Z2585,Z2585⟩,Z3280⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3563,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1202,Z4552,Z1202,Z1202⟩,⟨(R u8 Z2029 8),Z5583,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2805,(R (R Z7028 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z605 68),Z3793,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1385 91),Z4959,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z5799,Z2276,Z2276⟩,⟨(R u121 Z2936 121),(R Z7643 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z774,Z4154,Z774,Z774⟩,⟨(R u27 Z1560 27),Z5175,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,(R (R Z6078 u6 6) u70 70),Z2432,Z2432⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z964 91),Z4352,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z5405,Z1817,Z1817⟩,⟨(R Z2645 u116 116),(R (R Z6912 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z977 91),Z4362,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z1823 44),Z5413,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u52 Z2651 52),(R (R Z6918 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u8 Z363 8),Z3570,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1207 8),Z4568,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),Z5619,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2817,(R (R Z7036 u6 6) u70 70),Z2817,Z2817⟩⟩,⟨⟨Z634,Z3811,Z634,Z634⟩,⟨(R u91 Z1391 91),Z5018,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),Z5808,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2941 121),(R Z7650 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4176,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1571 27),Z5180,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,(R (R Z6090 u6 6) u70 70),Z2437,Z2437⟩,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1032 68),Z4410,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1890 101),Z5467,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2667 52),(R (R Z6941 u6 6) u70 70),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z469,Z3620,Z469,Z469⟩,⟨Z1231,Z4616,Z1231,Z1231⟩,⟨Z2162,Z5711,Z2162,Z2162⟩,⟨Z2855,(R Z7137 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z684,Z3854,Z684,Z684⟩,⟨(R u91 Z1425 91),Z5079,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2332,Z5843,Z2332,Z2332⟩,⟨(R u121 Z2975 121),(R Z7766 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,Z4222,Z815,Z815⟩,⟨(R Z1630 u30 30),Z5279,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u44 Z2453 44),(R Z6318 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3240⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3437,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 Z1132 94),Z4468,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1907 37),Z5495,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2738 101),(R (R Z6976 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z507,Z3666,Z507,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4664,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),Z5755,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u52 Z2871 52),Z7337,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z724,Z4064,Z724,Z724⟩,⟨(R u94 Z1528 94),Z5101,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2376,Z5871,Z2376,Z2376⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z878 u85 85),Z4272,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,Z5339,Z1650,Z1650⟩,⟨(R u121 Z2523 121),(R Z6570 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3269⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3510,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1183,Z4526,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z5546,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2791,(R (R Z7007 u6 6) u70 70),Z2791,Z2791⟩⟩,⟨⟨(R u91 Z557 91),Z3746,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),Z4714,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2237 44),Z5780,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R Z2909 u104 104),Z7478,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,⟨(R u94 Z1546 94),Z5154,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2406,(R (R Z6055 u6 6) u70 70),Z2406,Z2406⟩,(R u121 Z3138 121)⟩,⟨⟨Z929,Z4316,Z929,Z929⟩,⟨Z1736,Z5386,Z1736,Z1736⟩,⟨(R Z2592 u98 98),(R (R Z6898 u6 6) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4376,Z985,Z985⟩,⟨(R u52 Z1830 52),Z5422,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2655 52),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z406,Z3578,Z406,Z406⟩,⟨Z1212,Z4584,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5672,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,Z7068,Z2830,Z2830⟩⟩,⟨⟨Z647,Z3817,Z647,Z647⟩,⟨(R u27 Z1395 27),Z5029,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z5814,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2945 121),(R Z7661 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4184,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1586 91),Z5185,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2441 44),(R (R Z6098 u6 6) u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1060 21),Z4420,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1894 101),Z5476,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2673 52),(R (R Z6947 u6 6) u70 70),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,⟨Z1238,Z4628,Z1238,Z1238⟩,⟨(R (R Z2167 u98 98) u108 108),Z5734,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2859,Z7196,Z2859,Z2859⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3873,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u91 Z1429 91),Z5084,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,Z5850,Z2345,Z2345⟩,⟨(R u121 Z2979 121),(R Z7773 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4240,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1635 94),Z5296,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2465,(R Z6455 u98 98),Z2465,Z2465⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4486,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1913 37),Z5505,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2758,(R (R Z6981 u6 6) u70 70),Z2758,Z2758⟩⟩,⟨⟨Z511,Z3690,Z511,Z511⟩,⟨Z1307,Z4672,Z1307,Z1307⟩,⟨(R u44 Z2224 44),Z5761,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2875,Z7425,Z2875,Z2875⟩⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,⟨(R u94 Z1533 94),Z5128,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2380,(R (R Z6034 u6 6) u70 70),Z2380,Z2380⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨Z898,Z4284,Z898,Z898⟩,⟨Z1659,Z5366,Z1659,Z1659⟩,⟨Z2541,(R Z6620 u104 104),Z2541,Z2541⟩,Z3273⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3521,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),Z4538,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z5557,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2796,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u44 Z572 44),Z3752,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1378 91),Z4724,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2242 44),Z5785,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2929 57),Z7506,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,⟨(R u94 Z1550 94),Z5161,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2418,(R (R Z6066 u6 6) u70 70),Z2418,Z2418⟩,(R u121 Z3150 121)⟩,⟨⟨Z933,Z4328,Z933,Z933⟩,⟨Z1786,Z5390,Z1786,Z1786⟩,⟨(R u52 Z2600 52),(R (R Z6902 u6 6) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z1004 52),Z4388,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1873 37),Z5429,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2659 52),(R (R Z6930 u6 6) u70 70),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3595,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1216,Z4596,Z1216,Z1216⟩,⟨Z2126,Z5677,Z2126,Z2126⟩,⟨Z2837,(R Z7108 u98 98),Z2837,Z2837⟩⟩,⟨⟨Z666,Z3822,Z666,Z666⟩,⟨(R u27 Z1399 27),Z5044,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),Z5825,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),Z7676,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4198,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1596 91),Z5192,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2445,Z6180,Z2445,Z2445⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3412,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4442,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5481,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2712 37),(R (R Z6953 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z483,Z3644,Z483,Z483⟩,⟨(R Z1248 u72 72),Z4644,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2171 44),Z5740,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2863,(R Z7228 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u94 Z703 94),Z3880,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u21 Z1461 21),Z5088,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2353,Z5854,Z2353,Z2353⟩,⟨Z2998,(R Z7806 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z828 u72 72),Z4248,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,Z5324,Z1642,Z1642⟩,⟨(R (R Z2483 u104 104) u108 108),Z6472,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3260⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3456,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1154,Z4500,Z1154,Z1154⟩,⟨(R u37 Z1959 37),Z5529,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2771,(R (R (R Z6996 u6 6) u70 70) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u27 Z531 27),Z3703,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1344 94),Z4688,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2228 44),Z5768,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z2879,Z7431,Z2879,Z2879⟩⟩,⟨⟨Z749,Z4100,Z749,Z749⟩,⟨(R u94 Z1538 94),Z5141,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2385,(R (R Z6042 u6 6) u70 70),Z2385,Z2385⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z908,Z4296,Z908,Z908⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5373,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2557 52),(R (R Z6886 u6 6) u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3277⟩⟩,⟨⟨⟨Z346,Z3533,Z346,Z346⟩,⟨Z1199,Z4546,Z1199,Z1199⟩,⟨(R Z2009 u104 104),Z5579,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2802,(R (R Z7024 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u68 Z593 68),Z3763,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2247 44),Z5795,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2933 121),(R Z7531 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z771,Z4144,Z771,Z771⟩,⟨(R u27 Z1554 27),Z5168,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2429,Z2429⟩,Z3169⟩,⟨⟨(R u27 Z941 27),Z4342,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨(R Z2641 u116 116),(R (R Z6908 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1021 68),Z4400,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1880 37),Z5462,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2663 52),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3615,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1221 8),Z4608,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2132 44),Z5703,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2847,Z7113,Z2847,Z2847⟩⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5074,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z5838,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z807,Z4206,Z807,Z807⟩,⟨Z1626,Z5221,Z1626,Z1626⟩,⟨Z2449,Z6222,Z2449,Z2449⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1099 21),Z4456,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1903 101),Z5490,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6958 u6 6) u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z498,Z3651,Z498,Z498⟩,⟨(R Z1252 u72 72),Z4656,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨Z2867,(R Z7254 u98 98),Z2867,Z2867⟩⟩,⟨⟨Z710,Z3891,Z710,Z710⟩,⟨(R u94 Z1477 94),Z5097,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4258,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u94 Z1646 94),Z5333,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6540 u98 98) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3265⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3488,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1173,Z4512,Z1173,Z1173⟩,⟨(R u37 Z1969 37),Z5540,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2778,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u91 Z548 91),Z3729,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1350 94),Z4704,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u44 Z2232 44),Z5774,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z2900,(R Z7462 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,⟨(R u94 Z1542 94),Z5150,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2394,(R (R Z6047 u6 6) u70 70),Z2394,Z2394⟩,(R u57 Z3112 57)⟩,⟨⟨Z920,Z4304,Z920,Z920⟩,⟨Z1726,Z5379,Z1726,Z1726⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6892 u6 6) u70 70),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3281⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3564,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1203,Z4556,Z1203,Z1203⟩,⟨(R u8 Z2030 8),Z5584,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2806,(R (R Z7029 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z608 68),Z3794,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1387 91),Z5005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z5800,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2937 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,⟨(R u27 Z1564 27),Z5176,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,(R (R Z6079 u6 6) u70 70),Z2433,Z2433⟩,Z3187⟩,⟨⟨(R u91 Z967 91),Z4354,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,Z5408,Z1818,Z1818⟩,⟨Z2646,(R (R Z6914 u6 6) u70 70),Z2646,Z2646⟩,Z3303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34441 ok34441)
