import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s19966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138058944536) (lf 57349) (lf 57349)) (node (lf 3288670217) (lf 1080969474959999016) (lf 3288670217) (lf 3288670217)) (lf 14966972615) (lf 2056315)) (node (node (lf 92919001391241) (lf 131954483036212) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953460905) (lf 122054918258696) (lf 12953460905) (lf 12953460905)) (lf 6241869851) (lf 70926889394241)) (node (node (lf 6641530511650192507012) (lf 139654084452478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104466222637210) (lf 1212436) (lf 104466222637210) (lf 104466222637210)) (lf 6913040483) (lf 3162411)) (node (node (lf 10478164998020038606860) (lf 7822284261949826400280) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744817) (lf 120959567364166) (lf 141300197744817) (lf 141300197744817)) (lf 69826438291503) (lf 3309935))) (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1335431) (lf 1335431)) (node (lf 163834346553390) (lf 1117024660258488360) (lf 163834346553390) (lf 163834346553390)) (lf 14698569875) (lf 70926889558125)) (node (node (lf 17985404941) (lf 1026927930309902400) (lf 17985404941) (lf 17985404941)) (node (lf 103916265447589) (lf 6936642381429482881036) (lf 103916265447589) (lf 103916265447589)) (lf 53332555767837) (lf 141304224555201)) (node (node (lf 14429642887) (lf 963857191340261406) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187765) (lf 122056126218266) (lf 106115557187765) (lf 106115557187765)) (lf 134156258156708) (lf 3424567)) (node (node (lf 87421577519247) (lf 9150341751067296202780) (lf 87421577519247) (lf 87421577519247)) (lf 98530627489893313900199942) (lf 141303419363565) (lf 3539325))) (node (node (node (lf 10000343173) (lf 1035935127282958366) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877964951692) (lf 1144046259633373248) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 1540278906820018198) (lf 141304224653533)) (node (node (lf 7600842271574581174410) (lf 1008922877850550356) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515687) (lf 96766418878476) (lf 1515687) (lf 1515687)) (lf 69825498701915) (lf 3514795)) (node (node (lf 1269787) (lf 131953476108340) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 140749300564016) (lf 16980091037) (lf 16980091037)) (lf 8121016361) (lf 3342667)) (node (node (lf 1351717) (lf 1080973872201269276) (lf 1351717) (lf 1351717)) (lf 745539) (lf 2056403) (lf 95667175841838))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 1117024664285020260) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16711950549) (lf 141304358887615)) (node (node (lf 945840594210685075) (lf 1117015865977405536) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953526453) (lf 90169483231246) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161194702) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 1144031962760986710) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 96768029491236) (lf 12819325103) (lf 12819325103)) (lf 1126030764565946594) (lf 3162463)) (node (node (lf 8412526037914533249156) (lf 1080989265364287516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925259) (lf 16712114357) (lf 126456924602470)))) (node (node (node (node (lf 286727) (lf 131954482806808) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 9150485872852442087464) (lf 97318121824393) (lf 97318121824393)) (lf 14966972559) (lf 8523833435)) (node (node (lf 6198790635083801870468) (lf 878307492936286266) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174817457) (lf 8117306057544056471560) (lf 16174817457) (lf 16174817457)) (lf 14832853203) (lf 141304359002337)) (node (node (lf 7822230220957683957892) (lf 711654512695427100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 137451705688218) (lf 90169885884436) (lf 137451705688218) (lf 137451705688218)) (lf 15504007331) (lf 3309867)) (node (node (lf 121508719730843) (lf 7895918118056491204636) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545776) (lf 129757136912476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13503584176538181550126) (lf 3539315))) (node (node (node (lf 1597579) (lf 131951865454620) (lf 1597579) (lf 1597579)) (node (lf 15906250917) (lf 8264979113515059462196) (lf 15906250917) (lf 15906250917)) (lf 1531274456545771540) (lf 68726792364093)) (node (node (lf 13758505101) (lf 1135014321366990912) (lf 13758505101) (lf 13758505101)) (node (lf 103915996881045) (lf 84671790792716) (lf 103915996881045) (lf 103915996881045)) (lf 12839492374438441861148) (lf 141303419248833)) (node (node (lf 1261038683667218452) (lf 837761899331797032) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021045) (lf 103364428267546) (lf 139100906021045) (lf 139100906021045)) (lf 131407143526599) (lf 3506491)) (node (node (lf 122606218043535) (lf 1080962877084827676) (lf 122606218043535) (lf 122606218043535)) (lf 7896134315035445444742) (lf 140753663541484) (lf 3441023))) (node (node (node (lf 11074183301) (lf 878307491728326696) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 8486529204579442917448) (lf 7449485359) (lf 7449485359)) (lf 14430036119) (lf 9445872513900345131228)) (node (node (lf 97316511015049) (lf 1117009268907638868) (lf 97316511015049) (lf 97316511015049)) (node (lf 1368215) (lf 120955675049996) (lf 1368215) (lf 1368215)) (lf 69825364451359) (lf 3211529)) (node (node (lf 50031738707987) (lf 1135009370343440442) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592303) (lf 129754989428796) (lf 4362592303) (lf 4362592303)) (lf 6778593321) (lf 3293521)) (node (node (lf 10773348921001831055364) (lf 8412670146501176623132) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1695949) (lf 8121131109) (lf 102264246198330))) (node (node (node (lf 13355835527) (lf 1035935128356700206) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 1144052859924365436) (lf 35737416622121) (lf 35737416622121)) (lf 16711852185) (lf 1153061709118554302)) (node (node (lf 46732801155093) (lf 131956697292900) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 120955809267726) (lf 12953526441) (lf 12953526441)) (lf 9371954918370892693662) (lf 3424537)) (node (node (lf 1286173) (lf 1035953268285292644) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 108862657576996) (lf 17114325167) (lf 17114325167)) (lf 200119438647396) (lf 3514795)) (node (node (lf 11745435815) (lf 1080990364875931676) (lf 11745435815) (lf 11745435815)) (lf 15906480269) (lf 16443547861) (lf 136349106659448)))) (node (node (node (node (lf 548899) (lf 756690508633669660) (lf 548899) (lf 548899)) (node (lf 101716705222793) (lf 9298113868637915480104) (lf 101716705222793) (lf 101716705222793)) (lf 184724396556360) (lf 17114816747)) (node (node (lf 7379454317793767399558) (lf 1008913531397734458) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132504104607889) (lf 108860778528776) (lf 132504104607889) (lf 132504104607889)) (lf 16846151899) (lf 141304358904033)) (node (node (lf 5838725143) (lf 864776900026302492) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 108861583835156) (lf 68723839311931) (lf 68723839311931)) (lf 7315693605) (lf 3309873)) (node (node (lf 846763051944411276) (lf 9371657643955939688476) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620096901296) (lf 140203907735759) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684927117) (lf 9298167918430513791028) (lf 12684927117) (lf 12684927117)) (lf 14832804051) (lf 141304224768237)) (node (node (lf 1216014782356905990) (lf 1008916280780783688) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1098981675520925844) (lf 9445426597056309575692) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 139103053717661) (lf 9482770506746634698944)) (node (node (lf 84122774184073) (lf 131952670801960) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 96768029491236) (lf 12953559221) (lf 12953559221)) (lf 130857387704486) (lf 3522881)) (node (node (lf 999903581552459926) (lf 9297996768450533867548) (lf 999903581552459926) (lf 999903581552459926)) (lf 598087) (lf 140753663525040) (lf 107212585435160))) (node (node (node (lf 2617319431) (lf 1008913530189774888) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 1080990367828721736) (lf 131403519221927) (lf 131403519221927)) (lf 14430150809) (lf 9335178535360133824700)) (node (node (lf 96766755192968) (lf 1026938375871692886) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825639449) (lf 140746884644876) (lf 3825639449) (lf 3825639449)) (lf 105785658228184424664121374) (lf 3195149)) (node (node (lf 87421711769747) (lf 1135012668878323776) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 1818718) (lf 8523341883) (lf 8523341883)) (lf 8255283307) (lf 3490133)) (node (node (lf 125905424130211) (lf 8412679153700431380508) (lf 125905424130211) (lf 125905424130211)) (lf 1679499) (lf 8389566549) (lf 109964250185800))) (node (node (node (lf 9740205152082650513412) (lf 878304193998700596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474381430824) (lf 81372987424776) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 16711753881) (lf 70927023841401)) (node (node (lf 99516339626131) (lf 1135032463510175844) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622825) (lf 140747018862606) (lf 16711622825) (lf 16711622825)) (lf 8657838175) (lf 3293467)) (node (node (lf 33537051025421) (lf 136355549151352) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862567473) (lf 103365904662576) (lf 70922862567473) (lf 70922862567473)) (lf 139104396091597) (lf 3195245)) (node (node (lf 15503581351) (lf 9372062967922403770396) (lf 15503581351) (lf 15503581351)) (lf 909391) (lf 2039929) (lf 139647641542782)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 1080989266169593896) (lf 828759099802173576) (lf 828759099802173576)) (lf 5839167571) (lf 16846119099)) (node (node (lf 1269899) (lf 900827140743299136) (lf 1269899) (lf 1269899)) (node (lf 11363464596172608667668) (lf 78074720927756) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 10671546515) (lf 131951865495580) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 9445723839029763080212) (lf 35738221977629) (lf 35738221977629)) (lf 134156258156770) (lf 3473717)) (node (node (lf 8117414155484147122316) (lf 8264898035527627112476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1728707) (lf 9372026984762366017742) (lf 3187075))) (node (node (node (lf 1409392645) (lf 900827138461597726) (lf 1409392645) (lf 1409392645)) (node (lf 129754989985956) (lf 9371846814931498893376) (lf 129754989985956) (lf 129754989985956)) (lf 16443416725) (lf 139105067049149)) (node (node (lf 113811198828687) (lf 1117002671837872200) (lf 113811198828687) (lf 113811198828687)) (node (lf 466967) (lf 120955675049996) (lf 466967) (lf 466967)) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 10268876937) (lf 131953073455150) (lf 10268876937) (lf 10268876937)) (node (lf 16980123837) (lf 103365904662576) (lf 16980123837) (lf 16980123837)) (lf 8121016421) (lf 3162443)) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (lf 13490512009) (lf 2056437) (lf 107212988088350))) (node (node (node (lf 4764852231) (lf 1116999921246863400) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 1144046260170244168) (lf 131403384938639) (lf 131403384938639)) (lf 16711868617) (lf 14093889002893577404478)) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 81373390077966) (lf 8120705081) (lf 8120705081)) (lf 122610245099679) (lf 3162383)) (node (node (lf 102815008776339) (lf 1144024266179592264) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575611) (lf 130855172161606) (lf 12953575611) (lf 12953575611)) (lf 15906726115) (lf 3490135)) (node (node (lf 15369314469) (lf 1080987066340999196) (lf 15369314469) (lf 15369314469)) (lf 1794243) (lf 7852433461) (lf 123154967126112))) (node (node (node (lf 92919001325703) (lf 963877534721294388) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686383) (lf 103363220307976) (lf 16174686383) (lf 16174686383)) (lf 1117015867253129368) (lf 70927023808577)) (node (node (lf 117108525703317) (lf 1135033563021803622) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124059) (lf 8117261028144852451348) (lf 4094124059) (lf 4094124059)) (lf 141302345490653) (lf 3227941)) (node (node (lf 51129237020685) (lf 1144050654458658936) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601584) (lf 130853695766576) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15906676941) (lf 3162479)) (node (node (lf 2751782921) (lf 7084387486198430908456) (lf 2751782921) (lf 2751782921)) (lf 5302181903) (lf 17249018101) (lf 878297595049787416))))) (node (node (node (node (node (lf 286725) (lf 954870333587488792) (lf 286725) (lf 286725)) (node (lf 89462576903014139050622984) (lf 8412616109902717845544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16040714439) (lf 8523849851)) (node (node (lf 110511187435657) (lf 1116999922052169780) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 129751499767816) (lf 11879653521) (lf 11879653521)) (lf 8255168603) (lf 70926620958785)) (node (node (lf 7822122132367603810436) (lf 1135043458626453624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 137451705696443) (lf 120956211920916) (lf 137451705696443) (lf 137451705696443)) (lf 7181475939) (lf 3195179)) (node (node (lf 86322065875085) (lf 9371846792941266337816) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197728441) (lf 122059079008326) (lf 141300197728441) (lf 141300197728441)) (lf 13503584176538450182222) (lf 3342703))) (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 163834346553378) (lf 1135039058768003112) (lf 163834346553378) (lf 163834346553378)) (lf 8043744303020015894674) (lf 70926889492573)) (node (node (lf 147336437276676) (lf 1035935129564659776) (lf 147336437276676) (lf 147336437276676)) (node (lf 101716973625493) (lf 81373255860236) (lf 101716973625493) (lf 101716973625493)) (lf 68725987057693) (lf 141303956250849)) (node (node (lf 7895918115861830975622) (lf 1008893187614048286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559227) (lf 129752707727386) (lf 12953559227) (lf 12953559227)) (lf 1892455) (lf 3506487)) (node (node (lf 122606218076311) (lf 9297915703657241051164) (lf 122606218076311) (lf 122606218076311)) (lf 98531217785703672605851654) (lf 132507192107185) (lf 3359103))) (node (node (node (lf 11074084997) (lf 1116999920575774750) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9371900862525073948744) (lf 1433647) (lf 1433647)) (lf 14967038163) (lf 141304224522429)) (node (node (lf 7600842271574514024582) (lf 1026937276360065108) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 103363488743436) (lf 1515671) (lf 1515671)) (lf 69825498701911) (lf 3547567)) (node (node (lf 32437673631771) (lf 1135006071808557108) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697948) (lf 1540156) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6912811049) (lf 3178833)) (node (node (lf 55528894308389) (lf 9150485866255372320796) (lf 55528894308389) (lf 55528894308389)) (lf 876611) (lf 137455329886418) (lf 107214061830190))) (node (node (node (lf 13355786375) (lf 900827139535339566) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 1117024664419237990) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 15101239449) (lf 140204578824415)) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 96766553096206) (lf 12416622761) (lf 12416622761)) (lf 8265145767599913156766) (lf 3227925)) (node (node (lf 8043618172539944263818) (lf 1026943870007279712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 8117360116132747804708) (lf 12819325087) (lf 12819325087)) (lf 1941613) (lf 3211615)) (node (node (lf 3154452519) (lf 9150611967044938924060) (lf 3154452519) (lf 3154452519)) (lf 8634058124478226382986) (lf 16980549861) (lf 16107307147)))) (node (node (node (node (lf 548871) (lf 1116999920173121560) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 9371846801737359360040) (lf 101716705222821) (lf 101716705222821)) (lf 16040714383) (lf 8523833403)) (node (node (lf 7379382255801213173892) (lf 900827140340645946) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174686353) (lf 96766150443016) (lf 16174686353) (lf 16174686353)) (lf 16846135515) (lf 141304359002305)) (node (node (lf 7822230220957885309060) (lf 756690508969213980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 96766955749396) (lf 1548349) (lf 1548349)) (lf 8634112179769926238370) (lf 3326251)) (node (node (lf 121506572181645) (lf 8264852999531353325596) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 8781650087062056714310) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 140203907735787) (lf 3252619))) (node (node (node (lf 1335443) (lf 131954482839580) (lf 1335443) (lf 1335443)) (node (lf 12685025421) (lf 7822284277342989189172) (lf 12685025421) (lf 12685025421)) (lf 12544308438262509879316) (lf 114852675792889672658419804)) (node (node (lf 13758603405) (lf 1144021520621748288) (lf 13758603405) (lf 13758603405)) (node (lf 134702322458773) (lf 6936669403027247153164) (lf 134702322458773) (lf 134702322458773)) (lf 139103322218709) (lf 9482770506747171700960)) (node (node (lf 10330428896601853558792) (lf 864783497096069160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107357) (lf 8117414153830718210074) (lf 12685107357) (lf 12685107357)) (lf 127008828350631) (lf 3350935)) (node (node (lf 122608365592719) (lf 9150395794262824747036) (lf 122608365592719) (lf 122608365592719)) (lf 8486430125394151096454) (lf 132507124990128) (lf 3506559))) (node (node (node (lf 1105927) (lf 900827139132686376) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 1080989268317077576) (lf 61026184060943) (lf 61026184060943)) (lf 999917328870719638) (lf 9445872513900345131196)) (node (node (lf 97316510998665) (lf 1135023667417153620) (lf 97316510998665) (lf 97316510998665)) (node (lf 104465954029718) (lf 122055186694156) (lf 104465954029718) (lf 104465954029718)) (lf 69825364418591) (lf 3227913)) (node (node (lf 10404224882845128286226) (lf 1008911879311720512) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 140750105870396) (lf 4362592287) (lf 4362592287)) (lf 8120770601) (lf 3342673)) (node (node (lf 10773348927599102173188) (lf 1080980469271134236) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1679555) (lf 8121131093) (lf 107214867136570))) (node (node (node (lf 13355901063) (lf 1116999921649516590) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381430824) (lf 76974940848136) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 16711950537) (lf 1153061709118423230)) (node (node (lf 46732801187861) (lf 131956696973379) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 122055320911886) (lf 12953526425) (lf 12953526425)) (lf 9371950412022486253726) (lf 3490073)) (node (node (lf 15944730714125) (lf 131956697333860) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 120957285662756) (lf 17114325151) (lf 17114325151)) (lf 16175177963) (lf 3539301)) (node (node (lf 11342766215) (lf 9150620974244193681436) (lf 11342766215) (lf 11342766215)) (lf 129757137707148) (lf 16443547829) (lf 136352529252472)))) (node (node (node (node (lf 9518817198302440767492) (lf 878294296783290396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 1080987067146305576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 22549217352) (lf 17114816731)) (node (node (lf 7379454317793767399556) (lf 131953878130746) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855301943827497287824) (lf 120955406614536) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14967070875) (lf 141304358904001)) (node (node (lf 10671562903) (lf 1008892088102420508) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504349) (lf 120956211920916) (lf 33539064504349) (lf 33539064504349)) (lf 13134604257418382426148) (lf 3326257)) (node (node (lf 990878240020267148) (lf 7379454319987958022172) (lf 990878240020267148) (lf 990878240020267148)) (lf 1597507) (lf 140203907735727) (lf 3449251))) (node (node (node (lf 1089541) (lf 1144021518205829148) (lf 1089541) (lf 1089541)) (node (lf 15906349221) (lf 8265006138411358617658) (lf 15906349221) (lf 15906349221)) (lf 14295916693) (lf 141304224768221)) (node (node (lf 1216014783430647814) (lf 1026930679290298440) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1098979476296204436) (lf 90169349013516) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9298167940976811344076) (lf 9482770504547611443392)) (node (node (lf 10268893333) (lf 1116985076229275688) (lf 10268893333) (lf 10268893333)) (node (lf 106115557138589) (lf 103365099356196) (lf 106115557138589) (lf 106115557138589)) (lf 127008761233574) (lf 3547567)) (node (node (lf 999903581552459918) (lf 7822284264148849655836) (lf 999903581552459918) (lf 999903581552459918)) (lf 4899528713) (lf 958547) (lf 85771571781660))) (node (node (node (lf 4764803079) (lf 1026927928699289640) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155279) (lf 9150620998433449492552) (lf 105015240155279) (lf 105015240155279)) (lf 15101255881) (lf 9445872510601273245884)) (node (node (lf 96766755176584) (lf 1035945575126450262) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639541) (lf 8191345237617185357836) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424395685918) (lf 3244301)) (node (node (lf 102815008792731) (lf 1144019868133081152) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 1933420) (lf 4228243487) (lf 4228243487)) (lf 893035) (lf 3539285)) (node (node (lf 12148056227) (lf 9150548916650155622428) (lf 12148056227) (lf 12148056227)) (lf 1695939) (lf 8389566517) (lf 116557897359444))) (node (node (node (lf 9740205152083657170950) (lf 878307492533633076) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 167130062790696) (lf 84671522357256) (lf 167130062790696) (lf 167130062790696)) (lf 1117015867253227720) (lf 70927023841377)) (node (node (lf 117108525670547) (lf 1144039662764933220) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622809) (lf 84672327663636) (lf 16711622809) (lf 16711622809)) (lf 8657838173) (lf 3326235)) (node (node (lf 51129237069837) (lf 138554572406908) (lf 51129237069837) (lf 51129237069837)) (node (lf 70922862534705) (lf 108863462883376) (lf 70922862534705) (lf 70922862534705)) (lf 16980517101) (lf 3244397)) (node (node (lf 15503515783) (lf 1080959578684112926) (lf 15503515783) (lf 15503515783)) (lf 647183) (lf 8658034805) (lf 139651064135806)))) (node (node (node (node (lf 1597573) (lf 900805696709787676) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 9150611973642008690728) (lf 828759099802157192) (lf 828759099802157192)) (lf 6107603027) (lf 9372081034554964132026)) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 78074720927756) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1810525) (lf 141304224751809)) (node (node (lf 14429642899) (lf 1116978479159509020) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 103364428267546) (lf 68723839311925) (lf 68723839311925)) (lf 129757741858980) (lf 3506485)) (node (node (lf 990895282651824268) (lf 8412471988117571960860) (lf 990895282651824268) (lf 990895282651824268)) (lf 1859779) (lf 8855513644349823500462) (lf 3219847))) (node (node (node (lf 2483134469) (lf 954870333990141982) (lf 2483134469) (lf 2483134469)) (node (lf 129754184581260) (lf 9298167925027583557696) (lf 129754184581260) (lf 129754184581260)) (lf 1098999269653364884) (lf 141304224719085)) (node (node (lf 6420178585566483398790) (lf 1135017070347386952) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516119) (lf 122055186694156) (lf 516119) (lf 516119)) (lf 9298154428528259072156) (lf 3293443)) (node (node (lf 12416393365) (lf 837768496401563700) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 1441840) (lf 12685058205) (lf 12685058205)) (lf 6913040457) (lf 3195211)) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (lf 13490503816) (lf 2007267) (lf 92368641548328))) (node (node (node (lf 4764917767) (lf 1135014319756378152) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 9372081006510169096264) (lf 131404458745999) (lf 131404458745999)) (lf 14430052505) (lf 14093889002893577273406)) (node (node (lf 10403094675) (lf 1026943873429831776) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 84671925010446) (lf 3825541145) (lf 3825541145)) (lf 140202699612319) (lf 3211535)) (node (node (lf 120407194820755) (lf 1008922874427998292) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575599) (lf 122060555403356) (lf 12953575599) (lf 12953575599)) (lf 16846266603) (lf 3539287)) (node (node (lf 125906229469349) (lf 9150593952646429409308) (lf 125906229469349) (lf 125906229469349)) (lf 1925315) (lf 16980582645) (lf 123158389719136))) (node (node (node (lf 110511187370119) (lf 1008913530995081268) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783081) (lf 1114120) (lf 106114751783081) (lf 106114751783081)) (lf 1117015867118911640) (lf 70927023611969)) (node (node (lf 99516071190661) (lf 1144040762276560998) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104751533025091610) (lf 9445426601454356086804) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 17248821471) (lf 3309861)) (node (node (lf 51131384569877) (lf 1144052853481914492) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568816) (lf 108864268189756) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16980484301) (lf 3211631)) (node (node (lf 26940786647049) (lf 8264979106917989695528) (lf 26940786647049) (lf 26940786647049)) (lf 7449862223) (lf 16712114361) (lf 878300893584719896))))) (node (node (node (node (node (lf 548869) (lf 1026927927625547800) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 8486403086197690269736) (lf 97318121824421) (lf 97318121824421)) (lf 13893165199) (lf 8389615723)) (node (node (lf 110512261177481) (lf 1135014320561684532) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 130851011411976) (lf 16174686377) (lf 16174686377)) (lf 6376087579) (lf 141304359002361)) (node (node (lf 7822230220957885309074) (lf 1144050657881211000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004373065261210) (lf 122055723565076) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15504023779) (lf 3244331)) (node (node (lf 103914386186389) (lf 6198817663272125448220) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 130855172161606) (lf 141300197695665) (lf 141300197695665)) (lf 13503516619794991923246) (lf 3482023))) (node (node (node (lf 1204363) (lf 1026927927893983260) (lf 1204363) (lf 1204363)) (node (lf 12685025445) (lf 9371846805035894243374) (lf 12685025445) (lf 12685025445)) (lf 1744981) (lf 70926889492541)) (node (node (lf 9731940485) (lf 131954483134528) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025317) (lf 8117234002149041668108) (lf 134702591025317) (lf 134702591025317)) (lf 68725718556701) (lf 141303956250817)) (node (node (lf 1253401) (lf 131951999713310) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 90170288537626) (lf 106115557187741) (lf 106115557187741)) (lf 6913024071) (lf 3522871)) (node (node (lf 105014032031887) (lf 6862999529118679597084) (lf 105014032031887) (lf 105014032031887)) (lf 127008023060679) (lf 141303419363505) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1144021518340046878) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 9371909869724328706120) (lf 4228259887) (lf 4228259887)) (lf 14430134471) (lf 139104664527069)) (node (node (lf 79724190736521) (lf 1035944475614822484) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564839) (lf 8117414146134136815628) (lf 1564839) (lf 1564839)) (lf 53332690001951) (lf 3383707)) (node (node (lf 50031738724379) (lf 864793392700719162) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 120958896275516) (lf 1564735) (lf 1564735)) (lf 8121000009) (lf 3211601)) (node (node (lf 55528894275589) (lf 9298059818845317169180) (lf 55528894275589) (lf 55528894275589)) (lf 876635) (lf 2007157) (lf 98965711314996))) (node (node (node (lf 10134610055) (lf 954870335063883822) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1135043461646352504) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16711852233) (lf 140204578824383)) (node (node (lf 29139004497941) (lf 1144037463741677664) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 103363622961166) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194654) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 1135030261064368224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 8191147092427720228900) (lf 17114325179) (lf 17114325179)) (lf 200118431989860) (lf 3318163)) (node (node (lf 6912598055) (lf 9298185919634883772444) (lf 6912598055) (lf 6912598055)) (lf 15906611405) (lf 16980549845) (lf 16107307075)))) (node (node (node (node (lf 286739) (lf 1135014318682636312) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 8265096200508301541416) (lf 97318121808009) (lf 97318121808009)) (lf 6510207049) (lf 17114833147)) (node (node (lf 7379454313395251101828) (lf 954870335869190202) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751733905) (lf 8117360100739585015816) (lf 106114751733905) (lf 106114751733905)) (lf 14832853147) (lf 141304358969585)) (node (node (lf 2080579607) (lf 810733704497758236) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 103364025614356) (lf 35738222026805) (lf 35738222026805)) (lf 1876069) (lf 3178801)) (node (node (lf 121508719730837) (lf 8412426952121298173980) (lf 121508719730837) (lf 121508719730837)) (lf 1153027620231151792) (lf 140203907735783) (lf 3375481))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 15906349233) (lf 8265006135112823734324) (lf 15906349233) (lf 15906349233)) (lf 1531287650685304852) (lf 114852675792889672658419772)) (node (node (lf 7526974222789667537028) (lf 954873085252239432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846777897163456660) (lf 84671790792716) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709890928797) (lf 9482770506747171700928)) (node (node (lf 1261038683667218440) (lf 900812294115098664) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980091067) (lf 108861986488346) (lf 16980091067) (lf 16980091067)) (lf 131407143297191) (lf 3375425)) (node (node (lf 855771350710796430) (lf 9297969746852769595420) (lf 855771350710796430) (lf 855771350710796430)) (lf 8486466157489704943750) (lf 1153054011731837104) (lf 3539327))) (node (node (node (lf 1006706695) (lf 954870334661230632) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 9150611991234194735176) (lf 7449468943) (lf 7449468943)) (lf 14430150857) (lf 9445872513900345000124)) (node (node (lf 792713258540826760) (lf 1144030866671910996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362543157) (lf 129751768203276) (lf 4362543157) (lf 4362543157)) (lf 105785658228184424664186958) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 131954281414720) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523358271) (lf 1622086) (lf 8523358271) (lf 8523358271)) (lf 1621361843396968488) (lf 3375445)) (node (node (lf 11342749859) (lf 9150539909450900865052) (lf 11342749859) (lf 11342749859)) (lf 1794253) (lf 8121131061) (lf 105562781081664))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 167129056133160) (lf 78074452492296) (lf 167129056133160) (lf 167129056133160)) (lf 15101141145) (lf 1153061708313116862)) (node (node (lf 83417800140907063963435012) (lf 131956697751652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711688377) (lf 129751902421006) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 3162395)) (node (node (lf 33537051025429) (lf 1135032460087623780) (lf 33537051025429) (lf 33537051025429)) (node (lf 9371810785588751483038) (lf 122056797306916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091621) (lf 3309929)) (node (node (lf 15503532199) (lf 1117024659453181980) (lf 15503532199) (lf 15503532199)) (lf 647239) (lf 16443416757) (lf 138548129915004)))) (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 9298167911833444024360) (lf 828759099802173604) (lf 828759099802173604)) (lf 22549364814) (lf 17114816699)) (node (node (lf 1155211) (lf 1116999922454822970) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 122054918258696) (lf 1482805) (lf 1482805)) (lf 14698569883) (lf 141304358772929)) (node (node (lf 10268893319) (lf 1026906486611935260) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 129752305074196) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681061) (lf 3375413)) (node (node (lf 990895282651873428) (lf 7822176177757792567324) (lf 990895282651873428) (lf 990895282651873428)) (lf 581699) (lf 140203773485287) (lf 3506553))) (node (node (node (lf 872488965) (lf 878300893987373086) (lf 872488965) (lf 872488965)) (node (lf 15906152589) (lf 9371846811632964010042) (lf 15906152589) (lf 15906152589)) (lf 16443482325) (lf 141304224768189)) (node (node (lf 1216014783430770703) (lf 1035937878545055816) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1098981675319459988) (lf 103363488743436) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8265136760400524181660) (lf 9482761497348356702400)) (node (node (lf 10268893321) (lf 1134999474738790440) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472885) (lf 1343524) (lf 139101174472885) (lf 139101174472885)) (lf 130857387475110) (lf 3162439)) (node (node (lf 999903581552427150) (lf 8265006121918684200988) (lf 999903581552427150) (lf 999903581552427150)) (lf 4899528713) (lf 1007699) (lf 107212853870620))) (node (node (node (lf 1543626759) (lf 1035935127954047016) (lf 1543626759) (lf 1543626759)) (node (lf 131404458762415) (lf 9371981927318366765128) (lf 131404458762415) (lf 131404458762415)) (lf 16711950551) (lf 2089087)) (node (node (lf 1204243) (lf 131955758227542) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 9445723834631716569100) (lf 4362543145) (lf 4362543145)) (lf 123710025195679) (lf 3293453)) (node (node (lf 120407194837147) (lf 131954818285640) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 1949806) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3359063)) (node (node (lf 12148088997) (lf 9371909845535072895004) (lf 12148088997) (lf 12148088997)) (lf 1794255) (lf 7852564565) (lf 116561319952468))) (node (node (node (lf 9740205152083657170948) (lf 900827139937992756) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702697) (lf 90169080578056) (lf 11879702697) (lf 11879702697)) (lf 1008923978503880856) (lf 70927023841345)) (node (node (lf 117110136283283) (lf 131956831969382) (lf 117110136283283) (lf 117110136283283)) (node (lf 9150449853405299277976) (lf 6936669407425293664276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1585337444088922204) (lf 3490077)) (node (node (lf 51131384569883) (lf 139654084034686) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268288241712) (lf 120958090969136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16175177933) (lf 3309933)) (node (node (lf 8486285992611741450374) (lf 9371846796239801221150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6375989319) (lf 8658034745) (lf 878287699444989976)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 163831125229602) (lf 1080990365681238056) (lf 163831125229602) (lf 163831125229602)) (lf 14698586323) (lf 2072701)) (node (node (lf 147336437276676) (lf 963877535526600768) (lf 147336437276676) (lf 147336437276676)) (node (lf 11363716799950966136852) (lf 5682263784414951669772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 68725718605853) (lf 141304224686305)) (node (node (lf 10671546503) (lf 1134992877669023772) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311901) (lf 1261594) (lf 68723839311901) (lf 68723839311901)) (lf 134155788370084) (lf 3522869)) (node (node (lf 1302559) (lf 8486258964412544385052) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 2483200005) (lf 963877533244899358) (lf 2483200005) (lf 2483200005)) (node (lf 129754989985932) (lf 1117024661869101120) (lf 129754989985932) (lf 129754989985932)) (lf 1761367) (lf 141304224719069)) (node (node (lf 7600770206283894702214) (lf 1144024264971190339) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1396149973103722518) (lf 140746884644876) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 9298167940976408625308) (lf 3318163)) (node (node (lf 12416393353) (lf 864790094165835828) (lf 12416393353) (lf 12416393353)) (node (lf 16980091061) (lf 122057602613296) (lf 16980091061) (lf 16980091061)) (lf 6913040425) (lf 3260747)) (node (node (lf 15235080355) (lf 8412616103305648078876) (lf 15235080355) (lf 15235080355)) (lf 745551) (lf 2007251) (lf 107213659177000))) (node (node (node (lf 9597689991) (lf 1144021519011135528) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 1080990369707769956) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711868569) (lf 141304358985967)) (node (node (lf 14161191059) (lf 1035951072684589152) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 103363622961166) (lf 8120639529) (lf 8120639529)) (lf 140202699579551) (lf 3244303)) (node (node (lf 120409073868947) (lf 1135023663994601556) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 129757136912476) (lf 12953575583) (lf 12953575583)) (lf 16040943843) (lf 3195229)) (node (node (lf 12148056197) (lf 9298167905236374257692) (lf 12148056197) (lf 12148056197)) (lf 1925339) (lf 16712114405) (lf 125353990381668))) (node (node (node (lf 92919001325701) (lf 1026927929504596020) (lf 92919001325701) (lf 92919001325701)) (node (lf 132503030849705) (lf 108860778528776) (lf 132503030849705) (lf 132503030849705)) (lf 1794139) (lf 70926889590881)) (node (node (lf 117110136316053) (lf 136355549569144) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393243) (lf 96766955749396) (lf 138001394393243) (lf 138001394393243)) (lf 17248821469) (lf 3326245)) (node (node (lf 51131384569869) (lf 7084252369413516525592) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664571351088) (lf 120958896275516) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 9298240007368016167116) (lf 3244399)) (node (node (lf 3288670245) (lf 1080966176425066536) (lf 3288670245) (lf 3288670245)) (lf 6375989263) (lf 17249018041) (lf 878304192119652376))))) (node (node (node (node (node (lf 155655) (lf 1035935126880305176) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 1080973873006575656) (lf 92919941079177) (lf 92919941079177)) (lf 16040845519) (lf 8389615675)) (node (node (lf 110512261243017) (lf 1144021519816441908) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953460881) (lf 90169080578056) (lf 12953460881) (lf 12953460881)) (lf 14967087323) (lf 141304359002353)) (node (node (lf 7822230218758660702340) (lf 1144052856904466556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451571470490) (lf 129752305074196) (lf 137451571470490) (lf 137451571470490)) (lf 15772475619) (lf 3260715)) (node (node (lf 121506572230797) (lf 7379409283991684235292) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118384) (lf 122060555403356) (lf 869299194305118384) (lf 869299194305118384)) (lf 13503584176538449985582) (lf 3359091))) (node (node (node (lf 1335435) (lf 1035935127148740636) (lf 1335435) (lf 1335435)) (node (lf 11879620749) (lf 1080987067548958766) (lf 11879620749) (lf 11879620749)) (lf 1531287651155091538) (lf 70926889361469)) (node (node (lf 10537279629) (lf 1116999922857476160) (lf 10537279629) (lf 10537279629)) (node (lf 134702591025301) (lf 9445399575458545303564) (lf 134702591025301) (lf 134702591025301)) (lf 12839366271999406669852) (lf 141303956119745)) (node (node (lf 1261021641035644936) (lf 1144001176435408926) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685107381) (lf 96767358402586) (lf 12685107381) (lf 12685107381)) (lf 7449927751) (lf 3359035)) (node (node (lf 122606218076303) (lf 7084360458003596869660) (lf 122606218076303) (lf 122606218076303)) (lf 127007083520135) (lf 141303419347121) (lf 3408255))) (node (node (node (lf 11074117765) (lf 878300894658461736) (lf 11074117765) (lf 11074117765)) (node (lf 3288719375) (lf 9371954905720602493000) (lf 3288719375) (lf 3288719375)) (lf 14967038151) (lf 139104664395965)) (node (node (lf 97316511015053) (lf 131955624009812) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564823) (lf 108861046964236) (lf 1564823) (lf 1564823)) (lf 69825498701855) (lf 3178761)) (node (node (lf 50031738740763) (lf 1008908580776837178) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 122058407919676) (lf 4362592315) (lf 4362592315)) (lf 8120999977) (lf 3244369)) (node (node (lf 10773348927599102173218) (lf 9371846795140289593372) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1486246157188972610) (lf 8389599349) (lf 107214464483380))) (node (node (node (lf 11208351879) (lf 1026927929101942830) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 1144050660901109880) (lf 1450033) (lf 1450033)) (lf 14295834777) (lf 140203773386943)) (node (node (lf 46731190542357) (lf 1035953271707844708) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 108861181181966) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 1144037460319125600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 103365099356196) (lf 12819226783) (lf 12819226783)) (lf 200119438647402) (lf 3375457)) (node (node (lf 11342766243) (lf 9371972895929856196636) (lf 11342766243) (lf 11342766243)) (lf 14832738445) (lf 16980549813) (lf 16107724944)))) (node (node (node (node (lf 548883) (lf 878288799225069596) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 1080980470076440616) (lf 101716168319113) (lf 101716168319113)) (lf 184724396556360) (lf 16980598971)) (node (node (lf 7379454317793297612932) (lf 963877535123947578) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 103363220307976) (lf 132504104607913) (lf 132504104607913)) (lf 14967070931) (lf 141304358969537)) (node (node (lf 5838675991) (lf 837755302262030364) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 8117414150532183326740) (lf 35738222026781) (lf 35738222026781)) (lf 59930162520101) (lf 3211569)) (node (node (lf 121508719730829) (lf 9150296715071022415900) (lf 121508719730829) (lf 121508719730829)) (lf 1153027620231119024) (lf 132507192058031) (lf 3408249))) (node (node (node (lf 1597603) (lf 1116999920441557020) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 9371846808334429126708) (lf 15906250893) (lf 15906250893)) (lf 1531287651155091476) (lf 114852675792889672658288700)) (node (node (lf 1171471) (lf 963880284506996808) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 8117261023746805940236) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 139103322218653) (lf 9482770506747171569856)) (node (node (lf 1261038683667202056) (lf 1008898685172187176) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139100906021021) (lf 140747824168986) (lf 139100906021021) (lf 139100906021021)) (lf 130857387704518) (lf 3440961)) (node (node (lf 999886538786652302) (lf 7084387479601361141788) (lf 999886538786652302) (lf 999886538786652302)) (lf 1646665) (lf 140753663541424) (lf 83572548526104))) (node (node (node (lf 1543577607) (lf 963877533915988008) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 9371972920119112007752) (lf 97318524477583) (lf 97318524477583)) (lf 16711868629) (lf 9445872513899808129212)) (node (node (lf 96766755192972) (lf 1008923977362178134) (lf 96766755192972) (lf 96766755192972)) (node (lf 3825639465) (lf 130851279847436) (lf 3825639465) (lf 3825639465)) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 10404369013426366930962) (lf 1116998270368809024) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341791) (lf 1802332) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3391829)) (node (node (lf 99517145063587) (lf 8265105201110486532124) (lf 99517145063587) (lf 99517145063587)) (lf 1925325) (lf 8389566565) (lf 107215269789760))) (node (node (node (lf 1122313) (lf 1144021519413788718) (lf 1122313) (lf 1122313)) (node (lf 167130062790702) (lf 81372987424776) (lf 167130062790702) (lf 167130062790702)) (lf 16711950489) (lf 2105473)) (node (node (lf 99516071190675) (lf 1117018065000661092) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 130851414065166) (lf 12416524441) (lf 12416524441)) (lf 6510338141) (lf 3277083)) (node (node (lf 51129237069845) (lf 131956831551590) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 130852890460196) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 3178861)) (node (node (lf 15503515811) (lf 9298275991627431346204) (lf 15503515811) (lf 15503515811)) (lf 778319) (lf 9298276040562678857908) (lf 138551552508028)))) (node (node (node (node (lf 1204357) (lf 878304192388087836) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 8486529186987256873000) (lf 792726454291169416) (lf 792726454291169416)) (lf 22549364808) (lf 16846250171)) (node (node (lf 1171595) (lf 1144021520219095098) (lf 1171595) (lf 1171595)) (node (lf 33538661720085) (lf 140746616209416) (lf 33538661720085) (lf 33538661720085)) (lf 16846119067) (lf 141304224751857)) (node (node (lf 14429659287) (lf 1035913685866692636) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 140747421515796) (lf 68723570860061) (lf 68723570860061)) (lf 134706081079461) (lf 3391797)) (node (node (lf 990895282651873420) (lf 7895963154052764991516) (lf 990895282651873420) (lf 990895282651873420)) (lf 1630403) (lf 140203773452463) (lf 3539321))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 15906349197) (lf 9298167921729048674362) (lf 15906349197) (lf 15906349197)) (lf 14832803989) (lf 139105067180253)) (node (node (lf 96217938927759) (lf 131954818703432) (lf 96217938927759) (lf 96217938927759)) (node (lf 516153) (lf 1146892) (lf 516153) (lf 516153)) (lf 9298167940976811344028) (lf 3195139)) (node (node (lf 101715094446217) (lf 900815592649981998) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 122056797306916) (lf 12953559197) (lf 12953559197)) (lf 1071983720075411622) (lf 3227975)) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (lf 598025) (lf 1666398940121808978) (lf 86871083409438))) (node (node (node (lf 2617368583) (lf 131954482937896) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 1117024662405972040) (lf 131403519221903) (lf 131403519221903)) (lf 15101255833) (lf 70927023726687)) (node (node (lf 1812111379) (lf 1117010368419266646) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 81373390077966) (lf 4362543129) (lf 4362543129)) (lf 140202833862815) (lf 3326221)) (node (node (lf 120409073885339) (lf 1117002668415320136) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 2097280) (lf 8523341855) (lf 8523341855)) (lf 16040960235) (lf 3408215)) (node (node (lf 11342749829) (lf 8412724189696705167388) (lf 11342749829) (lf 11342749829)) (lf 1695883) (lf 7852564533) (lf 117660831580246))) (node (node (node (lf 84122371432583) (lf 954870335466537012) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953460911) (lf 96766150443016) (lf 12953460911) (lf 12953460911)) (lf 1117015867253227672) (lf 70927023808609)) (node (node (lf 99516339658901) (lf 1117019164512288870) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 84672327663636) (lf 1531963) (lf 1531963)) (lf 15101321437) (lf 3195173)) (node (node (lf 33537050976269) (lf 1135043455203901560) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 122057602613296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980484325) (lf 3342701)) (node (node (lf 1384489) (lf 1080962877890134056) (lf 1384489) (lf 1384489)) (lf 7449731143) (lf 1693423836756607032) (lf 878294296514854936)))) (node (node (node (node (lf 1204359) (lf 954870333855924252) (lf 1204359) (lf 1204359)) (node (lf 163834346455074) (lf 9150620980841263448104) (lf 163834346455074) (lf 163834346455074)) (lf 14430134419) (lf 70926889607277)) (node (node (lf 17985282052) (lf 1008913531800387648) (lf 17985282052) (lf 17985282052)) (node (lf 11363716797751741415444) (lf 81373255860236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 68725987057749) (lf 141304224686273)) (node (node (lf 14429708439) (lf 1144000076923781148) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 120956614574106) (lf 68723570810909) (lf 68723570810909)) (lf 1099008066820260004) (lf 3359031)) (node (node (lf 52228882915343) (lf 1080956280014962716) (lf 52228882915343) (lf 52228882915343)) (lf 56630687899719) (lf 9372022478413690945710) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1008913529518686238) (lf 9463472261) (lf 9463472261)) (node (lf 129754989887628) (lf 1135039060378615872) (lf 129754989887628) (lf 129754989887628)) (lf 1540282755446358038) (lf 141304224719037)) (node (node (lf 7600842263877932630150) (lf 1144024269602144328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564857) (lf 90169349013516) (lf 1564857) (lf 1564857)) (lf 1826911) (lf 3326211)) (node (node (lf 828746454143238280) (lf 1008905282241953844) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100905971869) (lf 129754184122416) (lf 139100905971869) (lf 139100905971869)) (lf 8121016393) (lf 3293515)) (node (node (lf 124255955353763) (lf 8486403079600620503068) (lf 124255955353763) (lf 124255955353763)) (lf 876623) (lf 2056419) (lf 95667176431662))) (node (node (node (lf 10134560903) (lf 878300895061114926) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 9150621013826612281444) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15101239497) (lf 141304358887647)) (node (node (lf 10403111059) (lf 131956429316192) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 1163278) (lf 8120639513) (lf 8120639513)) (lf 140202699514015) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 1008923973939626070) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 129757271130206) (lf 17114341567) (lf 17114341567)) (lf 16846282987) (lf 3293533)) (node (node (lf 15369412773) (lf 9371954881531346681884) (lf 15369412773) (lf 15369412773)) (lf 1794187) (lf 16712114389) (lf 125357412974692))) (node (node (node (lf 110512261111941) (lf 1035935128759353396) (lf 110512261111941) (lf 110512261111941)) (node (lf 132504104607919) (lf 120955406614536) (lf 132504104607919) (lf 132504104607919)) (lf 6376104027) (lf 70926889590849)) (node (node (lf 117110136348821) (lf 138554572824700) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001528610971) (lf 103364025614356) (lf 138001528610971) (lf 138001528610971)) (lf 140752589668572) (lf 3457321)) (node (node (lf 10478164998020038606868) (lf 7084360455804573614104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197744829) (lf 140750105870396) (lf 141300197744829) (lf 141300197744829)) (lf 1957999) (lf 3285391)) (node (node (lf 2751766537) (lf 8265006128515753967656) (lf 2751766537) (lf 2751766537)) (lf 7449731087) (lf 140754200461496) (lf 878307490654584856))))))
set_option maxRecDepth 524288 in
private def p19966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25405640bf881602fa63dc6971819062e04a818a98f3100c1f14c71891631c260bc401182d31de1e483d509691e0612782ca8ecb1d943c040618cae161a02fc05f00c20b2a366c72b0d9931d61d8841281270ecc20940918122005404940bf812e019c12c80be98e706841654c718912170a271c4e30b851cce11087090de11c9615e87330e4931be55a8b4502e62c6a636c6c90da31e6c3684c6b83b2085a5bfc39907c52df65be862316fd31a644f88ab0cee229a633c6130cd5319631485668e1f00d4100809f0e1e09ca631c05d00820222630c66104b616723b8c35d0ee206d2554cc6102fa05d45544c61957205c458f477185860e1a389c72b0e2503b609280ec8ebb01140c180db0211129e253875d0e8901d63b8879b0e8901ce03a800100e5317e1b5866a8dc71e2c3714c5d85e60b2a62dc05d018a2f2262cc4fd097115762af855d0b8531161db8c4497170b841c3478787e20fbc5c5474f8f0e1d3a62bc02d07c5199e33384e698ab16ec2df86508cbf197c2ce4c538c1e0c0a628c39b0b85313e24984e6989b0bac1c34c4b826e0b2a36bc72b0dad1c0638087990e191d763cd875c988b08040384c4380ba034a27cc48709f2139a61fc09500ba031405e4c23806a027a3bfc417086309cc1f5c7110e910ef61df8bc4874b30fc3bf83a507de0fc41f983bd16a210c41f5806915bd10c65a783e7156d0fae276809b08620faa271c4350bf611da218c3cd07960f2456f8b55088e1db427184e1075a0ee40ce81a90356069c33185290a5a29ec1658b1d006a10c42e184350bf611dc09d8b01184305ac6114431879a0f2c218842301aa0374580816b184130fe61f8c46988300d4038433382060ccc0834c3f987e1dfe1f68b4c8ddf1dfc3774c3f98860fc42768c3e8c6b18d431f85c2978f07f45e34c3f879a0f242238c3e978b027c5d285668eeb1d943ba856692ab0dbc357440d806a08045e243a587de2d4462583a507da10341f984ed079e0f341e48c41188a168432f895509ce167405b844715cd312e1f28c49969e311e2798b56874b0fbc1d28b508e231d9438843a587da0f3c1e48c41188a168432f8599074a2d32622c3ed07e2111c5c24c4387de2d42620c3f109da0f341e48c3f89c2197c5aa44e98eca1dd2272c4e907aa139261ec5910b160f8a5edc36517b530ee196860f0c9530e61788218986f03dc61ac2e505611d063a083c68823027c2088c338dae1cac3a54c3186c60c023d1c35f07111b2e3c586ca8f0b1e143d14c2f8db630b63cd877098570d7c349838e9853050c17d47a58f4a1e8a613c485033e0532612c4f7035d308e06b8c21813a053437686ce8dbb1cdc3c586dc983f1d843cc87428e631cc439987a0983b04e40454abb81d20a72393c7a50e4d2a6604c8097012a2aec554819f1531306e56f8c19833e2c723f8c7cd0fd219e43f841ed83da14ca60bc44709c5305614285b0982710c42e14c118bc615b4324426586d2164c0f48264981f0b8c2f381d5055d30361788bd698170da42cd4bd5858a0afc10c428f85d20d7c1478388961f0bc42ff4aaf82f62aba38ecbd5161d1b0e361871c98131e3c603c79f0e9d2f560718099012a2f52602c16f1639300e5fa812a980304340964bff866a0b845fec5e705612fee145823a8f0b1e943c646ff8f0a1bfa5fcc72f0f231e4c3c84bf78bc619325fac6c10f292fa604c8be897e718343254bf18e2e1e3a0d9c2250b6106be0d782c703652fb614585b097ab2fb40bc816f15512c3e04c809517a92bd657a8173161d2c8617c8b2097df1b0c3984bd597aa2bca5f6c099012a2ae4581816b163d2fae282851897b32f6409646e98f261ba25f4c35906012f9e2b9864e97bf17745ef82c10bfd2f962f082e70bfd2f8e07481288f0f1e7c37346c58d8a1e1c2db4be18e2e1b9a5efc5050a651c5e3cf871697bb0b0c15f8099012e06b25edc6150cd51c7e362871f05792f6637487930e5d2f5e2ed85fe97ab2a7c375c17316051b0636086ea97a718542e14a678272023a184c61506111d562a9856684c71e943aa426184c20b141314653891a0582327c6530b72193a532c60f060d14862f286508a3707bc28485308723146c2dd8520871b0e4415f838c947b28f4532867514cd2f462f48518979f0bbc10c4bcd812a01140564385870a0e04165476d888e0ea235ec6bd0ed92f2e1748219058a0e220c5c3e7008a062c05643ab872e0eaa10dc1ed0a69085e10b82c104352f2604b80be978f00ec5e2c09f04da1c3e368879b0e1d2f0e04b80bd017e0234045811f06ce0bbc5ce4bb7876a2eda5e0c7990e012efe01b81ff00e11c2635e8708977b155c1f146fb8eca1bea381c79b0e052eee12580b2974f2e9c3814bb989260f8a37cc03b0df2027a5dbc05300e12ed62aa8249043d2ece177821497630bac1c747358f321cd25d7c5530ac92eb6106808c975701640594b9f86d618345cf4ba981660efc10f46d98f321b62376c7990dd92e9e3cd86da974b1dd43b286d48df30724369878b0df12e8e24f85d10c5d2e8620c843e973f135c344866a973b07b4165430986ca0c225cdc3650c2a0c125ccc40b01850dee1a5837a972f07c429b4b9594c614f45104b938a76295a5c8c44b022e11ea5c7c0a703352e3614180a704810dd6166830d06e9075e0e681d70061) (ReplayFast.packedGroup 6 0x7f450c4d5f8e86104a5c9c6ed0db20ff45c94d5d8da21d142094d5b823600c26acc5290759355e08c80309aab130c5d047678f4a1d9a6a9c3b1076e2a4252bc3f3082528865108a569aa30f741e685a10af9353e2a089e89a9b0fb42094d4b809a01c2370c3b7009a1b826a4c049020133960248ce5020528866a48a210a9229826a4c54b0a8a286252bca071496151c52b4d478a9e0fc439044d3833a10f4269414d82e612040a64d4588922e7239cc47f07de1ce26a1c44f075112f602c83a2896f12dc1e684bc9a830d9c12f4bb3811602340f48bb29a7f022c04681e919a50e8602c83a0992f120464b4d3d9866105269dc5530445322e01f8c8b18b534e62058bc89a6f102c62d4d358772023c22e83a88dcb163c0f88530887f07a410a4129821e0b4409486e50dce098c38b843f0b660a72699c49302c519661aa86589a6309241104ba5807614445d246898c1a1a243244d2f8c160bea696c5d1094a18ba695c069080a2f22694c6030cb1349e2e882d706362aea692cb4f1a47188c5a94d2180c60ea422b808a97eb172c0948bf50bed294e33a8a4d869a0dda524c34b06ed282619f8c36940b04345f14a039492282450285391405292652685470a822922526ca530a7a293268fc3ef081e307c2664bf98cfe0b642fb8bf906ed1b861f984130dc202ca68ec487080e0f8a68dc03b013d34661f8841297571b845d54d1789de103a68ac05318fe344e68380929a1313f46844d118e421dbc2b34d0f891a12d2686c3dd0969342e246816485ef1c0c36885530e72027c23e800305ee05923a5c7030da2154c39c80a1013e051400182228dc31b843a54cf38e421d0a37ec5530a22159467986fd0eed2ede5db87790d9b1b343a54d098c8212ca683c7370e8d2e962b28ba5013d341601a87791a0730cc04f4d018072027a67fc26d016a33f636c870c99f700246754cf9892606d267bc5570b3933d63bd858499df17ac6774cf3836e0722672c0d905953286650814e860b183c18247418272318a379c5530e821bcc3858ce499670fdc65941a98f0206a405e4ce599ca0532678c55319121592392c7250f2d33be0ef82ae99db30fc1b38c5a99d7154c10f4cbb82ca32ec0b04ce987721e26202806307561e241d44ce780c60e5c1dc876899cb003410f4bbb87fe2eea671c3e7030e02b2670c2c904bd337e243844719be0f8c28383ac99bf111c29883ac99bb1bb40a64595890e111c27b83ad0b2a1382610c0c71841336e2c287650dbd33660f78509037d335602e80c90f021e7466a4cd789ee12ca66ac13718c5334e09e8135059533461fd87208f0302f43c08bc884b3096412d82ca999f06a40d582ca8f030d9c3c04ccd808601740648bac99970f8c0b286170605332627e84b2998f155410f406580ca019c1654c73834a31ca3abc419087e10ac6038756804300840f04133827604cc1654cc5974e02d265cc3971971299e0208a669987010c045808f041a033a660c131059532fe03682ca8887010421b81390205108e2218422997b155c5dcc099177132ee1b18c52976f07fc5db4ba9848e06dc5d446bb8e121aea65cc55718f132162aa81b7190932de2aa8c230dae1d022adcc710b86156c1f14cb58a8a26823b1c7390ec532ce2aa8738888b111421146dd888a0374211410b87f2149c12683a30dba2eaa082c10b002e0412636cc2318da3102658c6db0da2027a37cc0090df1125624a85c2995f0f942be8b7f8c8a18dc6388b7f0b8532b61b08c529957102c61f4ca980120e8a653c3e5194b19042be47998daa1b3c38486d90f31328e00480b28f271e4c36d86d10141028e36780a298ff0fdc63f4c8787fe321a650c6ef078d327e2248122993b0ee40464c9b8bca193264cc709043d325e06b816f0299047608c811d006132560db821e9773101c5dc4c93848e324436d80b299231c0c2a982470e72004410f46bf8aa606dc35f8740991f154c39c4c8d8bd6077c17282ae99170f240564c898e421dba02fc05f0111321e0268bba990b093410f4c83880a01a412180c2990306e40184c7f8a4e0e8a17bc2f7044531d606d816098c300d404e4c27890a1e1a610c25701812f0e20183a88c2b101403480c286cb18541b283029727067c613800701611e7e2a7824b0b0d1e76104821105951e6e202806901791e660598009043d1e4e1238baa8f17091c059478980ba2f0a3c3c03918411de61f68c7481270fb4049476d88163182333c4070ccd1bae0b586ea8ed310043b643a3872a0e8a3b0c53917250e861ca83a086eb0d1c1ba472b87da1e1a35bc7930d6d1afe39586be8e171cac38546fd8e561bf2379c72b0de51b8639586e08e731e6c39c40138f36004a37bc79b0ded1d663b487588ea31da43a846f58ed21bd239fc79f0f391ae63c586b88e6f1e2c39b47218f321c8239ec7990ef11cee3cc87608b6f1e242db43c78e7a0f1a39cc73b078d1c8e39f83c68e431ce41e342bd8e460af235bc7210579004e35b80128d7f1afc00946bb8d76004a35cc6b9002531f604c8097035d2eae1fc8baa851f1a4c14746538132194a0b1c09902c5057e04c815e82cb02640b241678132059a1d6c397075902ee04b80ba9733025c5cc40c3812e030a0b0c09902c1108e1cc842287530e5c1d4450b8736142a060c097018102f604b80bc815b)) (q (ReplayFast.packedGroup 6 0x92413745958b2a347209bc1371c1d388619d81e0992b090c64a4e1f978233aa70ec35d066e0e1a650c48519411cce399814a9c33031470c4e1b83aa0b8c19d82ac9c330f9c6bc818f0471385e1f5826c9c2b151c4b84e13841e081c1654e1182260b2a707c2a31a9137b608c8dec992b154c64a4e0d8eca3802705c48102ea0f1a700c5551c0135c626e86ae85530aa46b841ab8356382612d86149c0f13a45d744eb89d6115c27345878492161a702ce0509fa18cc31e8c131751060e06d8183020538161f381871c0713f45794d418f3635046954e01849216126ffc35d070d37b61b181590361342602e80c5007e34226e5c3e71bd9356639e870c963f2bcc31e8c7095e712e425b843518e11bae3758af302f22c7a579c6eb15e5335626c83ac96b3066c6e581969607069c5cc801f02cd2bfe1cb83bb0fa11e060338780812302440be817915fd02465a28177160501fe03f80908f3b0fc41f68b588f1301fc0648d2b04a610146ac8cd480ff032469582530f36101402e82110f1201fc1d583a9023e2e723c4c211019234ac129824f0f3610141cb8dd900ba1e246ab83ad0a361e72663c1b7198d156e1f2855a8b4f169c20482570aae197a6fec4850e41334623f855519a106a6064813918c60844204805d019206a26fdc119022635226fcc0bd03421e026fbc20f011137d606d818500920aa40844495892e12526f9c6d11be116ce1d785b29be31d146c84def8812030a6e5c0db02cd37262f582ae9b8f16e42df851c9b2f0eb46abc11f059501861fd80608f3b017404b879d00fe355a6acc13118c51cc633a8730998b09346624d358cfe372a697c0631a692fd616f8bf4940b0b445024d15876e3452690c3b91a4116562008594801f0044007460b8082365a25ec2d31b9108861a6822087f30fe425e435186a2182a645c4031ab130860628c8a94130d446974423891e108a4bdc40b18410cd619a8dc692f3179c50442238aaa088a4a9c97912a619fc4bd4ded891a26026f5c47f099d37a62f585189817302c2cc4de78772299a3b4c3ed07661da266bc48719ad2eb60218bac9bcb334c0474de38e861b643a28703048e33ec3c54de1991e1d126efc0ef0061345e1f78d1698a30e646284ce199c206c26eec0c71a7101c600580708dfb00dc37e4ddb806e07ec02941c980120722687c39508fe0fd439046fd83fe1bf2378c1ff076e00dc3784ba987ce343a363c1fb009a00dc36380708d93058c0b380db03351b1e36386d90d921c0c5d44dd980ba032469c4cff848e33fa656c32d1959328617c85551941375e06d815e99030e5c0368c808e63180c3988a52964302645904b1b9636067c5a34dd58c0e18ba637c5d7053930d604c809515532aa463745ed898a0ae207ec5ed01fa30d26dcc0f71b71374e16f8d6e91d310dc15847dd91d2025404b80cf0fb92f6608682d717b229226e8c469020123a63ee828b11d1373e39387149b9b0d8412e4dcb85b2171c188860706ee1cc6398862c9b93173414d4dc785c237162f382ae9b8703dc0c84dc18132025c56dcadd05f22b6a65fc5cd197d0bee30382fa844319d410ec6030cb5053e1b0859c801b2f043768221043a0f14006814e998b0ffc6628c848f070ffc3c14bf98b8e2fe26dfc6430971182e305865a80af353461980a080ab015402b86b69b7b0b9c1584dbb85ce17841574db9813202540c840b3801602ca3ecc7db0fb200c23d1c2ed0d1e1e8a60ec041183936de2ee8b0e9b6b0bbc1654db3866e0e325d5c24717561de26d8c26d05aa09ba6d7c1b717690f061f9804d04020f02323c6470b8536b6224852d0595357e3c586d91abd36ae3c58cfd04d936a61db84129a630f6c2cf43c38aaa34c2029c05307660f0c0494da781a634aa6d2c2e5055916261dc83aa8b0701a43a485890eca0f142c147838f0602ca6c4c4471b11368e21e83ac99e733cc2074d3984ae34e23c1c6df0eca161a385c70b0f05368603183aa9b3f14142974d9d9a06104a378c3f3009a104c1e1c6cd00e10f061db84130d9a3102007c3c1001e0f0c6ce82f90de21c241114d9d85f205d40a74d9b87ce061c6bc4d9985c60ab26cbc0d90262041a6cac5170a2a170a6c9c4090179162620287490e861d9439d84d1099a067421e80c3075a090c29185889b2313bc1f78414874b104c1d2841698af102c034852907550bf604c849705fa315a69fc7a90cb50f1e2a982f9078e1c8c3778709029e003469d4d0998b633b469f476980a60e8a2d9c3970ed110be1f28d08885310bc2d9842897c70b445f142b982222e82097c49f0ba210ba093c12f0572049a65fc2d30bed01ae0358cbe9b1f00e404e8c331a99343e0c38d0e9b1b0b2410c4d8b81020bbc09f4d89890e10042704d8782e22e4a6c2cb9108e5360e0158019020d31e604180d29457029c11e49b3883210aa4bfc35d1afd25f64d9897d01ce0394515497d92fe25f24c0c39718f125fe4bf80eb13013606034840507511d5e08887569aff0bac1c54d7d83c208e26bdc91b122a151c4854c5798ae05926bcc03f015935de00a802097e32fc414f4d75850e0e326b9c02b03c10e861fc83a0936725f44d380e9136535c60c681049adf172c2fb4d6d895617943244d6b89ae0dac3364d6995c214445764d67898a1d5a6b2c3f30165358e32184b69ac3) (ReplayFast.packedGroup 6 0x16fc1b28ddf1a0e07d41e982890b3a14ba13bc2e506b209dc1c349919c6230da4c5ce3306b2262c63a830093170f541ec8b98931326244c589cf0996277a4c5c4c7098a27524c4c98b1312130c4c84e3385ca0d641588e318b720c0a4aec91d12ba12844b24ded88b60eac225406786b2377c0da8ded070e019c03f8031009204fa6efc1b90595341e07d8dde83cf07ac0f343a187621de468383a09b6b164c12f4d0d8abe0f8a682c58f0c292e661e68b98977b0fcc6f18414964b102c02e80bf011602340b981151b69295e5de8b7b15863414547807f15ca295c3a286d1164a027c17b803901b62c325dec3b116f5079e0f3803096c7025c2058bbc964b2b945bd8b2907e6295c1ca8e3e83970f3c68641c78396000c0e34a89951a2d8c1008a88951b07f40ff8a8c94772d9c17c8b24946328c41868a3a9bfb0be458e4d439a86286429c8a1c9a87151c2a08a5c9997332c5a94b1b96362b72665c51116692e66180830301b6125c6654a69858a0afc1094a41818a33a221ac43519ad096e12d8b98947f07a46a148e985ce23a21bec35d03690de61be82b706f128f651f8a3d14d2290251fc655147d146e18a851a94930b5c5244df9809238ea6e5c0991b9534d61858090868f0d1c69a4cb3872a32ca3cfc3ff0f3d06ee28a81ba853f176414f4ccb8132332a66fc40119bd160e1fd85829bdf18441f14dd98e1a09b26eac3b9183906ee0dd8cf58a5233d26dfc6d10e8a0edc52b4da9981609726afc59306d219a26a3c017003e023251fca3d147e29a633c8a68947f19c451f4a698cfe29a26a1c3671aad347613d82e91c6110fe5638059153509f613e843e84d7091c135878a9a2b03146cd4c598c823162689cc71085d028e12380a299fb017472a4ac59346029c49a4aab80ba37ba284c1ef0a1214ca14fc2d101d20a7a08ac113022a02f2550cac5154205bc55549518ce2254267ac5590a15107e2328d4282e72f241b380bc8043010c010808e813b05cc04e411b883e046c0704ccd89fa36fa663c03b1c991da6689876885ef1b441f9809f014200140b482f68e971b4404f80050e9532a601d8ba5077e367263fc069080a0eaa621c5231c0130861238bc6977f34643a28d9d0e062ed60018bb4965710dc0824abf845214724dbc04d1abd26be2ab83e51a3925a610a8088928b0edc5df493d84da1c443a48da88e031c0413640c188162e6462180c084d733f4135478982aa065a029c20100a51df649e8945062a254235dc6bb1a751d063a287788e6f00d41db8d9c8b130f9465c458584ae102c2ab85a30b3514d64db8315135d146e2e98dd487ef002c6a342538bd6170a127c035076e392210dc0db032d0846307864c841308bc5a941a989de1ce471a418585ca38ca05cc07f1a2a29ea03fc07f017103262a783f70b0a1dec3be87030e6e32a4675407f819201fc1138ab6819331fc03f8ccd07722d3205dc0db05ed01fe03f80b99bb22d5203fc07f0f122d3403f81a916a2032403f80bb031608bc02e8c1d0e8202e41d78b5307ee0e542a78b1d1bfa1d0c68b8b4e817701fc0d4878900ba03246ec80bb183a0ebc3958ac716d2054601d8d9c817731fc55b40b984120844020805d0192025c06d8c731bf202ec1e983d50172094c0188c75037e06142df830280ff2cd403f803f019205446748b4c82a301fc1178b5300fe149c1ce822f072200fc02e80c91bb2025c288824f18422f2405d83d30812086c0448151058a14d44b4421b84360a1452e4151826a06c40a880310a3625a2127c05d0192376412782530a6a334c52e827d011101fe0648b2b0b122afc1f88c7f1b3a2da41d78d2b00fe093c1298cd28b13017406483f119ea10146958cc70a46162267ace5f156d331e1218cc70e06155467a4e5f969a31fe1d883f11b3a00046a68d0718fd363e1d88d8e935327844cf81c31351331e1218cc6844706dc1114b2b96562a8c01e8abe965700ec01c8b0895f305ac5954af595ea05c40be8af881730f5405c81668c8f0d7408981b08c7318e432349dd936a277433a89de9a7b34f404f4cf999f2059260bc33b020d082e2438c16840b082c10282ca922f242c29e89169ac710dc6b14e5d80c60ee40478b0f08f5396e5a584f1168d39661ee84ba9bcf04c402f429380c6379a128c2cb04a20a4c12ac35f0b39094612882549caf061463a474181921d0272ac409034e02f212ac2550595394e1fe87209ca32f940f0414b833a052a727c02b0032042258cc17702fa2c62726c3f31b39392e20186b50d6217f43308dad80d60ea46d683aa8f331e6404f4ca3892a059a051c09f0daa1b3c38486d9194633aa006c2f902e200340514c5f872e26042ce8d1d0916317a609c435182539261f88d9c9607124c5814e47841e2e726b1c18d1ac53916121840c9c1b383436a4e43873606ec0184767889611ca27ac65b0ece13d2154c1390551390617082ca9c7f1d2c3a24d039a06353271ec069080a0eac69581f11a810f0e17c83c29c7710e415581069c7304345fa4deb887a06746f54e378546041271ac745081d37866f084129c6703f415885e7096d38c61ad83889c5f1aa41c6466d86be19b206ec43301b90aa621b82a89c5b14b41d640dd81ba108a715c1bb0a1516561cb85949c5301a422383ac9c4f18a4712c54f0acd388e331861a9c1f))) (q (q (ReplayFast.packedGroup 6 0x17842f58da508ae1aac13f881103aa13e411a8b49168a158c29b85ab168e101c62745378ac62ce42d584ef1a6e2ef456e44f984fe010c27c806307722e3c04644f987ae020c22d823509ca07d4239c473170e18a45af447392da25dc2a38ac488af079c0df80f71b4a30dc2f585e1071a1aa427c43d78a660f5a13fc48d096506fe0f381bf1c5e09fc172806713420d746eb82b10bd6178407d899108ae11cc6c585370572131c4c3898f0a8a263229bc9f1138e15144f3447392262424263891e88af019c4d0835d1a662d421a8c78506a10f861f089bc84ff019c4d0835d02c60b946eb82b10bd616ec6d28bff01f6079c13f81d5071a04fc6a88083077214dc1eac91712290f2624f82b993b6275c2a3899884ff019c4d0835d05ca375c0f3813f02be005c04180ad047906fe4af806713420d740b183d502be007c1728dd7056217ac2f085bb17fe26440f3859d071a1aac236845704fd03ee4d0835d12be26440f3806705ca05a407d838d0d521a9c0df8dd702be058c1588457003e0f541ee85bb0bd611b42ce827f875214dc13f88c0837f03f407d81e7071a1a840b483c9079e0f6c17286a9057202544d08cef0c2e36945e681bf071a1a9c354846d00ee29a451043c985ca03f40f380fb071a1aa435082b9079233bc38e84fd08e51c761f4857c8793079c1e4861785ca33bc0f380fb071a1aa435384f983aa11b451043c98ac608e215cc16915520ae411e8cef194d03ee0b489a106ba079c03380fd071a0f246eb80fb155212dc320823c88e72d745a48175164503ee0b480fd01f6019c4d0835d0792375c0b484b703972d0c2398b4e81f702544d0835d02d20f240f3838d12be264407e836f05ca179c6e2869f01f6062c0e5878107ce31dc27c8cef03a6341c25a859d00ee31c4285852301a218543958b55167638046ac8e0e81f70b946e281d505ca371411a8c55012a03ea239c175163903ee0f3838d0d3e1a6c1728dc507920b946778a2103a603ec30b8533074e262a1e4c1e7071a26841ae895f1322019c5ff82e5056217846d2813f008605a40c2871d0b7a03f41e4808300ee11cc4918b910c2a033c6d28235169e25744ad8adc92bb05ec57e8ad7160e249c582495b96722d1c5a4892789de2ef2491c1691b4a34cc07781d300620f4c1ec84e687933694172813f008605a40c289231a660f24056817892473694172813f008605a40c2871d056217842de80fd124602b41e583cd03a6058c077825100f6018c6c2492381fa249c17282b10bc21aac2dd85bd02d20614491815f02c6007c1ea823d0b4214c46f681f5168e34d4569492782d2256c4ae4921941a129450a43c987920f3427341f583ea258449384c31241258626284c712c1268617281e7070d257e0f382e506b60e1a0dfc2e51b4a0abc68385bb037d09461728d0700623694021813e81df0b940778250926701b42018e2c8abb0b942ae492382d206140bc482982e22c723c0c3cb07b212d20bcc9330f022bd40bc8af88f0324cc55046278d4a2f921c0c0b914f90ae61e78e58840b132c15c41f592ce257c265892283e707cc5be8b4883e7189c3128b8883df26e44e2849f1375079e03380fd05ca079c0fa85e117ca11c423782b1186e0e041c286a50d3612dc0778205050e089c41481ef155205940f983d50f0107be4e0882b133e07bc2a189e8905330d441441f5850e07d24cec9ed1a9e267a0fac28903e9264e4c9853f0a9626724c9c9930a8226fa2b6c56d0a3126461af8e4083eb079c0fa81df12d5262e0778e431a0e0e5c299492d83e606b23b0c9c31342150c4f5455d81ee04fa0fac28103e91116201859d07ba11142ae427f8ec209fc528481181ee066a0fac81103ea14340f381d30512185c4ab892d1a0e01ec1d383ba92af262c47e492d85ca204409f83b903ce089c4ab8ab7168634d4496495788da0ee40c28169156e24b65808d8f169920462868a21052224b440849339266255c54e81751549255e0b68aae926705dc57a492d8a921514499481192ae151c49643e19326151c4e143d79322280a128c2b10b7a03820fac50d03ce03f41e883df1b7207d414382290512185c1288bff097630d2128cdb907c20f7c1e883d703ce03f417282ab186a12d425d86a11afe192c16285bf04a214c20f3c0fd05ca36946e48dbb066a03dc0f383d107be1f7425d881101fa0cd40f383d11b4a03dc1ef84bb051a30d43d94811986a07d641685471021079e0f381f49323264429d85490a8a287a4c8c9910a7e150c50d4991942e152c52f48c19496297429f8a6084ff151453141f58502369417282af0b7636ec6e4827f0a660e5c1448a21074e336468341e785ca0abc2dd8da501ee03bc07d83351b7637240fa81e703de09fe144861683e733e40af41ef83de07ca0fac281005e008c46081f504fe185a460c397058a14bc46085a51afd23061ed83cb0afa0a1c460498b8a8e215a460cbcd047d019e172835900ce38c415746179a862e545304277894a128c46041f383e6341a033c35917d20b946bf83871322262c62983650596081413b802303e6185c033495b894a128c4ad4617851213ec355847103be185c4e78a1d0a76281a4e7c53d0a92294230bca191496150c52e427784ee2fa4172835906060b2c1c3899113160c040ac85b9056203ec64082050c2e) (ReplayFast.packedGroup 6 0x97e505828d12b109466ae80a083031aa46ba417f85f605fc37a872881cf05fc0b5818080cb019406140c181d6039c3fd40a985221a4c3c580a9046e16c2054c35f05221a4c1c782c10152034c06780c10cda097c55540c18b260302054c78b066e0c8c349835f05220e3c1618bdd04a20e24496837d005a136c61e80a9019d0e26128859306be0a44349838f17ba0ba41618bb10f160ce419b83230712137c33584db09ae2c0c2c585ad0c2519a6580816b156d184e2c68c3d097200b400d81010b22209c2a088128b23076c5a7458b86be1a4c14883890f160cdc5d8838f0586094426f866b09ba136c25f8bdd05da0c2c2c58c3d1106202c41788d701ca04a22c5c693052216b226fc5910b16198c30981b084a30d7c1488693071e0bb45d8878b06720cdc1c4866d0cd235ac26f84db09ba16e4016801b04a1184e17e85ad8aea16c226fc6110c260d7c1488693071e2f7433684df0b5905260f2814892131e4465f42518202094423b48c18a8e239a2d6c3e30aea16b23c5c6931ae90e261708331071107c62cc81f10b3914262848533073600c210fcc8704960ffc66d40a3848e028c2a980030002087c5d3878a905b0f946288c7116c513e60f484f890370fcc69e4811877214a46d047dd8b1a1aba0b5c16b16391eae1db8ca88f3f0b0c15f81b48f0b03ac14e451b8cfa127c28d4781982e040a3b3c2e105d207823b0ccbb14c91d5e318863b18a118162a388a6822f045c6f645b786922fe2281c5cf0c0a140c2db46dd83761b742e1473d89e62d12009c03d002510a62a783f3049a1e640018001085233aa17bc0db05ed1c062a78ba48dd70cdc1c546bf8e86364235cc6b913e219ec4ed46b98cf21a0c4ef46a182e606c2253c06d0a5a0eaa207c4a7081d032629382490191199e1f98de30825197e706809e8c531c046d746279be6346a30bc06307722eb2304c55318c9172e27984168b832ed404f45bd880e168432f407d893e19cc03e45b589460c7c075842a8abb0b642e58a0517c22aea29bc0e70cfe2fe415d8bf48a630bb42ff44f986ce384227ac5d306360a6a267c29f17c22f8a264c10f02590d5e2658357040a08743ac87aa896f17846de44a582a630c2159c5e105ce0aca090c1211ab50cbe1408db28257043c0954305865e0c120f5c1eb03ad10ae2e8829d0e361b0c3a887a1085616d43174473876e346222bcabf0af9051e126803b0f3102c6232845f0d69004e06b81b70d7e004c35c86db0e0a02c40a38d3a87ef01346d5405587e21dbc39e87770e261b64125879f177602d41378db1069a0fdc26480550c1234fa222c3f10db2092c3cf8bbb016a09bc6d88603069a0fdc26480551a7d10be5d78c2f0f1510a65d38d6487c3091c37043d787de36721e7c7df0a721faa1e4c53f11dd0d3e1f784f1082a307c26742b992860c344a4407580ea1052158c4dd06d6047c33585c1089505261a9810d0e3d004e38181b7191e004c0a48d3a80cf0cc4033427f8b3619a2128c399079612e421d41ef8c3631420f3ca0f094a288a0b7c6eb155a2b240b78aa283b7301458041bf971214445b540fb837e03ec251849f132906fe5088a150942268a07dc921133103be1ef83d9006102ae02e80c280cf0b940f38067058a0e1a03ec603098e0d5c27a4079869e30a203bc4c706ae0872033c1e705ca03ec03380771b8601e42f08627056204e4069891880f303ec03380ef00ee370c0f380ab05ca08545e7807d00f2021c0ed81cf02ce06142a2882f105a00c20c2c8250fba00c20b3c81b103a00c2055c06700ee370c07d81e7191a059c1f08c791af501ee1e98d3080ef019c07781e701fa025403b83e7015625e461b80f70aba0e342de85e11b4a13f466b8cc907b201ec0e9825080f7018c03d8766815701dc0f380fd071a02ac34f8e2f096d02ae03b80fb03ce0e3405584fd13b102ae03b849b01f603f42768185096e038c0c58c0f1aea19bc34d869f133e272c05589ed05ba35ba055c78f180e10a203bc0770bce25e41728dc5046a193c34f869b18aa03ec0f380ab037e019c07780fb12be264407e899d0a66111429841bf85ca020410c40ab92f2246203bc1e7071a01dc17280fd00ce268405580fb06ba26440f381bf179e09fc238846f08ba1a94272898903de33bc4f041ef970e07bc2a4899e84ff038c07e827f0a1a059c1f0846d08b60ae44c483cf139a263c4f789d30baa0f221e7c5c90a8e26544c289a30792265a13fc0e304fe0aac11a83cf07ae2fac1eec16707c10f5e4c98760879f0b9407e846d08b6262467789e3131a27244f282b913a2171c1e4c49f0ead09fe07e82e51b92059c4e489e513360f84544846d079106fe09c807682cf059c2a48cb482cf278c2a5899a80ef0b9403380ab01de3694158813f0b7617842f580770796059c02381d50152023403183d682cf011c04a807b03a600c203bc2e5027e0ac42f585e10b763694023809503aa02b40e9808300ee09441cb83d6815703dc0ca406781f626841ae899103ce019c07e80ab079e0f740b1816712f230dc07b855d071a16e42dd85e10bd63694664881103aa2e3c11a8d470ac211b422d866703ea11cc5a340ab93420d740f3806701fa06fc1e6816301ee0e34055819b085e08f20dfc0fb13420d744af899103ce03f40df8979186e03dc2ae838d0b76)) (q (ReplayFast.packedGroup 6 0x23f2147c36f16ae0a3c15843a185e20e2a158c66d0aee23ba147c36f16ae17c4336857711d909f63068c508187229c29c88a080f7030c3fd856f0a46042c5ab8573046609f429c88f10cfe16bc03d88a084fb1fec2b7827d038a17643f5427d851e1fec06181d5046615cc2b78b57072e09f4478887d0d020c6c46d8b7b08d60ec4459427d8ff62c3c2e2828f018607542b981c10ade158c5ab802f0036008c016853b0a02144c3b586c304fa176423587ef0d021f6213ec27d10ea0a7e16684f4851f148c3fd80c30466042c2d7807b03aa07042b788a7114214ec280829e80f73474147807a853f042c2b183db07a62c3c2e285df0a261dac361829f0f4634742cf429f90e6226444d829f08e21ffa13ec8f10a7622ea061c10b0ff6085c2b780c3038a02141e741c5838a0f2445941c58a760fd2061c10b0ff615bc1788215058a09f458785df0b72171463d8be5042e01bc2918b570796006c01183d3005a0e5c2d7807b0cd6335c43d88bd038a21f435b83fd100a204c1d082b101851ade23786b711b5071629d8875038a200423786b711610716037801b005a0e5c09280e907fa2c2458883a1038a0fb46ce8d37154522f6456853b118521ee58785df0b8a2f9410b806f0036008c1e9802d010a021c5e483fd0f621f1c3ea83a1872e0b440748b1115b204ac1d0481390fa230c40288d105a21d8a3fdc56f072e15cc3fd853d0a82150c47888ef11662f94232887d11860b3c2e983bb08b211c403788d10ec620123fdc02f0036214c29d8539109621642328be503c21e2e4238785909a216c1ec83cb003600b42358471096621441fe87f7093e03a4589478181d22c223b1c0e902551d862a0854311711d6e24f88228bb30e5c04283ba85030e5c5a6410b850215bc085451d8e2a216a13cc5d90f7909d62ee851c82170a041cb839b04ea14bc5ab810b11ce0a2414285731146215421f88f90a921a0445a846b11b9042e1408275045e08a4145828504f21d6c085854310a51d6e00d8023072e14ec29c853d109621641dd875988e202221fac53911710a061ed83cb050215f41fa88ed0a7214f447e874f981a215a1fac27507360e5c29788f485032d5c13a8397073614bc1fa85770bba19b414086eb91fa23d422bc54110ad09d613a83d307b6168c1e5839b072e0e2c16085fb0a6631442cc860d08ad0e2e1ed83cb17ae17fc2ee857c84eb0f4c2d1838b0a460f6c2cd88fd0a8209d442b438b845a0f4c1ed85a316ae0e6c1cb88f503da14cc4ab82c1058a07c447686eb071619b2375c3db07960e6c01483d316fe18345fb410b872e042c375852716d2331c57346eb95de331c5b7443f8dd623e2085c397158e2b3c54d843f02151c56424867f10b11bae47b867f11451b9e1dd8d53113222e433f88ba8d6f13cc5a7466d91fe23f433f88a48c2721ec33d88868bb315043f544eb87b20f4c27545bb83da212213cc02307a609e41458bc8863f0f640168819063e1d8445445ad8796006c19b80ac8a6b0e5c6a98afe8a07178c28c44f99032222418b88a889cb102404b84911a1907760e981dd0061043e08782df180617da267c535061a0c6c4d84475813212342c444418cba186a211cc13084510b65bc824715dd0ff608387811b750fd628e82290a310d4e1fe847f19250d2e2b986970c9d0bbe17784f8865f18342ed86850c95087626187a504c6087415d8d5485e712c464d42118ce2180c6964177960205dc55b405580aa3892048c09104222a7c0bd8ab8857b183c328427b8bba146212fc86d0cfe21aa108c09115690436086834b0e3d04ae20c812b0e9e10b20fcc5c70cfa17da094c10f17c504462f08a2f0bbe290c2ed8a5b0bf217ec0888129147207e41858315146a0d641c541298bc228bc088898305a2177c52180e90bf2177452785db14b604a418d8d270e2a1c6c36182630ea2084422a8a47093e1a0421541118bf2178451785df1486176c52d846f08ba291c522825f13ea17b43ad8bef022228e4166834b06360bcc1bb41118bbe290c2f08a2f04be27d42ed8a5b0bf211bc523849f08ba29142e281111ace03ac4e385ed0eb209ec512835307ea0af40f1832e87eb0b3c197c32f1415097e2fc85fb0bc228bc2ef8a430b8a0fd42208a3906ba25fc1c7830b08ea0b3c12f44758f0a1bac4e344418bbe290c1fa81130bb6296c2f08a2f0bba293c166831b09ea31bc0e180e31416362c4ac43f588ba291420c85db14b611bc523849f0b8a0a7638d8751084d07e62f08a2f0bba293c52d85d1130603a4168829d0e2a1c6c36182630d821d440fc821108aa04bc52342119306174421288bd148a11d420c810f174211044d984ed0a060fd423f876309a107e62f08a05145d04a65f28a2f05a204440ce834b099e290c2ef8461089e2c3c5238a4509ca282c262812914b60c6c3408a4917b21cbc0fc86b6825308440948b4701ca0d044e3421186160c6418689c7146a12c410844cf97ca28bc16885d9099e2f8c37387171576349c1868a5b146a176c6068c3b141615dc0e18a4e82230434088898308ba291213dc35b05da14c42dd85dd0b5a282c13d838e8b5b293c29e8a590dca2952179c2f308de2f5c523868114b514862588520860b054c1b183048b170cf460744df865612921c4c1d51b31064e0c98d0903590a361708331070d) (q (ReplayFast.packedGroup 6 0xbc00d83c90966177c4748b0f03c10f265ab828906b622a403d8b530c4a06fc0c2801b005a12b444d8be508de21cc3ff810707910d6e0f981bf030a0a24257889f114a0a24450802f00360d6c4538c0d1ca10d6e1448b570cee22ac08883398a72228a0f9c1bf00f60e6c0f98503051201ec5ab839b067209ec33643398512070403d8b5711522d4c310862509360f641e5839b0a322f442f585dd113612cc43988a709da19c425e88ab0e3604443a884f71146109c5a3853f0836106468f41f380f608942d885ac837f0614144807b06b606fc19c88a8837f0a2403d8b5703e60e444508d23037d152e0e1833b10e507ce0f98b5700f61874144866d114e19c445581111146150428e854b0b6107ce03d839b04f62d5c03d85ad03e600bc00d8c151c4116b614488a486b70d6c1fecb5700f634921adc18500f60ce41ad8185051201ec5ab866d16a614c42d683fd005e006c1c582311c4214342b487770dae028455b45ad92060e6c1cb81d903da15764788539087d152e1cb820d0dcd14c65ab82890cda01ec3f7842d814e2fea168c66d06762d0c16883fd85161fba1adc18506b6147c1fe833b1b750ff628f88850a962c3c03d842d11e2006c01685df11961574406853107fa03a42888b148abb0e6c1cb847103da22ec29dc53b11f1152e442807b085a23c442d854383862cd2298c80d003600b446583fd0f0110b61cd842c8a3f01ec1cd827b005e006c5f281e111fe12a6142854a885b177428f435b830a01ec19cc3410c9d0a561cd8518830b0a2403d8b5710320ce40c2882f052a1a0433d88311066176c3068648852b0614417829517ca205214ac823030a20bc19c807b07b60f2c00d839907a600b414a835b0fea040421688310c9e176c21d8649103e0bf40748b1516262bdc24084a90ebe154c3ba442d852a061441783390512206403d8b5707360e6430e867503e620cc1a18b5317a6188c2ef8b1301d2207a1adc18508de20ba0c2c3390512206403d8b57005e006c011802d0cfe1a0c33c8831104620cc415864f0d122e7c3068c11061617942f3880f030a207c40a855d0fea11b42a2881c86730a2440c8b5707b20e6c1cc802d06720d6c41786830cf2208c4198b9f0c1a058431c8c511736179c40b8815061a2d0a1adc28910320ce403d8b5707360e641ad88230cf620cc31c832e86b70a2440c83390bb60e6c00d8399005a12ac2378103103e1fd431c8c51096e183c40a842d102d0ce65ab83d9079612e441884bb0cfe118441742eb8cee23f212ac35b04a90a262fa83370be60a242f985310a8617d45ab85ad07b200b419883230672059400d802d0fd61fbc3da86710cd21fcc08082eb18551ade26b8bda8bff19a4231c01b005a040423181088a630bb45eb85f5066e14c42ef83cb07b212ec2a185ad005a0c8c0b2801b17ca04240b787b48beb17cc144838c82230e6c1cb811084f309e43f045f38fce150e6ba83370a8516ee42d88bb0a9223c22d7c95711d9152e03d85b08a8701ec2a18bed1055150e03d8287005a0f64191816506720cc400d854317da23fc440854b0202202433480e504622c2458a83910a2223b22a5cb5708de2ec447e835f0ce224022a1c02d07b20c8c0b28339050e0cc45ab83cb003612e42c88101021211a45d8835f0a86152c472867111c5152e33b867d120d150e48189050ce62382299c01b005a041c433885f0ff221940e187808a270e6c1cb858f172d14060a18b2889eb115c483867b11c5115e340867511c909fe13f89030d06238a13ac3db07960e6c2be823304e910b618683c981d22c321dac9050cea240a1d0c42d049a0924571438f96ea091c574438b96860b461b88b3a856319f444f427f8cfe1a04470407b84fe15cc03d41118b1a14ba085c39b072e23ec0f6885c81530e6c1cb85bb114501ee054827f00f6042c5ab839b072e0444158852f0a661634168838b0a8e23c433888f287170b141608b571206241433a838f114d0b462b7827e85632d5c1cb88f7087e23e42fa85f30a9619c433e88b511f623741af846d0776117c229880700de2314469812b071e03a4170887e822302a413f807b02162d5c08888f7087e23e442a867105d230ac47d411187360e5c088852e851f0e6c1cb88e703da214a088c39b072e07b42c6885910b619c442e40a984fe042c5ab839b072e02a429781ed0a661b942c68bdf05820b145eb85ff02220e3c4548849114222ac2a48673113211ac44f411197ca006c01781e116ae0a3c08888f110da09a45b081c3110904465ab86810cea2394479846b0a920442147c85b0cea2172094c39716e22dec5b381fd07621e1442540a984fe15cc5f2807b10fe2d5c00d802d072e23e42e980a911f619cc46e846f08c211ac22a8807020e231445a88d305a203a458883b5025502a603d88f904fe04a445180a90fc104a65f2887f0ba62d5c1668681063623742378461100e231455d871b0d8204a422a88d284ff01ec085839b072e23d40f6853305820b141c58957051e0e3c452407b80f60e841e482b100f60e841e483f50a46042c47688fd114a0ba42bb8b5707b60f4c47f81d90ce2371c10a8901058a07a413f43f588ae23f21e4c38b05da22921d0c07b16ae0f241d083cf11da215c2bb854311fe22dc340846b11bd0f3e29e8856879301ec14782b18a72) (ReplayFast.packedGroup 6 0x24041878b5303e60f24159884509ee16c452b85a91bba06ba0f9c075065e0ca20dfcb57028a0a24158818501ce2254187814307920cf40d9c169073206cc2f284630875050e0c2816900f6006c016864f03e612ac4418109119203ac58640e7830a05a4144807b16ae006c01680e70562050c0a2860f040635b408483291192220c0758319037e0f24586414396ae0a2407382b1030a05a403d801b005a229c45586711152183c1018d6d10e6042418f814285630d6c63440e785122d5c1cd839917a6039c184827f114e0ac44544309830a05a403d83d90796179425a8143865a193a073c18502d2079418440799112050c03c87290dea039a0f2c3d9005a059435b8160828b0ed433f8679120d01d603d8203030a0a245ab85e704fa00b40b483d902ca18740f288ab111219dc5a9833d072e051459683ed00ea1d520a2c393072e05146fe8b7b07da154c68841e58bce09f433c81e5112d0ce60848437065f06140b4801b005a04242f2828900f62d5c32484630c1a0d6c19c889e863f2d5c144818502d20cbc4558677113e12ac44d80eb07922c34189831f11110cbe306816907b20f2c1cd8399005a18e462885e5113612d40758b9f161a05841898b9b11110ca65ab839b073219e419485e5087612ac1ad860d18250ca60c2816900f60f6401683290c9e0cb40b2859083b7076c5894329830a05a41ec83cb096a0f24580816907b200b412f8b9f02c22e6c14e82b310e203ac44642b3861e140214ec83501d620ea12fc8cd01d6221a0f9c1850512229c03d81f30407179c30783290c9507ce44a81e5861e0cf45a141b3919205a400d802d1106042407581b2837f232403d864f030a05a400d802d0c92179c441810901d60cb40d9cb1302d20f64016816503b506360b483d90796006c016835b11c2183462885e50bce12d408488c9110612840758b12830b0a740f9818d038206cc144807b16ae0e6c0c285190b72178c33681bf1106240c1da82cd053e04446af8719087e097c37f81e503b214720f2c1e5072e09a41018761047f01bc1dd41bf80f62d5c0f98289030a0e6c28c85e30cda06cc33f8bed0fdd061614e81f3031a06cc0df818505122d5c1cd802f00360e5c0f081ed056619fc2ae868307360e5c0f684af095208fa159c29d031a00bc00d81e103e606cc0df818516ae0acc257834111c2143c25e42b3831a006c14e802f03c207cc144807b16ae3054336429d83e606cc0df8185051201ec5ab832f0cda0a7428e82b30cfe0ed4088843f05a214f447742d1873637a2159cb5703e60a2403d8185037e0b440d9429d83aa06320f9c18d00f600bc00d81f31ca209ee1cd827a83e72f945ab829d036607dc3a78db7031a07040df849b030a147c34081f2853b0a740d9850f16ad0a7614e8185031a01ec1cd802f003609ec710429d831a089403d85b11b6e06cc5ab8185083606345f2851f0d0207040df849b03e7220446f88ed0bae0a7c25684550e36231c46a87510832109a0c6c1bf030a07cc14e8dbb031a0aca14ec1f3036606fc0c2828900f62d5c14e867f05a30b44197cb57095e0cfc197429d83e606cc0df818500f62d5c19d829d095e0cbe2f38bf306b50a765ab807b051219b40c2842d0fd507ce0d981bf030a0a2403d8b5703e60a74197866d16a614c448188830c4a14ec5b381c30a1e147229dc18f0a76150c38a4531853a0cbc0c28b57036619fc298453b850a08ea197c29d036606fc0c28b57095e0cbc46f84bd8d0623f2197cb5703660a740c281bf095e07cc1cd83990c7212f43418883166a070c197850f850a0e2a25ec8e1097a151c42844bd87360e5c0f684a98a7223721adc35b11ca19e4470435b8d0619ec482432f90a21a0c42c429d836606fc0c2807b16ae0a7425785db06b6106c1978b0f10a219ec42e4457920219ec46f441b837e0f261cd83990c710d6e14e8185037e12bc0f981b300f62d5c2ed839b073218e4628832f0c1e184c0e18b67061a224433d8896853b07cc286829d06b616ec1ad88bb07360e5c0f6853a86b706fc1ec83cb08ca11ac259429d83e606cc0df818516ae0f641e5835b053a0f2422b84b30a7a1524088846511690f2603d818508d60f2421687d0879315240f9429d8b9e1a0424d888111be11540e184ad11aa0a7c463841905390d6e0f985cf03662d5c34081bf093606141ad888111be115425688d5118e106421387530d86349c237880886b707cc2e781b316ae1a040df849b030a01ec5a9861f0952211c42884ad08aa21344278419084e1d343a986c50d86143c14f423f91b61a0c47741f3830a01ec0f988ed085a1f7a0f9c07b072106ce03d81b307220a241cd8397114216b40f988a9047e21240f68c7b0186228a11fc289114207cc454818506820a2430281b3051207cc4548185037e12bc44f835b10e6070c03d85db0c96183c444801b047e28ec0538ce286b70a2403d8b570bce36ec32588a70c1a0ce633b88aa83e716b414481f3114e0f240d981bf030a01ec1428339031e08ea19cc1b3030a0a2403d8b8d0f9d07ce144807b0b5a2d4c5ab8625036606140f984a9109107ce0f98b671b76070c43941f38a962cd20d9c5ad03e601ec0d941f3851207cc450835b114e0ce40ea83c98a8e212219cc8a1073600bc00d839703c207b419c435b86b607cc0df83d90796))))) (q (q (q (ReplayFast.packedGroup 6 0x18d2175c08b0f9e019c33d827d0fe50ba604587cf00ce18fc2ed8b570d061faa14ec06707b200b465d829c8567227426188aa853b2aa43da427f85d6237a13cc0f90bca097e1cc84b10875084644181c311dd07ce1cd839703e214ba09ec5db0fd5022e03a80670d3e1f9a043c2b30539019e04387bd0fce021c29a801b00460224046846d08e201d403386af022209e2033c0870036008c29a8089011a116c09a813d08e211b43f780750cde1f9c13f869300ce022c174825f07b20f4c27082dd0bee1e343c787270e7e084417e887903e6221a108c3d907a6138446788e506ae20fc1ae8647070e05041858a09042222440a9882285fb16d428d82fd111e20841ac832518990bf613185ed03e6211444b883302a6191a174c0870036008c29a8089011a119c3ea42df91de1504473429b9092216c42c812705b214e42fb88530f1e0e4416887170382211c105829a85a721b428988f8859b216429c8852856712fc26181ef0fad0ac61ed83cb19de15f2156c5cd0405097e12f87ea8417082c42d429d898e1ee20f8c3db003600a401183d3005a0e5c0f885090b31097e043825e84a70e6c1cc825284cb23f446a880911020994463429191fa23d429c88ec810f1f9c04387ee851f0b0c6c6426581d2043a101c2d317e232fa0fcc0750cde23844648883093e0b3418d842a83df0e641cb811f0895049e1cd85c50b8e173c28c88ee822f0b7c2fb408b8ba6171c4414087811607e4093865500ea0f641e5802f0036008c1e9802d010e1abc3ec846508b212cc3ea87d709c2127c2618b5a810f07e43e7808b010e1ec41cb83bb00de01d433786a308a6117c3f587d70faa171c0f7810f0f6a038c0748e1b0f8d022e093839b072e07b432a83db0036008c1e983970fc21f4429a808b022e0bbc2cf87c30b020ec45c241178fc219541cc802307a60e5c3dc84eb022e1f5c1cf84cb170507e603a839b072e07b435281f9053907160e2828f116a151447b41f980ea1aa435282e9024e180c337839b072e07b4017801b004600b41dd808700de1f843f587d90f620b7c0fc878d0f2a1e94360807704061ee43e18a3f09921f5a101c5810cb1049e03a8291024d021e1cb80870775049e10187f300ea0e5c346869104ca0ac41dd808700de00bc00d8023005a1fac3e787d90f861ec416c85b703f20c2c18d87950f8e1b040ea82e3055a038c09342b180ea1a341cd839703da0a763f087d10a7e1faa101c27f07a6008c5e481e904061fca148c6930fe50a2603a8399072e047c22584fb1ae109fe13f82850fcd09fe13f87eb04bf14d400d802304bd09fe03a87e704f717c41cd83970b4a14bc13c425f8eb2023210ec4c511b1082e423831b1091080e1b48db482870d7c0a141f38ce608720f7c31d0a6d07961488c7880ef19cc03b41db880620420c1c4f7041501160228182837f100c25341b38806317a0c6c3fb194106161e68b1e82df165466f41498ade05160ec839082870f6c1ec835903dd0436119838c81cf216c2a388f0818315bc13d407b85ae0e6c1cb810d0292078c3f081ed0f7901e6060887701ca200a03acb5700f60a240c2816900ea050c03c8145031a05bc0d98b5301ce241c3118b1308c2097a073cb57031a06fc0c2814500f219d444281db01ce20320edc07516ae050c0c6828908de06ca0dfc18502d201d40c6814502de01e4144807b16ae22a44398b530c462c4c07280eb0ffe11a444d41b389ea22ac4548673113d06360a28079028601d40c28169051201ec5ab83d907960e6c017801b073200b42ed818d0366314431c860f02ca06fc05681db18f609ec1458d7c83b7115c45241b3831a0e6c1cc8639031a12ac03a846f0bb6051403c818502d20a2403d8b5707b20f2c00d802d0c96183c0b281bf015a2c044be81b30716031c61241bf837e05ac561816d155906fe5868af702e22a8a0d9c169005a0f640b0897d053a0acc43880e50ff9063603a85db028a06140b4807b07b60f2c1e9864f0c920bf42c8414580f201d40c28169003600b46e881088287050c03a85db04f9050e03a818502d201ec1ec83cb028611a425d8145030a05a400d8079005a01d40a1846902120f2c1ec84bb110a232c0758b130942238c0f281da8287050c0c2816900ea05bc1fe4145828a2d4a0b7c3d9079612e423084ba828b2d5c3118b4e828706140b48079003600b4080880d110a039e0728b0080f32f9403ac28900f62d5c03a80790cda2fb43f5407980f206140738075112a0c3c0a28b57031a050c13e83c90bce06ca03ac079028a05bc03a83290bce09f20b7c07916ae19fc0a2802d030a05a41ec80e702ca0a2403d866d04fe04440df843f0a7223c416885fe80f30514016818502d20f640738165051201ec5ab839b114e05bc33688a909f22d4c088861f0c4619f421f889f00f220dc1b584d70cd616e428c80c282df0a24453814504fa178c45085470a7202a203ac18502d2006c016807506710516016818502d20f64073816505122d5c0a288a7114a22ac33888a9037e07cc101832f02dd080e144814503e621cc4538b57115619c445482b1030a05a400d802d0956042418f41f396ae0a240a288a7115619c403a88a8837f06140b4807b0796006c5f680ac828b2d5c14482b1005a06140b483d901ce059403d8023072e05140df8679112e) (ReplayFast.packedGroup 6 0xe6c017801b014e0cdc0f282410bee1e343d2807710820d7470e81ed17a21d9a02bc0a90522019c0a4828b00fa0bf442a88a304d221a402b85930b55015e05488a311f223dc47d834d00ae0c745fc405780fa019c1d78397104e029c5a68057156d0a460a480a911ee01f417e885500f623020a4c39700fa0eec0a4807d00ce020c04280750cde0e6c2d7839117a223f44408809118e0704184426380f22c020a4c2d1052102a60a480a916a505260a4856f029201f403383f50506097e0428c6a841701f400d802d03f304242338100828b0f6c1e585e50bd215f203cc079064904ae4418329101502a6291807d00ce0e6c00d802d072e158c0a4814505fa01ec12f83bb05a22f440418107059a04ac10581f90a8202a20fcc145029201f403d80750ac60e6c5e8802d05a2006c03383970776020c083812b06160f641e582628257148c0a2814900fa01ec03a825f0ac60e6c5e8802d05a2006c03383970776020c08382cd0a321714037839103820bf4337829b0a82240c45388831192202c16a829f17b203a438b884303f204ac3c782890d220ba2166c07507b20f2c1cb80671992158c2d583db07a60dbc35486930b3e090c190827716ea2e0413783eb0ef105160a48563028a0fd20f6c06707b20f2c25982ed0641071642d82691151064e42e826911550526291807d05be0bf416641358eae01d207ec5f918a101f619c80750666052407e86a50d4601f207ec0fd03ee0ce41cd839703da04d20a4c33907360e5c07e81ed03ee01d434681358292071207ec0fd06660ce403a866f072e212c45c87610a8e22d445985130222367c43188bf0afe16841aa830505a222ec43a8d2912121ea207ec33900ea1a9407e86a300fa01d419c86a301fa1a5c1ed83d90796006c01183d3072e354c1d8808f0bf2299c09a846908ba314466484e10c362e045c1827703de054c1b18192867b063c666433b90b221ac13488a6867322dc199c39707622d32197c01b005a0e1c1468337020107c60f88074840701d41cc85e5040610ea0f8c65d03e10cb647683cf11e9043e2e3810e865303944174325903e01e43fa80e910290c8619b8b8e83d307a42cd427784ee232c41884a111c509de13b875b103d0bb600d802d020e0bb45c5431f81060eea0a1c3db07b21784628861b0642050c25b42ed803600b4199414385da019c00d802d020e17840a18287070d0a461cd8397052207b42d7430981d20ab2182c39b0a05021e1ec83d309c22d1c46f8087120109fe307827e85bf0b7c2a3853d11ed08761ed83cb073600a41e98b7f18a218cc5ab85b1043908163fa882f1042081441242fd8bb2019a175c54711e50ba646c88d70cf232fa15ec39707750a762f1839b0aee146213fc5db18a109f6439884704d2217a13dc067068228aa13cc279102a0c3c438427986320c3440b40a98152229a131ccc9171d097e14580668443213444d826910c901ee2f1807a843b09fc48042058b92043a0f7c1ef11ca087442241ef83de20fc261883c83df131c26588ce82cf126c5c7413d867628aa07ec68d00e901f644c88b1073622fc33d834d16ae01f445c86af05b203f409e880108f617941bb872f0f221d5c08b85c90a3222ca09ec8b1117e19ec5ab83d907360e641e9813d115a114427088af098618d45a3413d85b219ec6b7879717de293207ec8b1117e01f445c82d90cf60f641cc83d3072e04f407e88ad1ade1e34131816712f221d4186888b060a139c41c8b91040a22ba0b3c30b07b20f2c017801b004600b40b384b506320c3c43a888b0bce15cc15e40fd861600bc00d8023005a09e407e8167063221d209ec39b005e006c1cc8023005a11ec2f285c30c1e222c186830f10ea097c0b3407d8cf62d5c017801b004600b434b88bb027a0c2c18e831b0622059c43a888b096e03fc456807d09be20e209ec67b16ae1a5c45d813d0f5a2fbc3d3873f0c062e8c4568a5305ae11a4400413d844201dc25f84c3107207bc45740c3850e019a054c82f0632220a033c06700e9022e45380c31142151c054407b873615b2033c07b00ce1a743f3407b81161f3c017801b004600b43ec807b00ce0bac341813c80f701ec5ab42038c66314203dc06700f618cc31e8c50810f130c46a407b80ce006c1e58203015a0d0404583d9005e0e6401183d3005a0e5c3e787d90fce15cc1a5829d0fd619bc343827b0f8e021c65f860f060a32b43c685210f72139c3e182630faa17b403d87d70f62116c5c8427b84061f9c03383cb003602b414e86870fe6022c3e7834106961fac3378573005e00b401187d90bce25e412f86510f621f5430082fd1ba5080e033820304f6176c1748b570d2e1f9a13dc02f005a006c01187d901161f3c13380670fd61a0c5ab83090f8e179c13e86b3050a09ea184c08b0f9e1fac16c868300ce32fc3cb8bef06f60dd43dc87cb060a1ed418c8378810f00bc00d8023005a1f643f587f30f96021c3e38351197d097e07f825e85fb0d343c687a5010e196a14ec34117cd080e101829d05d30bac3ed429d80ce0e6c1cc8b570c6a2d5c03387570479080e03385db04061fac3ed8b5701161a0c3e74203853a080c03385e70f8d080e033863f0336176c3f580e300ce18ec31f866f0b8a080c0e08240853b0a74017802d0036008c3ec82e905d62d5c033839b0732)) (q (ReplayFast.packedGroup 6 0x33c05580d280af006c6338def0cd500be1db8416805b38544b540298fba1ad2011c20103fe2d9200dc07500fa008c014869708ca030400d802d11e21754465402d803617442e788c28053006c2e2802300fa01d4628802911da0a54318846511fe174446340298036008c03e85d508ca231a00dc02300ea00a400d869b0d2e229200dc02300fa01d403383d90796006c016802f00ae1a9c34784650966050c083832100ed015e01488a900ae008c03e807507b20f2c1cd8399072e119423585f908b212cc44d889f0d62227420c849f17a6109c5c088890e9a314430386c503e2149429788a280af008c03e807507b20f2c1e9846b0d4a1a3444f88a908ca1164259889b0566138424f8b86805f008c238807c805301f401482d505ae0bf4011807d08e21fda014c02900ea008c34c827f0d2e1a1403e806707360e643ab863508b200bc2c58283010e28ac13c402f804601d4342869703e60a741964029804601f403a83db07b20f4c1cb80290bc23144017846b0d1a186c232847108b2138402b8b530b421cac1ec83d309c20f6c01185e118a2186c173807d075e006c0168327096e0abc081823502d2129402d4057804601d403e847108ca019c00d802d0ac6015c2d28327096e04f4081405b83de0944565405780ce0a2c2d5402f8052008c2f08c5103e22d541cd83970a5e23d42938280805300bc011807d00ce00a417e828b057a01bc22c807900b6213a014c02300fa00a42ee829504ea1194235847100ad00a603e80670bb200a4196402f80fa0e5c11f802e80af01dc016801b020e0f641e584b3171e019a017c43d004601f4033802f0036015c17e846500f2030414581e100b61e2a03cc07d004611ac0338075057a020c232807707b60f6434685f918a20cac30d4077805a006c08383d9079612cc073405b80fa008c0338465057a020c17e839b005e006c060805b03c21b9429982691675016e03e802308ca019c15e808305fa00bc00d80c103c2204c29e88f910fe0c6c0944057804601f42328471101222043b188c68053008c03a839b072e07cc297865d01f9008e03e80770052008c03a80790d5a114c1cb805b07960f6c02b857d08be367c32e8c510b8a11b41dd806f0cde094c132407980b6015c03a839b072e1684297407780b600a401180750d6a0444357405b8052008c054807d00ea19bc033839711ee23e445185c705b20eec2fb806f01061e5440386c118021324420828911a500a609a8056804701d4011875700ad008e02b807d00ea019c1ed83cb0186016c349857d0046097c375402380b60f2c02b80750d26022c1af8695018601f403383d90736006c0148023005a0e5c29785090cba0b241608c51028a12cc03b827704162c4c03c8083027d01de19b8c4d03d9016e03e8067072e0c7c02b807507360e5c02d852f0b4207ca02dc07700b6038c02b8563015201d4337806711ee23e447d880710fe171c301811701ca1e3c413873f0c5a18ac185816680ef0e5c02b80c30ac602a403a866f07360b8404585a10d5214bc47b88f911f6201c46e85c70c06045c3c6878f0f4a1cfc03b862d10820c2c6ff405b80ae02a403a866f07360e5c02d808b0b421aa4297807b11ee23e440388c511ba171c08b8c09025d022e17083310561016e02d807b80ae02a403e80750cde0e6c1cb83bb00de117c22686ab0b4214bc47b88f9100e043c469405b803600b40838b0080af01f403a806707b20f2c1cd801b0052008c01683970292015c297850907761694162808300b601ec1688bd1020e332404586a903da039e03c82771625022e0a4807d00ae016c1c881c107362f44168807b00ce0bf41cb83bb00ea14bc2d28b3b010615fc08885130cde039c13e8221197e0ab43c680e90f4a203408587f880b7052403e8067072e015c1dd8075073614bc2d28083003600b402d808b04f60404101826281170e640a4805700ea0e6c02d86350d3a01f403383970776020c037801b005a008c0148509058214bc2d281110cde0f642f38bfd043a038c09e8cbb020611340e5820480b702a40a4807d05fa0e5c02b8075073614bc2d28b3b00b6022c0e282d28117039c0a4807d05fa0e5c02b8075073614bc2d28b3b0afe0444289866f024e04ac3d487910bee0b64045412b80ea19bc085886f10c20d34694410b80ea19bc0c986030cb1039e0a4807d05fa0e5c02b8075073614bc2d28b3b0a260cea02dc07d00ce0e5c0a480570776020c037801b005a008c0148509058a0b0403a839b0a5e16942bf81110a260bf4337802f00b62164481880b120a21ac16d86030cb21ea43748c0110863874146832f025607841088b0880b701f417e80e700fa019c1cb83bb010601d417e866f0b8e016c2fb811705ba1fda02dc14900ae144c03e83970152019c1dd839b0a5e020c037857f0222016c175810a80b71e54360878d0f4a01d433786031a52196415b82bb025a1fe202bc14900fa019c05483af072e0a2c02b8b7307da1da42098a8b0e861cd41fc83a315c600040628d031581015e05488f7052223e42e3814900fa0bf442a82dd075e01d433783d907960e5c02b836f0d521a4c46e88fb03ca209c25c84a317020fb420987490e861c4439a826f074617dc0f1835500b61c920f2c0750d2623ec35488dd11f2171c033828b00fa0bf442a82dd0cde) (q (ReplayFast.packedGroup 6 0x3c03a8007076e00ec6d38243036e308c20881ef0da9001e12b8615033a07fc1db803b16a2169c0d3809d0d9e1b4c36886ed0d961d1462085cb000e053459741f1887a13320f7c3bf193107b603a8a6a83d730cc017419580760edc20840c3809a31b203cc945076e030a03acb3500f201d4062803f19d2003a03fc6a1017901d60078ce7156e003c0ca807903d6017403f8bc7048618540ce8b1d07722f0c0df844903620afc10a829300e907ae03c81c580fe2cea0cac079032a003c67381c483cb2cec5e38ab6838b2d3c55b862716a103961dc8da080f32b7c00781c5012a08bc03c847501ae0fcc59a8b3b16a207f460c8cfe80f3003c0e2823719ce01e458e8b4f03962d445c986be80f30fa411780e5169e2cd459d807916a107160e28ade83c7033c0eb41dd89fa392a0e2c1c7156e003c0e28475163a018c0ee83af16a230642428787160230741498283019d077655b8cc71669075e0318dd4838f339c00741c5838a2b7a020c04102fd07160078ce7166a2d3c55b803b16a213bc40d41a988a22f0a0ccc19902f21eca0cac3e5091a03b20c9c0411bcd0636203849319ee0d94364418b87ca03b424581290a2a145c4164185879a15f204ec09d163905fe04c80db006105f66d4859a825f0124083821b025d05de0188175884203820b7c6b91369059e21185c2829713ec23b85fd199d04a61f285a10251052600b8d72828b156471541438aaa161a09fc7391be104f6278881a8273155c2de4135873a003a097ce3719c904ae203812a825b036c651836517a637d420e8e56825712442af80588253155c652412787ce0cf2090cc3f18b633b4670411d87ce0254243840900b1045e38580608223191421a410f808a1d741728dc4801f003c5a6401b80360772085c01b09c9040e00d81ea81fb006c08e40f380360482076c01b16c5039600d8cbc81af006c4d740c98036156a05dc01b02dd02ae00d8bb880b3006c1f140538036075a018c01b006100560cd89188027136c02b400f87da014c0098015001e29ec03f8adf0e821b440558d011601003e0078013002a016459d83b106160fb41ca8d4d1b3a09443a2800300721c0c61687550e96323c6758d3b093a09140bf405987620162055c74b05ee2c7202cc3ed072a2d0c6a682510e8a05a441480bb02ed004e5a98013002a0ec41f68d9d007608cc59a4015801e2ada009c00f00a6005453d8b53168608a455b8b3b00b22d540098adf0f2605a4414817702fa036c2218b4e8027006c1f68013169e0f945b183b1091a20a4128401382fa004c050405987622cec55b8d190e8a00f636887030b8100560078ab7166a346c009c6d10e81003e01e80ab002a003c0298b4d044e062c1ca83ed14f6366c1178b1d16a62b7c02c8b0100262cd203cc24703fa385c6c8403d969a00541158015007a2d3c5a183b1045e01e45a940ab802a032c064407987e6021a02ace03030a18cc60984b4809701545aa403d801e2b7a00acb3b001e2d345d58ade801f014c007807f00f2031c53e8ddd072a0054025822f150602ac53f818b0456338c1138a6f14f22c7453a82f901ae06dc01e86ba8157014c007807f00f208bc541897b14fa02ac1158a788157154c1f683951c162c740d38a811a1e1dbc30440898a2207f4055400f811203940648cab1a6e0674121800f07ce062c6cd8d79163a05a40c780ed16a62d0c58085531bfa035c39940ed8036366c2058ced00ba00fc65580bf012a08d44d781b1058604544b4400f8112032469b82431956067401f80e5001e08dc5a98b4d169e154c1ca83ed164a0ebc0d48b5119fa2c7424086f30e4233cc3b784a30acd003e5a68089019203941ca83ed001e33f40768b53169e2d0c5a885530c1211fc64440ed803632ac1f48b6302aa35e2007c3ed163a2d3c5a180ed00362c7404480e501922d3c69b800f007e01745d983af168605d4240840b19da32ac05f80951af208e40ca855716c604e4631821505860bc40d884db09b2135423b842501e614242cc85a1188e103a007c23516a6003c5a140ed87d2003c5a940c980a629ea049c619060d003e0078e0a811302245a68b3b16aa0ec4064408981ca014c07e8b4d14f6040c1f38d79031e05a46cd8b1d00ba00fc1ca818b16aa02240498afd1672035c17c818d04462cf43838d930dde052a044c24902161c145e086e30e1a09b459a8b01168607dc01e829701ae03b4044410b9b5e0f0c59940fd81ca1e740298b4d14f603f4081c23516a503f602e803f01fa0ebc0468b3b16aa2cd40fb82490c5103f65aa8b4f167615541ca8d1903521d143818cb31b5e120459b8cfd1639039602980c514f5024e0728b3e80a7014c01b8bb71699014e5a6805301250196667806480a7014c073c2271669014e59d8b4d01ce014a074c3111a75014e0498ddb00a5024e1d980e91a062ada029c20116a62cd4049823100a61d143a48b43000630b438187110eaa34ec188827281cf2cec5a680e700a603a601a8ab681cf2d340738ddb1675039e11a8b3481cb08d459840c38d9a345a060c19d034e325c58e40ab8ad2071c18d82728153172c1b8843081170934370408788261d14616860880fb00d46df809e80f71d14239407980fe0e045424077849207ec3144075956e2d446138b0080df19d433c897680cf0c54189891c80b7) (ReplayFast.packedGroup 6 0xb403240ef8806001c03a819701b6012404c8c81025e055465c815301c206ec034841f18e6001c097819701b602646fc84330b86014c2ab82f50af611046d940758806155c07080ef024638240f180e101de155c2018123000e01d415581bb01a604ec06d81368277034c064813795522462077c00700ea03bc0ea829281df155c20180e100ea001c151810b01a603ba085c28f02160862077c00700ea0a8c07780d901b60b2c554852d07a903be151806b0092074c0bf803115521eca03ac0750aae100c09d4075800e01d4075c0eb040e083c165806301dd03ae02481e1005606e40808137198101d600380eb009201d209dc123057e0b1400380e1021e04c6031825b03c5048e1b583670b39043e02482191aee07840158e4f020207e40d4410b973a07a207dc4cf1356269c4d68347134903be06c8449026237ec09140eb800e012407080d312322aa461a80db020232045e7407583c200ac0dc807481c308a400340c9892a0582061c3b7151d02b65a38b4b09e205ba052c04919020b2c03584490266048a04fcb19154e05ec56a407582660402022cc9f059500de6c1860b189500666ab806b1785001e0078007046e00dc03a8a75006e001c04a83e91972155c00c8dcb012601d4117821701ae2cc41008a3b13fa1684022403780ea29ec0038237006d01e622683ac806f001c04a83e91972155c00c8dcb012601d4117821701ae01e40ff8037008b0e340228dfd013e2d5a022cb4b1cb60e2c022403796722d045938b7709e20be44fd80371252060404fc38b13f101e6003809507d232e42ab80191b96024c03a822f042e16840ff80371685006659a8007046e0062022c3b70efd006600c800e806f24c44fe80a7133e0c4c187831713ee280419a8a2280530d940a78302803301d453d8029003200dc022406581a20e344948935125624bc3408311169500de2d081ff006d008e0d584030a5a163c0324019800e02541f48cb9003201a42018045013e008c0d5848f00f238a4296858f19b2019416180e1014a03ba04fc0450b4201d40148007012a0fa465c821708060e3401181ab0216123c714852d0a52163c03285c3054e04ec2fd82f480f301a42018d2b0f36163c66a4023808a16840148075042e008a022c007003200a403a81cb042e01e201bc03715d22dd41c783f307ed00de1db86f115e22b8c0548ae4803301d40148019042e1684003809507d232e4249802389fe0e340ff8c4913fe0e2c5ab4019805201d40118019042e00dc02285e30bd207fc1db81e715d21b1c5ba4045806e001c04a83e919720064014802302d201d424a85050aee0fa404a8cb90926100c2ab8c0b0b32015c10b817d03fe24cc0df845308b2113435a80fb06de2ba45ba83f3009a09aa01bc0750052006410b8023006e178c2f481ff03ce2d3a01bc00700d201d4014809507d232e420185570032085c0118169092612542828c571916302c2cd8599089a116c229844900ae11640228259056a0bd434581ff01f62d3a00cc0070052008c2ab809507d232e403a871d003200dc24a863b0bca179c087821703fe0edc50789f701d62c345898b0b01522c5a00cc557000e1c740b4809507d232e4249802900ea006431d85e709fe0e3410b81ff1402284c4fb83191cb5008e003802900ea008c635807983fe01e4053893080f307fc4cf40238046001c2ab809507d232e4249802900ea1c7401b84950c76179c10b89a9014e13fc624893f125e070c4b14037880614a428581bd02f9008e003809507d232e401480750aae00dc01185770032179c10b89a88033100c24b864d092a1db4294850b18a6166c015801902be02dc0564023800e02541f48cb9006e155c01480750e3a31ac0118a8d133d008e1db8022806f029c0aa879a8047124c28680370046345c3a286f703fe072403c40238046267a014c22f000d003624a8cb8800f0034559800d00ea2a1c006800700520edc01a8e4d15c100a604b80d7076e00d41eb8b6c801b01d406181351522030c0f680c300ea00340148150813b31c43f185888053100c04e8007005212fc006847500ea0ebc6c080690892034c03f402980ea003400380c302a2025c06b8a94801b001c23a80c300ea08b4014800d0076027c06486ce801b08b42d1803b00ea003454a409d818601d404e8cc714d905465458c2114d903265368a731b0e2a3a006c4750366090c0068a72813b001c03a80c3012e035c04e8a9481872adc00780c3076e001c0a88075032a033410b81ff0f76035c06441b787e62baa0cac0c3000e025c06b8b5082a3030c01485a302a2035c00e81950a1a16cc0ff86f918d906ce06b80250806155c1f28cf70b36198c294811102cd065606b8027004a155c1f2857d0c8a18dc67a816682a30edc064cd1b0da61b2c01b81ff1a962baa014c4030aae168c1f2809700d2161412b80ed1a7214a430a848901922dfc65781b30bba0a1c27e8028829b39146d34007800e2cd2061c3b7013b0fbc0a84007969e001c03a8a7a801b0034547400783fe0edc55b80c315be01d453d800709de0fbc0ca8ab6800f2adc0078075000e02740a68243178e29da0a6cda7013b2a0412b86150806168c67b803b0b4e069c26e809d1b021b441d787450b962a5a003c00f00ea001c279814d1b4e090c0f2414d96a2169c5ab4007956e)))) (q (q (ReplayFast.packedGroup 6 0x19e2108b0f19ce34842dc849901220574033406f80c6010c0ea8c9c80b7001c009804300c6016a009c0130ae600a2009c0190336020c070804900de02145e58019004201d40038563013e01141b2801302f200da04fcb4b013e244448e81d506362432009c08517aa2f2c20180070026058c69983cd00ae075402280b11695021661c893308b206fa009c00717aa2f2c201857503aa32e4058815b00262d2c0818c390089020e2ab806f0806038400c8bd502160b8c17882c100922f2c010808301620d942ce8a3d04ba027c03480bd1862054c48c4083969625cc4b8867f129901be070801900420124037802880cf244c487890d00ce396a03ac099033101be1c6809103362444485891500de15cc48e831b121a12dc03a406f9672080453c405b80423272024c5a10053008400c801581220052010c021003201b4031808317861174040819b01220f72011c6b10d6a198462e4021804215cc03780e100da033c03180851786100c6d08007041e155c03c8d44804300640cd80208037001c0e980cf00b6025c07e801a80430064010838900dd0086003806d0042168400c80e108060e3404880cf014a00a410780851b42163c2c6802300b613fc618804916961cf44ee40a5819e100c0038029041e02141038c731a0a3682014c063000e010c014406f800e01b40218063005100860368063000e010c00c80e10336033c0378557004201e620181231c1101be0ea80298772023a010c0070afa0f341e88403037600a41dc80630042360408d8052805301bc1b280290b3a16642dc80b70192052406f8e4680df058c0b281a11c260522036c0e101a5006e04b8575003605d40764049899e26944d68311134d01164a9806f12a2253a020c7b70fd21f4c3d787f11c7100de487891b123a0d1c488402d875a114c1d5402b88061634072401f8922388a00ec1a504b5006600c8007005a00742d0801f01c20aac0248293039e075c03180cf0102025c0d5803109fe03d472e4019800e0074031801f003200ac0cb4019803a00b42d0801f17ca001c15182ab01c206ec01b80191552011403c87b30082384a022c403019e016c04b8259008303640524019800e00dc55482a300c6012400c8027035a1ecc0c981cf01f900661518293040e021400c403780c600ae02081cf0525007e00e80e1003e04c400f801d01c200ac0cb81a503c500ae00f80e1003a00b414981d7000e06ec02485a100562aa41b1836b071a158c0678085010206ac6c0810509fe113c2b980fb015900ae1b180db008a10e4084401f800e012400e806301d6065c04c80db0082320401b80f9003e0a4c64f8e12803f00b4003801d0aae03ac0cb80990f1215d44c0401d805a168400380e10376034c00f82ab05462f94015801d00da08642ba8cb9092a024c0cb80aa805700b42d0801f17ca001c15580e101a606ec0158bd5017e01e40cb80f101fe125465182ff0db901e60778078817f03840158bd5005a168400f8be5000e0aac06981bb0aae0dac1b180ab032e1e2407f8099130215c430d86dc815701e4022c0db092a0592015c007003e075401685a1003e2f9400382a301c201240dd802b0156065c07880f70132320402240ab81a6041c6eb8079955235ea03ac547123500ae2d08be5000e0a8c07080490056065c07880ff01ee02646408d57059611dc0d184fe8057034c00382a3004e00ac0d68aa901b21ecc00d402b8132036c00d4027880634ac05f858f1b2d007e070802d000e06ec0138bd50056007c00e806d0aea01d465c402b81c2009c5ea800701a600b42d081bb00561e6c0558079032d02ae069838d020e375c5548911121a243c18680aa820f0c0c18085b901df036c06440ab9672375c554890f15b629e41e08ab480570384013828f17aa001c016802b035a01e604c80db00a500ae0708bd501a6100c0038d2b017e163c1778c7f075a11340974027800e012407080d3005a16841c680e30382155c0f085750ae600ac01381b9197201e41a280ef032e055c0a080ab016213fc72d8b391696252c4a3893f12ca0dcc14c8dcf05f503be15f810f000d01e665c8007037601d60998df91a9212540cb402d805a075c016806301c2155c20180750246096c0674075805a075c003802d00c601d4103820f010a2f0c22482ca80eb0a4c016406580ca28c451b406580ca0c6c18a8a3280cb28a41888a2c805b01d42018557000e06ec032802d055603c40cb812319460bfc014402d800e0124070806517aa07840158d7700ea06ec2018079020e00b4238845d178501e60cb8557024601e42ce836119462d642f2818480f3155c33083650cca2d641798184805b038403285570806048c70480cd17aa00b4498406b80d201e463f406580ea01940cb8007054601ac0788099003502c63be82b906220c6c49d4065800e012403a80e101a6065c04c80db190201943cd80b10266041a058c19701b6012404c8c810376100c12e8cf7031a0d940968b590bca35446334065800e01d40cb80db009202646408133080601d40cb8099000e038406d8049190204bc0328c391aee107a032c403000e01d40cb80e101b6012404c8c8101de097467b855702fa04bc032828f036a135c26e8053074e11e2032c19702a6038412e809902aa32e42bd80651b6604e43b8406581a60bd400c845f0162) (ReplayFast.packedGroup 6 0x16427e8e051752141c035401581a2005c00d4011956e2d44006801101a61f8c1f7800f080a01a43cd801500fe044c08f81191b020ebc1288d9d02d219a40198035007600c408081d3150d00565a8800d16ae034c0028011001e34ac3cd8069047a0fbc11d80151c7a35041d781b91b3a00cc01a803902fe29c200ac1a104b20a844a081c103120c2c3f287e30936190c1c189730686253414f85d302b21b0c02987a1126218bc3018551090625d4391859709d225bc29e856480232adc1f780a315bd00360028015008e004468a800d02421014007401196a20fbc022802b15be004458e4045826a001400a83e7091a061c0258049008a2ef4578404589fa011413083a1144d012e27684b916ae003c56f861d008a012a00ac04716a2001411e83ef156e2d5c00782a9077200545808b551a0200e42a786d50d9e2f143888765088a2b7c63f85230cbd017e7098026808f00140238e19156e2cd468d86d51996381a023c23b000a08e40c7805f035e00ac02383a104c227ca02fcb57091a049a023cb5707ce0114007401b835e00ac4924011890a004200bcce3008e338c0c380171a16194c3cf805f0592084c11c83231b9a006a02fc1b506fa29a41b3801a808b13f40ed8054801710bc3b780091c3d00160028b52800300045dd4005969e002c5a8804500be36443a28c2d0c1208c46c887470d961d1423f83ef01862a3c2a98c8f04020014038405f9b221d1423f83ef124e017c616860904622b92024cbbd15cd01165a8800b0092085c1c880450402332c50c404988fe0fbc6c88745124e012402fc0c500c1011610b8391008901261c88d6911d633c2022c045150d004664882470db602d2005c00f00be2d440328ac91b221d0c008800b153500465648d910e861cec3a284ef07de1c0c23f8c8f002233ac12183b9009101965a88057169d017e5a883ef00be2b2423f8d910e8a034c030c7e5191d017e5a883ef00ae1cdc5494005800a04fa02dc5b70a99015e1f784ef08fe364469e8745000a323a024cd811bd61852005c47f0aa60d4c0058e52808b14446b0402187e6028a00ac3b90c8600841c1837f002901060f58c22806f13f46b1400d881632ac0628ced1a2a00340d84029880a01a432b83ef09e21d0c01485830e76090c291861509a60eb2016c03d0ef500a6202806909e20fec32b87490e86160c3b2873b0a4601841d683c503e100961308938803f155412681171909006e498894d04d224e200cc3e518b1004e28a8144800f001c007400d80ba02f40b9809700860b0c08a80fd039a017a003c00719ce004a003c01901c2004c031800d0806001c2ab801b0b42062c12a82350466033c014401b821a001a00cc0e1001a11d4033801b012e025400c800d0026007c2d080218772077200fc01b07be025404b806701c2003406780408037155c00384030376003423a801301c2019c1f2806316fe260424584891b2a04a42be801f012608d4638847d00860ee46098ce91b422f0c2c7843d089218540ce801b03aa073402980810bde008406a8455165605a40128065005a2af405086cf19ba2c72016c4f116a100965a3834f1695006e2ab800d07ca15f42018013077236842c78007046a018c02184751a5e299c00d85ee803f0f9411a8043019e34840eb819115e5004e006801307ca0444033800d0026035c003802d004a11d40dd855702ce007c6188182805b003400980d7004a001c0dd86450c6e059a009c007001a08a40dd802d000e004c114810c8027038400680070376004c016c5a1031604a406885170139004e070800d08ea0f9400381bb0806155c033801316fe025c04a801998fa033c53287b70f92370458e8b1b033e2c82009c007001a019c0dd80e10aae01b411a80d3008231c424583e50afa304c024801300d20062009c007001a0384033806d08ea06ec11a80d3008231c4049847d07ca158c0d7802d055612dc0ea819115e613b40098655008a2c7402b8036808b2d1c061841707de1d0c39d802b09a1004e0c880451af62d2c009805782e205b454f402d800e0034070806700da11d40dd8557046a034c0208c710916304c02485c5012611f41ef83e50afa100c2b185ef016202145a38e5b018635dc1f784170e861cec02b802d0caa16346d184cc805b100c1b6858f005a016a02bc40300ae0054235845903e9010623a83e50b1203b463e87ed0f9a1edc58e8a99163605c418d83110f661f143e4819117ca36e407f8b9b01c60102036c00708ea0f940dd851718e21624076809518fa033c3db87ed0f9a2c6c18d81df0f89019e119800680b702c472d892f127e259c4a58965059e1cc2024c5fb054a17ba015cc1b16a1009e03183b9037e3792006c0070466003200ac4031b59004e558816b15f500360038235002615bc006802700290036009856f001a001c00980e10aae033c04b8079009206fc669802a80930ee4006402b80c6010c0478bc303a203cc709402980860e1c6268df6804f004c006800703b20a4a010c09700d205dc076400d802615bc01080070026145c0dd8579001a065a010c013000e06ec28b8579001a01b409b400d8132003200cc403017a05cc01340138026008400c806f000d006600c819b0092004c0148019004201d42ba802b197215cc2018063000e010c070805b00a6019c1c68045013d)) (q (ReplayFast.packedGroup 5 0x143a287490e8e30b438187110d961d5413983111a76000c00b400580220f9c1db8069000a025420983ef0b2a2d42008c005002a00cc00983b70402100c04a8b43169e02a4022860916ae0fbc3b9877709d22d4436587130e9238a4008807304da0e94296852916020494121812b01ba185422385c30872052a00ac0130462005200bc009188900463b787770dda1c4c0608c8304d90016007803304ce001400883f10742080449e40118052001600b80130ac600cc13385ab008e00145aa801116a1005e00985630066099c2d5801b01a2099c00b402980660f84577401b8026158c01982670b562d545a783f10026158c019826708e61d143a48c2d0eca015400d800480230fc401480108027003c0098a7a805b00b40304025876e0fcc4db803280272d4c03282350066014c0098acd07822bb2009c03304ce014c0668065000e09841d087c100ce1554018803d15362b2c0268d65043e1e0c09f86df0db2148c32a865715921c443a1801315a219041db8201005e24dc13884ed004a255201ec3f1007a000465b87450ef62bac20a84c1028500c60198053000e019c13380cd002e0e84130840100620fc43e087bf196e11f42b5857500b1019e13383a115de2b3c0268d65006a32c2029c03300ce014c566406187e201845df40678066099c0038067029a2b3a033c3b7006609241008e171a3101965a98b35000e2d5403b803280c30ebc6218c7e80ab01a4202844718860eb2029c2670299011e202806907ce025408e844700a602ec1d686110a561582019cb3b14f600cc1048033044e0052019c055156e011c030800f0066095c30a8069012e111c0d581a70b6624cc6678447191624cc5a780530b2a198c032866918c21b443a283a480cb13dc06e813309c5018655b807d15bd015655b824f16a9014e27b8d88808f011c59d404b8aaa051a024cd910e861b6412680b319a1011e53d8049008e082402580c7017208ac073807b185a1c0c7138b7b192a34aa025c08b15bd012653d80490dfa039c023404996aa001c5a94047956e29ec023824f00562cd43d58b52808f089455b8a7b049e2d5461186d509d2001c5a1860916a501161db808680672d441f787368063022c54d402b800e2d52012c4650bf2344a00dc6230ea9005e1d08024802313c420a400184960ffc2aa803d0f321b6c000400d807e2902002cb3b16a600340088005046229ec00ac6fd166900160068b51000a004400a8b5707de29ec5a18b1d090a005c0b483c7014e1f9200bcb1d090a0fbc1f38b431bfa005c2df8307076e224c6f0401789fa015200ac011001a00145ab8015001e12341f38095080a) (q (ReplayFast.packedGroup 4 0x2d5c2468187003100261f98005000e2d545a7804916a100165a980050022002456f800f0026000c00a80430022099c0078ce716a200140048adf00ba0ee420283a9089210f404d805f04b6007402b819d163a2d3c2428c27069e2c045ab803704790056008800500062cd468d86d50d7a1bec38884e9001e0ee40048adf00ba10141d58523199615a45e381fd0112016c1394013805a2d52008c003038a2b7c004c00500422cec0018011041a010c0078063000a0fcc057809b0016004c5aa8b510772009c1498cc3037e0b1c58080391a0204f436a86d116ae13a43a285a5070a0022009c4290009004659d800507e62cd468d86d10e8a10540078003000a002c1c88b350772346c36a84e9007613b45a88ccb027a1c042b48b5716aa18742d28e4b050e25aa002c00b002a2adc001800f001a004c56f8667048e001400885491bb1005655b80151676000c0658617001d005659d80030722003c665803f00c6032c1dc896b050a0232009c3ef036d004636c8bc119f63592005c1c70005002620a875509da18740114003800629ea002c24700162eba001c0330026000c01a8c230daa1b4c38486cb04020edc387873700821034622807305ae0ef41a48009009e014438f86810e5a03a41bb4003956e003c0128adf0066004c10080151686) (ReplayFast.packedGroup 2 0x2800700060004016800e8007000c0e28000800f0004001800f001a2ada000cadf0002001601580048003001c00282290012000459d4009800e001411a8ab6800f00241f98005000e2d540258b348013002c55b8009000a02bc0038b55166a2d44662801f1836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19966 : (runProg 6 (evenMask 217) (s19966,get4 s19966 0) p19966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h34 h38 h52 h56 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u89 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u59 := (R (R (R (R Z6311 u16 16) u34 34) u80 80) u98 98)
  have u123 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u40 := (R (R (R (R (R Z7445 u16 16) u34 34) u80 80) u98 98) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1008 52),(R Z5369 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u101 Z1995 101),Z3105⟩,⟨⟨Z184,(R Z4456 u56 56),Z184,Z184⟩,⟨(R u86 Z1238 86),(R (R Z6788 u16 16) u80 80),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u37 Z2285 37),Z3280⟩,⟨⟨Z506,(R Z4720 u56 56),Z506,Z506⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R (R Z7192 u16 16) u34 34) u80 80) u98 98),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u57 Z2490 57),Z3517⟩,⟨⟨(R Z695 u16 16),Z5003,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1641,(R (R Z7735 u34 34) u98 98),Z1641,Z1641⟩,Z2824,Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5412 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u121 Z2109 121),Z3169⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4532,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1344,Z6906,Z1344,Z1344⟩,Z2342,Z3306⟩,⟨⟨(R u91 Z558 91),(R Z4776 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1527,(R (R Z7302 u16 16) u80 80),Z1527,Z1527⟩,(R (R Z2593 u98 98) u116 116),Z3575⟩,⟨⟨Z761,Z5085,Z761,Z761⟩,Z1787,Z2887,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1147 86),(R Z5749 u56 56),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R (R Z2194 u44 44) u59 59),Z3198⟩,⟨⟨Z350,Z4596,Z350,Z350⟩,⟨(R u91 Z1380 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2385,Z3337⟩,⟨⟨Z618,(R (R Z4834 u8 8) u56 56),Z618,Z618⟩,⟨(R u86 Z1546 86),(R (R Z7433 u16 16) u80 80),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u52 Z2656 52),Z3670⟩,⟨⟨Z883,(R Z5153 u56 56),Z883,Z883⟩,(R u37 Z1882 37),(R u121 Z2940 121),(R Z3995 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u85 85),(R Z5857 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2261 108),Z3246⟩,⟨⟨(R Z455 u89 89),Z4664,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1421 91),(R (R Z7085 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2429,Z3390⟩,⟨⟨Z666,(R Z4882 u8 8),Z666,Z666⟩,⟨(R u91 Z1590 91),(R (R Z7502 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2748 u85 85),Z3750⟩,⟨⟨Z933,(R Z5179 u56 56),Z933,Z933⟩,(R u101 Z1903 101),(R u121 Z2976 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4108 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,Z5379,Z1021,Z1021⟩,(R u101 Z1999 101),(R u57 Z3117 57)⟩,⟨⟨Z188,Z4472,Z188,Z188⟩,⟨(R u86 Z1242 86),Z6800,(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u101 Z2307 101),Z3293⟩,⟨⟨Z510,(R Z4751 u8 8),Z510,Z510⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7205 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2529 121),Z3524⟩,⟨⟨Z707,Z5065,Z707,Z707⟩,⟨Z1654,(R (R Z7756 u34 34) u98 98),Z1654,Z1654⟩,(R Z2831 u56 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4174 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1134 86),Z5591,(R u86 Z1134 86),(R u86 Z1134 86)⟩,(R (R Z2139 u34 34) u44 44),Z3178⟩,⟨⟨(R u86 Z289 86),Z4548,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1350,(R (R Z6917 u16 16) u80 80),Z1350,Z1350⟩,(R Z2353 u38 38),Z3310⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4787 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1533,(R (R Z7343 u34 34) u98 98),Z1533,Z1533⟩,Z2632,Z3595⟩,⟨⟨Z768,(R Z5123 u56 56),Z768,Z768⟩,Z1813,(R (R Z2906 u104 104) u116 116),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4272,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1152 21),Z5774,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2205 108),Z3205⟩,⟨⟨Z385,Z4612,Z385,Z385⟩,⟨(R u91 Z1390 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2398,Z3352⟩,⟨⟨Z637,(R Z4847 u8 8),Z637,Z637⟩,⟨(R u27 Z1558 27),(R (R Z7441 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2663 52),Z3694⟩,⟨⟨(R Z906 u22 22),Z5159,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u101 Z1889 101),(R u57 Z2948 57),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4404,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,(R Z5871 u56 56),Z1206,Z1206⟩,(R u108 Z2265 108),(R Z3259 u123 123)⟩,⟨⟨Z475,(R Z4678 u56 56),Z475,Z475⟩,⟨(R u91 Z1425 91),(R (R Z7131 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2433,Z3434⟩,⟨⟨Z671,(R Z4889 u8 8),Z671,Z671⟩,⟨(R u91 Z1597 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3763⟩,⟨⟨(R u91 Z967 91),(R Z5183 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1941 101),(R u121 Z2980 121),(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4126,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5388,Z1032,Z1032⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u121 Z3142 121)⟩,⟨⟨Z192,Z4488,Z192,Z192⟩,⟨Z1247,(R (R Z6839 u34 34) u98 98),Z1247,Z1247⟩,(R u101 Z2316 101),Z3298⟩,⟨⟨(R u27 Z531 27),(R Z4757 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,(R (R Z7248 u34 34) u98 98),Z1504,Z1504⟩,(R u52 Z2554 52),Z3550⟩,⟨⟨(R Z718 u80 80),Z5072,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1658 u80 80),Z2840,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4184,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1138 86),Z5636,(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u108 Z2144 108),Z3186⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4564,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1356 u89 89),Z6931,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2374,Z3314⟩,⟨⟨Z593,(R (R Z4795 u8 8) u56 56),Z593,Z593⟩,⟨(R u86 Z1537 86),(R (R Z7399 u16 16) u80 80),(R u86 Z1537 86),(R u86 Z1537 86)⟩,(R (R Z2642 u116 116) u123 123),Z3619⟩,⟨⟨(R Z773 u80 80),Z5136,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u52 (R u40 Z1824 40) 52),(R (R Z2911 u104 104) u116 116),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4288,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z5779 u56 56),Z1181,Z1181⟩,(R u108 Z2253 108),Z3209⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4628,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u27 Z1397 27),(R (R Z7000 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2406,Z3373⟩,⟨⟨Z645,(R Z4857 u8 8),Z645,Z645⟩,⟨(R u27 Z1566 27),(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2708 37),Z3713⟩,⟨⟨Z913,Z5166,Z913,Z913⟩,(R u101 Z1893 101),(R u57 Z2952 57),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4424,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6754 u34 34) u98 98),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u108 Z2269 108),Z3265⟩,⟨⟨Z491,Z4688,Z491,Z491⟩,⟨(R u91 Z1429 91),(R (R Z7136 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u40 Z2443 40),Z3447⟩,⟨⟨Z679,(R (R Z4898 u8 8) u56 56),Z679,Z679⟩,⟨Z1621,(R (R Z7633 u34 34) u98 98),Z1621,Z1621⟩,Z2793,Z3811⟩,⟨⟨(R u91 Z980 91),Z5191,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u40 (R u37 Z1961 37) 40),Z3052,(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u116 116),(R Z5404 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4516,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1328 u25 25),(R (R Z6886 u16 16) u80 80),(R Z1328 u25 25),(R Z1328 u25 25)⟩,Z2325,Z3302⟩,⟨⟨(R u91 Z550 91),(R (R Z4764 u8 8) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z7282,Z1512,Z1512⟩,(R (R Z2588 u98 98) u116 116),Z3568⟩,⟨⟨Z722,Z5081,Z722,Z722⟩,(R u101 (R u65 Z1703 65) 101),Z2853,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z5716,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,(R u108 Z2159 108),Z3194⟩,⟨⟨Z346,Z4580,Z346,Z346⟩,⟨(R u27 Z1365 27),(R (R Z6940 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2379,Z3321⟩,⟨⟨(R u108 Z606 108),(R (R Z4822 u8 8) u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u86 Z1541 86),(R (R Z7423 u16 16) u80 80),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u52 Z2649 52),Z3661⟩,⟨⟨(R u65 Z859 65),Z5148,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u108 Z1853 108),(R u121 Z2931 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4304,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z5785 u56 56),Z1193,Z1193⟩,(R u108 Z2257 108),(R Z3233 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1401 27),(R (R Z7043 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2421,Z3382⟩,⟨⟨Z656,(R Z4867 u8 8),Z656,Z656⟩,⟨(R u91 Z1580 91),(R (R Z7459 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2732 101),Z3722⟩,⟨⟨(R u86 Z922 86),(R Z5174 u56 56),(R u86 Z922 86),(R u86 Z922 86)⟩,(R u101 Z1898 101),(R u57 Z2956 57),(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z175,Z4440,Z175,Z175⟩,⟨(R u86 Z1231 86),(R (R Z6782 u16 16) u80 80),(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R u108 Z2274 108),Z3271⟩,⟨⟨Z498,Z4704,Z498,Z498⟩,⟨(R u21 Z1455 21),Z7182,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2464,Z3491⟩,⟨⟨Z689,(R Z4902 u8 8),Z689,Z689⟩,⟨(R Z1630 u16 16),(R (R Z7650 u34 34) u98 98),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u86 Z2798 86),Z3818⟩,⟨⟨(R u52 Z999 52),Z5352,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u37 Z1971 37),(R u108 Z3090 108),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1010,Z5376,Z1010,Z1010⟩,(R u101 Z1996 101),(R u57 Z3106 57)⟩,⟨⟨Z185,Z4460,Z185,Z185⟩,⟨(R u86 Z1239 86),(R (R Z6790 u16 16) u80 80),(R u86 Z1239 86),(R u86 Z1239 86)⟩,(R u37 Z2290 37),Z3283⟩,⟨⟨Z507,Z4724,Z507,Z507⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7196 u16 16) u80 80),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u57 Z2493 57),Z3519⟩,⟨⟨Z702,Z5020,Z702,Z702⟩,⟨Z1645,(R (R Z7736 u34 34) u98 98),Z1645,Z1645⟩,(R Z2827 u56 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5413 u56 56),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2112,Z3172⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4536,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1347,(R (R Z6907 u34 34) u98 98),Z1347,Z1347⟩,Z2345,Z3307⟩,⟨⟨Z560,(R Z4777 u8 8),Z560,Z560⟩,⟨(R u86 Z1528 86),(R (R Z7304 u16 16) u80 80),(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2594,Z3578⟩,⟨⟨Z763,Z5086,Z763,Z763⟩,Z1788,Z2889,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4244,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5760,Z1148,Z1148⟩,(R u108 Z2197 108),Z3200⟩,⟨⟨Z352,Z4600,Z352,Z352⟩,⟨(R u91 Z1381 91),(R (R Z6982 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2388,Z3339⟩,⟨⟨Z621,(R Z4836 u8 8),Z621,Z621⟩,⟨Z1549,(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),Z1549,Z1549⟩,(R u52 Z2657 52),Z3689⟩,⟨⟨Z898,Z5154,Z898,Z898⟩,(R u37 Z1883 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),(R Z5863 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2262 108),Z3251⟩,⟨⟨Z459,Z4668,Z459,Z459⟩,⟨(R u91 Z1422 91),(R (R Z7108 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2430,Z3415⟩,⟨⟨Z668,(R Z4883 u8 8),Z668,Z668⟩,⟨(R u91 Z1591 91),Z7506,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2753,Z3752⟩,⟨⟨(R u27 Z941 27),Z5180,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1904 101),(R u121 Z2977 121),(R (R Z4034 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4112,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,Z5381,Z1026,Z1026⟩,(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨⟨Z189,Z4476,Z189,Z189⟩,⟨(R u86 Z1243 86),(R (R Z6819 u34 34) u98 98),(R u86 Z1243 86),(R u86 Z1243 86)⟩,(R u101 Z2310 101),Z3294⟩,⟨⟨Z511,(R Z4752 u8 8),Z511,Z511⟩,⟨Z1500,(R (R Z7228 u34 34) u98 98),Z1500,Z1500⟩,Z2537,Z3525⟩,⟨⟨Z715,Z5066,Z715,Z715⟩,⟨(R Z1655 u80 80),Z7789,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2834,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4176 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1135 86),Z5599,(R u86 Z1135 86),(R u86 Z1135 86)⟩,(R Z2140 u44 44),Z3179⟩,⟨⟨(R u86 Z293 86),Z4552,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1353,Z6921,Z1353,Z1353⟩,Z2367,Z3311⟩,⟨⟨(R Z589 u44 44),(R Z4788 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1534 86),Z7347,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2636,Z3613⟩,⟨⟨Z770,Z5124,Z770,Z770⟩,Z1814,(R (R Z2908 u104 104) u116 116),Z3885⟩⟩,⟨⟨⟨Z88,Z4276,Z88,Z88⟩,⟨Z1158,(R Z5775 u56 56),Z1158,Z1158⟩,(R Z2222 u123 123),Z3206⟩,⟨⟨Z391,Z4616,Z391,Z391⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6996 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2401,Z3353⟩,⟨⟨(R Z639 u5 5),(R Z4852 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z7443 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2667 52),Z3696⟩,⟨⟨(R Z909 u22 22),(R Z5161 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u101 Z1890 101),(R u57 Z2949 57),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6716 u16 16) u80 80),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u108 Z2266 108),(R Z3260 u123 123)⟩,⟨⟨Z478,(R Z4679 u56 56),Z478,Z478⟩,⟨(R u91 Z1426 91),(R (R Z7132 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2434,Z3437⟩,⟨⟨Z676,(R (R Z4890 u8 8) u56 56),Z676,Z676⟩,⟨(R u91 Z1598 91),(R (R Z7525 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u86 Z2783 86),Z3783⟩,⟨⟨(R u91 Z970 91),Z5184,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z1957 u98 98) u104 104),(R u121 Z2981 121),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1036,(R Z5399 u56 56),Z1036,Z1036⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R u121 Z3143 121)⟩,⟨⟨Z193,(R Z4499 u56 56),Z193,Z193⟩,⟨Z1252,(R (R Z6842 u34 34) u98 98),Z1252,Z1252⟩,(R u101 Z2317 101),Z3299⟩,⟨⟨(R u91 Z544 91),(R Z4761 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1506,(R (R Z7251 u34 34) u98 98),Z1506,Z1506⟩,(R Z2566 u34 34),Z3551⟩,⟨⟨(R Z719 u80 80),Z5078,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1659,Z2841,Z3861⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨(R u86 Z1139 86),Z5656,(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u108 Z2147 108),Z3187⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4568,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1357 u89 89),(R (R Z6932 u16 16) u80 80),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2376,Z3315⟩,⟨⟨(R u108 Z595 108),(R Z4796 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1538,(R (R Z7400 u16 16) u80 80),Z1538,Z1538⟩,(R (R Z2644 u116 116) u123 123),Z3620⟩,⟨⟨(R Z774 u80 80),Z5139,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u40 Z1825 40),(R u57 Z2917 57),(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1182,Z5780,Z1182,Z1182⟩,(R u108 Z2254 108),Z3210⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4632,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1398 27),Z7022,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2407,Z3375⟩,⟨⟨Z647,(R Z4858 u8 8),Z647,Z647⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3715⟩,⟨⟨(R u86 Z914 86),Z5169,(R u86 Z914 86),(R u86 Z914 86)⟩,(R u101 Z1894 101),(R u57 Z2953 57),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4428,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z6769 u34 34) u98 98),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,(R u108 Z2270 108),Z3267⟩,⟨⟨Z492,Z4692,Z492,Z492⟩,⟨(R u91 Z1430 91),(R (R Z7173 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u40 Z2449 40),Z3449⟩,⟨⟨Z680,(R (R Z4899 u8 8) u56 56),Z680,Z680⟩,⟨Z1624,(R (R Z7643 u34 34) u98 98),Z1624,Z1624⟩,(R u86 Z2794 86),Z3813⟩,⟨⟨(R u91 Z982 91),(R Z5231 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u40 (R u37 Z1962 37) 40),(R u52 Z3063 52),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u116 116),Z5405,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u57 Z2070 57),Z3155⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨(R Z1329 u25 25),(R (R Z6891 u34 34) u98 98),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2329,Z3303⟩,⟨⟨(R u91 Z554 91),(R Z4765 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,(R (R Z7296 u16 16) u80 80),Z1513,Z1513⟩,(R (R Z2590 u98 98) u116 116),Z3569⟩,⟨⟨(R Z723 u80 80),Z5082,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2855,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z5736,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,(R Z2168 u98 98),Z3195⟩,⟨⟨Z347,Z4584,Z347,Z347⟩,⟨(R u27 Z1372 27),(R (R Z6941 u16 16) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2380,Z3325⟩,⟨⟨(R u108 Z607 108),(R Z4826 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u86 Z1543 86),(R (R (R (R Z7424 u16 16) u34 34) u80 80) u98 98),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u52 Z2650 52),Z3663⟩,⟨⟨(R u65 Z866 65),Z5150,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),(R u121 Z2932 121),(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4308,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,Z5788,Z1194,Z1194⟩,(R u108 Z2258 108),(R Z3234 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1402 27),(R (R Z7053 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2424,Z3384⟩,⟨⟨Z657,(R Z4869 u8 8),Z657,Z657⟩,⟨(R u91 Z1584 91),(R (R Z7474 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2734 101),Z3724⟩,⟨⟨Z924,Z5175,Z924,Z924⟩,(R u101 Z1899 101),(R u121 Z2973 121),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z176,Z4444,Z176,Z176⟩,⟨Z1232,(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),Z1232,Z1232⟩,(R u108 Z2275 108),Z3274⟩,⟨⟨Z499,Z4708,Z499,Z499⟩,⟨(R Z1470 u25 25),Z7187,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u108 Z2467 108),Z3495⟩,⟨⟨Z690,(R Z4903 u8 8),Z690,Z690⟩,⟨(R Z1631 u16 16),(R (R Z7688 u34 34) u98 98),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u86 Z2799 86),Z3820⟩,⟨⟨Z1001,Z5356,Z1001,Z1001⟩,(R u37 Z1972 37),(R u108 Z3094 108),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,Z5377,Z1016,Z1016⟩,(R u101 Z1997 101),(R u57 Z3110 57)⟩,⟨⟨Z186,Z4464,Z186,Z186⟩,⟨(R u86 Z1240 86),(R (R Z6791 u16 16) u80 80),(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u37 Z2291 37),Z3291⟩,⟨⟨Z508,Z4728,Z508,Z508⟩,⟨(R Z1496 u89 89),(R (R Z7197 u16 16) u80 80),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2516 121),Z3521⟩,⟨⟨Z703,Z5057,Z703,Z703⟩,⟨Z1650,(R (R Z7739 u34 34) u98 98),Z1650,Z1650⟩,(R Z2829 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1132 86),Z5550,(R u86 Z1132 86),(R u86 Z1132 86)⟩,Z2117,Z3173⟩,⟨⟨(R u86 Z285 86),(R Z4540 u56 56),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1348,Z6911,Z1348,Z1348⟩,Z2348,Z3308⟩,⟨⟨Z565,(R (R Z4780 u8 8) u56 56),Z565,Z565⟩,⟨Z1529,(R (R Z7310 u34 34) u98 98),Z1529,Z1529⟩,(R u52 Z2597 52),Z3579⟩,⟨⟨Z764,Z5115,Z764,Z764⟩,Z1799,Z2894,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4252,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1150 21),Z5767,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u108 Z2198 108),Z3201⟩,⟨⟨Z380,Z4604,Z380,Z380⟩,⟨(R u91 Z1387 91),Z6986,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2389,Z3341⟩,⟨⟨Z628,(R Z4838 u8 8),Z628,Z628⟩,⟨Z1553,(R (R Z7438 u16 16) u80 80),Z1553,Z1553⟩,(R u52 Z2661 52),Z3690⟩,⟨⟨Z903,Z5155,Z903,Z903⟩,(R u37 Z1885 37),Z2946,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4388,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),(R Z5869 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2263 108),Z3252⟩,⟨⟨Z471,Z4672,Z471,Z471⟩,⟨(R u91 Z1423 91),(R (R Z7118 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2431,Z3432⟩,⟨⟨Z669,(R Z4887 u8 8),Z669,Z669⟩,⟨(R u91 Z1592 91),Z7507,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3756⟩,⟨⟨(R u27 Z954 27),Z5181,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1939 101),(R u121 Z2978 121),(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,Z5383,Z1027,Z1027⟩,(R u40 Z2016 40),(R u121 Z3132 121)⟩,⟨⟨Z190,Z4480,Z190,Z190⟩,⟨Z1244,Z6823,Z1244,Z1244⟩,(R u101 Z2311 101),Z3295⟩,⟨⟨(R u27 Z518 27),(R Z4755 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,(R (R Z7238 u34 34) u98 98),Z1501,Z1501⟩,Z2541,Z3545⟩,⟨⟨Z716,Z5067,Z716,Z716⟩,(R Z1656 u80 80),Z2837,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1136 86),Z5601,(R u86 Z1136 86),(R u86 Z1136 86)⟩,(R (R Z2141 u34 34) u44 44),Z3180⟩,⟨⟨Z295,Z4556,Z295,Z295⟩,⟨(R Z1354 u89 89),(R (R Z6922 u34 34) u98 98),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2368,Z3312⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4789 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u86 Z1535 86),(R (R Z7353 u34 34) u98 98),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2639,Z3614⟩,⟨⟨(R Z771 u80 80),Z5125,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1817,(R Z2909 u104 104),Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4280,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z5776,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2251 108),Z3207⟩,⟨⟨(R Z402 u104 104),Z4620,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z6998 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2403,Z3359⟩,⟨⟨(R Z640 u5 5),(R (R Z4855 u8 8) u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u52 Z2669 52) u56 56),Z3707⟩,⟨⟨(R u86 Z910 86),Z5162,(R u86 Z910 86),(R u86 Z910 86)⟩,(R u101 Z1891 101),(R u57 Z2950 57),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4416,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z6738 u34 34) u98 98),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,(R u108 Z2267 108),(R Z3262 u123 123)⟩,⟨⟨Z480,(R Z4680 u56 56),Z480,Z480⟩,⟨(R u91 Z1427 91),(R (R Z7134 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2435,Z3441⟩,⟨⟨Z677,(R Z4892 u8 8),Z677,Z677⟩,⟨Z1603,(R (R Z7526 u34 34) u98 98),Z1603,Z1603⟩,Z2790,Z3799⟩,⟨⟨(R u91 Z971 91),(R Z5187 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u40 (R u37 Z1959 37) 40),(R u121 Z2982 121),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z5401,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u121 Z3144 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4504,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,(R (R Z6843 u34 34) u98 98),Z1307,Z1307⟩,(R u101 Z2320 101),Z3300⟩,⟨⟨(R u91 Z546 91),(R Z4762 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1507,(R (R Z7254 u34 34) u98 98),Z1507,Z1507⟩,Z2574,Z3563⟩,⟨⟨(R Z720 u80 80),Z5079,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2843,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1140 86),Z5671,(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u108 Z2155 108),Z3188⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4572,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1358 u89 89),(R (R Z6935 u16 16) u80 80),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2377,Z3316⟩,⟨⟨(R u108 Z600 108),(R Z4797 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1539,(R (R (R (R Z7401 u16 16) u34 34) u80 80) u98 98),Z1539,Z1539⟩,(R (R Z2645 u116 116) u123 123),Z3642⟩,⟨⟨(R Z775 u80 80),Z5141,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u52 Z1828 52),(R u57 Z2924 57),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4296,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1183,Z5782,Z1183,Z1183⟩,(R u108 Z2255 108),Z3211⟩,⟨⟨Z406,(R Z4636 u56 56),Z406,Z406⟩,⟨(R u27 Z1399 27),Z7026,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2412,Z3378⟩,⟨⟨Z648,(R (R Z4864 u8 8) u56 56),Z648,Z648⟩,⟨(R u27 Z1571 27),(R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨⟨(R u86 Z920 86),Z5171,(R u86 Z920 86),(R u86 Z920 86)⟩,(R u101 Z1895 101),(R u57 Z2954 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4432,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1228 86),(R (R Z6779 u16 16) u80 80),(R u86 Z1228 86),(R u86 Z1228 86)⟩,(R u108 Z2271 108),Z3268⟩,⟨⟨Z495,(R Z4696 u56 56),Z495,Z495⟩,⟨Z1446,Z7177,Z1446,Z1446⟩,(R (R Z2458 u16 16) u44 44),Z3456⟩,⟨⟨Z681,(R (R Z4900 u8 8) u56 56),Z681,Z681⟩,⟨Z1628,(R (R Z7646 u34 34) u98 98),Z1628,Z1628⟩,(R u86 Z2795 86),Z3816⟩,⟨⟨Z985,Z5276,Z985,Z985⟩,(R u37 Z1969 37),(R u52 Z3070 52),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5408 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u121 Z2096 121),Z3158⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4524,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1330 u25 25),Z6901,(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2339,Z3304⟩,⟨⟨(R u91 Z555 91),(R Z4766 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1516,(R (R (R (R Z7297 u16 16) u34 34) u80 80) u98 98),Z1516,Z1516⟩,(R (R Z2591 u98 98) u116 116),Z3570⟩,⟨⟨Z724,Z5083,Z724,Z724⟩,Z1765,Z2856,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 (R Z1145 u85 85) 86),(R Z5747 u56 56),(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,Z2170,Z3196⟩,⟨⟨Z348,Z4587,Z348,Z348⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6945 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2381,Z3326⟩,⟨⟨(R u108 Z611 108),(R Z4827 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u86 Z1544 86),(R (R Z7429 u16 16) u80 80),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u52 Z2651 52),Z3666⟩,⟨⟨(R u65 Z872 65),Z5151,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1879 37),(R u121 Z2933 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),(R Z5853 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2259 108),Z3239⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1403 27),(R (R Z7071 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2427,Z3385⟩,⟨⟨Z663,(R Z4874 u8 8),Z663,Z663⟩,⟨(R u91 Z1585 91),(R (R Z7476 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2738 101),Z3743⟩,⟨⟨(R u86 Z926 86),Z5176,(R u86 Z926 86),(R u86 Z926 86)⟩,(R u101 Z1901 101),(R u121 Z2974 121),(R Z4026 u8 8)⟩⟩,⟨⟨⟨Z181,Z4448,Z181,Z181⟩,⟨Z1234,(R (R Z6784 u16 16) u80 80),Z1234,Z1234⟩,Z2276,Z3276⟩,⟨⟨Z501,(R Z4712 u56 56),Z501,Z501⟩,⟨Z1483,(R (R Z7190 u16 16) u80 80),Z1483,Z1483⟩,(R u108 Z2473 108),Z3496⟩,⟨⟨Z691,Z4910,Z691,Z691⟩,⟨(R Z1632 u16 16),(R (R Z7691 u34 34) u98 98),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2800,Z3821⟩,⟨⟨(R u52 Z1002 52),(R Z5359 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z1973 37),(R u108 Z3097 108),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R Z5378 u56 56),Z1018,Z1018⟩,(R u101 Z1998 101),(R u57 Z3112 57)⟩,⟨⟨Z187,Z4468,Z187,Z187⟩,⟨(R u86 Z1241 86),(R (R Z6796 u34 34) u98 98),(R u86 Z1241 86),(R u86 Z1241 86)⟩,(R u101 Z2304 101),Z3292⟩,⟨⟨Z509,Z4732,Z509,Z509⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7199 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3522⟩,⟨⟨Z706,Z5063,Z706,Z706⟩,⟨(R Z1653 u80 80),(R (R Z7754 u34 34) u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2830 u56 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1133 86),(R Z5568 u56 56),(R u86 Z1133 86),(R u86 Z1133 86)⟩,(R (R Z2138 u34 34) u44 44),Z3174⟩,⟨⟨(R u86 Z287 86),Z4544,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1349,Z6916,Z1349,Z1349⟩,(R Z2351 u38 38),Z3309⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4783 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u86 Z1531 86),(R (R Z7333 u34 34) u98 98),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u52 Z2600 52),Z3589⟩,⟨⟨Z765,Z5116,Z765,Z765⟩,Z1801,Z2900,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1151 21),Z5773,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2201 108),Z3203⟩,⟨⟨Z382,(R Z4608 u56 56),Z382,Z382⟩,⟨(R u91 Z1388 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2392,Z3351⟩,⟨⟨Z634,(R Z4842 u8 8),Z634,Z634⟩,⟨(R u27 Z1554 27),(R (R Z7439 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2662 52),Z3691⟩,⟨⟨(R Z905 u22 22),Z5156,(R Z905 u22 22),(R Z905 u22 22)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z2947 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4400,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z5870 u56 56),Z1201,Z1201⟩,(R u108 Z2264 108),Z3257⟩,⟨⟨Z472,Z4676,Z472,Z472⟩,⟨(R u91 Z1424 91),(R (R Z7128 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2432,Z3433⟩,⟨⟨Z670,(R Z4888 u8 8),Z670,Z670⟩,⟨(R u91 Z1596 91),(R (R Z7512 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3758⟩,⟨⟨(R u91 Z964 91),Z5182,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1940 101),(R u121 Z2979 121),(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4124,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,(R Z5386 u56 56),Z1029,Z1029⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R u121 Z3138 121)⟩,⟨⟨Z191,Z4484,Z191,Z191⟩,⟨Z1245,(R (R Z6829 u34 34) u98 98),Z1245,Z1245⟩,(R u101 Z2313 101),Z3297⟩,⟨⟨(R u27 Z522 27),(R Z4756 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,Z7242,Z1503,Z1503⟩,Z2548,Z3546⟩,⟨⟨Z717,Z5070,Z717,Z717⟩,(R Z1657 u80 80),Z2839,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4180,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1137 86),Z5616,(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R (R Z2143 u34 34) u44 44),Z3181⟩,⟨⟨Z300,Z4560,Z300,Z300⟩,⟨(R Z1355 u89 89),Z6926,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2371,Z3313⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4792 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1536,(R (R Z7361 u34 34) u98 98),Z1536,Z1536⟩,(R (R Z2641 u116 116) u123 123),Z3616⟩,⟨⟨(R Z772 u80 80),Z5127,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1818,(R (R Z2910 u104 104) u116 116),(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4284,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z5778,Z1180,Z1180⟩,(R u108 Z2252 108),Z3208⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4624,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u27 Z1396 27),(R (R Z6999 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2404,Z3372⟩,⟨⟨(R Z643 u5 5),(R Z4856 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3708⟩,⟨⟨Z911,Z5165,Z911,Z911⟩,(R u101 Z1892 101),(R u57 Z2951 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z141,Z4420,Z141,Z141⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z6749 u16 16) u80 80),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,(R u108 Z2268 108),Z3264⟩,⟨⟨Z488,Z4684,Z488,Z488⟩,⟨(R u91 Z1428 91),(R (R Z7135 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u40 Z2437 40),Z3446⟩,⟨⟨Z678,(R (R Z4894 u8 8) u56 56),Z678,Z678⟩,⟨Z1606,(R (R Z7529 u34 34) u98 98),Z1606,Z1606⟩,(R u86 Z2792 86),Z3810⟩,⟨⟨(R u91 Z977 91),Z5190,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u40 (R u37 Z1960 37) 40),Z2998,(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u116 116),Z5403,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u121 Z3149 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4512,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1324,(R (R Z6847 u34 34) u98 98),Z1324,Z1324⟩,(R u101 Z2322 101),Z3301⟩,⟨⟨(R u91 Z548 91),(R Z4763 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R (R Z7256 u34 34) u98 98),Z1510,Z1510⟩,Z2585,Z3564⟩,⟨⟨(R Z721 u80 80),Z5080,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2850,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1141 86),Z5691,(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R u108 Z2156 108),Z3192⟩,⟨⟨Z334,(R Z4576 u56 56),Z334,Z334⟩,⟨(R u27 Z1363 27),(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2378,Z3319⟩,⟨⟨Z605,(R Z4816 u8 8),Z605,Z605⟩,⟨(R u86 Z1540 86),(R (R Z7406 u16 16) u80 80),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R Z2646 u123 123),Z3645⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u52 (R u40 Z1837 40) 52),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4300 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,(R Z5783 u56 56),Z1184,Z1184⟩,(R u108 Z2256 108),Z3219⟩,⟨⟨(R u1 Z411 1),Z4640,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1400 27),(R (R Z7038 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2418,Z3380⟩,⟨⟨Z654,(R Z4865 u8 8),Z654,Z654⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7452 u16 16) u34 34) u80 80) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2729 101),Z3718⟩,⟨⟨(R u86 Z921 86),Z5172,(R u86 Z921 86),(R u86 Z921 86)⟩,(R u101 Z1897 101),(R u57 Z2955 57),(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z172,Z4436,Z172,Z172⟩,⟨(R u86 Z1229 86),(R (R Z6781 u16 16) u80 80),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u108 Z2272 108),Z3270⟩,⟨⟨Z497,Z4700,Z497,Z497⟩,⟨Z1447,(R (R Z7178 u34 34) u98 98),Z1447,Z1447⟩,(R u108 Z2462 108),Z3489⟩,⟨⟨Z688,(R Z4901 u8 8),Z688,Z688⟩,⟨(R Z1629 u16 16),(R (R Z7647 u34 34) u98 98),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u86 Z2797 86),Z3817⟩,⟨⟨Z989,(R Z5348 u56 56),Z989,Z989⟩,(R u37 Z1970 37),(R (R Z3075 u44 44) u59 59),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5409,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u121 Z2106 121),Z3160⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4528,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1331 u25 25),(R (R Z6902 u16 16) u80 80),(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2341,Z3305⟩,⟨⟨(R u91 Z557 91),(R Z4767 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,(R (R Z7301 u16 16) u80 80),Z1519,Z1519⟩,(R Z2592 u98 98),Z3572⟩,⟨⟨Z739,(R Z5084 u56 56),Z739,Z739⟩,Z1773,Z2858,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),(R Z5748 u56 56),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,(R (R Z2193 u44 44) u59 59),Z3197⟩,⟨⟨Z349,Z4588,Z349,Z349⟩,⟨(R u91 Z1379 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2382,Z3327⟩,⟨⟨(R Z612 u80 80),(R Z4831 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1545,(R (R Z7431 u16 16) u80 80),Z1545,Z1545⟩,(R u52 Z2655 52),Z3668⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5152,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u37 Z1880 37),(R u121 Z2939 121),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4372,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),Z5854,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2260 108),Z3245⟩,⟨⟨(R u65 Z443 65),(R Z4660 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2428,Z3388⟩,⟨⟨Z665,(R Z4876 u8 8),Z665,Z665⟩,⟨(R u91 Z1586 91),(R (R Z7480 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2740 101),Z3747⟩,⟨⟨(R u86 Z927 86),Z5177,(R u86 Z927 86),(R u86 Z927 86)⟩,(R u101 Z1902 101),(R u121 Z2975 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z183,Z4452,Z183,Z183⟩,⟨Z1236,(R (R Z6787 u16 16) u80 80),Z1236,Z1236⟩,(R u37 Z2278 37),Z3277⟩,⟨⟨Z504,(R Z4716 u56 56),Z504,Z504⟩,⟨Z1489,(R (R Z7191 u16 16) u80 80),Z1489,Z1489⟩,(R (R Z2485 u80 80) u104 104),Z3512⟩,⟨⟨(R Z694 u16 16),Z4980,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1636,(R (R Z7696 u34 34) u98 98),Z1636,Z1636⟩,Z2806,Z3823⟩,⟨⟨(R u52 Z1005 52),Z5366,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u37 Z1974 37),(R (R Z3100 u116 116) u123 123),Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19966 ok19966)
