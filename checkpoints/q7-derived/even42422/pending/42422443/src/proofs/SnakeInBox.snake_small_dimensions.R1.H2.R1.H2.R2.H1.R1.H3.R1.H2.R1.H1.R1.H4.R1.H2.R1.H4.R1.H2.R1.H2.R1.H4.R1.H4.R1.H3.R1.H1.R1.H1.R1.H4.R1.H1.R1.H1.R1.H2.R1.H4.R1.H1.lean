import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s37208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 8264952087519248678956) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630516849915559964) (lf 1071931485487104008) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9003074083391570215076) (lf 129749620490272) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205143286557491204) (lf 3473779) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766243) (lf 806225706286743560) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 792710503452639244) (lf 1646789) (lf 1646789)) (node (lf 132507192107185) (lf 17180917840) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570256915) (lf 1135001673762045996) (lf 5570256915) (lf 5570256915)) (node (lf 61026184060943) (lf 98416626106394) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803989) (lf 1071934784021987342) (lf 14832803989) (lf 14832803989)) (lf 16980599003)) (node (node (lf 828746454143238280) (lf 8412526031313100505116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002839869819446395028) (lf 1466448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766813) (lf 1153002877057892372) (lf 139103053766813) (lf 139103053766813)) (lf 3227907))) (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 7084360467899201519662) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819226783) (lf 8117450172732132589576) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 8117450188125295378468) (lf 16846266603) (lf 16846266603))) (node (node (lf 106507) (lf 98965710725172) (lf 106507) (lf 106507)) (node (lf 10920724719606218145800) (lf 16577003528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128657491869900) (lf 792710505600253964) (lf 128657491869900) (lf 128657491869900)) (lf 2007219)) (node (node (lf 83417800140907063963435012) (lf 1135012668878323776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 16576544800) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255881) (lf 107761669537806) (lf 15101255881) (lf 15101255881)) (lf 114852675792889672658419804)) (node (node (lf 981871590655615122) (lf 9371954881531346681884) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 17180917811) (lf 1368215) (lf 1368215)) (node (lf 8523571231) (lf 7231862351899992031258) (lf 8523571231) (lf 8523571231)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 9298023806540972556346) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624272048) (lf 8781713103371979554824) (lf 106115624272048) (lf 106115624272048)) (node (lf 139104396091627) (lf 8117450194722365145136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891648401540) (lf 756690508969213980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550774947) (lf 98415686582284) (lf 12550774947) (lf 12550774947)) (node (lf 1695887) (lf 8707854071681992327180) (lf 1695887) (lf 1695887)) (lf 16980582645)) (node (node (lf 7822122132367603810436) (lf 6346391613663047041048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783057) (lf 990882084149420068) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117010369560772760) (lf 84672327663636) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 115457138711704186634747966)) (node (node (lf 2214830101) (lf 7822284265248361283614) (lf 2214830101) (lf 2214830101)) (node (lf 12953526425) (lf 5682236760618164142088) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 10335420442) (lf 53332555735073) (lf 53332555735073)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3391845) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 1080987070099095636) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284611965060) (lf 7231790286609372577804) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9298226494919463764140) (lf 1062957271447371844) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927837190414786694) (lf 1026907586123563038) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7315234853) (lf 16577052686) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 8781316789903305113614) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 18143619768341) (lf 7822176177757792567324) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 16577331248) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 8707601874500905631764) (lf 68725718605909) (lf 68725718605909)) (lf 70926620958785)) (node (node (lf 120956816408716) (lf 7084387486198430908456) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362559517) (lf 8781316786604770230280) (lf 4362559517) (lf 4362559517)) (node (lf 64328745918533) (lf 1071946878649925664) (lf 64328745918533) (lf 64328745918533)) (lf 3309861)))) (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 104464276209814) (lf 9297996777246626889772) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592303) (lf 738665111048454152) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 1062970465587003424) (lf 16040911075) (lf 16040911075))) (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503515811) (lf 98415417753608) (lf 15503515811) (lf 15503515811)) (node (lf 647235) (lf 9395503116) (lf 647235) (lf 647235)) (node (lf 1153054011731837104) (lf 140752253354076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161191059) (lf 837768496401563700) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 12013748250) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206597) (lf 738668409583337486) (lf 134705007206597) (lf 134705007206597)) (lf 17114816699)) (node (node (lf 85232590957989897477251082) (lf 9297996768450533867548) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 135805524607056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 9445723839029763080212) (lf 139103322218653) (lf 139103322218653)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8264979113515059462196) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 990866690986868744) (lf 1581121) (lf 1581121)) (node (lf 1958123) (lf 990882084149657636) (lf 1958123) (lf 1958123))) (node (node (lf 1206980094170578948) (lf 131951999082526) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222821) (lf 1152996279988445192) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 882782498147827724) (lf 15906611405) (lf 15906611405)) (lf 2056419)) (node (node (lf 83418980840616371454885892) (lf 131956697333860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 974880) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430052505) (lf 9530114062) (lf 14430052505) (lf 14430052505)) (lf 141304224719085)) (node (node (lf 1286173) (lf 6346436652957855711262) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 5460866824533992112136) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932333449246) (lf 8707601877799440515098) (lf 12913288357932333449246) (lf 12913288357932333449246)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 1080980471687053376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441873584) (lf 639588115048153100) (lf 140750441873584) (lf 140750441873584)) (node (lf 132507057823949) (lf 990888681219424304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593097067773902854) (lf 837755302262030364) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128654538801314) (lf 9395658764) (lf 128654538801314) (lf 128654538801314)) (node (lf 184723389923400) (lf 130851279847436) (lf 184723389923400) (lf 184723389923400)) (lf 16980549861)) (node (node (lf 7822230220957885309060) (lf 1080969473886257176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318390276241) (lf 11006828580) (lf 97318390276241) (lf 97318390276241)) (node (lf 761947) (lf 882786895388737556) (lf 761947) (lf 761947)) (lf 1153061708850118846)) (node (node (lf 6241394717) (lf 1080987066475216926) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 78074452492296) (lf 16711622809) (lf 16711622809)) (node (lf 17181712604) (lf 120956614574106) (lf 17181712604) (lf 17181712604)) (lf 3277083))) (node (node (node (lf 1122439) (lf 3178861) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 1117024664016584800) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909065) (lf 8707529812508821061644) (lf 15503909065) (lf 15503909065)) (node (lf 13503584176538450182222) (lf 8781641078763290329156) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97316511015053) (lf 837761899331797032) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686285) (lf 1112496870032703508) (lf 11879686285) (lf 11879686285)) (node (lf 64327672045637) (lf 693632413309550606) (lf 64327672045637) (lf 64327672045637)) (lf 17249018101)) (node (node (lf 31337759285257) (lf 9297915703657241051164) (lf 31337759285257) (lf 31337759285257)) (node (lf 417811) (lf 13153894451) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 8117360107336654782484) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002305)) (node (node (lf 18144022454295) (lf 9371810772940340330536) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389091381) (lf 693629114774667272) (lf 8389091381) (lf 8389091381)) (node (lf 13134604253569890156580) (lf 990888681219162144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424553)))) (node (node (node (node (lf 548871) (lf 3309885) (lf 548871) (lf 548871)) (node (lf 35736342749209) (lf 9371810775139363586092) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 8781388844198808289288) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 15972810784) (lf 1925227) (lf 1925227))) (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 792708304630841352) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 6493992581253686394892) (lf 876635) (lf 876635)) (node (lf 140753663525040) (lf 140753461313646) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7748434236364146507923) (lf 131953476108340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 96765009592352) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 8781388847497343172622) (lf 1761367) (lf 1761367)) (lf 68727732019293)) (node (node (lf 120407194837147) (lf 1080969474154692636) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515671) (lf 140754065293392) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344028) (lf 9445795896623801139220) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260681))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 9298023803242437673012) (lf 1351843) (lf 1351843)) (node (lf 4362543137) (lf 1152996279988125704) (lf 4362543137) (lf 4362543137)) (node (lf 68726792478821) (lf 1153011673150914596) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 95117487743109) (lf 131956428505099) (lf 95117487743109) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 1112473779751305228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 8781532961585907662860) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 99516339626131) (lf 1135043455203901560) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681343016) (lf 129750358917152) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101239449) (lf 8781641049076476379150) (lf 15101239449) (lf 15101239449)) (lf 9445872513900345131228)) (node (node (lf 51129505521691) (lf 8412490003615593103390) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825541145) (lf 7231754255613330292744) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552483) (lf 9298167925027583557696) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 639588118269378572) (lf 1613893) (lf 1613893)) (node (lf 132507057627309) (lf 120958090969136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387271) (lf 1116978479159509020) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 1062947927746248716) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 5682263785514463297550) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 10671562903) (lf 6641539521041959993372) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 1062939679999754276) (lf 106114751733905) (lf 106114751733905)) (node (lf 8255135771) (lf 1062930883167911956) (lf 8255135771) (lf 8255135771)) (lf 70927023841377)) (node (node (lf 6241361933) (lf 6641602578033813061672) (lf 6241361933) (lf 6241361933)) (node (lf 8254873627) (lf 666607513789169672) (lf 8254873627) (lf 8254873627)) (node (lf 15504023779) (lf 130852219371546) (lf 15504023779) (lf 15504023779)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3309933) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855906) (lf 1144050660901109880) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457663258758) (lf 7231817308207136849932) (lf 126457663258758) (lf 126457663258758)) (node (lf 140203907735783) (lf 8781713136357328388164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792713258540826760) (lf 1026913083681701928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15906218125) (lf 12013699092) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879316) (lf 8781343811501069385742) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056315)) (node (node (lf 10330428900450345598984) (lf 7379472334386467536924) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 1062957276212330564) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 8117450179329202356244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9482770506747171700960)) (node (node (lf 2214846487) (lf 9298167911833444024360) (lf 2214846487) (lf 2214846487)) (node (lf 4362510365) (lf 8781343808202534502408) (lf 4362510365) (lf 4362510365)) (node (lf 134706081079493) (lf 107757508788256) (lf 134706081079493) (lf 134706081079493)) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 9298167914032467279916) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 8117360100739585015816) (lf 17114341567) (lf 17114341567)) (node (lf 7449960547) (lf 792723699739787300) (lf 7449960547) (lf 7449960547))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 135798813491208) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925325) (lf 90169349013516) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586)) (node (node (lf 46731190509587) (lf 1135009370343440442) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 135802839924768) (lf 16040452263) (lf 16040452263)) (node (lf 15101255893) (lf 96766553096206) (lf 15101255893) (lf 15101255893)) (lf 8658067565)) (node (node (lf 102815008776339) (lf 9150539909450900865052) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466519) (lf 1071977669606621276) (lf 1466519) (lf 1466519)) (node (lf 8523620443) (lf 990876586591125530) (lf 8523620443) (lf 8523620443)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1135039059573309492) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 9445723832432693313544) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639370194860933164) (lf 129753378816036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95118293049477) (lf 783709907710230552) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099802173576) (lf 738667312688955404) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 909391) (lf 1062926485121794060) (lf 909391) (lf 909391)) (lf 8121131061)) (node (node (lf 99516071190661) (lf 6346382606463792283672) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369129474381414440) (lf 882803944261713956) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101141145) (lf 693635708623208468) (lf 15101141145) (lf 15101141145)) (lf 1139548161054703836)) (node (node (lf 1946378253) (lf 7084360459103108497438) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 107762474844186) (lf 8657838161) (lf 8657838161)) (lf 3326229))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565667) (lf 1135039060378615872) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868501719538221060) (lf 8781289767206029213708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167116) (lf 130853695766576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 810734804009386014) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702989) (lf 806234502782550030) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 666610815545278478) (lf 14295916691) (lf 14295916691)) (lf 974951)) (node (node (lf 14429708439) (lf 1080950782456741916) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 135801497845808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569883) (lf 7231862348601457147924) (lf 14698569883) (lf 14698569883)) (lf 70927023611969)) (node (node (lf 121506572181645) (lf 1080958479843557416) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856923) (lf 666607517010395144) (lf 16845856923) (lf 16845856923)) (node (lf 1053968771944571042) (lf 90165322481696) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178789))) (node (node (node (lf 40134925950983) (lf 3309935) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113757855876) (lf 630578722608611336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535120437257) (lf 8707556834106585333772) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762366017742) (lf 1071977664975962192) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 864785696119324716) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 806234503587856410) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 78070694543374) (lf 121510330785989) (lf 121510330785989)) (lf 8523833451)) (node (node (lf 101715094446217) (lf 6862999529118679597084) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 120958292295760) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218715) (lf 990873288056635412) (lf 139103322218715) (lf 139103322218715)) (lf 9482770504547611443392)) (node (node (lf 2080595991) (lf 9372080988917983051816) (lf 2080595991) (lf 2080595991)) (node (lf 3557138461) (lf 74772159660040) (lf 3557138461) (lf 3557138461)) (node (lf 1099008066820260036) (lf 1071964470836232224) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326257))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 8412526040109193527340) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126495326236) (lf 1152996279987732488) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1099008066820014244) (lf 130849266335776) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205152082650513412) (lf 3506547) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 693629112828510216) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 882782497342226444) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363505) (lf 1071986461069115472) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 82814444134824463330082835) (lf 864786795630952494) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026049777679) (lf 135800021450778) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416773) (lf 1152999578522615822) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 1269787) (lf 1080962877084827676) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 974928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218709) (lf 120956211920916) (lf 139103322218709) (lf 139103322218709)) (lf 3252619))) (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 9297969756748374245422) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 107761266884616) (lf 17114325167) (lf 17114325167)) (node (lf 1941739) (lf 107763145932836) (lf 1941739) (lf 1941739))) (node (node (lf 122891) (lf 16107307019) (lf 122891) (lf 122891)) (node (lf 97318121824421) (lf 1062947927477813256) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738501) (lf 96766418878476) (lf 14832738501) (lf 14832738501)) (lf 2056439)) (node (node (lf 83418980732527781374738436) (lf 1144019868133081152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 135804450734112) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950551) (lf 8781532962685419290638) (lf 16711950551) (lf 16711950551)) (lf 141304224768237)) (node (node (lf 981886983952629915) (lf 1080989265364287516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 17181892736) (lf 2023591) (lf 2023591)) (node (lf 8523538463) (lf 738675006653104154) (lf 8523538463) (lf 8523538463)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 1080987068354265146) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119024) (lf 9445795890026731372552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127639781) (lf 107763951239216) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828892453732493) (lf 774704907478728732) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15772115117) (lf 135799081926668) (lf 15772115117) (lf 15772115117)) (node (lf 16040714383) (lf 8781641047976964751372) (lf 16040714383) (lf 16040714383)) (lf 16712114405)) (node (node (lf 7822230220957885309074) (lf 7084261376612771282968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 990890335318802468) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867253129368) (lf 8707556838504631844884) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358887615)) (node (node (lf 51129505521685) (lf 8265006123018195828766) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711688377) (lf 639585916024897544) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 1062934181703188506) (lf 70925010313249) (lf 70925010313249)) (lf 3162395))) (node (node (node (lf 9597689991) (lf 3457381) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 1144046260975550548) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878649892996) (lf 666609716033650700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298240007367613317292) (lf 1071964470836330564) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927837191354318991) (lf 131951999713310) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 59926403915789) (lf 806229005626982420) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 6051225688587089690638) (lf 51132995625029) (lf 51132995625029)) (lf 2023639)) (node (node (lf 18143619768329) (lf 8264898035527627112476) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 107764152664132) (lf 434227) (lf 434227)) (node (lf 68725718605853) (lf 8781388850795878055956) (lf 68725718605853) (lf 68725718605853)) (lf 14167680482238421270592)) (node (node (lf 990878240020267148) (lf 8265006128515753967656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140539) (lf 9445399573259522048008) (lf 8389140539) (lf 8389140539)) (node (lf 59930162274341) (lf 1153011673150554144) (lf 59930162274341) (lf 59930162274341)) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3440955) (lf 90119) (lf 90119)) (node (lf 104464276209806) (lf 8265006130714777223212) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228341791) (lf 8117306057544056471560) (lf 4228341791) (lf 4228341791)) (node (lf 15504007335) (lf 1071977664975962144) (lf 15504007335) (lf 15504007335))) (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419399) (lf 738665109102297096) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 1062926485121400844) (lf 745551) (lf 745551)) (node (lf 132507124990128) (lf 8781713149551467921500) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403111059) (lf 864790094165835828) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1062947928685772826) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 8117306060842591354894) (lf 121510330671253) (lf 121510330671253)) (lf 16846119099)) (node (node (lf 85232590957988797898440714) (lf 7379562406379015110684) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 130849870561360) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 129752305074196) (lf 139103053717661) (lf 139103053717661)) (lf 3178761))) (node (node (node (lf 89070240841860) (lf 3162443) (lf 89070240841860) (lf 89070240841860)) (node (lf 2617548835) (lf 9297996781644673400884) (lf 2617548835) (lf 2617548835)) (node (lf 4362592289) (lf 9127460872) (lf 4362592289) (lf 4362592289)) (node (lf 1925347) (lf 11006509092) (lf 1925347) (lf 1925347))) (node (node (lf 1206988890263601156) (lf 131952669949963) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 806222408020246540) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 8117450174931155845132) (lf 14832738445) (lf 14832738445)) (lf 2056403)) (node (node (lf 83418980840616371656237060) (lf 136355549151352) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 2023456) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868569) (lf 1071934784022380558) (lf 16711868569) (lf 16711868569)) (lf 141304224719069)) (node (node (lf 18143888236565) (lf 6641602572536254922782) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639449) (lf 5682227753418909384712) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932333383710) (lf 7231916395095520575514) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 9371900858127027437632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 6051171644292049518604) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 11811815472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105863866925062) (lf 864776900026302492) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128655344124076) (lf 12013633548) (lf 128655344124076) (lf 128655344124076)) (node (lf 184724396580942) (lf 140746884644876) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845)) (node (node (lf 1677910035) (lf 1080987066072563736) (lf 1677910035) (lf 1677910035)) (node (lf 106114751766673) (lf 16577232932) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869851) (lf 81369229426708) (lf 6241869851) (lf 6241869851)) (lf 1148555360443678910)) (node (node (lf 1946329101) (lf 9371954882630858309662) (lf 1946329101) (lf 1946329101)) (node (lf 9150449853405299277976) (lf 8707502788712033533960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 8707854079378573721626) (lf 6913040483) (lf 6913040483)) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 1135039062526099552) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909071) (lf 8781316788803793485836) (lf 15503909071) (lf 15503909071)) (node (lf 13503516619794991923246) (lf 129755526299716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 97316511015049) (lf 864783497096069160) (lf 97316511015049) (lf 97316511015049)) (node (lf 15906250925) (lf 81369229582356) (lf 15906250925) (lf 15906250925)) (node (lf 51132995510293) (lf 8117261024846317568014) (lf 51132995510293) (lf 51132995510293)) (lf 16712114361)) (node (node (lf 31338296188937) (lf 6641602571436743295004) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482931) (lf 13154803780) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 96766955749396) (lf 68725718556701) (lf 68725718556701)) (lf 141304224751809)) (node (node (lf 18144022454287) (lf 8265096200508301541416) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959791645) (lf 8117261021547782684680) (lf 3959791645) (lf 3959791645)) (node (lf 130307497681093) (lf 11811553312) (lf 130307497681093) (lf 130307497681093)) (lf 3457321)))) (node (node (node (node (lf 155659) (lf 3326269) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 8265042159511796252716) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 9445471630853560107016) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 17180917792) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 882803942382665736) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063621130) (lf 7231862344203410636812) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958515)) (node (node (lf 1220629) (lf 1135006071808557108) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 107756703342624) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540295949585891350) (lf 7231916388498450808846) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8389615709)) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023609) (lf 14764703795) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811278492) (lf 792718200034033690) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 9371810779537410097204) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 120955406614536) (lf 4362477601) (lf 4362477601)) (node (lf 59930565189677) (lf 120957285662756) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 95118293082253) (lf 131956428505155) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802173604) (lf 98415686189068) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 663631) (lf 9445615748240659480588) (lf 663631) (lf 663631)) (lf 9224480056518695862450)) (node (node (lf 117108525670547) (lf 1144050654458658936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369121227842879528) (lf 130853897093152) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711852233) (lf 129751902421006) (lf 16711852233) (lf 16711852233)) (lf 1153060609606975724)) (node (node (lf 15944730714125) (lf 1080958479172468766) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 630578719991365640) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 8707655920994969059354) (lf 6510321745) (lf 6510321745)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063587) (lf 9371954901322555981888) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 8117206980551277395980) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127590605) (lf 8707854091473201627184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938927759) (lf 1134992877669023772) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288703013) (lf 1071955127001006092) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 6051198666989325418510) (lf 6107619411) (lf 6107619411)) (lf 16443416757)) (node (node (lf 10671546515) (lf 7084261378811794538524) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 1071955128611618852) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832853203) (lf 1071938082556870676) (lf 14832853203) (lf 14832853203)) (lf 70927023841345)) (node (node (lf 86322065875085) (lf 7084324435803647606824) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957909018) (lf 6051198663690790535176) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772459235) (lf 140747824168986) (lf 15772459235) (lf 15772459235)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3342701) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1144052859924365436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200129670) (lf 693631313797922828) (lf 126458200129670) (lf 126458200129670)) (node (lf 132507192058031) (lf 9445804930211334963268) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96766755192972) (lf 131952670801960) (lf 96766755192972) (lf 96766755192972)) (node (lf 97318390243469) (lf 9933086740) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804051) (lf 738668406630514702) (lf 14832804051) (lf 14832804051)) (lf 8389615723)) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 1071964475467087940) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 107762072190996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9482770506747171700928)) (node (node (lf 34636831121423) (lf 9371954888128416448552) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389140533) (lf 738665108095631368) (lf 8389140533) (lf 8389140533)) (node (lf 134706081079461) (lf 990899676335603744) (lf 134706081079461) (lf 134706081079461)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 9371954890327439704108) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 96766150443016) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 96768029491236) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 990890333439754248) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 8707601870102859120652) (lf 1794255) (lf 1794255)) (lf 2056437)) (node (node (lf 29139004497941) (lf 1026926277821235264) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226767) (lf 5369126944) (lf 12819226767) (lf 12819226767)) (node (lf 14430150857) (lf 8707655914397899292686) (lf 14430150857) (lf 14430150857)) (lf 8658067549)) (node (node (lf 120409073901723) (lf 9298113862040845713436) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 15838576691) (lf 1564839) (lf 1564839)) (node (lf 6510305311) (lf 10335027226) (lf 6510305311) (lf 6510305311)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 24741763391523) (lf 1144046258828066868) (lf 24741763391523) (lf 24741763391523)) (node (lf 96718788228421268019740704) (lf 129751499767816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441399517228) (lf 130852890460196) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 112711552966797) (lf 810731505474502680) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099802157192) (lf 792710503654096908) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 647183) (lf 1071933684510752780) (lf 647183) (lf 647183)) (lf 8389566565)) (node (node (lf 117110136316053) (lf 6641530511643681980440) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526737) (lf 98417297195044) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950489) (lf 6493947549655459119124) (lf 16711950489) (lf 16711950489)) (lf 1153060609204256988)) (node (node (lf 51129237069837) (lf 1080962877219045406) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 8781280757807751200776) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 8781532969282489057306) (lf 6510223393) (lf 6510223393)) (lf 3375385))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436579) (lf 1144046259633373248) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 9445372553860781031436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167084) (lf 140749300564016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113811198828687) (lf 837756401773658142) (lf 113811198828687) (lf 113811198828687)) (node (lf 7315267629) (lf 990869989521514510) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 8117234003248553295886) (lf 14698602707) (lf 14698602707)) (lf 974935)) (node (node (lf 14429642887) (lf 9371657643955939688476) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320592) (lf 11811577904) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846119067) (lf 738671708118220820) (lf 16846119067) (lf 16846119067)) (lf 70926889590881)) (node (node (lf 86321998758028) (lf 8264925063722461151272) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998078618) (lf 8117233999950018412552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 990882084149297184) (lf 1876069) (lf 1876069)) (lf 3195173))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (node (lf 2751782947) (lf 1112466082901360648) (lf 2751782947) (lf 2751782947)) (node (lf 180325276262468) (lf 8781343810401557757964) (lf 180325276262468) (lf 180325276262468)) (node (lf 8855513644349823500462) (lf 1153042459476590672) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 1008900884195442732) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 792718200235491354) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 990869989521358862) (lf 121510330785941) (lf 121510330785941)) (lf 8523833435)) (node (node (lf 10268876937) (lf 7084360458003596869660) (lf 10268876937) (lf 10268876937)) (node (lf 828761849185206420) (lf 120954265763920) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709890977949) (lf 9932767252) (lf 123709890977949) (lf 123709890977949)) (lf 9482761497348356702400)) (node (node (lf 2080595983) (lf 8264925065921484406828) (lf 2080595983) (lf 2080595983)) (node (lf 8389042221) (lf 990866690986475528) (lf 8389042221) (lf 8389042221)) (node (lf 1099008066820260004) (lf 1153029265336860704) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 9297969755648862617644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11658900732827557789724) (lf 6493992579054663139336) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1892455) (lf 140746078945312) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083657170950) (lf 3539315) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766215) (lf 806229004821676040) (lf 11342766215) (lf 11342766215)) (node (lf 1646729) (lf 76971182915596) (lf 1646729) (lf 1646729)) (node (lf 141303419347121) (lf 129757136912476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10134659219) (lf 963865987433283630) (lf 10134659219) (lf 10134659219)) (node (lf 61027123585039) (lf 990890334647713818) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295802005) (lf 6493992582353198022670) (lf 14295802005) (lf 14295802005)) (lf 17114816747)) (node (node (lf 85231410240267290920763402) (lf 9297969746852769595420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466995) (lf 2023504) (lf 466995) (lf 466995)) (node (lf 123709890928797) (lf 8707854076080038838292) (lf 123709890928797) (lf 123709890928797)) (lf 3326211))) (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225560) (lf 8265006131814288850990) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 8707745983091911983112) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 8707745998485074772004) (lf 16040943843) (lf 16040943843))) (node (node (lf 221195) (lf 16107307075) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 1071955126732570632) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480325) (lf 8707655913298387664908) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 83418980840616371656237074) (lf 131954818285640) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 417824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255833) (lf 9445615749340171108366) (lf 15101255833) (lf 15101255833)) (lf 141304224768221)) (node (node (lf 981886983818403986) (lf 1144046257217454108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 1071986465699643500) (lf 2023575) (lf 2023575)) (node (lf 12913288357932333449294) (lf 8117306067439661121562) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 9298167921729048674362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 9445804897225986129928) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307900350637) (lf 8707746005082144538672) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 918828892453707908) (lf 783712106733486108) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550791331) (lf 990868890009886732) (lf 12550791331) (lf 12550791331)) (node (lf 1513262256791076936) (lf 9445723834631716569100) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114389)) (node (node (lf 7822230218758660702340) (lf 6346436649659320827928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849681) (lf 11006271524) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867118911640) (lf 738671705165398036) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153061709118619886)) (node (node (lf 2214830093) (lf 8412580075608140677150) (lf 2214830093) (lf 2214830093)) (node (lf 12416524441) (lf 6051171642093026263048) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 1071941381092147226) (lf 70925010214945) (lf 70925010214945)) (lf 3195163))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 1144046261109768278) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276696404100) (lf 8117234002149041668108) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 1153029265336959044) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310790) (lf 774711504548495400) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7315234829) (lf 806234503185203220) (lf 7315234829) (lf 7315234829)) (node (lf 51132995624981) (lf 6493947546356924235790) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259515448)) (node (node (lf 18143619751945) (lf 8412471988117571960860) (lf 18143619751945) (lf 18143619751945)) (node (lf 483379) (lf 135802840023108) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 7231916391796985692180) (lf 68725987057749) (lf 68725987057749)) (lf 14167680482238152835136)) (node (node (lf 120956816359564) (lf 1080969474959999016) (lf 120956816359564) (lf 120956816359564)) (node (lf 3959857197) (lf 6051225685288554807304) (lf 3959857197) (lf 3959857197)) (node (lf 64328208785445) (lf 882802288551657504) (lf 64328208785445) (lf 64328208785445)) (lf 3375401)))) (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 104464276177038) (lf 1080969475228434476) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 90169080578056) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 1153042459476590624) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503581351) (lf 806234502379896840) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 1071933684510359564) (lf 876623) (lf 876623)) (node (lf 1153054011731837104) (lf 130857722298476) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161207443) (lf 900818891184865332) (lf 14161207443) (lf 14161207443)) (node (lf 11879702671) (lf 1071955127940530202) (lf 11879702671) (lf 11879702671)) (node (lf 134705007206549) (lf 90169483231246) (lf 134705007206549) (lf 134705007206549)) (lf 9372081034554964132026)) (node (node (lf 87421711769747) (lf 7822284264148849655836) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 135805658841168) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 130851816718356) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3211529))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 6644080675) (lf 8265006135112823734324) (lf 6644080675) (lf 6644080675)) (node (lf 35738356162593) (lf 1062924286098538504) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056427) (lf 1062939679261327396) (lf 2056427) (lf 2056427))) (node (node (lf 1206988891270258698) (lf 131952670171176) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101716168319113) (lf 806225706555179020) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 107761535320076) (lf 15906480269) (lf 15906480269)) (lf 2056371)) (node (node (lf 86321931657363) (lf 138554572406908) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 129749620252704) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101239497) (lf 120955809267726) (lf 15101239497) (lf 15101239497)) (lf 141304224653533)) (node (node (lf 18143888236557) (lf 7084324430306089467934) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 630578716770140168) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357932064948254) (lf 792718202181648410) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 1080981571198697536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 6493893502061884063756) (lf 680003) (lf 680003)) (node (lf 139104396091597) (lf 1062946276331094064) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105864873598986) (lf 1008892088102420508) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128655344107682) (lf 9396215820) (lf 128655344107682) (lf 128655344107682)) (node (lf 184724396580936) (lf 8781713105571002810380) (lf 184724396580936) (lf 184724396580936)) (lf 16980549813)) (node (node (lf 2080579607) (lf 1144046256949018648) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 1062939679261089828) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007707) (lf 990873288056242196) (lf 1007707) (lf 1007707)) (lf 2105473)) (node (node (lf 51129237020685) (lf 1080989265498505246) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 8781289765007005958152) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 9445723842328297963546) (lf 7181475939) (lf 7181475939)) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 1144046261780856928) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200178888) (lf 9445399575458545303564) (lf 126458200178888) (lf 126458200178888)) (node (lf 13503584176538449985582) (lf 130855037943876) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 97316510998665) (lf 900812294115098664) (lf 97316510998665) (lf 97316510998665)) (node (lf 11611185293) (lf 81371847065620) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045589) (lf 84671925010446) (lf 64327672045589) (lf 64327672045589)) (lf 17249018041)) (node (node (lf 10330428900450345598996) (lf 6862963500321660567580) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532083) (lf 13154312260) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 8781442893991406600212) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224686273)) (node (node (lf 2214846491) (lf 9298113868637915480104) (lf 2214846491) (lf 2214846491)) (node (lf 8389091373) (lf 84671522357256) (lf 8389091373) (lf 8389091373)) (node (lf 130307497681061) (lf 1062946276330831904) (lf 130307497681061) (lf 130307497681061)) (lf 3440943)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 1080980470344876076) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 7231916385199915925512) (lf 12953575599) (lf 12953575599)) (node (lf 7315742819) (lf 1071986461069115424) (lf 7315742819) (lf 7315742819))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 74772159815688) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 738667310071709708) (lf 1695949) (lf 1695949)) (lf 974931)) (node (node (lf 15944596496403) (lf 864793392700719162) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403519221903) (lf 107764152565792) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 792711605111881742) (lf 1761491) (lf 1761491)) (lf 8658067573)) (node (node (lf 120407060603027) (lf 9298023790048298139676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564851) (lf 14765416540) (lf 1564851) (lf 1564851)) (node (lf 9298154428528259072156) (lf 882790193923620890) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 1080987067951611956) (lf 1368227) (lf 1368227)) (node (lf 8657575985) (lf 8707854069482969071624) (lf 8657575985) (lf 8657575985)) (node (lf 68726792478765) (lf 8707854084876131860516) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479126669) (lf 702645114417414168) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 738667308125552652) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 990868890010124300) (lf 7449747535) (lf 7449747535)) (lf 8389599349)) (node (node (lf 117110136283283) (lf 1144052853481914492) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381430828) (lf 130849870561312) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295834777) (lf 130851414065166) (lf 14295834777) (lf 14295834777)) (lf 1153060609606975708)) (node (node (lf 1946378261) (lf 9371720695450234617886) (lf 1946378261) (lf 1946378261)) (node (lf 8120639513) (lf 8117197971152999383048) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 8781442897289941483546) (lf 8657838173) (lf 8657838173)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130211) (lf 1080989267780206656) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042021381) (lf 78074720927756) (lf 55531042021381) (lf 55531042021381)) (node (lf 139104127590573) (lf 8781641067768174051376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124972175) (lf 756691608480841758) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055082509) (lf 1153019920293822476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 6493920524759159963662) (lf 14430150867) (lf 14430150867)) (lf 991351)) (node (node (lf 14429642899) (lf 8264852999531353325596) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607889) (lf 96762392371248) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846135515) (lf 1153002877057499156) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 121506572230805) (lf 8264916056523206393896) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 6493920521460625080328) (lf 12819325083) (lf 12819325083)) (node (lf 15772475619) (lf 792723697592205344) (lf 15772475619) (lf 15772475619)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 630578718045208584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200178822) (lf 8117261023746805940236) (lf 126458200178822) (lf 126458200178822)) (node (lf 140203907735727) (lf 14764703824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96766755192968) (lf 1134999474738790440) (lf 96766755192968) (lf 96766755192968)) (node (lf 130304007577765) (lf 1062947928283119636) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916741) (lf 792711602964267022) (lf 14295916741) (lf 14295916741)) (lf 8389615707)) (node (node (lf 10268893333) (lf 1080958479038251036) (lf 10268893333) (lf 10268893333)) (node (lf 3557072917) (lf 1112519962998456388) (lf 3557072917) (lf 3557072917)) (node (lf 12839492374438441811996) (lf 8781532965983954173972) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9482770506747171569856)) (node (node (lf 2214846479) (lf 1080989266169593896) (lf 2214846479) (lf 2214846479)) (node (lf 4362444829) (lf 792708304429383688) (lf 4362444829) (lf 4362444829)) (node (lf 130307497435301) (lf 13153894432) (lf 130307497435301) (lf 130307497435301)) (lf 3260721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 1080989266438029356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 8781442887394336833544) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920724719606218145828) (lf 9127223304) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 8781388846397831544844) (lf 1925327) (lf 1925327)) (lf 2007267)) (node (node (lf 46731190542357) (lf 131954281414720) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 12013142048) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 8781442890692871716878) (lf 16711868629) (lf 16711868629)) (lf 8389566573)) (node (node (lf 120409073868947) (lf 1080987066340999196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564823) (lf 15838666860) (lf 1564823) (lf 1564823)) (node (lf 8523620383) (lf 1062934181702795290) (lf 8523620383) (lf 8523620383)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969251) (lf 8265006138411358617658) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744817) (lf 130851011411976) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788191944845590572) (lf 140748495257636) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907479523460) (lf 131951597060120) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791341) (lf 792710508217499660) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 1152998479011381260) (lf 7449731087) (lf 7449731087)) (lf 7852564565)) (node (node (lf 99516339626117) (lf 6862891440528599253016) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524493969) (lf 90167940087844) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867253227720) (lf 693635711844433940) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2089087)) (node (node (lf 6241361947) (lf 9297969747952281223198) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 9445363544462503018504) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 9445615755937240875034) (lf 8657838113) (lf 8657838113)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3342687) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 1080987069293789256) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 5682263784414951669772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855504637150434525356) (lf 990899676335702084) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206245908614) (lf 864777999537930270) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 59926672416781) (lf 9529876494) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 81373390077966) (lf 14698569875) (lf 14698569875)) (lf 2040055)) (node (node (lf 7895918115861830975622) (lf 6641584557038233780252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 12013928496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1126020867820241050) (lf 8117306064141126238228) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70926889590849)) (node (node (lf 990878240020267148) (lf 7084360464600666636328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362559541) (lf 81372987424776) (lf 4362559541) (lf 4362559541)) (node (lf 59930162520133) (lf 11006148640) (lf 59930162520133) (lf 59930162520133)) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 806222407751811080) (lf 3154452519) (lf 3154452519)) (node (lf 1477224663142137864) (lf 9445426597056309575692) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762365821102) (lf 15838576720) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5570207763) (lf 1026915282704957484) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 792718204798894106) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 9529720846) (lf 14832804037) (lf 14832804037)) (lf 17114833147)) (node (node (lf 12416393365) (lf 7822230220953321111580) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296319140) (lf 135804450734160) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766869) (lf 1062930883168305172) (lf 139103053766869) (lf 139103053766869)) (lf 3162371)) (node (node (lf 2080563215) (lf 6862999537914772619308) (lf 2080563215) (lf 2080563215)) (node (lf 8389042205) (lf 9127067656) (lf 8389042205) (lf 8389042205)) (node (lf 1062975421309026468) (lf 120952453726240) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 87421510402190) (lf 7084387488397454164012) (lf 87421510402190) (lf 87421510402190)) (node (lf 11658900736126092673052) (lf 7231862342004387381256) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1612353544697692198) (lf 14764703776) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 9740205152083657170948) (lf 3252619) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503532199) (lf 693629117391912968) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 990868890009731084) (lf 13490495625) (lf 13490495625)) (node (lf 140753663541484) (lf 130856648556636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 131953073455150) (lf 10403094675) (lf 10403094675)) (node (lf 11142328850567594819598) (lf 10335182874) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416725) (lf 7231862345302922264590) (lf 16443416725) (lf 16443416725)) (lf 17114816731)) (node (node (lf 85232590831888008332066826) (lf 7084387479601361141788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417831) (lf 129754385449040) (lf 417831) (lf 417831)) (node (lf 139103322218701) (lf 8781641052375011262484) (lf 139103322218701) (lf 139103322218701)) (lf 3514795))) (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516209176) (lf 7084387492795500675124) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9371810785588751483038) (lf 8781532959386884407304) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846282987) (lf 8781532974780047196196) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 131951864864796) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 1152996279987888136) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 8781442889593360089100) (lf 13758931085) (lf 13758931085)) (lf 2023603)) (node (node (lf 83418980840614172431630340) (lf 131956428898400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 1466400) (lf 1450033) (lf 1450033)) (node (lf 16711868617) (lf 990869989521752078) (lf 16711868617) (lf 16711868617)) (lf 139105067180253)) (node (node (lf 981886983952621714) (lf 9372062967922403770396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 5239505895649074839560) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913153246644708950046) (lf 90170288537626) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 1080973874617188416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922736) (lf 5460875833932270125068) (lf 140750441922736) (lf 140750441922736)) (node (lf 139104396091621) (lf 8781532981377116962864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 810733704497758236) (lf 1171471) (lf 1171471)) (node (lf 102266259734690) (lf 990890333708189708) (lf 102266259734690) (lf 102266259734690)) (node (lf 1513262256791076936) (lf 129751768203276) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114357)) (node (node (lf 7822230220957683957892) (lf 1080956279746527256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 12013830180) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 792714901499150356) (lf 1794139) (lf 1794139)) (lf 1153061709118619838)) (node (node (lf 51129505521677) (lf 1080969474288910366) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 8117206978352254140424) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 1153006175592775706) (lf 17248821469) (lf 17248821469)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130181) (lf 1080989269927690336) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964839556) (lf 81373255860236) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438324271) (lf 120959433146436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79724190736521) (lf 810740301567524904) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686309) (lf 882803943187972116) (lf 11879686309) (lf 11879686309)) (node (lf 46734814781461) (lf 7231817309306648477710) (lf 46734814781461) (lf 46734814781461)) (lf 1693419988264583224)) (node (node (lf 31338296188949) (lf 1080956280014962716) (lf 31338296188949) (lf 31338296188949)) (node (lf 417827) (lf 990899682174271556) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 792714903646765076) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002361)) (node (node (lf 1302559) (lf 9298023796645367906344) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 6493947543058389352456) (lf 3959857181) (lf 3959857181)) (node (lf 13134604257418382426148) (lf 96762392346656) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408169)))) (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 18144022470681) (lf 9298023798844391161900) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8707601867903835865096) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846502) (lf 15838576672) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503515783) (lf 738665113665699848) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 1152998479010988044) (lf 876611) (lf 876611)) (node (lf 140753663541424) (lf 140753327095916) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161240211) (lf 1026919680751468596) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 90167939727392) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 8707601871202370748430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701)) (node (node (lf 102815008792731) (lf 8265006121918684200988) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 140746079264848) (lf 1515687) (lf 1515687)) (node (lf 8265136760400524181660) (lf 140747421515796) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227913))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1080969475765305396) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 1071931485487497224) (lf 4362543153) (lf 4362543153)) (node (lf 1941613) (lf 1071946878650286116) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 131952938606636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716705222793) (lf 806229005090111500) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062970472097415308) (lf 8707745985290935238668) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1859795)) (node (node (lf 99516071190675) (lf 139654084034686) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 129754385448992) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950549) (lf 8707854072781503954958) (lf 16711950549) (lf 16711950549)) (lf 139104664527069)) (node (node (lf 2214830107) (lf 8264916051025648255006) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 6051162634893771505672) (lf 4362543145) (lf 4362543145)) (node (lf 12913288354633530064926) (lf 8117360110635189665818) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3391763))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608580) (lf 1080987068756918336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 811075) (lf 7231763265011608305676) (lf 811075) (lf 811075)) (node (lf 139104396091565) (lf 1071953475720052784) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81605370723245044522893318) (lf 131951865495580) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128655344124066) (lf 16577036300) (lf 128655344124066) (lf 128655344124066)) (node (lf 5839167571) (lf 9445804899425009385484) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 5838675991) (lf 6346391615862070296604) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833297) (lf 1062947929356861476) (lf 132503030833297) (lf 132503030833297)) (node (lf 745499) (lf 9932374036) (lf 745499) (lf 745499)) (lf 70927023841401)) (node (node (lf 6241361941) (lf 1144046257351671838) (lf 6241361941) (lf 6241361941)) (node (lf 4228341787) (lf 9445372551661757775880) (lf 4228341787) (lf 4228341787)) (node (lf 6778806307) (lf 129752707727386) (lf 6778806307) (lf 6778806307)) (lf 3178785))) (node (node (node (lf 1171591) (lf 3260781) (lf 1171591) (lf 1171591)) (node (lf 6641602578041397330052) (lf 1135043461646352504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661570236550) (lf 693631310576697356) (lf 117661570236550) (lf 117661570236550)) (node (lf 13503584176538181550126) (lf 140750642741316) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 79724123619464) (lf 1008898685172187176) (lf 79724123619464) (lf 79724123619464)) (node (lf 15906218149) (lf 9932529684) (lf 15906218149) (lf 15906218149)) (node (lf 64327135043605) (lf 8707556835206096961550) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284664)) (node (node (lf 10330428896601853558792) (lf 7084324429206577840156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466531) (lf 16577495108) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 882786896194338836) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303419248833)) (node (node (lf 18144022421519) (lf 1080987067146305576) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362510381) (lf 8707556831907562078216) (lf 4362510381) (lf 4362510381)) (node (lf 125909316706469) (lf 1071953475719790624) (lf 125909316706469) (lf 125909316706469)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 1080987067414741036) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 792708306576998408) (lf 12953575583) (lf 12953575583)) (node (lf 8255283307) (lf 7231916400593078714404) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 74774777298952) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794253) (lf 8117306059743079727116) (lf 1794253) (lf 1794253)) (lf 1007667)) (node (node (lf 46730922074131) (lf 131953878761530) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745419407) (lf 107760126033952) (lf 11745419407) (lf 11745419407)) (node (lf 1761431) (lf 8117360104038119899150) (lf 1761431) (lf 1761431)) (lf 70926889492573)) (node (node (lf 120409073885339) (lf 9371810766343270563868) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466535) (lf 1062970470351863900) (lf 1466535) (lf 1466535)) (node (lf 9298167940976408625308) (lf 84667764310042) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 1859747) (lf 9298167918430513791028) (lf 1859747) (lf 1859747)) (node (lf 8657575969) (lf 8781641045777941495816) (lf 8657575969) (lf 8657575969)) (node (lf 1639378441399517284) (lf 8781641061171104284708) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 112711552868493) (lf 756688309945958424) (lf 112711552868493) (lf 112711552868493)) (node (lf 828755251310133384) (lf 806234502648332300) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 9395896332) (lf 5436465167) (lf 5436465167)) (lf 8121131093)) (node (node (lf 86321931657349) (lf 6198808653873847435288) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369129474381430824) (lf 792723697793630244) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950537) (lf 140747018862606) (lf 16711950537) (lf 16711950537)) (lf 1153060609606910172)) (node (node (lf 51129237069845) (lf 6862999530218191224862) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 76974940848136) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 882790194729222170) (lf 6510321697) (lf 6510321697)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1117024661869101120) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565910847266882) (lf 8707502790911056789516) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127393965) (lf 129754184122416) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198713999) (lf 774706006990356510) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926672416805) (lf 806229005224329230) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 7231790287708884205582) (lf 14698586323) (lf 14698586323)) (lf 1040503)) (node (node (lf 10671546503) (lf 8412426952121298173980) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 96765009854512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853147) (lf 6493992585651732906004) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 121506572230797) (lf 8412490009113151242280) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845889723) (lf 7231790284410349322248) (lf 16845889723) (lf 16845889723)) (node (lf 15504007331) (lf 882795691481792544) (lf 15504007331) (lf 15504007331)) (lf 3326241))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412526040113556504708) (lf 806221308240166920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 84671790792716) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 1062970465587003472) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 96766755176584) (lf 810742500590780460) (lf 96766755176584) (lf 96766755176584)) (node (lf 130304007577741) (lf 1112518860265586708) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 882783596853854222) (lf 14295916693) (lf 14295916693)) (lf 8389615675)) (node (node (lf 10268893321) (lf 9297933718055750565916) (lf 10268893321) (lf 10268893321)) (node (lf 93091568007182266614972436) (lf 120952453726259) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709890978005) (lf 9445615752638705991700) (lf 123709890978005) (lf 123709890978005)) (lf 9482770506746634698944)) (node (node (lf 4228128799) (lf 1144046258022760488) (lf 4228128799) (lf 4228128799)) (node (lf 8389140525) (lf 882780298318970888) (lf 8389140525) (lf 8389140525)) (node (lf 134705543946405) (lf 1062957271447273504) (lf 134705543946405) (lf 134705543946405)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652056) (lf 1144046258291195948) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 882780299124572168) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 882795692287361060) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793767399556) (lf 3309953) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920724715757726105608) (lf 12013600776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 7231916387398939181068) (lf 1925339) (lf 1925339)) (lf 2007251)) (node (node (lf 46732801155093) (lf 1116998270368809024) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452239) (lf 7986610208) (lf 16040452239) (lf 16040452239)) (node (lf 14430150809) (lf 882783597659455502) (lf 14430150809) (lf 14430150809)) (lf 8389501021)) (node (node (lf 837756402579759250) (lf 9150593952646429409308) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 15972810803) (lf 2023615) (lf 2023615)) (node (lf 8523571287) (lf 6493992588950267789338) (lf 8523571287) (lf 8523571287)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 1080969476167958586) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 140746616209416) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639378441399468076) (lf 882802289357127728) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 918820095555379332) (lf 711654512695427100) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15772016813) (lf 882803942651101196) (lf 15772016813) (lf 15772016813)) (node (lf 1958095) (lf 120955675049996) (lf 1958095) (lf 1958095)) (lf 7852564533)) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 135800692539428) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117015867253227672) (lf 8117261028144852451348) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8658083951)) (node (node (lf 18143888187405) (lf 7379562407478526738462) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 5460875831733246869512) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 990876586591518746) (lf 70925010313297) (lf 70925010313297)) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 1144046260170244168) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964864197) (lf 666609712812425228) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9298240007368015970476) (lf 13153992772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927828394321764486) (lf 1008893187614048286) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3020201997) (lf 12013649934) (lf 3020201997) (lf 3020201997)) (node (lf 981902380739747986) (lf 8707529813608332689422) (lf 981902380739747986) (lf 981902380739747986)) (lf 2089207)) (node (node (lf 1253401) (lf 7084306414808068325404) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 11812134960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (lf 70926889394241)) (node (node (lf 120956816408724) (lf 1080962877890134056) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362559533) (lf 8707529810309797806088) (lf 4362559533) (lf 4362559533)) (node (lf 55531981545509) (lf 1062939679260966944) (lf 55531981545509) (lf 55531981545509)) (lf 3260709))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 1112467182413004808) (lf 6912548903) (lf 6912548903)) (node (lf 180324806459400) (lf 738667307118886924) (lf 180324806459400) (lf 180324806459400)) (node (lf 141303419363565) (lf 15972810832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1812127763) (lf 131952939237420) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060967) (lf 882803943590625306) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443482325) (lf 1062927584633028622) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 12416393353) (lf 8264952078723155656732) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319124) (lf 655411) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733455517) (lf 1071938082557263892) (lf 121510733455517) (lf 121510733455517)) (lf 3195139)) (node (node (lf 4228112399) (lf 7084360466799689891884) (lf 4228112399) (lf 4228112399)) (node (lf 8388976669) (lf 1062924286098145288) (lf 8388976669) (lf 8388976669)) (node (lf 1099004218327990436) (lf 655392) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p37208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212e77d884aa0771e343ccc8930f3140e602a84629d2f0db474b4489807e122c24484eb0ae61164427c84f10ee208281bc7070e8d40d638f863aa0673b2c19a503186360e9a817c743064619f280ec417203a0832816c3c11fe606021edc36d083a0f6a815c4170882409e1c8820898eb409c0e281af039231d2814c31f1d29409e81381d1037a31ba813cc87037236627d1c48d09161c7c7d150258e3e2482811c5c30ae140861b683daa03f0c7c31482c8a03b0e44220501b86e6051280cc4330669405e31686b2a02b0bb4769501385da404611882cca01f18a416547f9902a1fe27ffc01f1ffd403626a86b29f473e8c31d500b8166238a804c2fb063e401e3148f7690ff21fc34c50058096074c0838146a0070a6419c5001804e09ca7ffc02704dd3f4618f86291fa13ff60d78c729ff7079c7cd4ff9835e070469e4ff790ee1e427facfa7106d21ae0ef80be8f6721ac4498836810f224c3d94085810e00040424ff3873a11027f8c4250e8d3fbe3ce8fa9044d3fb609487b5910e1ed27f5c62b09413fa6316862b0d653f9e10e87c38f8622443e74fe580c6039c0704fe3863e3e927f0c0e71da93f7e031804301ce02627eec5c70b253f6e1138fd9907e1f5e40a87d69faf12847eac6270c4a1aca7e9c43304453f46167802701c90a5614a80829f9f0edc2204fcd8092121c2314fcb86f20e9a7e4c2fd03ce03927e3c0fb02413f160af81409f8708dc1674fab809a3eaa7e0c6291f7f0bb44ee4fbd84620b1a7ddc23104dd3ee61e084409f6f16d42b84fb586f205127d9c0271f1d3ec624f82ce9f5f13842b94fad809a3e761188f9c901f21dc40747a1902a1e827d5c2ed01893ea643b87d49f4f224c4254fa58c5219f27d1c86f1f433b0c2b84f9f8c5212827cec2ed04dd3e6e07180e51f33018c07b4f97863e18a44ee4f9580c6039c06f4f93839215c27c8c1070e753e3e31482ce9f1b00bc0554f8b899a0ce47c4c7f710793e1e24c8317046a0b227c2c23100553e0e1cb86b10c1d3e06156809a9eff00340414f7d862a03827bdc02f01053de60d68f4f01f63ca23e4c8770f913dde11882ce9eeb01bc2374f738092026a7b8c069090611c27b7c23104e53db628281409ed71c7c17281d10c763a740564f698c763d9e43888509ecb0dc41b7802a9ec73a7431d4f6188521dd27afc41d0e193d7614883389eb71c3c31d4f59863e03823fbc85b0fed3d5e41f8853098e122c2b74f2580763c927aac0211ea712b40624f5180a6128c28584609d7f12a475f4f4f814200dc0df80a89e9b17042664f4b806e02bc74e863890e3216c4384f49894e03127a3c05508c93bd636f841f1de91d1e36f87469e8b012424384649e870f1c15c4f4181021e8e3d188910f153cfe64081bb1bd120ce41984929e7b207441b4f3b80763ce60558f37898e3cd63d08815107d1e3e443878e9e671e94798c89310d53cbe0e38dae91370e441c682049133226c44c46ef8dba0f1c3774f2d8a9e07ec0c34f2b9e4602aa40ec89310393ca60c38f279d421e5a792c0a908b23c8e3d0881510493c8642a889110693c7e0bd80969e3b0ee415c4f1b873a060278cc6dd0ddd3bbe36e8eee9e2f13cc3594f158dba0f1c7774f138d561cd2788c4230cf53c3e14e8eab87123aac3f24f0d839e31d2785c6df0dfa1d12784c88b1083225442047878f0e05ba3f5c87b0fd53c1e1db84429e0b386c16c8c989e071b2439a47878f0e223a1c1c36b07053c061b583b706fd082e2808146840f081c1ce820a869f0d3c3484eff843e3bf63cc8efb91261f4277cc6cd0e6935363668d4c8f7f22343df486790f6219a43ec6dd0d8e0ef437747898f1221f434c4ef7908a1eea3fec8950ff93bd638487468fff1e243ff83888fd322343f44ef382da3bc61c48eab0f753bbe36086ee9a73071c69c4eed8da20e026a6c6fd0e691f060dd81ad1a991e1e3c387c086fb0dac1be438186d60e02775c17b01353ba6120829c908b226c42249e18c46277611882c8902f20843dbc8770f6d1cee2ab81a086f70dac1bd47378e761a6c39b460392be27741f389e08bfb1b2439c85d78d5217ea21dc40908760e24755881685131b8414485d70c1d11262fe869d0c05111e224838d088d3b9e1c6839b056d3b9652b8a6f0ea629c2771c10703413b8602780be9dbf0f1415c4edd809602fa21ec43f087a0e9a76dc2f9095a01340604ed990da207e443881e9daf0efc15c839b08853b56255804b03b202fa749c04f1d251fb61c487ed111a200a769c04f094e030215dc2f301810ad615a838f05753b4614685d10c1d3b3e01c82d501563b361998ecb8f32224c3f84ec981be038404c809702b210841e28e988f0702ac3cd8783103e116a763c5711d8b1e74761c877109d3b0622585e30082116a75fc62309413af630e84a09d7708dc3594eb985e2197275bc8230fc3216c3f04eb58602032a74dc0391d3602aa759c71f0c7902ae05080aa8197028c0654eb1861a0382757c099012e3ab61e282b29d57226c3ff4ea985560262753c165043d3a963cb8ea391221e8a750c8910f853a7e3e288930f493a76438885b0f3d3a6e12487dd8f3604de44387dc825b04b409b802a9d331b8414383a69d2f107c38483da9d2b130c072426784aa099c0154e93894e118a12fc2870c1d0946128825f0055) (ReplayFast.packedGroup 6 0x45ac8bbc21f22eb3ea43d44f4b82f63d2a775c0451dd545ce0ea8f4aa2e3011c04b809b055603ca8b7c173074d45b603983a6a2d712ec0fa80c8a2d3041c02291658a0245928b3c04522cb05ec0a0516381923a94054516185f623f28afc6130c71419e11890668a1b12a4397850d0b29457602c8080a27744ec054515b82ca02028acc2c9059a0a0c20d8324a2af16d42b65151895a45428aac04f05e23d228a9c4ad05f20134062515185e203128a7cf2320f1453616a80aaa29708dc2ec514983f621fa8a3c3090591451625d81fb0199450e083813f04a600aa8a0c13f0da605027acc4c31eb144fe2808142a27b02ac89dcf2308b544e63d28799015544de31091358c3e1aca88bc4a9222d44ce09f814122631b4c1be512f8da20e0a896c0fb0366217a895c26f04e617cc1bf512983ce1cea893c6850e5a197a892c7a1106505260a48244a247188430f90d0a243365c35986210941447e18f82cea23b176c22d511b900e215a88cc4a50941445e32e86610e5a1a3a88ac51509bd444e14880829edb014c7b6511185d6197281cc4a520711e8e3d1807ea21f187483150398bea40e20a4c373028705240108142a21b0bbc139510b8aaa155c810510985aa0a64883cf8d20763dea882c2fd2207188c17582c8a203003c74d50ff8e4e1aca87ec5590d6543ee18f8876a1f312a432c90f78e5e365c25050ab836642aa87ad03b015143ce0e684eb1109416e02a85f520b543c617880c0a1df130c7ca50b5809242d2876c72d0cb143ae25284830bea3b42874c4eb08b1439e1dc837ea1cb119c871c3b90da60dfa870c2f71da5437e02a85f508cd437675280ae8e131dec3bc86fd0e95107e20f87090e95219e2e8860e90c7179c431882a8ecf1d9c39a480190ce200286dc50508cd436630e86810cb9422625e908889271f2424950d789023a4a86ac30d10ed434e2a788330f9a061a868c4f50a061aca867c5490add43362ff8660a1971e8405450c98482116a863c2a506494316024848300d242d42318461013217ac12f851f08e5430e17e8876a183106c8104ebb832e15642ad8ebb059942fe25285f10cc21b2c23350bd8092141482950bb8f3202a285cc6cb0e6942de0258146a16b120c0348096a1671c2c1ed50b1874e055e0a98157005542be75180c8a15b1f243d480c8a15703ec0c350a987360aca853c6cf0a1d429638b863ea14718c42b950a1804a025a84fc2e9208142761b99004a1371414230509988c2425e36785faa12b01a401550938e2e18ea848c51f08dd423e24a80bea1170134845508d909215ba845c2ed01793b862538ee0a113016475a5087898201bc17e80e4a10b08bc01550838a960622840c1cd006e02ba83fc63b092215c283ec023059141ee2f785f70d6541e6275845ca0ef1b0c2e885faa0eb01240348483013141ce3d7889ca0e300bc054506f8e563f52836c4a300a6142c233505f8a9e21fa828c0590191412e16e8f8ca05f12fc2374fe380b2032a7e8c49d05913e0e260806f1eb13de6260806f01c93d2e08381409e5b02ac794c00101953c960fd885f1d930034064489f8c260c0433642a7854e0abc1d34895898201bc06f489380d2417a448c4c31fa12236017904a910f018c764488581423c92441c0a51ef122060508f4a8f0700ec3c1487f806e3ca243dc44b20a121d6261902e90bf029479647c183661f02303c6d90c0d1166225845888bb112c22e44578896115a22dc44b08b50f4e1b283d28dcb1b5437246e78daa1b9a289c6db0a251d0636b8740830b02940c2418b814a062a0c4c0a50311061e0528186819b028c066437786c60dda067c0a3019d032605180c88153028405440ad814202b2057c0a1015d20562618fe28f5f22343d74785902a1e12409c81510251f8e40a87e28f9b20543e647b9902a1ee23d6c8150f59201e4498806803b224c00e47db91261f6a421c85f108520a642f882890c721ec4314861912a21fa081c8950205216e44a886090ab216c44f481190b620423c0c8870f01200e44888028efb22443be4831912221d2417c89110a91a664428698905b220c34c482b91021a62249c82f0925201e4168492900b20c424948039056124a1c4c8070711200640283888f5f200c1c4477f90020e22081c7af020500763bf801c8f0b1e1400e47818f0200723bec77d00393b46024846293c31b8476847458dbe1d123a5c6df0e951d2636f874882230dc4088437f86d60dfa12fc6e104bd183e370860e8d4f1a9c7c1487785de278242cc87710b13ca605081b301f63ca405742c180520b040d2506b85ce2772834c485012d419e1738272a0cb015425185090bee119a831c4bf0941365e2aa8d96a0c312047a8505f808e3e1243cc85b10f141761738270a0b7128c82cc4fd08cd415e39f866c9efb130c7be50558092128c27e9053890e1182828c03b05c6178c3c1504f8e060b32826c06500ce0e9a825cf7b01020ec478750498bb618fa823ced90c71411602180be8f2b20543ca409f8b72132a04ec09d003e027a821c4a309fa015423050418c520c3c1644ffd891609e638f857084e309e401182709fef08041d34d978aa61aca40cc819038a3ff240ccc850372365a404c389103220223e2c8930f891f5611380851fee1f5281fc2ed1f2d40f61df84409f8718ac7e14efb844e)) (q (ReplayFast.packedGroup 6 0x16ec05a51d3906e207487440b5896602d46af91e323a638ca8f1c4b3016a357c2558c9925563d3a782c56f1dc73b0c2cbc83b099502d605a859681d716ec2a781ed23c61e5a05ac5490b6648149548479181a16cc2a4847702f60114034809b0522125423785110966025c3f888570b4e079c6ee8ee303ea02d468680eb01ca386c17e8f0508660cc2954c4b32552165e2cb8e32a55349ac2d98549106e48163cc8fa71bba072495d8571193212b438f8e389dc7474c6af8ee31b4e4814962926aa40b474c6af8ee31b4e07b42a485c10392125423b8479181a0114034846f0a22169c42b885d1f4e1f143eb919901f248128e9c5490b82072424a8b4709d647cc2b7847708f221244298c0d105e1e8403492bb08de11c464c85110086169c8e981f51a193b8e24b84951dc6041c0d2841d259249ac41b883f0f321f5c95d92a919314b265a3847708f23034022817b00d2026c09f846f08e20ee428b8e98a58f15242598806a553125c0838ee303ce20747d392a903924812962c837103a43a46af883f0fae1f147d387990b6e06c494b81ed219e466464c821f09c203e49548fc4a58712cc71545978952165a960c51d08dd4afe2d885908b2f12ac64c84a31c4600ec71c82e501561e6441b8e2b0966132c2dd8ddc8b23164424b8596a57b06b416e80aca5471e6475192a301514aee01d9254a573025c04c82832375478602191e0a56f1cfc2d54f639ec602ba95ac0490906221a959c2f12563188c16652af909e15ca956c459109e15ba955cf3509954aa6025804f1abe43a471152a7805e01647f180c91ef60204206814d065209f444652a5838a3772951c00101914a8617280aaa53f00dc0e680a8a53b18c42b8529b837a15c294ccf3d08b14a5e0dd9295807602a2847c44b007613ac0e680a90f2e1e6c3ce8803103e3b0c851845c9057010c8478fe48fd71fac41551e1895a4782331c4c31fc9196e32d84990cc54a4e146860ea5231bfc38084a0a137014c240909aa51f103c3a0528d83e2058410f528b89461282944c44b08f21e0a943c62920d54a1635c86e6a507104c810528180de1304070527f80d211bc2928096a4fb1b343819021071a106c43b837ca4f7047c0b65279831e0f6a93bc48d1072132293ac4b70992492406552738c3a197a7dbc5491f6d489605181fb0a9e489406452719b2e1c9c2c6526f80720b8c055526d800202a2935c5b30989225e17980c48fd31fa444b5269838e48e49215267884a1d2a91ec5c724794986308870f0cbd0aee02682baa3cb479477145e7853a49842f35265893e1972931c5570b1d498642d87e6a4bf012c0ec80c4a2b700c48ad525d89e613fc89b525b83a63b8a92cd2571e6a490a92bc02f24ab071c0545253a482131a928c5570349493e857878aa26b198c32e86ff226949363c0879a8a13188430f850909f21aca925d0af106949263d6883ea48f200c41a524583d60322921c5c1098d1f8e3f18872a4831e5441f523f803a040e081877ea0371f6c00e824b01f2406a87ac02f21e948f6396858ca47717d417a84672246197291ccf35015148de01786391d3a02aa91acf35015548ce2a58806a1a703ec8695231806e02aa917c333019a48b675187ee9f0305e47c0522b897607d40665229804a026a913c61d0cf948963d6883284d71b44135511f8c52447a911c17d0281488622d8823104a1f843ca8249243f003c041521d8bb6486e3878660a4331c0c810521782be051290ac4ad21e13ade75b8248a42700ac0988276a41f03a4907521185220d62907c2e9061a03040708499004e0b22906c5d10d6520164388804a41701042f1845ca41308c489952078a2e11ba901c03508b2480c04052058b6e433c10f920389c23f12900c5b10a8947fe1d0820c84d709ac1be51cb83a6472a8e6c505239947f67ca84211fc947ee2d3851108dd3f5e25f8fd6a3f30c0406651f7890a221a8f8d1f108b1221e260806908e2221c23751c58086471275ac4bd1d6947d625581d7017d47ce27590e923e3213c86743ad875a1b923f4c7e9054147be17682b2a3db05fc81851eb904220943db879523d3048c0068080a3cf03ec8cc51e5883a0692874c03f21d1478e41785a6a3c303b48efc2f701811c361ec870ca3bb07d42db9178a3b7156c2ac91d98bd617c435951d79f4e433a8ead0cf22d61eb442951d381ce221a8e8c1eb20a1473e27e91cd890211828e5c4a723930ba406251c7809e129c8e2c0ed05d203028e1c5e322bd47062418f50a37f12a432e51bd85220912758c0631d61468e02484a51da211842f59123234643428ddc17f02ee0e9a8dcc7991e9d46de2a591990b6e3a8484651b58d9217ea8d9c4b9100546c61dd837ea35f1ee442951ad831e0b3a8d5c02901f209d41b98120a3530c8419183a6a34f13ec89b510d84624432818c3172061469627090cf8b6e433a8d1c55b0941275619689d49d6303ac75851a183aa041c0d2519f8f1a1e64838519d84b600aa8cdc54f110546660f691978a9e061a8cac4c31f3d464e2e3858ca1eb06fc87a915a9f6b05f47da5191851211d28c7c3231f354636035806d074d3fde1018ff6a317130475f518989e2461e421882ca30b129485e518380a6426e252909aa3031f0c10f517f8a9607ac8568186a2fb1ffc3f282a0a2f705f40ba83a6a2f3) (q (ReplayFast.packedGroup 6 0x133c37c9188a3cf06ac8f3541583a6041c901521b8ae2184490d541385f219827abc0e91ef91ee62e08479006a13ac0b281c31eae1e543dc91e8a823003c124521185fa4842a07c51908d950362ed845ea1b7014c86d540b8a9215caa04c6230591501e25d91faa80b059449b50df894a437a829c04920a5473e25191cea4c712ac93150b3833642ca75bceb708b5500e874816ca80316ec26353ff809e13f49b053b183ea12ec2db854927614ff625b9242a7f712ec06453f983ae3d5439d51b38a9246ca8bcc1f522f14e062d992d510924e02842c07321094a1e187928682771b4c09d91b0a7ef1ad437243b7876e4fd6366837ca7e7108c3a453f1896e42be8579070a77312f49dc5145a49245123eec7dd04994fbe8dc8836a33f00bc02c919f0105283e3408a0ea7db0ee4368826507014fae2ed913a8f5f017c03087aea7d3105c22243bd877a0dfa9f3c3bd0d8e0df2407c80f0f393c7e0228f1e9d970ce476580aca7cb1b0c37753b1a762169a9f1c7ad10b90a1e14382b2a2cb01149149164a7c303349168334a7bf3e2419a53dd838e02b2331c31f0cc54b9e03492e6a7b70ccc1d78334995f0b6465753d985a640629ebc1d701894f5616c81d10159453601c914ca78f0b447cb53418e564f1a02dc05b26814f4e28b860d074d3b760e98edca7a30b4c9c453cf85fa3f029e6d08906024f2a99dc4bb26754f2e9168332a79317042654ea783863a9a9e3c7250d654f16339868aa7871304037889508de079c28885a686f70eec1bd4f81808e3e029cdc06f107a4e6c43c84910cd14ee69dc80caa7830f5416353bf8a2211d29decff50ae13f461748fd083df017c0f780c8a777493c0405001803e40029dcc7ab10f219b29dbc027051211c29dac04720cd4ece0348470a76321743d680c8a75f12dc02c84c92482020a9d6cecd01594eae25581d720894ea60068186a74f0ee41bd53a583923f4a9d1c2a5045e09ba9d0cec501594e7e2f985ed0d654e76955929ea737130441e883510f220bc2d585a503ce1444072847505fa181433753998b664e5e25984caa72b12cc2645265892e49929c9c04908c94e4638f86131ec5181e13f85cb0c0d4e3e0f99050a71b130c037860908e14e2e25a84caa41f17cc2f68d96a0230bbc808507d8c26186c4314fd181d20c3483e80c1003e008c7e880e0a0fb0c3424a849920fa483a9c4c43306714e1e2a581b1030d4e1602184a720a54e0e0e485b72703152413c537f8f6618e29bec03508f211629bdcfe5257347f495c51fb8a9220bc75185b722d607d402b91faa6f3016495382411ef54dde254849f0c8216529bac70f0c6d4dce16e80aaa6e317ac2f88d970b194dbe24682e30c714db64f0845ea19715c48658852a6d7043c26f4f1d84e609dc1438f1ca6d33c9c0545367a3c602b291ec4a9247949ee1d5927aa6cb00a40859363a5f208328b6c07122d94d862538460a4c7075c931535f87420ae29aecf250f2d4d6e2558faaa6b306e47925357809e119a929c059096e494c040534180ba1ffa4c5c02900460512445c23104ed1ff61bb87fd111525c64c5934112e14a1626784f09117222c9425355882e08241c884449e6f3cdc05453538c52418a9a8c37512754d3e0d69294a69b01bc260846ea69712dc26553498482090c20353478902117a9a2c479098d4d0e25a84c89e370f0478d8444a6830d2c223418583d6061299fc4b7098d4cf60078244a67707ec8285339839602a299bc04d266b0bb4060533385be02ba998c4a308bd4cbe2128748a65b343469085e31a654ca683d9328a657244448e83dd122d4ca602a8466a64f0fd41fc83eb144d27f64fe932512d60f744b7532593fa0f841f389fe941f0bd49394a0780b2493c041420b86d60dc410549fd92da27f41f88a06941338746524a05a64a283c50283dd14114c969928a0707d227fa992c3e307e627f2980c13b26014c8e39585faa6434134015531f88f200d4040531d807602aa98dc4b701953d0602c8f4101954c6654f847916d542de1b58371216d4c5e18c831d074d4c562fc82ef0bfd4c4e41a84caa623178c6564f259d423a8c25d8f24a61f1f2441d530d8f3220dc264530b8cfe49ca3e3c1370f8d4c261ba824c8a7f1b8c36e853ea27700ec89d5307903e116a0aac15500554c161b782371b2d4c0e3048474a6031b4c1c052ff85ca387616c82df1c39326e1698c9aa5fb32642f18cc6a5f7365c39584ff0b214be6210841d1f1d4bde44c86d7081e4a3c34b87fea5eb13fc6cb52f3896e0332978c4b709914bbe79e84c8a5db00fc22c52eb899200fc94c52e997ba35cc23c8d7a875b1ae41d652e7890a11c2972c03b1e561162971c6e10dbe19e2970c03325bf016404152dd837202b296dc051027d1e0e2258782a5b303ec0da92d1a28a3b8e74f885e88d311a42a240b5816a388c2518e2b1c664b446ee85c11dc54b5e27092cea5ab184c25a8802a5a716cc2b852d1816a388c2518e3303923772857c059215e1e5a967c4cd0c7211dc2ed8464a48f0b940564ee3816a388c2518e330a9238ac2538c99094a38e42598ee30ae24aac92352cd83ce14442d65247814202a405680090c6a491c26540b5816a38aa965cec9030d4b260dd854b030d4b1627592a98a9216cc782c4b31e0948160e6929f23c73b142b740b59bba) (ReplayFast.packedGroup 6 0x4e0c4258fd2a8e712aca3952f58b264bd42c85499838a088a8d0c5572341525e2e19495886e088a6ccc1c50396352a69fc063008e3d9269ccdbf23ce35e23e0c7c11a7206fc0e68d989a731f0469c8d3ea33b09b48ce549386d60dbc13b511385520de4138500180ae444c8005491838a07446fe530383ca4c0c0f0548f9d8a02baa46c497093e197aa45c6e10dc601bc23a53778952196c9bb8660a91307447055487815e3c8c22c54859c6613ac6af542ba85643a2a41c03b246b48d426451118c464442a40ce07039a353aa3fc6e108e944862549120a8fb071c867547b8952196424f858c870f12541c3546fa8de5002a3ccbd923ce2fa2a3bc4b328eb153c401547185220212a35c16522b6003409054658a9e07b40c4545f8c460c3416541a586e20db40d253efa8be092c168803b27dd517e5ad82eb049551560f3873d0b55203e057880f0801511611890c0a87b0ab404a543b85fa0cda87ec55b21f9092e125803b16b60b649f7c0ab0f3e20449f7543585b202aa9f7d4351649430616690c105914e8e13b927d0cc14e5e05493918f324d9641b93618b764e5a9abc5c127494ce6a2c914ca5bb125c24f86608497092c96e5327a55602a2992c5150d654c0e08381a6953b125424e8660899b4fbc26649818da20df21b1c69b0d5217fa1adc6e302b20e9a125c35b0d02092c01d8b25038a02a43cc8837173e2dfc25a84c908f22a721adc623061a0b2411a90d504960d8c1ac835b077e0ada1b1cb250c460c341648237004e0b2c86a836308a24c0c1ab89810bfe1a6c36486d10cbe125407281c524f2260a4c0c3630cba196c24a8703076e03940e29279130225ac4ae824116894c0e311830d059208d411b8023004e00a416590d504960d8c22880a706a20adc1dc83c5260617fc36486cf0cbe051425481e5038a25ac4bd83f713094c0e1b1803b0cba196c24a84a90e0603940e2927903ce02a44bd893b027e1e7410d8fa9153a2e4c7538aeea0af11e492c4add8972415a125c24b15ba3ac62608eb0a603116c79ecf3d24d54b761258adca4ff4aec79a93c8a49b12349264eb780823ada92fc2e52721489625d9224a2ff06c48bf4ebb893e3aea8a1c05122853cb625b8f2ca39b4d9410351b7a64e4c928a4c54f2291452e242927ea1e706c48db4f6b81423daa863c03f287941e6018943aa08f00fc99c501185ca4b725d0c44b21e52cde01f9078960f011c9d14a91897e4c0a49ac053239924ce823845a8fd312ac92f47818c464042390c04f26c11a5e25393568d2718ac8a5440587764c021c3c49d0cbd0e1649989230eba24d21b0d46f0991092e1259465174251ac01d844b01460da41b3838510ee0bf41c382d906c10e1e57d8a910aae016475f84b10f010e1601d844b01460da41b3947106c302ac3cb94550ef9092e5d0862f049601d41b082d105de2c9401d80ab0f3e20443f0838486c351945d0946b018e0d841c38b0710ee188c808841b0952155ca2f910f218d0e1e311946509522e84a228b24870b0e1434b83870d260d941b38363038a50d42028401166e10dc12287e90e4151c616c82df166d51161b28363038a4a543cf87e1102250d459b82df288a48742024ba185d62e8443b928705fa2e7ca3884bd0076112ca2a8780a8e30baca3854738aae418aa38d46b17420aac1b0945f160d51be79e845aa8bf224c118804728de041c1c9912a8f03028c1b483670f021e9c0654ba1a8ca2d1431184a900760b7ca2f80ab0bb61e6486c865d106e2e7c34284bd16fe027c5d0546f808e188c44982312022043c13983d9273d517e01d82df28be02aa8b4c1d522d151b62d884caa8d706e49ae9294a8d34a543cc8837096e16ec26554678e1e1652a32c24b1725518e21c8334a8c31054192545f8f3e1f84a22545d8c46197aa29c5490b4d3fb633385aa8497092c7f68aeea49b15242d9866727323c842d5424b96fe4934a298b9f097a00ec05380c706ce0d8c0bd8b252576071c2e080690f3e1e743cc84851dd61f84761883722e20a442638b450496114c867545b8b6a4adaa1ac2d9286941061689040a8a72dfc25b9453164a4aec25f91fb0f2d51663cc9457906e4e62926c44b01460744a2a924ca8a70744a294f4b808a3d2aa2ac0591539514e23b844b01461214926929500b21e6454a9451906e49aa926c36906ce00ec92692949e233c4433c544f808a513608393b70055512e2e8825ea89312147754fed80760da41b1929f09d63fb28a7c03b229e4a7aa23c5bf099551161b38363007209327f6c1cd1fda1e6aa21c44b1109510625b844b01460da41b3805908f200d42648785107d50fe25382baa87b0da41b184eb02513d260278f48a8770da41b1816502413e460ea8f90a87301548e7543586ca0d8c0e29434a86f15548ec5435886610028e9d1d32485470e16b91c2a3e7070c8f954338b6e50c62a492049d53011c754542f86023b3aa16c2fb059150ae7919080a85346ec04d516582f64592a13d3c91e6a4f7295cc06920d120ae0318043017e20ac24a92b8a61f500498791e6a84b010c17480ed0179508e097802aa84315e4250526b896649aa8dfc623237d500625994009f9742147e5541f80b245aaa0ec5490ae1506e0ea9202a83312ac92f81d90096041c2ab90050282165436683bb05da0df2a0bc5ab0b9a)))) (q (q (ReplayFast.packedGroup 6 0x350c21982ed04623dbc8008291066e0bf47df8499242603126a1cd85086617049d28f6f03ce0a44a1d8f78951f20dc40e88390f1e00d422d85db18251a363468949a6863a32346c18b006a20dc40e845b0bb64df435e84e1107e1f5c41c878f0abe304c547874d087217143468447149e291c29b85210a72295c5268949076a1b9c7849284951f0bb43f485bb151d304e0b28c0ba9da02124b3c21712cd2a3e6c894d30b8e498c6a14a8ba6f64e923f6c5bb29a5062e0c58bfc860f0294a75418b831630ec93b9401106e0c1c7d38f3117a61fb460585c129c51fb693b9401107e1f5c28094190b76534c5f24307807e49dc41b883d107e3cc43e2881d0fee1f5c22c90e909c2302c1838c110c260b6c31d87191826479c2e3926317c910b621c873f0ec50c1e5458a8f018e199416d843303824e2480c827d0b7610b49468227060e059c3f65187899e461c942418b831640fca789343187953de16d94f58e3e53ce309863aa9e320f43fb88371e620b6c9c4901905220bf4a7286390bb63dbaa77c837103a116c2ed883d0fee0b6c9c494ed85223dbe02682ed1edd53963088fbea9c70b6c38f907f839241faa6fc4ab03b216520c5c04d089640fc6209343106e1f14a6f8003000a00fc5ef82ed04621fa461a92c70922184480983cd00de00ac0838bef0362062aa6fd343107a1fdc41b881d0f8a0134225845b0bb610cc176823104e60a4419b94df05fa2f7c7df87e90c22126461a8fab258e074c0528beea9bf43a461a84ab1f56075c8f38bee822f045c3be54d79946322405b94d7198e537c17e8cc9268620f43fb9018a8ef0294a3b54df863e535e0a9921781ee4a028fec8890dcd3e7697e845a9f0f087c07c921682a725940a942218f1222220a9c2211c96088405b94ed29de198ca6b804301ce018c176823101823e1c24a91fd1f2a3f9401581531f39535e73f94df1c553e7602194e329ca3e7404a511b814a446a0bcc17929ad446e2a7911b295153be1108cb6a9db088473e54eb8a964b52a6fc61329bd53a641188710c7d434e05290d2a9cf178c6ee53818a924e02a72c28300860ab4a714f9d87763e72a71cf65074d5386085802aa9bf01042f182d7126553762f18e1aa9b70dac1b786a10d6217e413a54d980c640a2216c42d03ee088c08e822493b70ab415283a686570cbc19589da853f1ffc3f2829ea9af0de496d501985b640620b9c02b020a40c20aec173020a0572a6ac0e1093a00ac16780dd293b054ca4e54d383da40d2a56c1c11fa50886031822101ce010c7b291f6a4ef3b0402085e305ae207c93b893284432b2c110548b808e0ab4a56537b866a47be0f39086a35b00a41375035835e3f4a7fdc3231ef13f2e0ea8f91020e051c10082031f95088624284c104413f7e7ef8f79082e10943ba4fdf884610543ba4199808e1214260806308de145c1188198816f02dc4b2c4c1291520ae16d9034816f534c4158ffb12ca208c3f0887108a2392c73e8fdf08920ad405b89d79c56470c73f40b7898238ac61580410532178c16b88f113ae092405b82290c520c7c7cf8f7921660b3a7efc82b08a2534c260847700de3c74238482b9ff6534c03184770086039c04b8fdf078a2e049bd882b092a0e848f780c09057018c23b804301ce025c7ef83c526f620ac24a849d018240c417680dd05660e6c11a91ad0411534e7fd8cb6a98f152ca6354d188f24d845fe4ffb898253447fd496592ca2e04a68c4512632018c7b280431595204e4098872a99f12ac0ec8faaa99b005c09454cb895653260eb8faaa98f06c42b7514183a601348a092db02820de427b8ff70d66156c92d549fa93e171c392872b1e2e498aa62c501283108be083804d092e00ac92d822f1fed530e0a8810b0e754f5e25593d6a9833a848f354bf86460c848dd54bd887216f4111508d8a9216dc0e184eb211952ee176823101a63efc163862d24f152e696a8834a96f12aca5ac1d72967155c2ca54b18c26124aa57c1c1044d463e0bf91bb1fee463aa56c37904dd52ae438863ca95307b42a785a6892702942a7849323cd005609b801504913da69c1871f1ed1528e0e194a2a94f1cfc52d54a5820e074c0a054a389d6433aa50c1d70aae068aa4fc4ab03ae4bd62e392f4a8eb0294a3a52e98bc60b5c31c4965898211dc228806f08e23feca4f8cb71e3a0ad422884491bfe39f47258c2b1c560b5c90585e3053213844eb88f1016625940d781c10392370497494191ce93c76176804d04623e5c78e85d1289617e4368826ea93f3fec23b937b196d06660cc802a9f37105c2204199863e3e3c7cd819925f208227fdc47700de11c4302846f0a2211e41108bb717fa30ec60d8517096616ec9b08837107a20d47988879105e3fec60682d70bc6470c31c8c3d09220c7c2d381e71ef13fee03782ed009a08c47cb802b187a184c33582fd293e3de2110c06f08de14449bd8cc71912328c9b084b30b7620dc41e8835107e3cc43fb8879105e1f5c11092fd19320b5c8e186391992124418f8ffb0b4d088664485bb0966328c037846f0a2e11c4302804711265284168843327120cd414882fd1dd6026c7cd8c6702be079c0e08220a94308c47cb8cc90c2619ac17e8f9b293f0b1ca4ec41d033208229bdc06301ce010c9bd4a15942e146450a537fa6fe4d82a4dc1c90b6e) (ReplayFast.packedGroup 6 0x16c4a4803b1b21252602d89491c3a3ada4a4c05b1db20b644a44f5d9b1606cc6e74efb8c5a0b224a4c03b12913b669e38eb78966520a4a4c0ab0f3220dc4a44dd581ee3e0a6c8d3730f3220dc9ca4d3b906e500260cc0a703312f561688b7b9f2e386a5bcc5db0f052dde9a188370f3250d24b8c36d06de3e3a499c4b928e9205e438915e8ff71c7c7d047ed8c2619aa3eac4e126f91f4e28881e728a51f2e0378f64860f0c1c41a926a8f8f112449447c385b61c7c31f440b863e3de20c5c71f2535054e30c907c827704ec1bf86cd0b2102de36e854280b702dc0a9818b00b62f521bbc1af02ca0dd47e3405b80b6392a14aced90c79016e02d8dfe845f10d470241498f86534a02dcc2b006a052460c805b052a0b6c219822f1c524e0c0e4871f293621448f881ed102213846d1909d080d08be219804b0a020764a628da3045e1e343c887c51f520dda14ac05b0096044c6158149006a0a543c68fa70f8a207422c845b09c217842ee94cf27062df45bd8b7716f2102c6df810703a640140a0837902ea4a32205c1af233251941e8810123110dde0f681af0f8e466214acc2b0292016c21982db009600d4a67829506ee057c205938303921c7c8f88851109a1384408881f080e116c1b985db131634ea205cb7d16f236fc083804b00de4214015823322810dde219808100ae0ddc6df8403820e3e121bbc5b72706072477d429588660b6c01a844b03da526c81f8e790c2612e449994750bb61fbc7ae8f6e845f10cc0f6854f035e1f4c0af814302820dcc07c81870f963a8440887cf080e3f4c38792be80b730ac0a48c191c560524117805b0f1a3e9c9c18e7480b710cc0a482db183200d43ea8aeb15da35e42db938303921c7c428885323e220443eb84e9080e100c9d28227081607c40b583770ff6016c14a87fe8fab47cc73a422f829200d4255822f0f1a1e443e2881d1f52116427087d5086605940e091e7044e16c49318dc0845f0524255822f0fab364402682db03da40fc1768fab018252ec34589b28fa707b4040821d001a1f443e29198845f013421982db006a05940e08d931b82075c8fa897124c6138422c881723d1052601a822f1c5a0a643f68d7d0096052473b85b7086607248f884e10fa6370c08381d30282057c3ea47d38b6e07b4a6987d10fa61f143c78f7f270d05263f68d7d00960a6401a850103b250646e181ed0a9e10cc0d781490f1a1e443e28fa9030e1f1e10e80f91f890526042808302be003c00681490f8e46623f6c299006a0594042878d010e1f6c16983750382091400b8120845f2e245c38035009a37546be94cf1cee16dc21981c923e213843f68dc3020e074c802814106f2057c11387d10fa620743c7920300ae08bc9bd80c48fdb00d4a6987d10fa61f1440e878f2332116c00687ec9bab05948f98e77095610cc0e08d932992370a4b8c5c7088e25c429c893e9b2707b47f391e69b23532469e4d618382048a69dc2ed04ed306601a8ec10bc60b5c14c88251d6e1e5490f4c0b806a059487484eb038647aa3facfa90fe9301620c874897eb01447e54bd5996e062e0a980b729ae062ca778bd517cf12d472c4bd5831653b4a778bd5006a2f9ca6e8def1baa184ca7c4be7831653b4a778bd5089601345f38def0c262fd46f485b3098a20dc41a8839103a4b1ca3a878f21d2002c6c994151a8d2fd602684c9089620dc41a8f31103a51d49be8d9309c22fd25f3c18b29da53bc0268bd5006a112c2648837106a20e45f38fa7103a1e3c9be845b09c2176c60294f1183234ec08381d30282057c6054d3ba70635a260cc613270651d46d74c05a70639525f3d4ed031653bc5ea8035009a112c41b883510723cc4043881d0f1e4df422d84e10bb639643098bf51b222f9a5fac4ab03ae155c0628d610b292f9e30994cf28ea34ea5eac44b17ea307425a8613280220d4a3a8be7280220dc40e8f311f4e2f549c18c1897ab3b04602804d0956155ca6281d717aa031497682d109c2519c31d54f98bc60b8449954ef831637ac0c594ed29de40fca6ec03529ba51baa78c7b91ca153be0c58c1aa9db062c72b537b84ae00aa78ec60d08e9062e78e937b24ee062c6ee4f1d83163c749a1903f1c213c760c5937b106e3c7481f8f311c2253dc7034f1d88a212ac260806f009a3c7417682311f5611d43f4802b03ae53ae28b8515022151560838208a6f7062c70747ed81061a362ed94ec8317062c34687ed26f649dca2a8f4d1c65515641b94550b82538e7d38f3129c5515693b8e32a87720242688698a6f74dec7a68e84a6f720f43fb8e391eb70a649e84da989860c7c40a945501c91fb63f694009ac30b447ad47ed8d1a1fb441b881d107a1fdc41f87d71ac2062c9be84e124ee357ca0c85bb1b0b534c6d34d618316059454747ed8d1a062ca008035106e20e441f87db103a1e3c3eb937d09c236143f68299010a020c0af800f1b1605263f481d905a205223f6cd6128321fb46d44d8590721e3c0b28085053238e2346c18b0d1a3614a00528d9f5640c4942c4991f7d3c2616d93889d1708cc2ec4d9189560bb40b2808505220134062827103520dcca354d85806a53ba6a1c51129512a3e2199019038247bc10e468d831640fc3468a8f26863d347454a8f951e00d441b881d08b6176c41f87d710721e3c41e87f7009a)) (q (ReplayFast.packedGroup 6 0x534639186b2a99f206c4128ea30f2a4842a0dcea3283552fe2549110a977188c2548d970cbe1c9c35984fb1d7e163c25885b1098d52e634093431a69484696f92111fc54c8617e829106ad4ade7518fe29a7712f42a781fb256d2de62ed92a68d4b0b9c155804728aa4a9c118826f29161b442fc86a50d52174c86082c9020e0c2c990478385ca18b401d878316f20714057879b103e116c2ed92a71b212de63c182e5007602ac3cc8d3a8f070b945bc82e50f0552ce20c867c96f32de43165467883a083275bc3711d6d2de65bc92a68f07539c3c1545586d60dbc137541b85fa0332944d3fd1e6a4aea70ec107283521ee1878f8e8fd71fac14e462d9c3a30ac70e803b1bfe21ec71582e50f0602ac2ed879b0f1e1ed49448d2905ce08c4186900120d60b1ca2a862d083a04bc6bd81bf033305940cc412f84620b9c028921320ce09dc015812f20414a266ff803b01561e5c7afcea3283d387670e928905ca00ec7af928718794a2670e887b181938761729289007602ac3cc88371c3a4a1ca008e10a51300ec0558799106e4a24a0094e69f4b0c3c7d24199810a0664a355455a0d61274173830d20020392a27c30d1ef141761b9905ca23b207488e54358e3250b621b8406a83b05440c053d386da0dbc16753c7862a4a029ddc611061a41aa262c5b909893c8e8408f23166d4ed62f18638a6f7178c05a53798976200a9b4c71729e54bb63048692813f027c71e52e98e3253ca40bc8170f3d46c636891b0a57f01a423947318d921cc2953c2ab2769223644680a8953f2a8454f83a6a5374a1c69a52998c2618da946c1d11b05497e02c93ba8adb15242b6521fa9724d0a901c81d106a20e422d8ea30f1e4de28f8c78d0f4a4a9a6c4c1cb03a236228f5c4910ad947a61bc916ca0773e3481d915ca35722347c6513d8bb644f28cdc6dd0dbe1de28c7c2e31a1946263099236911b12f402c87970f363a8c3c780c9019622340405141897e1dec3bb86ed0e8645b423793d308e1446e84283a6a13b00ec843c0ab20fb1e6441b92f0a0470fcc47b5017a1fa069a7fbc4e11fe34a642644fe783a2497a446c14d081a0c0c4464fdfa0c619f42aa8ff082fb05f428385449f97163478bc4ff1e2d3f160e38fc49f8f06b40f694bc9f8b1c5c8114f87929207b47c34fc38dae1b643344fb597c213ac61b4fa183aa52ca7c1c2cf1f86405a0d9c1b301513dfe25a92ee9ebf12d491a4ed99d2e224260cc5b728392f5617e93d8825f04bc8a1419985220dcc138405b8332016c725408b9266370202dc08b0332016c01d80a701ee4a0417e8e7d26e61e7c3fb90191bfd2a3e28085c708d104160829454822f045c04049d79af6417c6e0488780a23ed230dc0f71eb1097e17d8a1c811706640458dfe811b3fdc7bc408b80b61214260806308e211bc28b81990076022c353825f02be05fc0bd861b26e61e7c43889d700764dcc3ce8fa90f361ed43cf87f710e20b740af84c100c611c435393b7008e221c015808d17aa457c5478d7e97ab00ec2ed8ed91af5186e4b28d7d037e3d3c3ce8fa920623de40f38bd484bf00ec73e93730f3e21c44eb803b26e61e7c3fb82dd0982018c23886a7276e011c443809b00560a4412f8333210e034ca4e8fc2881706b49b489488117016c0cc803b014e1144205861b05ba4dcc3cb8ea11832112417d817f090a130403184710c1a0acc6c8896511fa3f140458f5f1eca463a30dc17b090a130403184710c1a25940538b871afa52fc8c78f791b86079c8cd440b8816016c01d861b26e61e6c40f81991832364422e84e105ba1214260806308e21834237851712ca029c7c18fa104120c7c7bf822900460dbc04d8ff705220ee474d898b1ab53f167758d7a9f430e34159809b00464be27c1c1e703321304242806300b6186c16e803b26e630643cd881f1b221174270879d1f521e5c75084710c1a259405381bf229e52f47af831f1efe08a4011836f01363fdc14883c71d36151471885c71c513dfe314942c9ebf479c6e04ed9837e46aa766c5bd0872089275bc36b028936462f18e2a97ab10cc10e461b833239f22a6c61b0a9a200a5bdc557034d25260d691988333252423c819916f6306a2ccc613014202ac3cf87970f3221e496a88370b312dee02d894903322dec23b8e5717aa1e6441b93611bd52f562608063096611bc288844b1cb237ac30985bb1e9e446c6b5944f1b612dee0cc805b1cae2dec01d8deb272202aa5bdc2d105c62dea2ccc59927151fb676693728333016c4a4803b17aa4dcc3cc883703325342374c4b50fd9066602d8bd5129211dc0cc84c100c611c4237896500764dcc3cc88370f36207c3cf887105ba36445938ddd29ce4ba48e1920b09664e6431f86111c2213842658e070e1e4e3430685b10b720c7c70986e91ef1364601d8eb68dd31ba42a28fdf23751ba630685150a2e259437686e91b220e9c6cb86b30ce23d7a0ccc94908ee130403184710c0a016c01d8bd526e61e6441b879f10f21e5c05380a108963b6425984cb0332384430992d50b3316643344ed980b600ec5ea8eb7a7224dca5f3c17b0a0215125eac05b05b2016c01d80ab0f3220dc9b08e0e9293016c4a48e5717aa0b945f3948297ab21ec5ea8eb69c3b12d4a414d918a2a145c260806f0a4e1bb437484711faa183443a83a69293) (q (ReplayFast.packedGroup 6 0x1faa83ed07d0f35533e34294cea9f31a1492e54f18b824e7292ec5c70e5a12a4a3d925d0cb14dd62ed9374a9db13f42e386850e5a48f4a3d94378aa650daa67c72d0cb5444e0f691e70a9e444a409c1c106ea0b8438c8812a977188c88c54b98e5a171c509d23d14261642266c4fd00720284251861305c63d8c057870f0f3e1e5c43892d522be151c2ed858d08be16c45fe8bdd08ee13328efc4ad23bd524e7588c2a916b063c0f0437b86ea231c1bd88b4a91f24bc99788e29e470b8c7914813a86a204c31f545f8e3e15d2a2ac6cd070541ce2189072a89321a48af542d88ee4f0a9f5cfd119191f8e3f18638a5134a248f353c188ee3c7a9cbc0491ec94e3e175945ea70f06e49835377835a4e5a9a4c4871e3d4c1e01c9332a5cb1a148885289a9521f3442e524f8b8a132a908c049090e4842893c49d092a449a908d1bb012d480e01e81c106ea04823eec1cb06ea1f740574af78f66457a57acaf715ea0e9a8f8cec3270546ae6638f7f9efe3b02558cab1155e0e9a8cfc30d220544f60239454a2271f1442b85aaa13b12442d5507d903e1172827c37b0139411e0d78c8898df31bc0e08c5c9e271a7c78945cf80761e6440e80a908b611640d485ce8eef171c39687769f6f056423a4f5d905e514a7a0c50124791a9e37086a69de7008c8814ec9802e0932353c6a7237533a695580aa96f3190c2c64a138aae076a27dc4fb02120502442c62320d608c483e482580d251223cac1b9038a36723c2c05922b50a8e0e581c51aa109ee27984de84230aa415183a682c70c2c9e0412f83d63b249c34119838a07447044115825e045408c8163042250ac84e8e74842342746bd416382320454097816304222e8473a42119af6058e3c1832704222e840b18c3317420b7c0e593eb1c65058e0e581628423360c9448d4e823304540978cdd174234b208ac21102320454097827b297e176c89d8309839607146a7427b89521a1413d87851bfe3a040df8f4f22761e7c2ed88110f2a188c17592a70cc238ac38783088f2b0b7c9538e2a8f0b4bc43c2883684f700ec6bd908725e220dc40e845b0bb60b7c9538d5e842304bc08a81190f060c9c13d8c2b1af608446cc816284f712dc9f7803b210e4bc441b827b0f0b1e64823427b97ba2bcc13d45cf8bb613849bb41199a5204bc66e81150952411c0e58ef2822b04bc3c18d330f0639f43c18d8b064e045461d909d0f06072c16f913b16f238e208acd8b17423a1425b8b9d173600ec84e827b02c60b449a28f5d022a16c42ab811886130dd4a1642118076112c05592e50f3608449834077848a003403b812084231af4055879b0f1e1e5c050821082c700ec225816284f700ec901883684831af4271815284770c248dd4211a076016496f83b1022e05a611e827a82c744ec44280a90f361e3c3cb86bd014201648cf915d022e09040b141198232116208ac0590076112c0508825103a1e548f8915d25be08ec08a8784823301640d4803b08960284270811d0232163c8ae8f4109321e3417e801d04520b220b1c16904f504be01d812f0b9e33a40b1913d04211bbe0dd8f24842300ec10880ab0f3a3b0c377909d1cea37fc0e382eb0cb61c3c60c46ef842252fa1acc069090a026c37785448687413c8604211808a00ec34290871d0237fc05592e50f3e138440882eb02f6084473a85c3090a172450942118c4612a48b986610e1e1c9c0e284372182101c1b9898a82c704bc01d913d19d204bc0b1909d1855058e089812f0b9e33a41088163007602ac3cd878f0f2e3a8c053909d01de4b7c14882eb24220d6425e830f1cfd058e01d80ab0f36207c22d878f0f2e3a8c97293ef089602841938681210e39fc6158b831cea12f48d5903b00b24b7c271834305360a4c11e816302061df2108c5cf095233a40979111007602ac3cd881f08b61e3c3cb8ea30f3e204425493ef064e1a048438e7f0c460bac6158b831bfe12f48d5866120764b7c828870f0422083c9a44343876201647f180c904fa0d0a779d13b0f32176c41b94b922213876175865e99d304bc01d8d2901561e6441b8cfd19d23d346964ce9825e00ec0558799106e173ca5c879b103e116c2ed94be954300ec0e8948f111b1c6c7db46a583da33a22f3c49f0b29173e09787830b9e427473e45cf8f0634ca13dc27b0b9e179a081d1d1271e040a1a1c14d081a3bca097c6a51c3a04bc9f582d1007606a41ff81c507ea074402882ab28aa4a9c1a185db0be617b422d881f10722cac70394bb1bfd092e0e280a8825f493c70e86a505be04bc0e294ce825f0144168824b2276176c8899493111a196c028878110ee419c381830b052204bc8cf8aa122d9223601d80a90f3220dc193868125e230ac5c1888d1cfd533e9278e1d0d4a0b4401d80a707fe0fd40e894f101de37fc5fe8e07096e12a4a6794eca9e301441a1c877067e0d141a190670c8e2482927cbc91a5238749438d350d4a21dc118805105a212d467e81c524b244ec69685db20fb12a4139833f2221387616f8d0d20fa3874715507d85be4a9270ec03b20f91a9616f8783007611441938b9b173a34cc71c928700a21a947468c3b097a016444691f10372074440e8dcf1d0a3e4470e81e7249d53be38d8574a7d74fac953525f8976497aa76c45b29bb176c88854d783d64e1a83ed07d0151) (ReplayFast.packedGroup 6 0x1a841b5823906ea0b842f186011405082e0ec820a95ab0dbc1b682eb25612b1e23c811495630aac89e41a5834a2c9a227c44f1d4d2ab63878570927b12a488741a596ba0e541cc81a504122ab449e839507320824758836f06e22c245638ab100de00b40154ac783da2bc456386ad072a22542ea8f79062a0d043a58ad300ba2b4482b877715a9415e39f89ce95e306b49c89070927b12cc758836f06e224f47e8806f0056014c5788aaf150a415c57f4af186de0dc4037802b00a600b475881b103da2ac45788abf08f25422578c5bb0966496423b90ba95634ddc53b493d9d622a7c1cc8395041224f4556c0e9112924f67588399071606042af85bb09660db41b581dd155a1f4441b8857280211dc57881ed155e2b8c3e08165044e24ec1ee893c955b0e5c1ca838b07321e643e294931562479c55641a58b762d7475881a5172a4c649358837107220fc3cc8fa7010e1e3c3eb950d292650fc7e88aad038600c40b2946b183254461f98226a87f3ac435886a1150229dc8f981c301d22a4c8678ed3009e50fc25384e105ee17ec233550d96ba06945ca931924d620dc758836f2a1a543c8cf8aa2aa1f3e9c9c1550d96ba06945ca931909664964a84550b862a130c30e86810cf554269358837103a0dbc1b8806f0056014c028804b156e2afc760919f15a1541e83891f10f394c66a838eb106de0dc4037802b00a64c62a83cfd115963ac423b81a50b7612cc1b6837103ca067c0f394930f2e20bc57854939e9e495c54050bb86de0dc49a6806f0a2200aca29802d2176215a54fc397072a0e2c1cc8a9e95e3514c288934c834b3ac41b683712342155c0d281a703ae079c5658af1035216ec1cb839507160e6401b80a90f3a3ea410f8165153d3cde01b8f369fb73f6c9a2509586de0dc484a545f83ae06929bdc36f06e2011484a533180c64e5a991c99507d2261a7cec069272d364617688f891930db41b588c9118e0f7446541a58aae069240bc4a9226a1cbc32d44eda1663de2045c2e3102e49ba02ec08b00ba199492384ed1d622edc9b08d91106e3e9c9c18cbe9b234d8441a8837103a3cc430985011f3a4c8c63881af1b214c8e309844b126631da7cec96523420db45fa9323266218bc23c80351f394cc61708c92a64753cc8af870f26223e849bd8c92a48f4d84900c8370f3243d28d5c00b00224b5287ac1c5248d417623c87828117022ca4944ed80a601bc26084ec9eeb176c27084649b233a8449980192331022e0458cb69ac30724a2f481386763de22eac5d51129022e03784c100ba1994045805309db1414240846508e24edc43389e100560e6c0828f78889b1304240806f0497014ca26408b80ba00bc125808b0f2e02843098e751cbe112c8d9408b838a00bc30980a90f2e3a8422684ed01151c4617292e8889b14044b286130c5e19940ea91a1089a0db420f85c717ea1a1c22489a513461cfc6c88e6489db112c00c91991b6d11360ea85910e1e0b947b1405d89da113402e8eb10902204c5d485bb26c235842a48bdb239e00b4388481389023ac404085bb10262ed42a4938b1ac301bc26084710c0a3dd428884b5107a20d443c882f0dd247bc2d348139d6213042408f750a2e01bc238862f0cca13f48219331175e176c2e888670bf60e3c36181810a8a171c4098bbc8bab0d147bc44ed89da113402e806f098212d431784811eea11c428886051ac216ec9b0939b0e7e20f441a8c6d10f220bc37482fd1ef2079c2d394530a8e319494584a309fa410c2e385d526624c8c2c64d618b764e2c41b8799104f07148384711898212047ba851700de11c43178665094613f482187112662057c43389e10ba217ec1cd8f790d861b2410485450aae16c42ca938b035248e2276c05d089a02040b2806f09823ac424084710c0a1c442dd84ed038632fa388c06f0982120423886051eea145c3178665094613f4821933110ce27842e885fb071e0e6c7bc86c30d92060410485450aae16c42ca81a909db4e2c41e883f0fae21e410f91ef0dd111366bd9493196e13b402e84511706113473a44ed89da32da316c5930a3216522cdc5d50c1d13b602e8eb10cca18bc0b281bf1e9e1e747d4806f0982473c27e848100aa4cc47ba847113c217442fd851710ce3de4361838f03ce0604900821e88f720bc3e7444f83ce513a226c1bf1e9e1e6c3da90790f3a3b0c3cb80a10c2646cc8678c19089e004422684ed0e2243d43c4882708f506662db8e7a80bb166c02e8eb117ba3ac40408bb680bb01746b9805d0b3632b4040d3911e9d01762cd84b50c2618bc7588327089611e401a862d235613246338acd193220dc41c8165103a1e3c040937d08b6002c27784e70bb6177440381c1096a132441c878f106e021c798805d03321bd43f5c2d129e518f6121823f22bd01768ad805d02ca0214a3590790fd5166e2cd8e5f196e36443098d7b1c5606fc17188808b373ac46158cb71cbe35ec758862d02ca06fc7a787970142184c22584b910061e747d4859b0f361ed43c7879f10e200bc172863d001a01fc14888810bb6114c82e812a8c7b3584090845307e618f22cdc21d0b36089a13dc51504f5541621e8708931745ec4c555038bea436aa80c6131ed553fe24d8594a9fb4b1ca28443f887e1deaa7dc4e10e4109ee087827a82770eec09d47eb8752))))) (q (q (q (ReplayFast.packedGroup 6 0xdb488f46b1816202e41b7836d0d620bf44648aab06023e3c56948c995be1ac417e819101720dbc1b6830111920b747c793d31666184424c849f11ce02ac95e8001132a2c32473c4b706e21e7c3cc8871106e18e431d92f12792132c3878b990b62163427e8b7308f2178c552889316a523261b7836d1f1e2e923eac837106a1e647518f2c8d632c9c05c832715f20b443588adf096e1f5479680cd0f3e1e643fb8837066a085426547d58f4a1eac75187990fee20d405683350432132a358c0b9064e2be416880b115662aac25b913d08664f820cfc4c3033e3a5232bcf8928c5180e7ec8222833f3e64071419181722c9c21982bf06de188c1b682cf064e0e541c584410162180c0c880f701a64dec32b819f0d62076c3ea81e48d630db41b5932312f5067e1b68371035207140d7819f155d195e05880b9064e0e541c584410c460afc59384330c06064407b937b06de0db416780d309820dc4327865709421ac40cf8991038a06bc63746b18b0207920c8c4c106da0dac53e890b122a225432b83e7094223242c0819103c1180e15f836f0c460db41678781072a0e2c220839706d603cc1928a7d1216245425f86550cae0f9c7cf891b119216040f281e126f6064415888dd15aa07d456c46018b8200fc8e984eb09164ab215fc36f06da4ac2058cab7016202e4193894515f102c605c82bf160a02c43008327072a0e2c220839705620b443018299168d180e1b6836b11ce23a41ee86028d4311e493b4601864e0e541c58441072e0ac435886a106d62a2454682d3086623e456a8a7d1236195430040b195fe0bc405c82bf160a0c9c07a8aff016602c41b5837100b62b9c85b813f0a3e14d49a64aff81720c9c07a894595c62512573c399071606041cb832705622c5459c8a9315ce0a64584816516ce24dca2f81ab15fd25161c5839701720c9c58282b1057e0dbc1cc837100b62c545b88b3915260b5c14c806f0056012c0c08ae702ca2512582c04d1eca2d0c1768b04968702e419383950716110415f8edb16862c545b8843305b636425a1cedb01720c9c02d82ed15f12c2e15c826e960b02e4193836f06da2c12584c1c328092be61cb839506de0db416382cd0c520c9253ec36d06d6240e485891507d2248215fc0b9164e0c9c1ca838b08822be455b80b9086618a4193839707162c2416882ed057e0ac4301890314072a9414c8b52920702e421982d107160e5c19382b10c06280c07a8903060229f414c8ad8940701bc5014b0994060dbc1b68ed3160b0b1c06880f495f32b8c05c8b27064e0e541c5844106de0db416782fd059a0b448098a0300ae0c9c1cb838b08662adc158860315f22d3c80c87ef1d4601bc98d8ad895f310cc1b7836d059e0bf402b8299154640643f887ef1e623a8c57c931b14f92be61b6836f059a0b44167836b063e03445528ad522bd2b96916901895c70dbc1b692b28c070db41b589d30c0602cc4754ad591d6090c4854ab181ea405253bc04f05f22b5a0d2c4910ae502e65ae81a5164e2b5405c4a03809e3d9205cc0b915bd08162828720817312dc05c820503d606b49f88a7715c611dc5588a031e9e4a540548a81152600040028f5122fe2a6a558c2d106de0db4558806915ca0b1c9cb82fd16720334752929495cb0b441b7836d007202a43cb941b058d2b8e25b80b9040a07ac0d69401150b20dc951883494ef081405c81ad26ba02b2501c205017206b49ae4995a17606a405687398f2e3a8c8b542059612081405c90bb0e721e5c751941f153d1ce60d49071015a0b945514205817208143cb8739217606a4054802d21291ce6585926f15f22ac416881c501590816102873916121f561b6837116f51ce61ca839904190816751916b01720e5c1ca838b0732015c0008205172e071c054939726f61e745b88af504173b0ca51420580ae4e5c05c8b6b096e028c10285e326f642540238b4315ca15248474205814e4dec10281e521750816582914f15c502e65658ab714ee3a8c10580b9283e2a6a05cc2051596082c39c8a77096e0dbc1b887d503a6265402b805915022a8c015804f009a02e45498a0315192656751836f06da0dc406480cb03ce0bf47d881a68fab0814565820b0e722a143ea8aff132a11dc390850503bd26562538a8500b24ff441c878f22b624d45714739a1762c14542873915fe1f563dc84790fa91ce65828b0b0d5a1a841b6836b1dc23d241a587390e3e07244c4898507ba265253bc20b106a29dc5ca4abf807a4c22105cacb040a517c255820b15c62afc3c5931f238a2a1298fd45f00b205948ad931f08ee4ffc57f4abfa8be12dc75181f5157d2b4625591c4957f41445428ab78086425253bc4b7279126ee25b81eb20a2236e751887b906a4f22102c3950732060c10288db10f5082e025820a91b707ac46d836f06da0dac17482c706820d144d989c707de26ea46dc36d06d6236c46c83e505d2235a43dc3950732060c10281af15a207ac0c184b70d621a841b8887b15a651ac8e880c914ee015c449937b272e2adc30081db157e178c4ab546b9d4616eca1fc835271521ee1b7836d10f52b5656a8b5ca6330124230513d83ea2aaa85dc39507320db41b8820d033d415e17a8ab095af0dbc1b585f504ed1f562e0803515ae2b8c9fe9253009620dc0af881d0faa3ada501c62f0d62) (ReplayFast.packedGroup 6 0x1c4085846f02b21cea5b5c02121412d9e27581cd23c642025b1c1cd1d8e42025a9c1d1260d2d3e9888c9296970084012809896933b945a48b478eae2d1a5a4c74f14b12d1e3ae8a72911f20a44474b45807641f40574b43a796032a04fc09f1c552c9e0e191dc95bf46e43d24ad98aae07542c746778cee0a342cd4827a8fa071c8ea885300021e8492a41b3806e42ac79381b283e706fc77f8f4e818b039c9d540b58e5a3f7204fcddd1686326404f8c0d15be209c6d393ab01ce34340fa80b50086075c06282d101da386c9618b4516924d8441e88350fee3a8c0f98ad9164e51cc71d4b439bba027c6068adf20aa388c599c1c527224a5256fcddd016a027c6068adf217a388c5998c99007638cc59cd45924a92cce04f8c0d15be209c6d3810702f6011471981d31bba050427081c925512b7e71985b30a92027c6068d5f1666326456f8f0503863772599cd5f1c6616cc96180b50172073479b84e1290a11dc98c8e22904f027c60680b5104e32645998e331672012424390bd08c2357c27080b896732ccc71988271932388ca2c9296966737744138c99013e303482a8e230a9e4b0c2dd81ed035a220c94a8d5f0f2e1e743cc804502f61404750882f1f5220dc7c394a928024f9c28884770a81209e6ee85bb013e30344138e3923c2386c0d794d30fa21f3c7d487c51e4a20ec8f38d0d2802357c07380632781209e6ee93650c5e027c60680b50f8a479c6af90bd1c4618f46869361106a18c60d78f24813f4b0c05a809f106e20d43e28ea30c6237744138da715e2479c8e88c991abe34343fd89351c45209e6ee86311c72027c41c878f106e20747d38799104e32645998e2308f200d422c84e12a1e38cca0c8d5f22b601643fd8d0c9667013c59991cf1c652cce9c18e389103176c34b4827805e4a823fdcfd100b518c66ee809f106e1e643188827193118c604f88390f1e20d441b881d1f4e4b0c5a28b490ff6388c2258479006a116c22c86bd1102157c2719485009637740e48c190c6251d49638da700165052440cddd013e20dc71987fb1c4611e401a881d08b2138422d844b107e1f5c9618b45169216ec4408da70aae506491e8d5f1c7a05940e08437044d220635e8835105e20dc3e2854f2952479ca3a81ed282d1fee04f883f0fae20d475180b516962d1c3fd8e1b110238cc27e86970be217ac6cb923d1c7a16e459781d71b0a3772597c6971e9219542ca4881813e20dc7d385b311022be6240872095af0bc493941178062045a440c54909c2141456b856e8ff70bdc7698ddd01d2507c686409fa586027c57c84791c4602d449a8d5f08ee2cbc64c8b331c72220471d84bf167238cc94f85490b6607343fd879c967311e471180b508ee171c27e91cf08be007c23885d10bf61cac2c685571b4e2bc46ee4881816a184c9cc8e3309fa117c2ed82e503962202599caf908f2388c23b80b516962d1c9cc8e330b8e13f4396858d286e117a597caf908f2388c23b93ff273238ca573c0491da211843678ae6964f0c043148e3a853f0c0419a41f383de032c066833327b601840f9829e962b188424e806920a62a0426a846e961b3ea42cb4b0b80964542584c3630cb12c162198e1a825f1f14751812e95ff01a4238944b01312be696184c895eb188c573c62b0bf52b7e2709485270a388a56cd2c3016a0334064830100b2386c8e28c0c95af073c6af4ad58182008c8604ad385f623fa559c5c127922abea71883695570b749ee879f0f3a21c4761909309223f12552ce9d27b92a8e7e6909720a518c62e686310de6218a54dc22307c63062549c969016623d2546c02f015d05ce118817295130b6416f8e1693fb06e40e58cd0930f27f48db898712f20f7c4bd498787de0f944c349218e9e24822ecc61f0bb114ce29992c0950347647e64a7d81c2108406f4a03940652046444a03932a32fc0df8d82932b070c0e38c6692e3011c13983b913b64134a70494589521cb4985491b837602a248ac1b905b202ba44bc04d112d242e02c93fa86df02c45b1436d86de0db417382c691d301bc2608470830f1f140c348e7872e0e2c15c88ba919312dc7f148bb86de0dac02682f904dd22de23c934324924222450c2991d9d1ac622981288c7b3ac402d44cd894e24d21ccc2df015509d61cb838b15ae09d417a82b884eb0dbc1b585f504e908661cb838b06de0dac5854077801e01da0c8c62327a5036617e8970817316cca1840b1872e0e541c5839901720c9c05881910d62016c06c8b2f16e24cc407b8aa304323d9402a8053169e0ac457a81810532059445b421980de1ac206cc0b9064e0644358805b01b208649988d3f1671086605c88e705ba0c9c0c886b100b60dac1b88219106e1e6405692311f1a02ac0d48a81152600b42828146843308649ca421b89fa163210cc0b101720c9c07b88e705ba0644358805b08ee01bc94084c108e23d9417e8605005a02ac3cf87f710f20ccc37488c9140601545b940d981721ac4058832701b2485c05c832703221ac402d821881b302e419381910d62016c06c8219a6622daa06cc0b911ce0bf47678299229a1e7c16e87f7066a1e6441b887104720c9c0c886b100b602c41b7836b01ee2a24549831f140612d49c5863d2792086410d821511b222ec46388a11536133406c812c91cf02c456548c986de)) (q (ReplayFast.packedGroup 6 0x3b8e771933a8c1b0a0c30682b8830f4cec0fd854f01f6061c3d249a793c223a20aec15502b926867928848933f26844d38759133d26863ab87611341326687382768a1b127c28691a68f4f11e402c8c990f4e4c6a9d1c623094a1e0411885f500aa4e8aa86ca7d041154261cd82091ef118361c6832480e701cc3068470a8430bc4a04537985da4b8293dc4ad05e24b82754c069090a3aa23c4c0a326f102fe02680be82e701440b946f991321be43c486190e81161e2c3942092cf0f0c78c494792ce251a858c421216116162c285c88d8f02cc0f243bd828a014c02885fe82b71b1c1de415582b6055277bc14d042649ea267c14f099e047c2898ef702dd540e9618f0b0cbd53fe25a9446a9f703a415d488189c22202a73c0210341538e25b84b518b1536e2ed845c9067184c25e8832a9272adc56054858a9216cc86554838e3e432aa40cea5121551ae0d681eb117d0e5e39f911287170e5c1c582b929b550de16b809ea86303a476951ab8b6e514a5a1c301097a2d0a432c479275d216e25a886910623a8c180889f1d6a03342d091aa8bd3181c2e5886510b617a2795c0b11701246625b8b429227244c1ee89189dd31ecc265496188f200d402c84b7099249d44b093af106a09f41d88ea31dd203243f28f1d881a05343ff4d0d88f2258257ac5bf0b8637c24f6d4311bd1117601d8f2b08b927ae57a82ca8ad715ac4d1476f8ede1a424b4c0f70c7a03ca4b1c417082a50da4b0c4b71a1915a602d8e448acf3c7411a828b058d15962b389630ad215944b0456793da27c42b3896892c727ac4b1546780863d4aa31d4eb0222136429e50598b6e4162233c4a508cd50fe23c9482a86f018c06e54318b6e16cc6f354238aae1632a0dc88f08fd50666f985bb1cb9372e24a94fe9b3b372c0e481bd1b39372e70481af1b9527ae4f5856b13e1505e20b82089e3b08d40154d9580e612fc78e4c5d838a06e46ca47958f2a31722f3c4990bcd50160e68d72a7f70b9c7de53d3976e11e465b53cba57e11bc25f8288a08f4f2c8238c76a79706e40e28d9a9e1b1b7436f877098cb31946cd81bd1c0d31960e481af1b91317663c81af19151f063e08f0d18ba06f46324f0d836a3c32036c23500da535281dc02f20754f063819282a76300dc7f34caf85b632ba9cdc52908e10a168ce8980827304e4a114281850a0a029cac47729f53ec60738fb0a40b15242d99204a6f711bc95f84bf28953cf679e90e8a1e312b487853658a924f0a8ebd1d7265312dc98fc83727914166a5181c310a61f5c10f428f88da11bc2e8828f0d66219c2ad862720c52de602784ab20b11426255850916f21a5a3d7c4b70896444c39f87ae9dff12ec77f531980b24ec292fc1f524bd44e601d913922d54c4631182ef0f0208c432e865f0be617b41a187030d6615642504fefa4ae071c7f753098046427a970c04301ce030296ac1f516e14b3e187900ea30309748c04281850200aa961c7050e8948162759204a58306a48a84ec99d9204a2835c28306493bee02a823120d60b9c77d84990c5641ec99486b3256b1b4c13b4ebd89863af2959c72d0b21093e31182ca848f00cc03f4007849e001c12352b18e164302956c09f2547394414c8c32a54307d467745d78d36175a94bca3707ba2942357c6af0d52157293bd4e71c1d49b61cd838d0561492e17887e8940f07ec503523b896e04bc9fe50f1809643c27eec0e71fb948b62529052a42714448fdc4bb038e3bfa8fcd4070f2e495a085cf912342075408594669d3f06b474f51f780764dda896d2d5287d3a7e7928797269d2bde8968e9f2675227657b938a8f5f07ac25b80fb035616ec8f38f250926444c96887c90f9e1be420786670f52087c947916b02ce1ebc44e51e589d650ca8f1c5b7240947563119444a3a70b3c8dcc029034d46de04e809900ce46ea191c3231d293ba613e83291dd146061dc93f4a27b0dac1dc83a6945709749f343eb87d60f941fd83f913110fae1f5897907fe28aa1f5c3ed07d62612513c3fb07da289a88fc3d91f053b961ef83f707de28aa5a3cb491dca2d1c52d50c980d2120c02490b50132147ca2592bea17b5004924916aa16f0bc4850c0f51da5424e17487e8a12345ac9249360a11f129c073904495031294540507d8092120c034809aa09b0a6404f50158bc6027a71cc1ed1c712d2639e8b4884eb015413a4fdd8f9647da0bec6eb02f9227e25e889e8bb317b42ec4fc5820e479213dc55904f53ec699892b482bb01940ae4b1d81622c725c3c0b1170d3e6625c939a9f0f129491d4f6180a2484a79bc70509413cb63768f609e4f05945934f059dfa4a5277fd1fb27621e5c9364ecf83ea4fc2763c04f239d3a762428f1e9c7b12dc02c924b268938ee25d80a31d46200c008916a9c73479c2dd81ab02ca4602719c613097219aa715d3670f3e1e642708871106e4b3a711cfcd272612548484e1b81ce4052097c837025e20d26eec0330532020a6d3c4ad2a05364617886608bb308cc30485d89b0b03a402d4d5f85324b82686c4c92482457264cc0350f1e207c86492de98df065c16640e38986038a606c3430cc12016309880522bd2e9617c865c973319e47889036972f06a42ba4b9589ea11825bdc4e108bd038e7ac8629063e009c25080e321663e3a5b9c23106852dc625e91f88217) (q (ReplayFast.packedGroup 6 0xaa1b4c623059d0d9e1b383690ef90e0636983b9070153363da94cca133426476841bb83f612ec0dd9162938b1b4c78049c185b24c724dfc9bf138a114c4e04fd78ab63f5a806c6cf2019220e2a58882aaff07643f4855712613b261ba8ec89263041c02581a11f8a0834160815682571d4c3ab8930824b04ac0028124aafb492496a557b837e16ec9935239a472527a1f3c917119e0f9c4884981877209944c0503d873601cc3a54f3786a240f23a3d0371e6e1d1aabcc6c30a064e4a79fc47726993cbe79f81ad1e5d3cfe79f8d9aaa7754ec3bd557780d212fcabac48508dd55ce241934caae341347214535828e14d409f556f8c26216c31c554d838e5532ab6c03922c514f6371853caa7b16ec6fa4d0d806a343297fc2830cf53fce1c88ff2a1532fbc61a8bff24762f2a221c393073e110a363c5890d8d0d561aa8446967702c459d4767877e0d1c13090a88dfb1bf4360876699370e4c1cf8440869b1db41a64a09a5fe326c504535f87224d7aa92c41b0f013e1e38f8c868fbb00f43ee427584ea3e1a9fbc3af2a490ece1d993f6a82712b4a0953cb80d24f2a036c31700d9289e1fb8a26a94b12fca9e53a385de4e8a82bc04b294909d682b82748ed71b043b54073897e01ca4b8c0232429040e1b4810286d70dac4b84fdf897e3f7a8a0d19b228101de0008076962b126458a47dd85be1f727c3c0551f0d468e24391a2965f128c597460183861802a4fc4b5249d221617788848a9b12e42a6437780660dda6c9c1ab1b25517ea2f949ea92f0724a4b556b80b603d2783c1fb1b35104e2098f06a96700e46744415882a52ca1a6c34d088d55a621a84371bc9559e3c087031df119d633a8876aac308fc04f4af595ea39742e28df2aa9b07d48b14fc99f923f4a9e9c6d307054d1ea628d76825f17040975323802e0912134c29102be025212bc25704d200aa4c4d32307ba0fcc4c44b0d85c2027a573c49915cd2b3e0e593069597128c27e9346854b155c49e420b854a319c64485f50bda17cc2ed8b0d1596082c65f4acb996e2b3c6568acb27a611dc260934d0a2a44829e9cc8918ce00fca374b0d996e17d465682a518ce00fc2ed8c55096e0d8462a8cb7096e32240e08cad08ee4f4c034917102be16ec0fa8b0d043d082e6568b37041620821ded1751fa50a962fa8cad0bb60a945db803519120ef4a378cb688af072444643bd854a17d49e98cac86b300d4ab042a58bea32b42ed8359197e0a941de84e108ae207c41c8c891e9a32da1dec359197e0a942fa8cad0bda17cc0bd85db191232dca3780050966490c41b88250f8a09941de8143020e06a48cc8c7686b317b42f9850106b205ec5678acb22d212a46cb858d18ee32242d88cb72a9a01a42429170aa9b3ac46518f41a9a63ea427dc83b26c10d665658acf02f617cc02885ed0a0213ec6cb8f410b120d622cbd45310b2165a152c47702f60144644882504aa0aac15682a51946553462a956700ae45c2aa6c4771596018c65b934d11d2055474c88672a9a0c8aab3c5b703ea45ac3d48fa927490dc61b8810f273d2c1e1c7837f160d5596ab181cb1b05558e0e6928c898b12cc262556188f24c0226fc01f0042145426f849b08dd557e15f8d96aabb0e94106453d8dba14f2aadc2d91cb555661fc89108eab295c527875514b5555e1cd87430c1d1fb616e8b43060200043f654e1890e0124aa584a52346140c27a8ed1093647641ec91b9223d1ce639c8f4ea36f012424391b68f0f10541a08fb88dcf35240e58c8280cb0194a7046b7876a1e1c35b86e68ed71dac4b35555896650fa1a3c3bf068e11023fec1650ff9554e27e8590a61b4c340565551a2da11d28fec6c512cd46368c680e49f373c748fe489b91363e6aaa7c4a50bea19721ccc0390731553664485b703ce3ac465193a51f5220ec25993c91911552e2528460a2fb46ac42e87d7274904be25b812f09951026204827d075e45f2a77c5c329dd53e639684a90d0a0bd4a7c865f291a17cc89b84f324793b2e21981c51d9523f680a88fcaa930fa44b540b78dc602daaa3d28721f6016a852c5bf1dd242928a2d14527315516387945caa8700ec9b955418aaa1652674c4b719d154fe5348a6b0eba293aa9ec4850c124eca955d2ab229954ee3388774aa734aac9b954db89c2536aa9bcea30c26200c0088eb488db1b8c370846c8b9f20dc16885ceaa6b1a0493944f99b2e13e47ea928aaa670e441c6820ca1ff0f141e385429d6f190c32984a089f73adc6cb84a909f643fc2ca4c9985da08c464c8f6e8c6f124431b51578a921c5c8ab522188f200d49105409846a0c5ca04503da4da40f2a98c2f10c46130c18f94090596009c07290b321cd486617884ad0c461984026915310ee1e041188f6f0636486413b81d3077254be366837eaa5b12b402581d31dba548407a552b87360e3415c55298b7a34eaa93c4170419549613e832d05391bce21a82d306691a6639f8add0cde124430285a50a224afa2e6c6bb0de6173434c5523903e20e497852619f4e201c9308570aa430bdc7a9540d89c25032a8fc2dd22be21a44398ea30f423ad40009372aa3b16cc9ce551b83aa155c7c88fc5041954662d582fd0e7a19f2893c2eb224e3afaa8bc2d72a2b0a649e652ef896e11e497755138686197a8d3c1d31615439e31184ad0941) (ReplayFast.packedGroup 6 0x4344367851f216a41f4079833d07ae0a9a4aad659016212fc03485c123461214817851123f6255464951a3acb2170425b91a3038e00e499351a3acb2170405884bf00d212148178cad12ab121423684a520a624d48d185191406079410381f512a9596604f8e07191251641cc5657894a58747e656558a3e40bab29d53327d146be0e4804106ea528c27591aeaca307d40f946578cae511ab27c433293159360e192a8909f2cdc427959895430b6455055d585fa5752b25cf251ba5341616f82d91a09592634082eb259e3bd47d25313896e16e47929312a6470dd40e593229d5b120c85a907500e63ab2b23c049090e13d4aa554cd906e3e9c2b65131855e26048988466959f0dd456787dd299a1e6ab22c2810565590e0de885eac834a4477c4fb3863e20547ac8e971f6558fe25485571d7958f6275837526474c8c094563b9bfa497c6bc54958b7a5252473d16b1bfd22ee01c80371ab502260268edb1176239c0448f64ac7349843e8563589520e0c369872f0b2952f617894bd2c6958de1699634a97b25141698da31bb238c40d794bcac6b0bc44a28447045e26b2783c1f51e0d58ce0e581b91a79536e254865929b61632b18d3dd263a37c2277c4e709de2182b17c5b5197957c626181e701a657c42d550dd806e06fc86e916a9237246c92a8d9aac5b07ec841562b9ade307c7938df0ac5303d476d56279d0219fc4795617a6be54acb0b562586c6588e357855d0d3e17fab10c109020e1572b0fc1070055560e94895830e6958768ed84a0ac37586c615422fab5e08bc6f344dd8056137408855d7abae0622b0dd04d1c9558668268ca2ac2f44f413b56159af6302c6ff5613895a4b82762cec503495846172923097b707445ed560f8c423c5ab06c2d91f1922162ed8884a00f390c02d8d189edb0f548034265890e14147b696091e8a0994914530d85ba4c32b05c1d11ccd46fe16885db237d5826282817b0285581e16c88c2ab934e9421981e72b920cc2b02c20b254d100e0238402a0130f641b84f979d62018c023823129b23e5c015949d2011221e0838886ac0740e429690dea1db12a433f90ec8adb16cc2b65601a4924e62affc04702bb0bbc0ae418b8a96062a745c61f1d1557f68ec845ea5f712947e652b397763ac462c4d0f9a1e303a720c5c725f535962e392b2982b36ac6b28c1522d23902afdc0fb036a04a2afcc4e12a9557de0f288ccabeb055c10649eb95e236e21ebc2eb07ae27aaaf9c37503960492af8c73d244d3b6676c8814a8af4b1ca2b55ef8b823dae0e39326834b1c7c0d28f6aab8b1e6492a5029902a5714814488383da220aaf6d1e71b9157ae2dc8ce8abd316cc2a4926f0f3a3b0c13c55e783a22232af2c03905aa33a2af1d0d108bd578616e9234abbf12ac984d3092391577688f86b2a2ab075c8aa55db846221dc3c0819307aa5766015806706494ef62a485b3277a4e62687ceb11a1d18963128f169a373eac68245698ad2346a99ad56b26693ba68ef802305ee188c7748ad4abaf0f3496755d5879a093aae9c1df22a157461c185030da21a5aae7cd2d1d6230caae6c2312a253036178862312e23032ae5c2ed04623efc85680d709410c6617c8edb01a2188c1188318a3d7012cad2482b8e3e47ac4155285a50a3eaaacdd59b268528961948a24ab930bf40cf55c7a79e49d27c9c03528dd18de38f86371f2556e6adc8baaab8b079c39e85acab8731ec7c88c6aab8332b4adfd055176d56f62ab8ebeab773ac465155b98aae3e7a876c61d21d956de0769044ab6b56bcad9d2c1044556c602d8d3292d70b841ba81c112d549763968f0d24b945960ec9164ab5f10cc21b8e5aaa231d4c49754f5a0aa390a8e2c963068d41fe82a8d209fcb47146d84f958e3e17049e488371f4e3cc483f42698086039c0318fe51f2a0bf40f3833304d2087a9fbc1c3219d15d641b883f1f4e021c3eb85752a220492764c03d05a63b22755c017157d1ece3d994f4875f0ebc75593f6a9eb0b84a7a4f938e3e3e4a764c1c11d91497e0b2925ea453008491453c781d24f1aad6c5db1d7156ae93d8ceca9df0724a774eb9895a188c75c470d8e461c32ad4d175292d569e16983750e36101aad2c0f524294fd682b900507764fd2919c0a52465568e0af9056ab3b121c024959cab430bac4a2559f836a366aacec50502f63d1404e8b6b04ca0512a7fc48702f62dac7b6548b83ca233a9d3c83527314da69b487b329fd4bd62d98e0ca19b018c11882ef10ee522c0b9504fa74e413a774c3430d361aa486647e389d63fc22c7d2f525f61c9478b858e891f1c642dc8ee90c7d006e00d848f0fc6092290ec4eb08963e9c40e88070ae62cdc308921cab371ecca7b51afa35e04a2accc4eb0add565e924926aa16313840bd905686331a8c860415d90ee08c4a458319262e42c40ae485b90b653da958d4ff0e3616fc9de50ada5620b32841d0ad21054b4e2a492d281a3013443b87810462486406b80d121ce00ac385959589ba4e7aac9c84d0f6a0492a89c6232a2556462d98c86822f00cc41b8835107220743c7845b08b2020c11e8116ab1f06d40c34d038b72340aac6c7bb2805562e21a8338ab1340fc55855879c1e53dc7085585a9ee37e2920d24124d509e60e88278ab071a7c2ae45438a8a40342a155818512467a3bec10700a6)))) (q (q (ReplayFast.packedGroup 6 0x20940bd807322420acc1dc817d0af644fa0eec19f01d606cc75881dd07ae1bac394847b1c52368c95d87970f3a3a84761894888f703ac73a83d7033e06cc07586eb08f645343ce8ec30f2e3a843948eb11b8225264c780f912911bae1eb81dd033e03ac0d98eb10dd61ca408389bf1c524aec3ce8ec3131d26fe0838eb1229a1e747618e75131f0114a3e84e1090a20940bd814500e60ee4159472987ae067c37581dd01d61ca471491e51ab51ca673a914d0f3a3b0ca518d7a8dd703ac0d9847b9d62392a1ebc0eb196d07760cf80eb03ba0f5c23d8e291b46387c2a5922d230a13848f18d5a88f703ac23d91851cbd11ee0ee847b05aa00e40cf83d701d61f0405787970f3a3a847618d3928fa13849168db723ce35ba23dc3d7033e03ac0d98eb11c9236b471f84a520a6120c270918321e603ec6b343d781d606cc30e84c307ae397a0eec19f0366259407580631d62130c30e8ac1196a32a425290531f9a120cb2b91192ae6147c29984f50a3247640398f7318e6460c948870705660efc0d885b703ba1dd4117898e833f37fc075c09f036649ec0d9847b0e52067c3758eb100c61214817851120fe36c49a784b301d51bae394819f20fe06cc031847b0e52067c242902f0a2200e475884b30b761bac0548797105e52a46d846eb80ea071c79781cb035a415460a419f8e5206cc4b2847b0162018c75884c3137e453416a8799106e1214a52902f00e6145428b8d9b09664e64703912109fe51b40cf81e70412417c1c68d4f056620920cfc0631d62067c19191a923761bac2a25131aa1a037a4dfc1b31d6237aa42ed0551c0d1d9ea16926a8e5332240d9847b00c63ac46518c77096616ec0f68485205e1444a54885d0fae40d223dc729008211ec0d9963f0ece26fc65f907fa7224532720d14d0f3a3ea4a6c81e7274926fe2e0806309661214817851129b2079c8be47679d62328c59c8e508e5311ec0d9963f1d62130c30e83d7195a399c72182d50966509a23dc1b32c7e3ac46448e07267237aa0d9c1b30e520a9423d876723c224f42a38207137e368c6848e19035e07ac25d87d1297926fe0d987670e5211ec152820723c234a40fa96371c951d9e0d98d290e520a943b3847b0366255665b8e9f1b81206625f95a12c911d9e3b38729054a06cc40c47678e5206cc3b390551c3d1d9e39482a5036612fc82a8d1f1b6e32a401c8f250f2e02bc16882d5128a592471f4729836639d4394847b036634a48f08e4b097e07240fa85b728d11ca60d98e750ece11ec0d984bf013e34a465b80410e511d9e0d98767156e255472f49af836207ac25d85b7130f1f44a69476788f606cc4d789871952347c70f8e5d097e1d9a4c3c4a520a601a4241902f03c2147c25f848308da01a481784a51f9a17ac8298049216a41f4079913106920d447ce9535130e1c0c80649af836612fc30e83d71c3e06cc30e84bf07ae397423d8ca91a3e1d9e01c8729a4aa1e5c242940687af01a4252939707ae44622cbc0b3136111ee6ff81b38c3a06cc25691e10086418c2cb847b054a081c67e809f1a3233b416985bb03da0bc48a8857b135d11ee2cb861d036612b4831854723c201a467e8d2d1a3217043948ced090a40bc25981ed0a22534c23d85a68e531874256906301620724a5287291a6e1c6c9de472995c215642ad86b3095a1ca22cbd07f0c3a06cc25690630a8e47842cb82a5040e1d9c04f81f5137d1f463e887cf0f8a3a8c96549bf808201a44df8477205e1444b2e885909f526fea00946f106e176c40e90ed08b256bc22384e1090a26fa3b3c5970366010c30e84ad20c64784058806916564d2c2d885b91c261214a52867f128a43b43968e41228202cc3b38098a697010c1528d9b2b6a20d49a555b5a5823c92a34cfd3090a501c3e745978b2e4d842cb81b3095a16ec30e90630086478425f8835107e3a8c41787d72b6942c6a0387cf2749165e25b907f0c3a06cc256906300d2381c242902f0b6614448588f070b2d42c62d9854700864e6441b8fa725825664858856ea7fb131c41b881d21d21164858d0b11a9d41fe0d993fd20fe02c44aa8d20a7fb06cc8f093fd054a41546fa8e431b7207d40d785bb1e4a1f3c81a53fd836602c44aa94691cce17048f08e43097e07d40e48fd30f9e3ea4a03883b08ee4ff2b2ec4b703ea16ec2d355b5896e151c0fa92f30b560bf439e92270cfe56d2a34c0b11bea255630e84ad20c612fc1eb804309060814ae947298e520bc498543d79f9a120c23691da836725540d983d728d20a9467e806919da4d3c3cb8799105e20dcae0c4b30b765004a5484770a2240baa34c1b318a90f5e1eb81b3ab8206cc4aa965d054a411ca34565dab822554152809f2cb3366c823965cab83255464482a518ee411c792965aa383171c8a041b3a38206cc25b8955054a027c0fa803920aa36e420581ad001a458a8e0c95500ea57020d9d65912aa0a946cd8df51e0e153c8e081b31a9d59769ae9386acb3255482a8c8292ab59644aa8cfd2cba34b4b31d391257559764aa8c549d3b01a474e565992aa0f5e1eb8d2092ab2554b2c965d197e00ec04f966185be16ec674565dacba5962b2fc0452c3d597625f8485280e596e41a9360a3474954934879708ee501a4aac9551cce0f5e0348485205e145c25f846d294a02c425290531f9a) (q (ReplayFast.packedGroup 6 0x4134a378dea8b5302e42d484bf0c3a1a0497184ad05ee443ca4692910cba1b0c4a496228d8712b4a46865d0d9202c475d45a9895a4c220fec61d25c602c4b0e90fd0ba219ec17e8d21096e016406587a51f4e4b4c73341bb806611e422d88211d861c3c96940b98172027a0a7d0fd221d02e605c8cb7007206ec152814f01720b7c2d486c3127a15542a981fd0dd606e405787971e4a34a2375c2a516022c0c4c741fd9b6e347c0fe8e3e8d8720640dd45a9967206ee05c81bb196d10ee4f8875313e507f648a81b926b906ee05c8e75037603ac0fe82b501e202e4b0d82df007202ac3ce8ec32bce589a0fec0eb01720b7c61580b9037639d47c6879f0f3a1fdc7d480b91c9603acb0d85a88377053c05c81bb03fa32a20ddc14f017203ac0dd8c1f03fb3cac25f8728837702e40a78e5f05be39d401c84bf01561e747d48ec30d8634a402c81fd08ee06ec2528e750c3a1a049718f2b2c3a196422f84630e1e13840299565281507f601c80ab0f3a3ea43618d2900b21e6c3c784bf20763dec14d829303fa06ee0dd8dc083fb02ac3ce8ec30f2e3a8c3cf8811094a2e0c5bf861d0d024b8c1938f2b2c3a446432c85470e1e507c25d890b1fc607f40e895e708763c74865940b080e1eec77b46c3862a3de46ff81e70b6e3a9c84d8d7a829f02e465b80eb029e02e4615414f8172053c36182a51c9637048a687971d461bac99d8d288dd703ac05c814f0d8612a456346c385be3cac36182a5263a1e5c7518d29267637020a7c0b9196e02e40758c2b0172053c3758e4b1a5245343cb8ea300b2239a375c0eb029e02e4b0d8e751c960b547c6879d1f521e7c3fb8e4b05aa16a66ff85b72b91053e05c814f1cea04546948477097e47e46ff414f8d0212fc18a92270e7a01bc74a81e71cea37fc92b8797105e053c23b934d0a2215242db85a8829f37fc92b879d1d863ea43cb882f038e2e0c39e81e727de44eca2185e50bbe138c2a485b7183216a410f814f0a26211c3898860817302e404f44c583ea0714a4a40b981d613145db80b9054a13140758b7b0dd5281e2aa8553131d275e47288f30c962b2a375c03905be02ac3cb8bc926b22fb2262c4bf0dd602e405884c508ee11e42368cad1596473c27e85f10bd6137c89044c5896602e415286eb006603ac26289d715ee0ad4078961911da12045034af7903202e2570cd971279281e6278a0718e1275e05c86eb098a25942548ebd0aaa154c058898f1959131637580b91032586465182d32442176c8768ccb098a20f43fb958a8dd702e440c8b7b054a12fc375847708f211b449e80b113ae2b8457b933b0f4a1e648a68e431ea235aa570c5530aaa263c6dc49d78aa615544c78d208dd7275c1528ae10dd624f2570cae116c2016488446eb85be154c2aa84b300663e343758f390f2e43b42dc8ea31a6e4cec6e94b7b81722ce6254881901d62b1e07b80e28dd702c42ed91d90dd60a6472149d785be55524c7d1d915951bae88091068d8712fc30e868125c612a4037950b062a3af47be86091ef2154c89090f721f23f7c361865f0696171ca9d40b9813e03ac05c8c330dd602e405889d7131e2b1c23b84bf08da187473384a5213644646c18af71b9258749768abc958f01648848e51131e02c425f87291ccd275e37580b9097e02c430e8ac71a5a25944eb8477271a399c88c8abd158337245788e0693af2b0469684b3097e187473391191c0e151c2dd94011e42275a563c6eb0172263a560c4b30072394416a8f39157716ec703498f88f212cc70385bb05be3cea05cc0b9131e1bac0758039179212fc5fe88c1896e468a05cc5b309661bac4c7803901d603bc05c82b5157611e459c8df51bd6426c14c88c0957700e479c925905aa37aa05cc039097e18743408ac725c62aec67e8df5094a12fc30e868125c602c4240909b1a9e596405c961d16f52aee25980b124aa071c57892690f2e521423b94070e1e348467684a52c3a19624c7c6eb131e03ac01c8abb2672306a55dc5490b6612cc4eb8bfd2b8a215a4c7c6eb131e03ac6ea498f8a9216cc25989d710ae21643cc883b24ae4a7c9a28d4f213637d2375ccbf097e02c430e898f12ca1bac55d847708f24e3465691192306319c55e8c771c72322255ec4a52c3a156caf14abb8a9216cc259898f01d649ac41a882f1baa275e0378681062a3df4af88f78937f14442d2498f81d6263c07886eb18aa26fc6568479033e0f5c55e8abb02f926fe65182b52c320f5c23b91831183280c0f288c0931f1bac4a48cad096616cc9a2883518aa112c01980a300b2067c1b38acd02f9252625f80b10e5121fe62a941f19111ca6252861d0d024b8c7d282eb259e4444b0e8e968dd703ac5db457b896e3a8c417951925e511ee0de8f2487af49046af41dd80b255320d9cef12805067e0fd85b31c7905f623c844b0066016405185b324d638f441b8839022e07f40ff881d0f1e4df422d92df09c60a6c149823d247d03ae0d9927b01d606cc75884c312ca067c0ee963f07ae11ec01d857b1676368c20580fb02fa356a2bdc3d7033e15ec16a81b303ba58fc4b280eb1d62130c5c08dc103da05f44eb457b87ae06cc0758eb11c320b7c0cf81b303ba58fc0758eb11b5a07b41eb8b5d127a151c4b284c310fe05f46b3447b83ba41540758e5e82fb24f42a98485294a) (ReplayFast.packedGroup 6 0xa0c3ab864d221e16bc52081e28b5f0a0c0488a3f0376234476b82630eae193c25f864d25223be42d7952b221e40dc57a8a030b92267c46545af8b5e0fbe46588c707de230a3abc28303ca1d5a140c281123923e61f789108eaf0a0c04886519406233a140c92b0eae24ba131c985037628fc4688af51dae0a0c04880b90c3a2bdc0f18a93032e19d40c990630256194447c83b904c60a0415c48f994a223e4811890095ef26140dd8a3f11a22bd476b8283012202e456b867502552b5e2d78ad71196234c12e83f3118d2bd67a18d950a4e01ca56bc5af14792a4e3c080b88ebb24b4495875d12392946aad8cca91a302e425f81bb0506024451f88d114a128f646588d307ee230a468c4471406079446595af147a234c1f988c702b623443ae8e1294a3261451f80b905de559c1384a459406522a51fc0910506280c0f2867f119d28be60d8deb02ca35aa1f4ca3f145e0fa452c4a41832e1e0251bc03b2195024651b8091050602e44bc8047055a54bc5004a3d8c9e1934b208270870b53ac0154091930a12fc4bc80b9146e02441c293b2946f25e405c8a31808e44324c4c0b9008e28024c2c0b905de196a4bbc4bf12ee3fea4bcc0b9037643ec07849219cde11e461f491f931225e44c283e312f50e16339887682570e140958921123d28b625f867125cd1d1e2128746945300eca43432384060c8a141c0b91e560a0c25f80692bfe222e371947e850702e44458379037628a415c828310ed28a605c8a2780a2443250cc1070341281621a8a4e9227244c94b8a449227244c1f983e91479244e51483e3145924264bb92e307aa405a28dc06f0a3623a2481c90312260f8c1f98908940308c4177827693e731d4467496da6be25b415c49f180a23e124bbc425084219f2445c0b900a22514445496d9d324bfa33cc96d0cf233124b6c1d1037237324a2c2ef01711ca6b178cb4834343f40d046c389ee4e7a1f5c3eb12ee55244b6467b94da29a43ab8a4e8cf306f463e43138d020c4c91387431a9916be6c48c6d039e33121f2c5af140a289c51883e514810aa6154916d04cd0fee33c83fb146e0fbc52843fb87f60fdc5164679940228641f98a0a89131a0418984888b5f10a47728a048acb16ec5fd4489a44e10641ab4321a3d246720ddd287017103ae2dd92f4817303ac05c81bb06421874a3984ad221e1b0c4f843219e5625120ddc0eb037630ac05c8489009e1b0c33c80eb0b5e12b42b28320891302e433c84888acb02e42d785648cf31b0c05c84ad221e16bc07580b9095a187407a82f112e231bc06145af813e02e479584ad097e0bdca9a929121b2443c2d787292c4516be05c8f2b03764f1c25682f721b254d436484bf0c3a1a04971910f0a8e03ac2ac90fd23b6182433d86790e7a27cc02c82fd05ee206479584ad0976032c3d48859152611dc14785110b5e2b1e0fa8dfe95270164019963b2c2a58aa4f9c1bb1a51146e28d84748377187405c80b10376251436180eb095a443ca3989f18aaa12b4178898f81ea2b524a2c4ad221e12fc30e868105ee54d4971894521ee18245cc41bb8376027a4a4c4e115f124560b288e780b22c9a435cd8302ca381a430cd6b1bd64c3c6d84847a99a49aa3d3c059217905f60cf817c8b533fd496941bb8d8616a405c84ad01d606ec3d3804f21360c823d3c0b903761226256910f2c4a12b488784bf05e23ae496e81fd8cfe560a0ddc6c30b5202c405c80eb037612240fe4769907a4e620ddc0eb03761b0c05c952d17fa30cc6118bdd03924b12375c06f0dd51bf60e481cf17a11bae474852108e9159636180eb23d5030602584ad01ea030221dc43b13c506ee05c81bb009e1b0c2d480eb2b490c8607a886a837706ec05c84ad221e12fc190867f2b0658941ebc2f125b90c860dd80b9095a443cb128eb8837703ac2d481bb01720c841eb8489a142192c86b43d781720c8425684bf016218744b2961d21ad0c860dd867f017212b488785a901d61b0c1eb8321234e2082190c183006611e424482d110320c8495193af10c10c8637e8320891311e401987a708f200cc3758299275e34dc2df84351f150f5e15a8565030600cc23c876910321e9c23c80332602176c96e86eb0e1e0f5c275848925d5206602581d31ea51da623c82b50066193c3b487a7a5461e9a3b4c47900661bac14c8a93275e1c6c69b46c3aa6202e22b2c5c9088e55c440c89e32b5e55a46fd41bb8aca02e425688470b5206ec0d480eb0d86195407a80c28d8712b456b45658b5202e4256861d0162211c2ed81fd0376159436486d10d9e197c80282d10d8620822b2c0b900de03ac2d484ad221e12fc30e92e30162211c15a85db03fa06ec0d490fd0ba24e345488f110cf619e428d85290a42145c3a3852720ae46a41c183cb0ed2197c16886c32ae215946f981c11ae1211e75c80b89043399c0e78d728f4f4ebc69646fd88f2073c1ebc3d719b90c8672881cf1ad507f625f861d25c612b4b0e8eb8837712fc30e92e3017212b4887855b030616a405880eb108e1974a4685db0d921c3c78182b521fa1744788867b0cf20bf437e8769064207f40dd88210f4e21861698d16864301bc9c683211522146c294851727ea0e9c1c183ca908f0bc405c4821a442413437592ac903316ec57a8dfa8dd72d7c5ad817d1a311b0e01984792442))) (q (ReplayFast.packedGroup 6 0x1bae99d93e31a7514d629a89668db70ad4b0d88f28d87437caa786ff21711ae652a8453149119ee33d87550ec21d6453846ab91fe23e448e46a58b6a39e2351c88b264a11d2196c8f3123a0cb448346998c460bbc32f468190ee19fea92906a8cf31d243a2838d0d363c6233ac41f07c902364b2808c8ce3126c5cc46538a9626ba328c1cb17b5193e23c8f928c9b0bbcae6464b8952544a18ccae3063119262e3925c8c3b34fc86640d195c603420b5c6b902d5104e35584128be70714a44426582f609922ecc6e32019166624f90ac816b12a405a454189821baa29ac4872af114262f68e8a89bb12e434c44d78b761eba267c4b30b31122636d91868887028ca9b4409865a10220b5c16b0ff9110616c8eca884f1b5c37c4417893e1422209c6a3223d0fbe4b28bf487d7022488b43c5809a32621d5c3ab099d0e56051883286db0db477d437fa4ee37d2195c48316290c860e890ca86271a743548734857300d443242ad865628944f142a5895a2e92141c5890b9109b6079892684c71b7c38386b309b6135c2a040b9890a4702044c0b904c60bbc05c8089054a187412d84a90bb212fc3308f2b21ed096e1cf825a84c702e417780b90be602242ec8263073e0e545704263817217cc04482a50bb2096caaf893d0111096e35190210f0106660cc85b90329094e78386a519f108667838cf703da339a0fec4bf00d2222c24280732851078e534825314d505561c6838f008e01a47b284bf111612148dd8154837712fc039846d011d066607581991c0906562de85b51bf905764908e80829f16ec4f64093925624bc3a7892c812329b45358753149d023e8b69207074d022604880b90112454c256910f011e077c0ca8892811f02e476d80e7156e12b488782f9097e187440c8413040e024c0479273261628b41aa8485097e01a444593b300e63e04339842722de0552047c4bf00d2222c887929106424e7c12d828309b6023c817409385f212b430e941303fa1972044c0b9012617cc04884ad221e0be48a98edb0bb218740ae808901ea01bc4b2814f03be104c0dd867f0c8e0d5432783e4837712b405c896500de443c02682f9097e187432f8977252258843619085005646744c5415d8172024c2f9809122a612b42ec84bf0c3a1a045078f2b25c64a440a786b31e06077c084815d06f24674189916c82bb02e402685f3095a12fc50792911e56176430e868125c61acc0849085221e135c17c814502ba099c244917a82bb12fc30e868125c6013417c8edb004e01c41378211067a1d0c9134093812212b405c804d05f212fc30e94130cba4a4433f8ef91401024605c84bf0376024410c804702ba09b41f582ad017217642f980470c92098c0f186470c9619fc25f844706fe46c415c8093276619c4326437f80d20dfa156c4bf043209b40dd861d078a105405c806905590fae03492b90a5655d21e2c26d02ba02e410c8091140607941e291b100d2011c242809904c20fba1e2c06901720dfe0239068864312fc034888b008e42540159595221d0ae605c80471f75055625f80691116011c04d902f04aa05544ed42ad808e11047dc943c8507011c0848283028909b605c81bb21f603ca0aec219097e01a444580b9008e3d940ae4263897e01a44459095029d086605c80910be606ec2ec861d04323cac32586490c8e098c156814f03c61f041368f01221e104c1f542ad897e0e4c1d1888b06fe0ae47ff426d84c6024410c86470c92192c05c85f303760c841bf825b04da0e441e280f105590f1603784dd1d790c8604882190c8e192432580b90c3a443c20983e484c7086433f81bb04c6110c190426381220864324864b097e02e430e826306421a8c11887811f3e065c86043218172176404885f304321924795814f0c96187419080b90bb202442f982190c923cac0a783c488271c2ca2243c581220864324864b0c3a443c1e2802721590f164f880b884c7024410c86470cfe25e413186dd0dbe04ac5d1426381220864324864b1e5602e42f985d90c3a053c1318321805242b488742638172176404885f304321924795814f12f2191c325867f0376098c43e8a3d0cea04ac33c42ad98ea28f2131c051028e14d496d80731dbe09bc01396548433098c0f280b904c6251430e84bf03760ab4028821908260c84098c131082d0c864a281bb0172014410c82ad0c3a12fc20a92e301220c8405c81bb0c3a12fc156894500a208642098fba855b0ab40f28262855b251413180b90376014410c82ad026202e41bc84bf0c3a4b8c04885f30bb246748b6890903c10ab64a281bb0172014410c84bf0c3a4b8c04882ad128a0f940dd80b900a2086413184bf0c3a4b8c04885f30bb20784083890907b23eec9cf896d078a13dc0a2464f826246722d7c91d2a2224b220bc0212359098e4bc8651012202e44a281bb00a20864131897913e5104ea9583bf12d90ab632993108507135c75b426380a212fc30e92e30be6176450c90fb0462055c9b142538e9e29b2048c26300d202e40238a3f01220a0c0dd87570b5e193c15681e311a2094c1b5c02b03261e02156c069055a0dfc34d861d1462094c860825300d20ab4a9792dd02b612fc445836b0cea193420984170345193e05c8069008e097424280988c9b04ac56b42ad808e0ab41dd80948b5f2624131c0b904c6) (q (ReplayFast.packedGroup 6 0xade08b832702360224107843904d602c450c82b687d325149b042b7895212cc2dc8cb116ea4aac26093611c4e20dc41f87990fae3d3c7e38d751b76155c0ea83ef054b1434250426b8e9a03cc223891c841f12cc2dc820f054a24241358c8c854b16e41358df8841f0c9c25985b90e9a03cc10784cb106e1e644e08c8d18921cfc180892f27e6241a107cc8319ee37e416c83010faa4e2a08dc117064e12cc2dc874d01121724136811b26c21bac49388370e7e03dc3cc820f19924aac7a792bb1c6e361c4b2861c841f32c47348b7525564a7c713861d1ae9046e2dc811b041e09ae4a2938a841f382c5508c8c823712cc6f98df9128a511a08bc74d0112230415284a90236045c10782b704d60fa415b84a9096616e43a68089141d0fa615b84a90e9a02244f8826b8e7e111cad78a5b0e92107c9618f0b2a060e3432c826b07d10ade42580891bde33d4178873f09521d34a8183ff143d083e3a68089194e1cfc50c8c8113e6313208bc1171fa2083a142ceb109824a0444a913106224d541c882b706bd083e46082a50236045c1078a1913d9083e0448a191919045e08d82a509521d34044828523c20bdc3f49503022e1cfc36f8437139e296c0f681f51e36253410789a503ae33440b28bc08dbf1cfc17b8a1f19fa0ffe2dc84b309961cfc41e883510aa20bc1ff8d3b134a075c6cd411785ee1fa48f084a9096616e408b84cb106a20fc75187d7086e1b7c5e689bf19c11b7e0fa941f292a07045f041179a02354c08b8c00850b0a944608089050a322417586de87d310dc1f446eb8b721d3446846df89521cfc2dc84b3099620f442a84372a8a1d8a142c4b30b72323462c84cb212207d441f805700b21f5c5dd8437292a08940d481c1035e057c63595c318f60114a9994bf020e0a1496d913282370a9446085b90e9a022436f873f0236327c6f284472b5e296c20f932f138e52840f68daa823702242dc88c1054a1b7c50c80890b72230415286df0e7e12a43a68a2505ee540c08d8437139e079c9fc821882370bdc3f491e10e7e12a42dc80b119ee2c645fb8d490dd6366c0eb827b1eaa225c4d288170e764944a99841d1dda083451d815102362532512c73f0e9a313c64181f5086e273c602932f138d273e4e7965314b5283ead782f10fd24b846b68c1d02ca07047ed49f19bde12cc2dc8d1d03ea38f460e82f1008607d4a3393d7035236d4a4a854f0fa127b606384a901124acca6e864e937f0594a57411788f2112c05180591c7a4cfc783811703ae225c6f046df895232c46fc8e4723c20bdc61387e91aea059471c8dbb03ae030c0748d2300b2115e0e09178854b23042dc874d0112172415286df08ae212c4c5c4472b5e293a425c089143237ba22bc5b90e9a212c4c58456909712cc2dc8a0f27d51b7e2dc874d0dbe3794723873f2b5e1d5a36fc5b90e9a1b7c425898b8e7e234621b8756909726fc65846df8e9a37e4641873f095a0bdca818a6c854b16e43a686df131612cc2dc82a51caa34746f781f5099620fc3eb9496854b16e445988b1054a16e4459884a854b2e7c6468e0b166a34048f08c01006a11e40be94572602378430885db05491b7e2dc80b10e9a234439f8a6d0dbe1d2420f874527e6109434d86a91392086480b80290825115e06384571fa24aca22bc5b909664fac9a288371f4e115c4dfc0e9124d115e22b8cc2909727b44df91e1198631640fa81c91096525a4f6c4b30b724d1441b88351f4e3a8ca0f84571a6126fe25985b9177630dc5e68437039212b417b8549014607d4b1c822291a312cc6918cb11cd237e472381f523c2309cad49050918312cc2dc8089118226fc4f688d1143200ec4f848d18b7202247588a1911a12516260806f0e7e12cc2dc894491a300ec25989e30076300423c88d1237e0d824f6c9bf096616e404489ed1c8e283e39f8a0e93db12cc2dc80891d6227b450cc73f096616e4507c06f0982132c4a2c835128a3e6441782fd0c0a3de4966847493db37e4613802f13c526fe4df89ed00761cfc25985b909964c9c41b883d0f3221541ff931c93db23044df873f014e1d3404489ed1a2637944f9c0f303ea523a4f6c73f095212cc2dc874d13da132c41b883f0f321f5c7a784c519ae0714a4a81e71f2208624f6c0a70966022467b8b19099620dc41a879926b20e646cd8dd705ea540c49780ef22221e048048892937f16e404489ed137d27c64f18dee93db00ec25985b9011238444f1c1c5264d26fe2598df91a46132c0fa89af838a2a124cfc4c5038a3c12460c5b90e9a02242e488c113171cfc4c4ca6d180a3c2c4c2c6792a7d230625985b9011223044c4803b096616e44c249899bf2391c7348eb1038e309c0179326918312cc2dc8089118200ec4c2c5f3264d23062598df91a4639a49cc81f5038e2a12425c84b11190e1e0e3948511821c3c1c349798aae462a4b6c2fd242d2516260806f0b7212e439f883d106a3e6443c882f0c0a2b7423a8491137d24f6a818a1e87ff0ffc1fa876292433ac47214909899620dc3cc89c0920307449de48d188f23cea432c0891cd920ce020837501f613bc09447af85b21eba3fec2d32a291f0601a84792b5a0d823d7d03326391d5e5368c05149d1d5616c8ce88e9f52047c64735811239fa37fc2df19d11be696187451e162c22190c71b0641) (ReplayFast.packedGroup 6 0x51ea140c093011232ec73c86a50a920a0417a8e2f00720c82140c50d022d047e25290c48127047c08b874d06a2024c140865505063d22140c04f08ce14b4749409386a202243a6811f1e16024c08b84a50b92415422380f7050221f42d186550d550d4604485b90a761cfc3a680931316111c5028dee8697591c54042858e9a14ec2c2873d0a6a078a08fc0930b72045c3a68089023e111c2e49055050a3b1c07b42858e9a1d7433c85ae834314bc29b8720823f1d342238584812716e408b84a50e9a0224049873f0a761724b01811f1e1616244d281a1076e28ec1fc823e834302243a68f0b022e12940d0823f85d624f20d0c3f514b5047e08b874d0b924154b0184a50112047c3a492c3180a4fcca81839b1dce196417b88670d8e0d7208fc1170e9a129404483ab125e161c5a340938162045c3a6808901263c2c08f85c90af216242c1960320aa2cbc11f828506960edc0d088cf2ab223fa0d0c0ef12ca1cbc2529111233e4e3c75f85eb00524f0406a81a08697045c82a8281231603ba142c655159508fe2528f150ed60d7c2d180ef0caa3adc06b8356823f16e4493823f023e19ec1a58351142e27bc27e90df076e558451a411f8e9a21f4777876b146a0f2452784fd1296298408f84372136354a11fc5b9124e1c3c058874d050a19ec1a58351142e1b0c4f783b7146a08fc71b83f927790a161898f130dba21f4360876b0d6628d4527870307ba290a049c089022e16e4252874d050a172482a852301261d249618c052a060e6c32c875d05ee219c363c54101dd024e3a685b9050a148c5a384a50126161e1a5945c8a4713f425285a30a4614dc2f884611e32007c1c7886708e50a163a6853b0b0a1cf40f183c30b0e0a12301d1fd12ce17c4a3d435f894a3c543b5835f0caa168a29dc74d13110eae33c887d0a7614bc29b85a30a4628ec4a68a6314be4f9453289f700fa0eaa2d1c52f0a6e117a2c2c74d0b09161e3a68927069616164c280908a1b1294a2e428592ce3bbc2f8865a84d7384461e8dd11c723632107c4bd23a1046e01a811a829317140f58603293d046e23c8360822f1d3408b820f050a046c1358447029210e617883ff83ae155c254946701863d5407a873b01aa439a0a4c74d2b5e0bc4254874d0112540c3f494a70b7a393c6e28d7f0292479a135c117041e0a1408d826b07fe10e43a695af088e1cfc254808914b64b0c3a28f0b0cb21a6c354931488730ffc39f84a90e9a0224a8184472b5e296a1ffc5bd0e9a02247278cbb087214346e2855707fe161c168931d0f3a111c7d481c52932089c0f38f911afe168c2c2841f25864fcc8e945858e9a248c4cb86c70b0a2d1c525815b023e28ca2d1ca5325863c2ca6d458789520224a81844705b228421ffc0891c9e14346e284390b7a1d342c382d1263a1e747d48447038a52640f385a31f220ffc48e8991149a1b1c2918b488b0f10e43a6844705b22832286cfc71dfa4d3a08dc2850952083c2de81170e9a022421b850d23c20bdc2c3873f0df203a4a7d91df0186007c08d46f98952022417b95030fd21be42ab81d7112e3d54b1a873b2a664fa44cb8a1107f228ca37cc0891ff2094c10387c10df1161e3f48c2f1afe07042c3450d850a045c107826b0eae25e428647d58a020fba286c2eb0a191bae40988948a1b0224375873f086e12a42de874d0faa022428647d58112540c5299355289d1d5e08b820f04d61d5c65b47c18952540c4ad858928b91d8e288860508e51be612982070df230144e14757933e34a237cc253040e272a375c4370b7a32ec0e2899f1a563ac461792950f3a3ea4a4c822703ce07b40b28dc51f2235fa286d5810a810a1610785bd0e9a17244c5820f022e10dc3a685c90b7a022428684ad05ee540c1428e790e7e294c7e88d2703ea594c4e542858e9a022421b85bd050a07248f08089185e161e35c8fd11a551436286820f022e161c73a46df9dfa13122c3c58709721cfc2de8549039222344248853105e1e842d581e703ea513c0e4929518a1161e2de80891cf232ec2a481c90e3628da286c20f022e1d342e480891cba14340e4858723c2307c35c8fd11a3d1ae60fa941f22ea52522c3ce5d039232a444688530f421f5c98384c51c3e435468f450d8b7a1d3471f8e6308720a1639f875684d7045c72f420f822e37fa08dc1d70509045e3a68089022e0c9c08d84ad041e10e4286873f088e09aa286c117041e046c19385b90e9a143435c898b098212b431182f10b0e197a35cc117041e0c9c2dc86438e9a17244c5450d822e083c21c811b064e16e43a6808913161724223891d01ea010c9b0883f0fae56cc0f681f519e255fc0eb8ce10382264215bd2c30e8a1c1c250420f841e1cfc08d81170e9a022421a82b689bb20f441a8879105e137215bc327088e12b4135ca5b05e2540a107c11b022e0c9c259874d011237e41078447086a247407387c11801083e25683270b721d341078447086a293c48e80f50086188c17891510b12197a107c3270e9a17242238a048237045c19385b90e9a022408d84a9041e10e415b9361107a2154135873f085a1c3c34c84470df2296a135d361107e1f5c41b8799064e10e413584a90b721d3404489c109820ffc223891d29a603dc63d84850aae4d3452384a10a46146435c92c30c862d1a1ffc74d1315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c08686772a110ed60888155094e12c425984cb106a129c25884c1009e1f2c4b284b30a7624d424085c91d261c84474934d0bde147486886050a220eac6c78a690de24a441da8a6b0d6a1b944448899082238340b28c38882320bc2a494530a5a16942088740896314ec0cc41558c0e01248e78155096232fa0aac4b10c0e04442af815501e6143485a41558a9204442d981550c0e120c03484b1016212ccab988e90a2218149cc883d106a1fdc417852d0b5214c416b9029193914c6ab9851705fa2594199829123da41f20aac607096204440aa85308a1b03cc02486c30a1914c602491cf197d05562418069009216cc0aa85308a1b143413641558b66120c05884b311d24e6441e88350fee20bc2d482fd051a0b6c24188e92ae60ccc148907d0a3e3d1c0aa88668963181c02491cf022212c416e86550b5e1e648a680ad038a376a2d7c83726c2381a258c2dd0c0e01a424184b101e645c483a85af11fe098428f86c71f9912c630381110caa12cc37c84cb106e1e6416e80ad016241542588a028df316ec42e46558caa4e6236ec4bf0af51b1e24a846e8c0f04443038ccb01ee228c45284b309021b1c5d685bb26c2249c41b88350b8e20bc5da85490a464b1c9e18bbb0c222e9c25f81f50af51b1e36385c7124e1b6e2dd8c888d8f120425986c3099620d4751882f1912507c65f936518a91b0e2dd95908d83155c25193528d5700bca9c4607822203dc303465baa7216ec709460785ba23fc17d848105ba12cc821865b0aca132c41b8799015a181c352c1c517f515962d985648cb7120482184b3005e1966a9c85b31575195641b86078f324f522d4d34d0fa63de22d3c5a924d5150e38f93bc8a77120402a846308c217dc13144d580d2136426a93cb005514d60b28d928a6303cc8b889270a1b14c48a5849520a512c624188e900d23bac0aa850528963d12088c1111cf9098e4b287cb04c509e60e893a104f111f687f82868223044429d804f094e12048e789351d261c842818e8117022e146ff8c2b1cea35ec1318165038634a402c91dc84c71304037934d11d214cc28c851f0ba2098c2a141118a7612c4088847c8963129c8298fcd1da641d42d390c888fb129c82a8fcd0bb63ec45908cf91bfa12ec2a483b71c060b6c29a43b7894e414c27a8483040a3f3455b804f294a0edc84c41118a76129c8298483040a3f343678069009e044423e907d0a3e4afc81785d110ce2c1c84c447d8a76129c7e6848300d24dec29d84a71f9a120c10293ed20a6415403a84510a32147423e4111894e414c27a8483040a3f343678069156e013c05984b120fa05dc28f93cb257e40bc01586e10ba22784aee811089630b44241820520aa129c82984e11f9a176c7d8829104c22a8ca5285d1257e3dc428c84b10a1a07d491783011afe39e40e185b7133914362868d2688fb39d42db847c8c07258c7dc45b583ea526a2d1d3d704a6081c4d9453b8b6a32dc07b86db0b46138402a91cf0a0a14ea2d1c0f70db601548e780f70db6015416e84811e8e11842ed84950b0e23a403785a28b6b32dc82a85b509c20b7428286031bfa352c0e68ec52461180e2da84e105ba15e473a453b8a7639d22dac0690906414c24a804908ca176c7b885a38c0a168a2d7d053092a0124241846520ea23fc57f85a784c23ab22d1c46f0a220b746ff8e75038e16dc9ee85491dfe1e7c3cb8d2910e220bc29686391cfe123481445879bfe39d46158d29283e3a949ee4585838e541a2bcc549038e16dc9b3453b8a9237fc8f18d7a8a6f5274015453588865122297c1c126a1006e25c8015853200cc00d80148a5b12e441788310b4e47bc71945238c2622948d94015a2be201400a886c8a1f0664493447d94d2297451a847d111e0eb2286ccf91a1233642868851109a1f843da8ec88a1b33e49fb8cd8880b072c5674381880a0e0404d44ed85ae0b7464a419d833a00aa24ec2db05da23fa233c49d0b363dc220bc207043226ca1fcc48107eb3a4c39088e90ba2425a1e4c2c3057a13b425043b7a0f601a4367902f1fae099e034851f29d6099c83e43ab8a32147c4a5435f890224921aec099052211021a8d0150f8d0c864d38aca82ab01a4243902f0a2e145425f846d02aa140c28f8fd520fa25dc4ed4155890e12fc236807320a63d1424c815512ee023a141c02f210d0a0685392b50a1d09fe16b85e32add098e94885190ee21c1413184a084eb1e7c3cc848b091a21c441b92d726cd08fe16e8613060212f4a8f87ed1d6a227c5b893db0cd609fc303805f0822200210dcb7103c71eb41ca419589024d32049c093022e1d3404481e3032a09d439f821b1e16416c82a82b52c3627da10dc0890e9a14ec08b84a505021d14383821a832b022404982750e7e065429d41e3822e078c8f082f7009e5484a1881a9012637fc61586b91a51078e0f18093047e1cd439f82830b7a37fa141c0890e9a3c2c08b8cb720b6027c16f82eb143508fe11f827581261cd20f1c1171e56024c252874d011209d417b865f03c616f40cc8b21082d078e32d85f1094a1d34a81858512ce078a140c74d14e61d7c3ad8a5b0c0629c213ac275022e3cac0498b85050509d6140823f8e7e045c04984a50e9a022429d87290b6a2df413a8e2905be08fa140c08901262e3408b8f2b05020a0e27e84a526e2) (ReplayFast.packedGroup 6 0x26ca20cc5c70162010c25584b3083216ec0fa93612122272441a8057040e3a8c2ab81d727ae498c06685930d9613cc17e901d0582466c015949d1f05106605884ab0892405404f82d704fe28747088351816614e2136c13b00b604441a88443083209b462d441982760d44221811108322ef4647846780b2424220cc05b0831110e25982dd007654e4a1f84158b762ff21a8c13b00b625a408684150886323c62d85bb03ea14944718ccf239a224c1a84443896600ec32d44158276016c0888415088609b662485bb0b8e09b2221c4b3007654e42dd8cfc882b04ec02d8111082a10662e386db04d910564b4825309660b7401d80ab19d2578447f879f0f3616ec23b87f70f6a224c07c8b6b1696057c148826104ba05ec19c89291222353c22983f102450f4617e93de84a70bec2f7422b80b655ac0b3413b9cfa04ec2d24167a996059a09dc13b2ad604440868467045612ac99b422b85b604ec6ff81f5045509462ab805103aa3f14afa422d88662372115ccb70e9e30aa0b3c4ab23ea075c01080c324a21ceca99816707420ac480e825082cf0834a93926d04a504ee086811102763a020b0c0fb0356178c1ba8abf24061004115822d02ce05841e883cf10661dfa09dc13b0b490cb625d854f035e261a129c4210659094615e832c8277110c09d82db008e016c9ad81d704a6081c80585a28277110c023805b12d201a4242809922e213b409d82db11fe09440c68ac711c50f9e24280690b8e529425f81bb205e222c9d995570a561de420c906f082904ee242804700d2026474e85c7119e04ec16d88ff07ce3664128949d190a07d447144ed92aa37fa221c5c700b6112480a844305b613b44d185972afe15ac6ec81c11ab5165e1038253139915ae255855724c6164c270870f29d2482a29cc0690b8e529425f888b0b1d13b60eb820704a6165c4704443a02a11244b484ed22c1097e224825e8223043408884431cd5148e84492492715110e0888e8500b6044422184b30b66148c29c8bcb19fe11e49a287b924b220dc41f8cdf18ae20743eb937d09c2072421994d3044e568c67745398b66383c0fa8e3d1875148e08885232b611496abe938a8a47044422185b30966383c2918e8d2afa132a291c1f5090a12fc8584455a34a415a221ce7d0223043422a8e6708aa148c08681110a4a110c29c80f5207e12cc9cc88371e620b6c7ca95848887110c0738538888712cc32c889300d208c41769399106a15242d984b3088618a425f90130af607d410c965f0326352416d81cf12e914e645285ae8a4b148c22a810d022215ac9cc883d0fee20dc2d982b50892308c82688f3115622b44fa89ef01ea4b1c1bf863313b20ce405989470a7214949a6444388862acc6fc456b80863f74259856b0cb32acc67b456ba73220d42a484b3088639b42429399106a12fca038df488ab148c088805b0ad6115469684b31c0e4d840fa88351d464b5406693cf1d0d181e01a811b08f21a349d745ef85b623fa22ac4550a4615ac22581112ad616be451945705da422c47f81a90c6a4ef222ac523022212cc2d99399106e3e9c79882db1f2a1f0c0c5882b1b36114c22a93fc8ad715ac02d8523013e0b5c2f18e071a5a16ec9b081f526fe55bc41a84910c221b74743456b8a4604340888449202a027c9cc835105ae20dc50e8f31103a02cc31f856b2415119eab5961b056a112423345a580b634a20f1c44b03c64222291c10d1cbe39d402d85228b0f112c2c345a19f820c740dd458783c64b52291c5231a5110663bd84190ee1148e2da8dfe8a3b16cc286c54904f112c60868e5e8223044428e810d096104462c38cbf0a1a011c2c3851d00b604442d99399106a25a413688a30a46452c25f8cc88b0f147408884b30076196228ec10d195a0444086851c8a1b0444286805b0b0e32fc9cc88351d4621fc5db458789660b7401d943f0aca54e22b6cc4f176201648488c828a3b1954733450d821a32b408884b3021a1434a0c86ab1841143616e84b30b66509ca9c802f17ed044608681111cbe12c64b48350880712c422141118222043472f805b196e01a473a82dd263a1e5c2868d290dde100c6e0450d8a920b7498e879d1d861e5c2258d290f1235ec0e6914f09d6428a233d01511e10446086811082ab12ec0ee41119cbe32dc02d82dd0b0d04360aa804f239e0554086811109021c84270820507033a1495481cf1b1505561c09055021a0e0407b943902a90ede2d985bb1c110eb627092a8870304440868cc70caa3a120eec02f03b9055615a88f3209a30ea086c155009e473c0aa84a7021a3f3482986cf090601a403a804f022211441db84670bf6174449a92bf0702146428e8a3514ba29a4a0d83ac88cf129c8298fcd0d9e224c7d582ed0266077c5838193202618a423343b7894e3f342ed8fb10b6616ec5918cfb076e1434705453185324e221e2c8371f4e3cc41e2400380060024a2b410d82aa013c8e7810c8a5b3c1c10388e28963227c2d08b70821b04340aa84b10221143616d956e8963129c49a84811d261c842ed86cf09c20e0c258871f0f863d9c2b644b1856a4ab44ef8411813e0dd46c1410d82aa043455843c58f86220441543b5871e0c92086c155076a419403784c1009e1f2c4b284a72b120bb41188ed30fd24f5c01583c52b9653ac2f78fe908ea)) (q (ReplayFast.packedGroup 6 0x541618e4a873f401c0fa8e3d18350b0e8038deb27063e9c9944269897616dc2a4938304d221243098e3a84d307d42a49383039221244298ea3105e38ec3eb916b03de03342d5861704460184947840f20e5097e93588371e623e9c2d985490ae2211c0d484e11e921a5c1689048824f005c09342518f4e313211fc1f51c7908ae517822a8007071c2dd84b3284e4c9c9de8635000508ae6b58deb2ca234620b3d38b02773cd4937410d85c652ca05bc015021a02dca7a80f71c8608ac09d816684570b940b3c48120862b4a09dc2e128723242088c6e108e5043600a8e5b00b604344b48e4b19460b9498e87971d46044468c8deb03ea16ec0e2941f0b8e306c46f88cd11fe063444982fa822334641368db0821b005405bc0b71946006c72840b79c9232846f3808f8a920b942db827880371c7c4804015821a04ec73580b7021a04ec1288111011e059c1b7822b002a37ec6de85bb1e81005600a85bb00360b6c2e38a170166249a00dc4ab26c220fc3eb8835105e16ec4b284b30b8e094c45884c100de3fac2a38da9047e534c6dd40159b36153c05282db00de12ac00a804d1f5640fc1768231005607646fc88af29d63cfc90f40159b36153c16d8bf712ca12cc2558dd70036094c12f8df906fe005212fcfb31db20c7c8ca80b32166403a129c5c70b1d006e6eb8d9b0a9e0b6c037862b06fe006c6fc8ed91522056476c8875041108ae04780b70276044408681d7045637ec2238433132207049a3422b82ce12ac2ab8965045509460868111027602dc0478e651be2307c0b3843304a236dc0f681af0a6a35bc0ec899120562562128c4ab0aae2d94115c4c11fd6517a0b3c0f502ce15aa047c10d027602dc115811101ee02c42598caf04a609444b2826904be0e7c3cc8837098201bc94084c9226229f418b84770722023a134cc8326c210cc1e8928084bf2294259825f261a02b423b8799106e4d845fb806f11d200bc7ac8605099e37e212fc8ff25020bf415e91a1122e0f9c3cf87f707c20cd2128c2310ad609442b6953d04bd08fe459912c82f31fdc43c8ea3047d02de0888179016e12ac9bc80b702f204ec0868269040e086416d82ed136509a60888179299602da12fc2dd04d105e605b822b096604ec088810d195e097c0bc82c3099620dc41f87990fae0e7c63894d319050e7e62e80ac858712cc2dd8c831b360e7c242901111d21e7c3cb860510f23a847cb88931bf203e430986690b3a465a0bcc063016232bc02384b30aae0b0c2658837107a20fc3cc87f70fae259423581d51f22041c7e2820102f2446a235c4c107ce320c630901903823f221f3d23121ea3522161ccaf0b760b0c64191691a9200dc1f3442593b607f21f3c5bb190602b43cf8879090a23a430284b31f2e224c6fc8613099e19a4453859d031a22a212fc10d027632bc05b822b09660444079856b0462094412f84cb107e1f5c1348c4f190631840fa94ac84d312cc26588351d4620dc3cc9539246200046a4916b19ad097e05885bb0586320c58b8dfb162633dc056848504f6224c3cf879716d61fdc43c8ea302fe0f9c11f8df8816f08ac09d8111021a02dc12f80e70956031482292e103520b4407180e71146229421285bb26c220f441f87f70fae130413444258966366c6fc854f06fe201212fc22b0276043412f439f98ba320a12fc52b09660e7c2dd837f04bd0e7e29584cb106e1e641cf825f21ea2d3a1cfcc832556375a161c5bb22d21b9a05bc22b0222168c255813b021a0b6c05b8207043215ac4d980b312b20b0c1cf8cf7035e339a1cfc2db09660e7c2658835107e3a8c3eb8b711bf240d46dd439f8b7637e41bf956e858718a425f90630892151c4e6932d06fe16ec9b0857b106902de11585a3022204ec08685a5016e37ec69284191ce502de02193d70aae075c1608065016202dc80e820d073e109420e842124a20b3c0878fe90e56179c3628772816f010c9eb855703ae169405884ab29421cec1ec83d50586009408784a10b8e010c0eb85570956164c3958485089202dc35986930c1611ac353847d0135169631494728b4703cc129456b840e0864471452b85ae0b7464944b18a9e07ec10d425184a23e42136d3590f2e4042115c4b1027708acad8826d027608ac61d847900b242f4707426d845656c4088813b045609b4747805b0a5615aa2cbcdcf2afe362a295c5c7095614ac7d5456b808e25a403484851d3a025c6c58e0f198e14b60af85bb2ca114ae0eb8f07040e27242dd8e0e84db08ac747813b045604342248111170e016c136852b095601a424285c71c1e027c29685bb0a7240bc5338a5d05a602cc2298a148a5b383c74684198b761492136c969125249dc97e85bb00762824674422b822209b425584190456013499a44ed978607b45e0422b8456106402d810d056a112480a89f5209a2f22115c419022208ac13640b7873e02dc7dc919a8457016cab5822b0a59106602d84191a6e106409d826d0222016c67e9361107a1fdc2dd85c7124e121416d9389142e0a440599165133a070466e44198222016c13684ed083204ec13681110956043470985bb03ea4d8429288351d464bcc17e8449202a3a444e686291fbd1066088805b027609b4295810d0831032678380c88a574eac2964419883213b616d82ed00864f5c221c2071e0e) (q (ReplayFast.packedGroup 6 0x2ee2302c6231c390dee92692f2849711b42fc41b780e20dec7e88071036e092c1bd459b9e42113a188c48111d217547bc83110b351136252936c8497157c226805d090223a4302824b1406183c2d9938a8c1f20dc3cc860e849712049a6851711d21994029850508ca092c104839b10cd092e24084c100de199412546058c0a3de417e86e910f21da2307c55f20e23e1c9de444d889a513c0f3860f0dcd1bbe63c8c8b1c7231a2373ccc71b161b9c707460f89821b822fcc4a50be217e22cdc4a510ce166c32e444d89024d3428b88e90cca014c28284650ba2513c22682090736183a373c5c10dcb05940f946e1a71e42cca5d46db833652ea1bdc6db06f51b760d492a88db7013c25391c9035212041d6872086f71a441bd46cf9406426c08c437b81de1b2c62481c906f6150c62b437b989207242af8481230640e40f28c47189605941bd46cb80b2424464446c7846e0b2219fc2eb0c4601542fa8877067e553a35ac48117290cfe19f90668d230744a2c90708bf344dcb0e41b7836e1a4435a85f881d303a487046b59c22516492b469180e206dc34886ab0d6a12cc2e08315090216a4362d50f10ad1ad60378f5719111aae18a865b24de1962349c71727791a46044806f1eae331c18a80890cb6157c08c90708bf33f446644575896616cc2a48766889f12cc2d99452836f06dc038427985ca09e20eec4b3273906de0db844f0bf21a4c2ba84b703ba0164666909b1e4e31aa2bac5c1096e15d40178f6a8aeb0224663444f836e113c2ba8e11096e07746644575836e113c2ba86908d4f12dcaf7469199122b2456686908aeb4a1caf4809e889f06dc00d8c54836f15d435381b71376129c22746a78d4e129c49a8cdc8d4f38e467e45758aea1a9c6e880891b9d1a9e35385f9122a1a4e3498e108d4f1a9c746952d1b191a9e2538089126a362a349c0891c1d19de67f80891a0117e669a80891a6515d62ba85f9094e24d46a045f98bf2366a2bac5750ced1a460e486b904d119de02784a70c5647240e98d8c8c57129c3154575894e15d431bc62b1c21065e17492cf2612065c7cf462b85d218a49679309032e418a2bac1650b8215d404f83751292070cac98d608aeb05940e185c100624a6c25b925308ee1c842708575279117e60b288e719d9113e49a8d4e80e301c461143af895a3ba2038c44f1fa201c2154c4c100de145c89840719bea3cac227867700e234840978db880e33f446fa8071055254b473542a99a4224546b9421185ee3bcc7a940719fa201c20c9c4b5279237d2038c4b500e237d43d993c880e31a9c348869305fa18bc17482111bae2c641188fbf1f7a01c40b1862b03260aa42fc86d11f5908460e981a9060a0c0c17e8613096a17049e48837107a20d441c883f1f4e3cc404388791d461e3c3eb8fc303de0ebc57486370bb63564038c2e9009a08c47de8163032600ac03882111edd0ebe02c803102ca41e403f83af044d1a4e02c86928d2312d434882fd250a027a353ccf70392150a349d60126351a4602c931b11b637d233bc67718451a362a48e3a8cef39b46fa844f1fa2348402c9319217a144423b902f004e427a32cd287013d06de0db8186889f32b46118659089e12d46fa81dd1a4119d6175824e889f196422784b51bea496423b866509824edc8cf444f8cb212d4017844f0cea3f9c6fb83990b8249643cb8477105e0c342d44675aa02389232cc865003639aa227c44f195a308c33a86590cee074483887971d461a3232cc0510d221a4c33284b50cb24962349c69121aa014494392570f3a3b0c0e385c10cb239c47fe92588d231a4486a86768d234a1c6fc444f995a113c33a8c23280a41c43cb8ea30cee1a3669088c90462441233bc02f1fce39aa33ad2871cd9113e2278df500ba4354735444f8cea113c5eb8c27253e02243ce91f11849113e33a928724ae1e747d485c1089e35d233acdf917ee0c54a0290710cb71e5c3cc882f106e12cc2d9926b08ee16a232cc47700de1304a2689ea8c6b470c7998b708c674054224863312ae02cc4704633889240544d8450f885e1724287460380c6471430180948bdf53dc18088730ff240622d7c71f0bc6482c2d78823092252aa2d7d2af24150ef60e485b70779169616c82db19710dc61188781008e0f64032837113b64432098c2f922a6011c43b82312bb619fca9281df026257621dec1f5077a4b522d1c63f0c76176c2488faf08c906960e882d9015a1e7c3ce88711d8607443e18f750349101601b84048b1f19d43ba457b91260f54a75456d808e276c04a456ba10e48d425a8d1c8a77114c003452b86ea072c09044dd85ba05e4055447d9a6a11f466e44cf8b664c9a23ec4b52a3911ae17d844911f910be34880890d1d05e63cf81790f2d103e18084dc870b11bc9db838487cf10bc14b8330873f1ac43ee42c39092531a11fce4d0b7615a411f8e44816f005472b839f016e0b0c00a8e5b094e120429d83f4873f02dc1618ec7073e0054728439f802a0e7c6f582c3016e0054240872109c2593425389351ad50e7e00a8b5716aa379c72482691a290b0e00a8e43002a392c6f585bb073e016c00a80b70586392c6f58e51200e396c0fa83e10b8e16ec6b583e7040e27221f3c5c703ae07044ce43e1890a171c0ec817b104a1fa45f38a2b227d0f460218fdc8587) (ReplayFast.packedGroup 6 0x128c3a0412b8bce0a8c2f380eb00e23cac3a784a301de022425f8481159641848e790430bae007c01184710c1241dc2fd91b50da204ac1878f9f1f1e155c0ed928313fa232c46383f311a504ae077812a8eaf507c707412ba08212fc2368f8d0f2e3a8c46482fd1f3e3e3c2ab81db208e3a5c94182530256592a3a7cd2d01121d3c74282e30cb11d3e7c687971d46507c70345e780e203ac65685e7197e1d2625183151ef21d068e78023062a46547c792f922151b2e2518557232918b628288868bcf1b2c62a42c798aa1e9c64440eb80e23cac07582c7195a399c73685e70c591cd61448fb70411179e25484c112ca00bc6fa89eb0aae09ec250861f0c4244dc78b872f247a179c0d492391cdd1bbe260944f271e42cc75f462d9bea017473545458e5a1a1430242c781d632b4151cd211bea07d40e293f081d703ac0388735058e18b419d802f096641848e78481159613f4190805511d241dc7bc8867071e50742a285b105464c9a316c33b198d0b1e39a82c7289e079c3778e110a7a11dc7a88d8d0b761b9229ec02f096616ec1728f38858f14f431784a3061a513c83091cf09022b2c27e802311d24d342ed85d70ba241dc8da886702b2499c1c7839b030208242a285570b62171c3169279088a1a1c1638b4705a22274667432189020c8239ac6cf06763a12394c6852a091b3e743805d1c0d14f602a853780de0c34a2782310a6e4fea075c0711e5603ac29e86cf09022b2c82187291a6a176c8c791888e531bbc1728f8d0f2e3a8ca0f8e108ddf2b2c2ed861305ca48da371c1bf264d142e251850b20da4dd42ca46cf8a7a120456590430bb61b2c62c8c4b0c263124349c2e126fd14f6696805908e7424470341118dc604421bdc481094a117c3308a9d08da448a19fc5eb0be213f4252853d24e24762075c0eb0d260cfc3ca8472867f129419f82eb0c46058c1bd46938d261bbc8308cc08d2712941758623197e058e27e9061239e076c01181628c8f3c1c485437b86f61e5c6e493591a590dee83881b9073236920b1d0c106865502075c0ef06f6058c2d880eb076e128c1d582a308e7383c7678d3281d716c4252833f05d603ac2ab912708e60b7c47f84fd1596191ca1144738b7616e46f143ab8a162b62075c5b901d6426c36786852915058e01784b3264e058c15190610231058e25984cb106e1e647c682d1005e4c9c0d484a5067e0eac2ab84fd239e09ec56585950042008c2f885eb0e4e1cec0b1955d0d650eae0e283991bb50dee66382eb0c4632fc27e91cf04f61204565801f0046440c166844d07b211cc37191d880e301c460d837b00e2390a1bdc0710abe3cac1bd896500de13041d58089090223a49a685170a2a1ca434984a7009e3a4c39083f520f617dc29985191fae518c015825903be3d22349c08901ee4a0433986928e53120403782050c351c2e4a28ca687570eac34846e1839206f46cd4691898201bc240934d055203dc027820507090eae2af814f0d221b8434580b70e9a172424088e9269a3a4c3908a5d28960eac03e89ee8dc33cac4b284c10d221abe027915105e2188c87390bf1d751a462af80f70d221aae3458693816e1d342874691a42e03dc2af814f0902426c474934d03ca280c2268519119919462528621224657f22a1d4bb0d5e1574949870b06d10dee03885431a3203d41bd8ed305a212dc0448e571f2a37aa315c0891cad1836acb933a8a8701c4306837b01ea150c769460da16e0dea2a1c68b05a202dc72c93691cad0dee3488ca28623015443b85f505de08c43068272836f07240c5c69304d10426751837a80e306dc038818b1fa201c40db81090622062c18a8bb717fa1aac0378e9503ce02245f7865b24aa001496487c90f8a20ec39443118316150c5db85490b660c54044831104f22f7c32d8f4e8a8701bc3be8bb70a9216cc13c8542862309e45ff410980e206dc18881090315183e6cd805d17dd15d65dc836d80ba2eb219dc4c10dc2513a084c10906762eec5f88c0111062f8219dc7490e690426084909b0ca104262af8c752136042402e8bad1fce0284315410980a601bc4b280c717de2ee45ff9377061a150c01c802b1a1e04241b6431180e206dc0c5860f0e822f846008bbb1e9e1e6441b8797105e194432d85750676034c188474180de1df4328862f0a85183e30787410e9301745d693b117a11d06307873589820c34a2786e117be2ee432d929e8c1f183c02e8bad014207447f3862b80124e02307c06f0efa150e260830d289e1b841188bb9181e196c1cc418b8a86183c5e484b70b6630f4044818b0c5630f2394c8572b811c1683d85f71fad183e2a1860f176e1be600d8c3a8ca32eec00d8c408c1f022461e45438a86183c32885b3096a062e2af84cb106e3e9c37c81c91b3a062c6cd46f98b6615242af856f0ae2138439084770e3e42a2328c6510df11bc62d984cb106e3e9c37886e68df316cc25a84cb106e3e9c37384810e421384378c1cf25511b9e5e8938317bd194602791ca8c1f2f240279521035216cc3078549106a21242b7939524d5183e7518bfd06f707d41bd868c89db3c1c27641679796059c5e245438a862edca808c3b0abe194425a85b325524e7499384e10072437c5e945438a8654042a1855f21361b3c5e58bff096a07d454293988a872eb40e4909b0a86)))) (q (q (ReplayFast.packedGroup 6 0x40c7e8801c810701bc44a82a9226211d41448156803b08ac041801d01121994038845106b24a6c996422b810600740388089250e016423c90bd006a11e4228837f2601020e00e80711a5a0224742840d0cb10076115810300e2007469a8083088a113a041c4b3048200d423c804b06ce0bcc1838cff260249ac11885db106e20e413987c50f1e0a4480081c90106587c006919919dd0c1e23c844b060e4d0c41b8fa709be4e0c6cd44df88f24d0c41c878f106e207441a861308960e6c00591b286cf00d423c845106ce490c41b881d265a116a227ccdd0f7233f2222c2f7095a012ca969521035212d401a8479089633f42e09243106e207422d85db19da3e9c2a5921b24650d9e67f8f7f19e5090625a803508f21f8c66e401d8456040c038847900b200740d9860d24d6366c41b8839103a1e3c874839b1aa506ce02c84792179007602c807108f2090485e8059096e028c01a8479089649ac41b88351072207475183670f1e414498d915d25be0bf41828303029a0ec400e88770365090602c8479217a09021cdc04b282909061cd84b7165a2cc40be8607048106ce58781b2803b12dc5948b250039090625b80a3006a11e42258b4d16a24c047f8824129f9103623c95231d810e6e25b80a3006a11e422586132686487c7f8811b288220dc41e85611e6221e4a798fc312c108ae1158d2c847b456c278422b80e2016423c90bd1c0d05a63039014828312dc25a8d30820701c4081814102d211e4044811520ba0c5432d8119252905a682e814b81123a120a0c103011201c465f8cc7006a11e498092872029040e081822b00e211e4795814b02d22e8411e839b1b1a0416260806f289e4e3c8cf841d020a008c14493b70a3611d429488b502810e6e23c8ba1006a12d492c839b09820c34a27938f233e0baca04808d031e527401182890a36488c6a7439b92360c3432d423d9d1a05a423c84b524b2383a0b4ce851d0e00d4260806f096a2594a27938f233e0baca04841d293a008c14493b70a3611d428b939b0a4e14841048729031e06640a08a03264d052e081822b00e232fc0a58cc9098201bc25a85b3268a20d4417944f233e079c14493bf089d052e01a8479199a12d46458601248631a441b881d08b64bf40288536820701c423c81150206332200ec059014600d423c844b09920d8415c8d0d106e20d414d8293047a2074751801d20a24c6c0a5839a820701c423c811518aa01c41158cbf00b212d401a8479089613241b08ff10572343441b883509d213ac27183b11d46414498d814d060601640518c89159a05a4081801c87f301643c687a525be4c8498d439b9e3a5632115c07104560e6c82e8cc88737417402e8c88845701c482e8cc900e24174a71822b08f2112c9a188390f1e0e6c1838479006a3fc427583610bb608c4173900118ee319c028961e8737184c23c9343107a21e47e188351d4620dc798803506c217742f08ff108962b1462980a300b20ae4686896120a24c6c90f83b10c7610340a683030dea50ea115c0710456417423c8cc91efe017463f422b80e24174a718cc9006a11e42258f7f0c264d0c64b8c4b156a2ae41b08ff1106e028c4b08f31100e158431d40d181a23b6a075c1a92b5e089a038c0eb1c8608ac038436d809e188c17886af1d7e42fc98285988497092c1c241678c5e0fe2038c0eb02ce3754038432185de0faa038c07102ce03ac190921682cf059c115cec700e1059e03880eb02ce41846f585bb0455059e0758ca280e303ac0388e5082c7102412240eb81d6308c075807102c6013c8e78c3282c703ac0388c3302c61d24619816717924a1c8308acb0bb62ff45ee809f06af1ce419dc00f0fb9059e5d384b7175a12fc2519061175212048e7801f205e16ec28892892b71058e795807101d630cc0b181670676059c1b69061177e2f3453f8bc3006e06fc91c94ed179d059e1b684a3090213f456590430bb6059c474934d2896145c19088670ba241dc2eb8f79071e0e6c81e91b50412155ca119193088a16c43438357168e0b44622889d1885059e5e68bc30b76059a1b6cba706da0cec5dc436d86da2eea0b1cf2b01d601c461985e70c5a418425b84a30902473c27e8acb003e00b401184df02221b2c175862302c51b2e5ef957b17fd18b65dc8a7b09460bac3118481239e13f4565802309be058e8ec82cd07b2058a2f3c0eb00e230cc83085e70902410c3168415006e12dc9938ce9037e0b8c5f9462d97a62f442dd810c8bcf2eec3098bad09022b2c82185db0d262eba2bacba70aea2eea22bc04f094e12fc24086b51d2611b438240eb81d63f4422b44679b42356471c8dd6843b0f7410e445781d601c422b8d2108ce37d229ec1c1043d115e02791cf1a5a013c8e78e070a7a059402c85bb08ad14f602791cf094e24d46c142a3806600c46ac41f3830e3512095d203013d03ae07585e703e63cac038812b011239ac18a8f7903ce25947338df513d60a8c2dd853d0dca35ca29ec3151ef2080c23b934d11d201cc3ea81d522f6027c172913f24de0dcc9f3879f151e20440e2943502b90a8e29e8df483e703ac09585e700e23cac15186cb01122594240938d00e601bc1918315011a17ec70385bb1c0e0c547bc81e71b0621ac0f945fb80a614148bd81070c5a11940a286d10bf50a8e18a8f791582) (q (ReplayFast.packedGroup 6 0x12ac5fe81af179207ac25f830f0c520ba47cf82cb0a8e0f340c487c909f5040e7958071003a03ac00d810517da3f4425582e90fd2055c0d7814903660944081965a84a306bc259844b04f2094407d85bb09264b44333911284a302941288bde84f32efca588bca829306bc2598149179a040c62281eb0f9e52520a4c1af04f209f40a48aa71552135a0a4c1af029109f69898be284f32efc5e785bb072d055e259844b178630045e88f07036a434c3098bff262606cc6014105803a01c40828bb702fa4a543cb815717da3a7c5e442518a9e16ec896415797863c946cd4105803a01c4082806f176e05f494a87970f3220bc41b8bfd2b822fb2082c01b01d6007403880c708961bbc2ba810506062fc4620934f0f0612cc2dd879708ee20bc6a1934c820b02846008d9b17fe12d4309854f224a404200dc01d1866041400d80eb003a01c41288fd102a22ff40448bc9096e055a128c105003603ac00e80711fa22ff412884b302a2055e9e486f1106e13ac7d386e682a3012c08381d32392125c92d8fc52a6608340a8920902ad0946038801d01d6006c0828bfd1fa20bdc40c86fd05ee20641288fb525510946259812f1791062e8d386fd258a2f42082c01d186603ac00e8071020a062c0448bfd04a229e453a8bb9036e2e9a128c0890df1062e08284b317fa062c93f8bba831712cc5fe9663174e04be084887a820b114409785c1020a022426184af1f3e151c5db8279187504160978105061a031c2ba865b25750416259812f0392467c09784c1020a11dc9db41058b82180426388370f324a540828ba8825f0c345d681d10539006e00e80eb00e209f4619801b1fa209445fe8bc9025e2a1c541818b17dd09f600d82e91fa209442258c3317da022461e84ad0b662ff42a492b104fa1a140978d3684fb02942599261263d006e12881e1003603bc10384ed117d006e128827d018e30ecae7801b176d0c0e8fb860e84fb4e3c1e6827d08ee513c9a6841d0a2e082214ecbad0cb64a5213ec27d106e49aca008bfa84fb1e643e29295175651945d642518dc22fec0d78bea847f440c1a29512829310dc0a4417d83722fb209ec2e12769040e7928bcc81d7306c00ec1030abe0074038803508f2114409e805b02fa12cc07a823f02363fc426486bd0bc620d441c8ea30f1e0d9c1288ed501d60164a2082b91a1a414493a827d07620a743f287e71e3a210434a823d162103ae22884b308f208fc264883f0fae046c2f1805b19ea0f5c66a830301d50d9e0388451003a04f42598367047d0f5e2558d1a86cf0b94a1f417d803a01c409e805b020600d423c80f502fa3b542598ff109c2171c9318860860b1a2c05b417d803a01c409e805b08f212cc12884c9287e20dc3cc817d252908fe11f8dec82fb0b940e28dec827b04f41b340eb82ca03aa09ec0710966040c09e811b0bb611e401a8ff109c21cb41eb923c827b007404484b3020601c423c8451027a0944182817c84a3094464043058e5a022401a84790992173c2b5413d803a12cc0818071006a11e407b83ef027a3fdca5c42a58e5a284a09ec89500de13044b2808902060074795872d054a44c475f8501010615541ed8ff31aca04f448142a58952155c0ea82a51f4105f61828e5a8207040c00e8071081a55ac728805b08f2053c2599345106e20d440e8ea321d205f422783f9283e351a0bec479006a207422d84510966016c225817d19ea1114672444f8096074c76e80bd092e24c2222cfa70b82152c91d81b124664a742b4427185f209c2206c01d1ca201c400e8103029e11e42599345106e20748748d6b234e1b8423c803509664d1441b881d08b6176c25682f10c46198438785a6833f12b4178862315a905f60cf84b315f62bf40be86071b3d0fe679e8cd486cf007472d836700e10fbe72d836788a20c1e04483058d1e045a120c0891cb1040e00e8103194507ce028887714020de40b94103803a01c4728847903a24a543cc9450803b040c7e8801c83671a1439694cf0b8e197ca468f0d0b1a174cb07411da02a18fa00ec103003a1bbc038801d0206047423c81b3198e500441b8799038a4a520d9c4791e56417402e81b3280216ec664883f18ce0c543eb81651ef2079c29e41b38366193caa390148367017482e803508f2112c32794010bc620dc41a8c9d103a4eec22c947709c20fbc63d411d9c1e41746444103803a01c41208103023a33f40d9804d110a193a0d9ccfd05ee1fa423c9401106e20e4043878f19ba456c00681650255061e43b83450c99047612082e900e20074120810319fa1fa408e8cdd02ca013423c82310c9e50042ed883904e61e3ca38411d99fa193c228932c8207090400e807108f2016408190bd05ee1fa46a782f7095600d423c811d0aae075c9eb91271eaa030c011873b284254cc9f48345297e44741fc411d896e00d423c8d9b1a1a13247f88835023a3c92081c07103660904174801d048212ac3f48d4f0206013444b93d70352061c6cd410380e2007412087e91a9e383c3f484ab08f2040c31b80351b360c143c5881b22ba1164760811d03e50c167518646848301c423c811504810c0e2dd8d02848301c423c82c6845712a42a2414d81123322081c613096a11e49a1883d10f23f0c41a8ea31efe016415c8d0d288249d4828814d07620c141818f0e803b) (ReplayFast.packedGroup 6 0xc9c02d84791a5a33f47a685c1155d03ae25995e118a902f6005801d064e56c2052c00b096a03ac052801b064e016c05e956b02360c0411e84ab1daa095c0eb91f5017e030c01082d10e7649440f39533057a18d49f0941d118a2fcc10b88b884af03ac11e84ab0036046c193800b2ad64cdc12b423d847a046a12bc257003602f4052844b09622f9212bc01b04fe02f211ec0a51866006c42d80bc8237002c00d832700b602945e440bd801630ec052c0eb096a002c23c8035003a4d0c193883700b63fc479884e12ad60ae405284ab017a075ca5a80c30e1e1faa05ec0eb003a0c9c005956b00b60ae405284ab266e0074193800b00b60ae4350861308f24d0c41a88b7089624cc67140a58d4211e401a84b51fe213849a188390f1e20dc40e8f310236176c45b80a529ee33ec68580bd1826336a05ec04d03a60e6c0839005017a015c12b40a588f24d0c41e8879096a184c7e1811b0bba1a8401a8ff10d7a20e43c785db116e112c14e8cfb15b6342c67580a5243e13442a8882d108608f402b908b05da08c47b081de85730c9c02d88b71a650a7623c959a84fb14040ab427988661eba0abc55703aa041c0288fc5210a488c8b994c3074d03ae005801b01d62edc25a803b04f2055c9b995390f3e1e5c43c8ea3113e16745b842798016062e193805b179103ae45b832700b603ac62a41579876002e0448279031609f400d8327001603d476d84510c460bc40ab897107fe0d8c860400b8982006c193818b096a09f4005808905e2082c0cd8ebf0fd20ffc2ed8599276e11dc1b08041007e2f4a0c5c00b1866006c13e829d0b660ae49c5883d107e1fdc3eb832701ea3b6c00585b3095a0bc44b880c32842077c17e818b27b24e940fa8bc48643079c18cc59b27310a762d9938b106e3e9c14e800b0dfa16cc260827d21ce151cacc8bdc853b09f422884c105e2439c8d3829d0632589215cc32723d509f6044800b187a002c13e82b9175a0c8400582b926c22eb2190c01b107e1f5c2dd852529a62e9c4bc8baa8573006c16c931d0f3220dc9b0800b17f909f60058bb7096a002c01d8bfd2bde30ca13cc00b187909ae2568c0c82af12a431182f112e2040c1ff83428207188c6c8400b82ae040c005801d064e022417887e907fe09aa105c78110ee3afc20d910a82af055c0a6810382060074105800a8207040c00e81570651040e00e800b0206082e19384b50236176c0cdc62305e20faa0a0c6230641040e00e84b50236176c005832702060b4413c410388f200749a1883d0fee055c13e400b8016050408183670112007416982d102ae0c9c0cd80c12c5211e46888d6325de43a20cdc2d1064e11e40448c5905a64bbc64e90e9041608c43118c6b22b2289a081c2d102ae0074193803508f2022425a88b702363fc42ed810309d6314c169819b1a15040e16883270112040c06082d319a6066e1188f6f0c464562081c2d1064e311c169862318962774028867f2219002e4b2814102ae0074044800b0206330c16980d11c6d040e0058965028200740cd80d108f2022408182d31bc218046b1410385a22064081829c833701bc4b28157003a02c404482d3193a040c0f98c6b0f723232081c5db06b1002e25a811b0bb60ae490c801d0282066c15c8479268620e43c7883d10f220dc01a84b51fe2046c16883d710321af4193862f08960b4c5a08ddb1aba456c273830300160bf408143d7896a046c2ed82d105390ae60cd8157197d066e25a811b0bb6066c90c801d028211e49a1819b006a12d47f884eb106e3e9c08d85db09820ae425682d105a635142e081c90c46439c330854715590ae60a0819b096a046c2ed82d110320a7625684c10112188c873829d0cc1066e23c801d006a12d47f884eb268620fc3eb811b0bb6055c19380b101ee22540f3819b05724d5c62f42b980de25940f9419b803a0c9c07b928105fa11e49a1883d0fee05040ab904d066e0b4c2198c7e8283066c0ab801d01120f5c1f78d310282330c04482b90532181c71b43ef82ae00741938479011203d466483f9096e43c41f743f9803a0c9c07a808902ae332476d803508f213247f8883d107213ac3fb878f07f2357c8788d6287f3022431786770a6234421f7c0890c5e19dc3008ce087af066c00e88b71a5a007425a811b08f200d47f89343107a1fdc2ed88b70336055c19384eb07ae0bc40608cdc87af31246238f5b2712312c1488a26865322dc62a419b83360ca41b3c0891d0d0ca600e819b08f202247088f4d0b8220f441f87f70fae10cc545430389824a047bc80f705e2439c859824e833711e400e9343107a1fdc25a811b0bb6055c26080890c4609f4256921905e2439c330829d03360bf4826833283373de40cd824e853b1c0403784c10b32157426d919084fb0c9c07b928105fa0cd42198c8884f3188c1f5425185de1e0443b910d1402502420d913c82af007416c9554829311e425b92f1057220d419492b68207040c0a988070cda19ac37d85cb10c5040e36b86d90cdd03ae01a847916ed006e00d8149095603ac08181d7261201c400e80eb0036040c0a484ab03ae225c17491c90186008c5fe81571876405461e809f0c261a4a0abc55708a2449c8818345022e30fa0a4c01d176e01c400e8b3317f9041661e805d1875040e00d80eb003a04140818bed1fa2))) (q (ReplayFast.packedGroup 6 0x247419788ff057a4caa0c9c167001601c419380f7003618bc15a904d013e0b5c17d88e482cf08f40c9816902cd08f611e800b0036399c38f825f0036002c038823d0326095c02c816704c60b6c23b8327009a18bc1c58fc10b420bf41bc891905223eb2131c0592b8e064a12fc8212779059e11e816704ae006c3178449001601c48268327056a016407a88f121220dfa12bc23d02ce002c690423d809e473c0b3800b00e20c9c558823d02ce002c038801b209a027c01993af1a5a1c7c12f423d82ce002c0388327156211dc749823d02ce002c038801b064e18bc15a904d0bfa03d4703871f11e908f60c9800b00e20c9cac4823c849713247a684b71a5908f60058071064e059c07a8193003618bc15a904d090212fc7498721212e17442dd940f11dd059e0058167032601c46fa823d207e413211ec00b00e2006c78487f7107a4d820a0c5c105b605020b3c193207e059c00d4193803618bc0058071064e1a2c11e81930496095c07a849c84af006c0058071064e18bc15a904d089227d499694372799092e12581939d8e064a11ec23d003618bc0058071064e1a2c12b8e6c847b002c038801b064e18bc11e41938016064c131824b1cce002c038801b10b63482131c193003618bc0058071064e1a2c05b84b3053a098c00580711a5a16e4291429d9d0e098e2df80ea8327006c317800b00e20c9c11e824b1cce002c0c988371e62006c00594f700e1095e0058071064e006c3178a19016d092e0058e6c847b1304037868b009e129c240846108c602dc9a688e90a66140c28c826313c2219c15b8f79071e4fa433d41dd83ba27ea0a0cab303923e8a075c01b001601c41e284ca803703ac00d8c3a81d703ac00d823d001601c419390b7028108f604480eb0036002c038832702820c4400d800b00e2022411e8bbb182245343cc883701124d84600423d803603ac11e800b00e210645fe423d8966002c0388bc5174e4aac2dd8bc2842f4aac04f419d89964e2c25b8bcc81d7006c00580eb033a309402791cf033a006c61a800b184a03ac5ff8481040a1c845ef84e12c99067607580b1033a022402780be833b006c0a0c00b184503ae058801b187613040378141033a03aca5d41dd93aa282a0cec14109822594a5d8a0702821304a5d8623011201bc4b2800b00e20c9c240909b11d24d3428b8515056a02fc9db802d0a86485c8ed8abd05fa1134818869d0a66147c1c183cb08520674168800b00e20cd43f887f70f3220f40559399176906761bd92650eda0c4a0a0c4c112ca002c0388327176206740ee8c210282483c75f41dd80161954038419d801601c45d88c07229a1e6441b936117ed046e6638e8503ba362a05fc481269a145484d84a500de130412584628037006c08d804f239e006c08d804f094e02fc240893508c213841c0419b89820f2208dc00b1cd602fe00d800b00e20c9c04482f1017e030408d804d031708c443b867f2a4a05261da912a8237046c0058071064e42dc178862307d60d8c25683ff001601c4193898e8237002c038832705e2428400580710112046c69087fd1cd9046e6838e211c4e16cc29140bf80360bc4005807101620c9c4b284c121ce034405f819b0fd20db42ab82a308ce41344b294090112219c474806f098211d428b85270a52002c0388327056a176c2ab83030b320bf48188229260a1b441e58429066e1fc43ed82d3049102fe00d896509820224058800b00e20c9c05f86af0d2102fe4b280d1001601c4193830305fa027c7338df527323e249ec401d85a6375a00dc01b198e007400d80bf097e18a408d928b0aae373c5788e0e8237046c017801b001601c47428d330b661d5208dc00b00e20c9c037861b017f002c038801b064e1a2c25980150b72132c05f8836803b006c0058e6a8037002c038832701120074063811b06220524044904d1992006c04f4149a09a129402c8089005e027c8a682d522121e7c3cb879b08ee1f8475187b52112426c6c6837526465034003411b801632b40058071011201647368eb50f4a02fe3cc960c803b02c400e80bf18aa188c4b284c12232281c005807100de188c260911901d6413408d800b00e20224193847711d232fc84d8a032552485c270844c8237002c038832700de188c260911901d60ad424080f711d902fe044800b00e20c9c05f80f10622413415a811b1a0a275a08dc089213611f469640bf80de188c2609119017e03ae3c0823100aa06749d140bf801601c4193809f12da228200ec01d014b002c656401d814a002c00e8d21001601c4260928105fa2284105809e814b002c038832701ed007673384b3005e582c267401b85a64f32005c00b08a2046c0a480eb014a05a422490150c5251cc05f801b064e031c00e8bed03f655ac10388e082d312fc25586291f3e08c417694730b31052600d80bf003a03ac0a4803b05ba10546744149803a2eda08dc01d186603ac05f84b7003a006c5598bfc81d7002c00e8c3a814b00740528c3c817f002c00e818b003502f60eb855729ce47d200ec00b017a007425b8479099220d4751803525de116c0b48756803b0074193800b017a02fc23c805b058d02fe25b803508f2052491a40bd80160074193956b017a046c193805b006a11e407584ab1daa337467e946f1c72405467681d7017d046e00e80bd0016) (q (ReplayFast.packedGroup 6 0x493c744800100060c3c314848300d2044481784bf1f3a0124341867d0e86043628b82a703f903ae9438002817f00048e380030112331c0008eb100e202ae65f8ac9159a32240db8c5480e34154000400380024154001405596a6027a005c109274d000e00080490162015405f80031c0e000c743800300161064696400b80aa000424184a51da217c42f580b100d20444024922d023e002c07984d50d6643ac19580030966345c0a781f500e21f3c8c18d6922a20bc40d4821f02be3dcca259159257e00a411a85112c8a4a241c695331b5e0c94a7040719d464bcc17e915105e2093c0d483d91e4a36ba02ac0550007002c0588001009202ac0538003023e02fc079400380e202ac053800b000602c4000848300d204442598ded1c2a0edc9ce938b25561aac6a888351bbe03cc7c0882f02e616a2055c0b10002012403880ab017e000403880ab023e002c0798049258201c40558001075a48b2055c00b000600042418c8b1bda38541db8fb10d164e2c00a840f19fd01c60588001009201c405f8001009248b408f800b01e6138436e915080e31704005868b0c8602da005c0010162006c005805580063a12005c0010162002c00dc483094a3b442f885eb023e48b403481110656012417584d500e21acc95f851f1ee60cf41a986750e061812005c00b0006383a005c00b0002006c91690eb09c2027c00fc2df0af1006e00580011d62000c69980011d6203ac034848300aa027c01c86a6801700040758c89000203ac7588003198e31540008483245a13848c18a0323ad000e00184b3003618bc005814f099620dc7d386ab01e61a2c05b801f0e9a395468b8de90b921cfc0fa89c9265e29b200fc62f0d1602dc00084830e4213848ab400b80060004034848301d6002c00f80ab00aa38da055c00b003e382c0018d310b760004075810d1985007e00080eb0006120c034801f00ab45c401682e702cd007e0058e0700aa16ec00f40558016000407580030c5e01a42418c8718a61b0c64b81f526c220d475192f305fa01547b990b5069201e6573807905910156000802d0bb60b8444e400b80aa02ac70882e5001502ae00080eb19910156000848300d2000c07580ab22e200b42d9805505a2059e1558069009208c47dd8139236102ae00080b10c5e120c57385b300aa0b4403c80aa81d7120c0768e9321921c82055c48300d204448a382c9061648448dd833d1ee501e62418237276e125455140718512451c4334055800201a4241889d0bb63b449c9802d092a13847b990b508de0d241a98a14805b01a42418e2280174f743cc88370b82132c245848d0015007e900938a8007006c31780011d623ec4259868b029e132c05b870b003e39540018dee803f0004758814f099620dc31780b71e621c4200dc62f064e006c0168327003e12cc317800109063a4c34585db016e1d342dc85c9099620dc79892990e1e0a1200fc01b064e18bc00f802d81e61aaa00fc4b3064e18bc00084831d261c842ed84e10d1602dc3a685b90b92007c4c58e0a803f429438b944705a220dc7a48fa7172d006e259862f064e1a2c05b85b9099620dc3cc8f3100360b7405692e90be5006e31783270d1602dc0008fb10036330c1f48c8680370b6c193862f00364da4182401b864e00042418fb10b66132c41a882f0c5e32342d482fd0cae0c12005c00100924f740e38e2a8003002c0008055184500062598001001601c403c801b014e18bc24084bf0156128c8e784fd15964184821801f005a11c4a9c86090b6246d4aa9942303b502ae02a8c330b6601e402a800b00e2006c16e84cb106e1e6405686a5001601c400d82dd0a1902963a683048003002c0388001064e006c31780a4800312cc000800b00e201e400d82dd00aa0c9ca9c92ab0996059c01b8837107a12442a387991e621fdc43c86390c7602b435d85630352064c0b582fd02f90006005807100f2006c16e80a100aa067441b88350f323cc47519231015602b40008009047a44b45e684b701d508f60d484910a8e18ec2b181931d6a2efc2858bc683272f842858c3682fb029c90b416b801601c400d82dd066617a43744167801601c400d807905ba132c41b8799015a54e401b802d00124aac0508055225a30445f0806f0462587c0be40eb801601c40508055003654e42658009106e44b43cc90f5180102962dc830480f301e402a8bb680f3013c8e7807880f73a8c201407980aa159402a84b301d630ca02ac01b001601c403c904b0f3220dc02a93611be901e602a8167014901560c98055239e059c00d800b00e201e403d816b191233f416e828282d7059c00580710036092c41b8799209632fc12b8c5480f701e40b3800b00e20c9c07b801b0c5e4a0418f868b06bd01e60c98055047202c40b3800b00e2006c317847702d601e411e807b02ce002c0388257088232fa11ec16718aa00bc11e40798326015400580710036059c23b807900f732240d28e0680f3064c02a800b00e2006c3178167016208e40b5807b047a01e42398257896e002c0388ab3003508f60b3800b00e2006c6968c5519fa0b7405581c72bde170413a416b88ee0c9c07b806f0982259444a9281269a23a453e828d02b20d6c9e282fd064e08f4479913d1dbe3d0c1df8911117a24ac48e816b07e223e49d68c88847b01f445e83c10776) (ReplayFast.packedGroup 6 0x1562ab8054823319a43b185ac8157000c00081190c7a02ac0a5811d02d6059c803814126c220fc3eb85bb0956534ca648cec82cf05ac08c80ab029604749b088351d4607d497982fd02ce064c20c81691f823a1a0c9ce5102d3539434641678002052c31e9361106a20fc3eb88370f8a0474021816903ea000431e81671ad655fc3188db082cf12ac00085bb016207048f38223292a36c4ad780b703ae059a0b5c11901560474000814b0162010c31e844b00d237ac67e8b2b014605ac703848528ae216c3088e111f7e40bc18e8517084905ae000863d029633f46f5811d008605a616d82ed02d24f5c3458442823b052c000863d000611240b58193023a401c0a0c1411a5904760a580010c7a027c001844902d64d8441a8193106e3e9c79887db105e2074905809f202a4e0c5c9811c8327027c000814b0c7a000c224816b26c220dc40e920b09c220d44178f310b7612cc80a84ab05c2227431f870f296a081c0c98d3519da350cabb4193a6c220dc80a8f310c7e1f6c0209091033a003c1fe824c82d7405400084b3013e01041b08477008637ac67e806905ae09fc70880731d5e05ac7039399106e3cc43e1416b8c5233f425980b1000212aca3982071e0e123c4d883511c25052e0a5800101da3aa20a5c0010c7a000c22480eb0296064c0b5419d800607d43194193800205ce0768e9c82d7353c6c18aef19ba2bcc0db414b813e405400080ed02260dd44878485209d04f617084eb039e16ba055c001023218f4055813d064e25a462a8c8903ea16ec20c8cc91126473447188df0ede08b209ecca30232000431e80ab055612cc62a8c8903ea01a424288250b76132c8b88c67107e057c3eb853c815704f408c80010c7a02aa09ec55f02324bf4000863d013e2b2462a8c8926c220dc41a8f310fb62074417920b023b424400782e1027a047455f84910c2a185c38e84892cb90466000814b0236010c08c83d102d605cc0008069090a04441e880430162000c6f98cf710b637e4abb85a10a2e0e34212416b823200041e8800300020c9c02182db05da05a49eb868b082d046600083d102d604620bec0031be905ae00083d1008605ac0b9d361107e1f5c41e87f70b7600042428069000610cc7848291104a026c0af8225044e07d40e08cd682d712ac00083d1000611242428069022212cc02183270162375c1bf8cf705ae55bc6fc84bf294a01cc7cf8eaf0aae081c10c848f136237ec05982528297052c08d41678a721a2a0a5c0030296390c0008eb10233000c5b48b6d023237d20a5c00301d6390a08dc0031959046669081b71ccd03ae568800080e3219c23a405583ae164a016c0ed09560aea00ac2ab008e4a9c17391b11f75000e0018089000200b40a580a71f2e03ac0b385c10006157c044814b014e046408d8001005a018c2418003205e022428b938d09863dc4088807301d6157c0388055016220940bd850505660f1c234838d0bf61724104874d1ef219cc00a41678006022408c8e0e81d7000c0448071000200b40a580a7023241541db84b325563e5c71a407180aa04643158002805b01540a580a7023203ac00080030112012467f807101e6120c034902f20ea42d482a84b30a2200b4697831904aa53c40f692a12c3e337a0a5c0010006052c0b580630906059a0b5c17300e1052e08c8001000602240b5814b02e7046407580010162000c04480bf18ad05ae08c800301120004038814ba0aa3ec466041198002000c241814b023201a40b3d02f0a220c84a6c414b8296491c42e8000827704ec9b0414b800204640b385b30006120c0a541678002046482a8fb1197d052e2599399106a20bc18f85a8823300040018055016201c405f80f320ea0a4408c814b088204640a58001090641540758049034a33ea0a5c119000202c40388003017e41540758c490282314a08cc0551a3203ae0008055018e000c0588071017e03cc07590750522052c2208166817f12fc7b8860900d2120c088902f009202fa075c0550002000c08c84b7018e022407580a701e641547048e9d1aa20edc9ce40eb8002000c04484bf1ee21824063807100d2120c088902f023202c40248c8b01d6129c74987210abe17dc2ec84e109aa3f5c6ce92a882cf00040348483000640bc28884bf00aa04640448ded02ce329482a91fb1ca5059e02a80010232000c0448ded097e3dc430480c700e201a42418111205e02c402484a71d261c842fb85d909c2135427c8fd71ca6053c6d994070585046602a80c702ce029c0798071000242d4172811882cf000c00084bf1ee21824063807100d2120c088902f016201240a580bf894e3a4c39085f709aa17647eb80be8297031c02a80f3000612fc000804920aa3a748a586c303ca280c4664119a0ea029c034848320aa3c7c016956503ca098446140eb800201c40348483000640bc0589055190e115c7498721017f081413340718006000425f8f710c12120c02a808900923ab484c84a701e501560008eb100aa000c0448d3301d600042418003097e0224034902f0a2202fc038855f00aa046477f84b70abe02246ef8039076e4c9a038c00120aa01540a5800280ab01c40008003090602fc0249287161a01540e8871f0f3e1e744388ec30b4501c603880011d6234b405f84b7000600049439055013e49bc3cc88371c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0be80ab1a9e481470340ab801600047548069090a044404080b1000653e40558e1281d703cc34080988157045c1a2887680bf03ac2af80810016031c055800100be03cc084c089026103ae06380ab00be03cc075808100160be400080c701121fa409840eb818e02ac000805f01e6020400582f9008e37ac6a78e0706024f5c96c8d9a80bf002c0408edb191100763298dd080170074084815b003a002c02f810902420204044800301d6389a090c0c7014e03cc25b80810112000474e81f526c2059c6b64109803a12dc08481210b76132c41f87d703ea0204000804322a206a47e9412180be04760a680808213017c00582410101017e00e8419003a017c00584b7029e132c41a81091ca1017e00e805f023a00ecb30805f023a00ec063800b003a029c07984b702420c0413c412180023a74abd8d56823b017c005801d027616ec090405f803a106402f844b010212a4005801d096e00046518069090a16ec0fa9361023a20d439f8ea31cb64bcc39685c70cce0154a3b8fe480bf002c00e84b7018e0204001816902d60c0402f843305a64f8421c821882d7000c64f8003010207d42dd8001090a01a425b9361212220d408e80111d461cfc9798e5b0cce1cb42e3893300aa36aa0b4c00b0277007400184191c2d04be20c8ca2824300e40058003151233a202fc0030832327a005c05f02d2002c000808123c20532005c01d00be04bc00580412cc1002e00e8121000202048f0800b197d04be02f801d096e04bc01d813a825f0484000808123c2007425b812f192d0486090805f02d300740adc03b096e04ee2dd89e282430204254800123c2007425b85450b76132c41e883510f220bc0348485199604660fa873f0231017e000808123c20074044800300be32c471380392cc1017e02f801d096e07d44d7936080bf0074000808123c2000c02f8cb30b8a01a425b848503ea1cfca4f811d907a20d443c882f0233427408c405f8006000404091e1096e017c0978caa812f12a40d9401d803a05f404f8121018e029c079803b000201a404b8deb05b250bc4e0908705221e6c23b8099013a1ed4022815f023a353a090c09f003a05f401d81211c0e16cc37f412181020bac05884a90366384c2dc86fe823b072c090406182b6240a02fc22b010100760558c89023a007404b8deb06020204000804322a206a470392a9228a13ac6cd91a71a9d007600080430146020404480031bf2375c6f98b17162637941809399228a20dc41e88351b361f6c3fb8ea31d6a2dc400e800f0022017c03081ff22a2469c1f394570352352440492a9277a2afc27285cc823b020431182f107fe1fa425b808107d6353c04f8deb05a6176c08e40ab800202048f08c88812f0204045c0891c210206040808b012e0c9c05595b081d716ecaf240ab827602ac0e28168815702040458097064e56c4075813b0156025c04085bb03ea05a419681c91d0a0004045863d0102165a075c0eb027607040b4c0970b764d840fa8fd91fa5025e0408e570002022c31e8081012e34ca0a5c1eb22c5025e04580010c7a025c08a8477014e052c155813b010201a441291710a5a362a0a5c0811cae052c09d808b000218f40408d33011602040e292950f3a3b0c3cf87e1000218f408a81690076362c04f882505be3a7c89c82911b9e003c124916908a651f47424169896e022c0e292950f2e3a8c0f7879d1f521e7c3f0803b0102000403a809f173a2e6c16f83750b7607d439c92f32932102499e414b812e020472b40978276000405580ed012e052c0004097812e03ae04580010c7a0204699409781d6022c000860108ee02ac02180ed00d2025c0af81f520b1052e74e814a81d7020405580eb1d0904861ba803b024a048422980170fb9052e0408d8a8277020470740ab8102331a045c081000639aa040c0ab02d2052c000863d0116029c034813b090a45c40bd808119b904ee05581690276027a0b4c001029618f40458cfc829705f492380aa8173000c690408b8156029c00080c7096e022c19380f30172011c0a5803b2a86578423b816900d20d720b4c79f0fee000402380c7014e0c9c07980b105ba01a40888e9d22e202645948b251a9e05dc14889db02f245241998e111b360bf47b6414b800202e402380c70156029c045832701e602c416e800300d2121474e9171013204440bf81770522276c3f684411a9237e48a493171eda366a05cc0ab0296022c16e8327018e029c079800308d5022e05580c7014e0004034808b017203cc6f584851d3a45c42968d6a82cf06fc54240b98002022c155804705ce4a9c4498fbb090a20948d892288117022c055809f027637aa045c0ab02961e0c23b84b7007600047958075202a027c04582e324de1e7c3cb87990fc23a8c4178837017207bc927913903ea16ec007806125e63a6c12683a905421f9442292f70b5a16ac269851281730b8c045800100d20444708957700e6145caf58e130d0610f405c851d1c0d02e6abb8515294a4d0405c414b8156052c25b8003000201d404f926f0f2e1e743cc8ea31f5220dc0f78b6916da54f40fa916b28020714111806108fe10ac21888290711052e05584b7029649bc3cc88370996000ca9e414b8006375a0a0cd9b0a9e086a02ac4ab00a904766cd81b501f63c9442f87d90f922afc3d4800f0191) (ReplayFast.packedGroup 6 0x4c8a0c8c19129c10efe25d962c8777073cad343b784162dcc6e543b59e161d14383858c84ef09cc871827686bb0acc10d822504a6137209cc13b02720d7426e82c2875b3a8c75080cf2baa06221d4c1e71f223c1a1d1d5f3281a3aac1d0c0390a550e6e17280ae871f10cc1698330871b075c297838b89560e0c36686d329690e2614c87a286e3224c3c083d506e10e1e14c8118824f0b841ba81270499078e84487ab10f2078c2cf889e800300042d24381800258ca1bfc0012c350dee00088ba845f00041174379800258c21b6c00129250d9e000949086c30004a3c435f80022e2a1aec00115290d6e0008e8286b3000473f435380022a621a8c00117110d0e0008b7c866f000465d4335800232e2197c0011c050cae0008b1a8653000459e432180022c7a18cc001171d0c4e0008bb286230004642430f800231ca17dc00119790bd60008d7a85cf00045c842d780022e32164c00116410b1e0008e7c8587000461642bb800238b215cc0011c010ace0008d7c855b000472642a7800238fa151c0011c9d0a860008e48853b00045ac428d800232d2141c0011ced09fe0008e7484f3000473d42758002307a137c0011cc1099e0008e5c84c7000472f425f800237c212bc0011add09560008b6484a70004576424b800235fa124c0011af109060008bd8847b0004631423b80023602116c0011a9508960008aea843700046b342198002398a10bc001185d08160008e7883ff00046e041fd800238120eec0011bf906de0008db6836b000469e41b38002370a0d2c0011b8906760008da2833700046df41938002371a0c5c00117d105fe0008dac82fb00047254177800230aa0b5c0011bfd05a60008e8082cf00045c2415b800230a20a7c001186105360008bf88277000460b413980022a5a097c0011c3d04860008e18823b0004718411b8002302208cc0011bb104460008e28821300046ad40eb8002325205cc0011c5d02c60008b3e81570004654408b80023282040c001196d017e0008ac2803b000466c400b800234a2001cde70003002c0408089000600040458e6d1a6a018c70884c1003a332401d805f1d0e49542e087970f3a20bc7618485269a4edc25994a30a223634a54965f1ba1017e0458081011200746648e11000639b402f93912639017e045808101120074664800b1a6a00047588e5909820b5402f809e803b022c04080890016007469a408b800212d405580eb022212144b2934d11d2145c04585bb0232085a045c08b021203ac05584b5121216cc703408b8222022c04084a9022202ac084803b01d612d4044809f229a0b543cf92350fee11dc26093b701623afc2ab859901724f62058c09f096a03ac055810900760b5491a847702224d3428b8081011213049db8965229a1e7c3fb92ab0b6212a40588ebf0b72155c2aa85991c26066c396836905fa0c6c81883350e963cb2088c0ab021200ec0758001064e029c25a800b01e633f474e957b19b9042600080eb015612d400580031a422dbc242953d269a23a495585170232027a075c0ab096a0204044800101d600ec08480631d6237ac24284c1276e16ec8fb8db12cbe1b8c6b5410981d6002c00080751a320424ae7800b015600ec25a95ef19f904260058001015600ec25a8cfd0b7647dc67691690dc63372075c00b000600044908d2081730bf40cd83688157020400080b924f602e400080eb064e044405584b5001633f469693c9106e20f47d387f729463374412810905224f4404f41098102042400040b98002044405584b50102022405c8063197e32242e093c9106e20d424284c11f4e20bc9a693b72946144463394a9008a587c63b41198002011c040808910ee278412840eb8102000408c927b01d5046600095bb017104460408001022249ec08c81110102322426085bb26c23afc41f85570fae534c63b41198222007400095bb022303ac05c811101020004021800b0b764d8441f87d729a60bc49eb95aa8223002c67e40eb8102002c00080b923c2346205cc00b18a902ae04080010156002c05c40aba4f6046a045c4c100bf082c040401d810249ec000400b8102022c000800b018e01a400e80a7090a45c40bd815f00be02242dd96511b19019e15681dc803b02ac02f800b0102022403382f9011603ac3f48819003a3a1a075c0810016019c17c80ab064e03aa045c08100be022a055c05f00020204044806723c23962033c11d00bf02ac00580c70102017c05380f300cd017e02f81190102002c088805f815604bc02f406785de019c075411185f20442033c0010016011c06380810162022443b82310cfe5494137832507420e8c03381390ad90466040800b01560004063810882231fa405580eb8002002c02380c7010202240c540ab81d6031c055811508ee0204005800123c201a40889171010202c40008877061608ea075c0ab0102002c17a80010556017c0018119038a03aca4f8e671cde20943428d73006e0e1a075c0ab001612dc07580808233017c04080b10952002c17a81b30b7602ac00082ab096e132c41b883d106a1e6443c882f1e9e209402f85bb096e000c0008d7700d2121408c40eba18620dc41a87991d463ca405440ab800202048f096050015017e000800b008e031c040808900be029c034848501d6000400580c700d2017c053848522e2)) (q (ReplayFast.packedGroup 6 0x8c911428f86220cd402e8336820b3ac4082426d89824e3c36d944e84132594260938f233e513c20e820907220564144955084d30d0c068811105a60a6404287930fee400a128c40b003224ca0f9c723085d04de14c80330f1e04dca088ddc80d701440f9806b04a1097625d81bd2c59055e28a83c6817f05ac05f825d014e022404c81f502ae014c8238089058e023e25d826d215e062a029c50500a6031c0b9836703ea12ec04790af02b509760b580bf04ba09a478384bb051e06d412081ad215d0a3e0df8f4f215e1e5c750836084d302fc12e808904d2023e0aa808f058509a60fa84bb017e09741348241050f0c24857426983ea12ec04c81bf215e1b040ad425d82ae08b405f809920aa07740e680890572121c024929f0f3e1e744388ec305ca1c7c2d14157817e055c04c8049090e209c2708461092a484cabb41578132051e82a827e817f026405f84cd010102fe0a380bf02ae05aa0d5d5ed0491055e044827f0392245435c82b304a6089413440bf828e026425f8481017e0c4c0a68a9f02b6090402784a70e423a4c0e184bb03ea1ad42708503219e2124750882f06c246ac288828e817f022404c94a502ae129c05f8aa282af55dc288814701120cd4188828d097607d436291aa828f026424093ff0101042eac7822c816f13f482a804f16f24f5c93194b723ea1b242e380f50e660bcc2eb409984c6057404c80b701b30ff40b54099816e06ac063809908ee04540be95430f2e05ac7af8176813305ac05b80c7013206ac06c84bf04fe4aeca03879681b3041c05380ef011200ec28081d5234242ec1e6810b08ee045406c805102ae051c17282c9053a0dcc0e28433101d042e25f810a8357098c04c80b7035655dc2888485097e022415c91fb1d3e0a0c8b481b2835706ac04c80b703633a7406380a701e506ae31784850132209474e80b7055e0aac1a48f2b0376112480a81ab07aa4b3a0d5c0c7040e3c1c4d882e302323a7c0ce4173a2e605d4a8d415d81120b1a086c2a704be09bc06381f5293610cc1338501298a07643f481b7040e0cb40d789530b6225641a68590816f02dc13140d9a02a036205bc08902d6020405b810d018e026403a80f5089e3b54a0f87a51f4e06ac9c1815c827f0ad41bf88d4821b0264163941f0f4a3e9c849938304fd02de04480b70132031c040810d027e053416184030b6a04ea09fc13f02e60ae40d5c1b3055a194c141417382d604fc632815d0b6a4e0c4d0817e82bb319425d80c7040e3c1c150843305b64f8417e8fc10c6504fe04c81d302f6012c083813f104a01a48a1815187725912086c099021a0534161815b03ea05440c581b10a924e0c4248ea105d2575a0a8c0c702a104360b98098816f026405b80811daa0764aef956b090a14040ec817b02861fa476a9165230216442e3834e816f02640408ed503b2577cab580b70e9a12140ec817b0a02050c3f4916504ba0ee48c094df050e0f2a04cc08904c60bd404c810d08ee0cca04cc2f502ba02640cbc16b00b21ce20aec099032e0bd40408035095601d40b38f2b02d6507c92f8357097e1e940ae87c50b8e479c0d581fe86db031c8fa8f07040e111c11788dc86af05940fa941f22ea3b320cbc2f5013205f404084ab02d612fca0f87a50f8a479c0cb81fe8357104c93186270c49061607d81ab0309043613f91f302d50366224837f056a23c204cc17704c60b1c04c844901b2043480a80a712d20d5c171916086af029c4b4812105ba4582086c09901b20bd479595770a2e1454a528485202a12fc034888b021a01cc1ab81191e4607721abd0151e9e1e5c8a78ea302220cec8b5410d82d640547a7879d1f520d5c086413d801e0932086c1bf023a07d4a4a407380e61a0c2e3843d2682450206cc09902ee098c163844901b255dc28b848500e601a408682f5097e04f4199c16b097e106413f413d818e12ac3148413040e04f418e8f070c650c760e0959e827b0b6c1708120821b4054063896906223abc0fa802326c6238206cc2c705ea55dc25f806911160db406c813d00860ba4a12810d259e0f540ef413d81d604f414640d995a2020204cd287082e05dc05384bf018e01a4445809906de1214abb8073063a45c204cc099018e01a4053848522e201ccabb84bf11162e1c18e4099808e029c06380f300d2121404c82912aee45c403984bf1116106caa182dd0f3e1fdc19980d90639106eabb80c700d2029c242917100e612fc4458b5d063b0c748dd4417882e05da20cd4072119105e25f806911160db402395770a2e109418ec629063a15ec7bb42798e321c7c13c4415a02a098a209c5570941103ea358bec82f3000c190832b0572097c0bc89c0881b3a7c0bf4139862600ec09c440985222d0a03dc83100f5100e07a8ed502b50ffe0df928c87fb3a7c0ff401b9e56006a1fcc30926650fc68bb9050875b3a849d483ac87df48cc3d2924487d7011c0a4c62305de1e0443b823122b2106c0a442958bc6482c170829482c30b840b040838982020a03dc4bd00f50f160e783c4847f0bac11f43af9db60eba1e0c2df0781032625d80c887cf0b4c1f343bb886a0eea1f4c5bd085902fe55b80be87af0bbc8ea43cb893e19c21e4c6ad082508d611a9146820712b408143ab89460eaa1e3c55926d50a3e236828e878b00fcb1e43c1806e) (q (ReplayFast.packedGroup 6 0x5569c1868d1091033e0aa886910de3a8c76180cf06ae0ae2067c83105e60c04309871f0bde227c11681cf1d4612f405180ce82ab0bcc05f83bd2b0d0546a2a912f0cc1052e17994f7027f01ec43440cf8a9246cc2b880110b3a033a09cc01922fd04567f486c70d6503ce34d86a90bfe040a077c55f018e02640ef804b242a31941788ae3095a0d4c0a6818b0182152c0f5823f0fa2525c11b814f0d0a4b9430286c929a1026617884ad1ea6519c061802301310366169817c819710cc0be4099847e03d203cd1e10261015e12f8d9b089648ca029c0150101009602c83012771005602982f30272005405f8025090a209474e8349067a01e404c827f00ae00e4065816a80af005404c8111025e015c08c4079a30601e200dc2e5154a006a00ac01505ea0094155882481334154131813922d2036202bc03b019500960d8802500ae114404c8015049608b410d8109022a4532012c025027e015c2288099018e0faa012c17b027e029c06380f305de011c09f805708a20264063862301de08c40129159012904fe02b813f014e25a474e413f80ae114404c803b002a0d741254057802a029c06380bf01e604fc0a5825f045a0b641979349090e05ec02b84090139052e09f80bf002a052c125825725aa41543d282490f32209c06593dd09c20dec16e90df0565052e06380a701e6098c0bd80452b3a4d242438505004a02740a88144827f031c05380f309760054001821b054e07d4ace934929fe048402b81a92ad903c627b815681df21dc118952500560a2c192405382e6029c063805301e207ec0aa814b040e04fa029c05302e64cec3d48fa90f4a1e64077815502c6404408c82bb0456131408e416380a605cc99d87a50f324e1a0aac14b00a60bcc25e80a702aa05cc0fd8c75215d0556a1c814b00a60bcc25e815502c605cc99d87a50f3240440dc929504dd05ce0a581fe82c7140431188770f020bbc17e83cd1fc61e943cc87c502c606dc94a81a9076d058e0fd854f037206220aac4bd002a06d40fd8381215d052e02982f3097a031c077814b0a020ea40b9890b00a21e943cc90af07324a920a5c05305e612f400a822d03ea0a1a09cc01505e903be13f805302aa05aa047c54928b5014e54f801504820d4c17980c7029a023c02982750076267c065814f02b6171c2808f912a3607542c8953302ea050c13e872b06f9014e00a8241029a023c84d8052811f05340e281f5014e031c077813902760bcc25e818b040e103c047854f0fa2078416184c50456053a09cc327002a090417980a7029a4b543d28799029604e41618275257a014c0c5414b85e64b543d28799153e00541208353213609d474f92bb229a062c0ad827d0235032e92a80cb0f2d047e2de8396819720bc75184bd0321006e30982e51d65005600a816305aa032c17980a7018e0c9c0798197003600dc089814b029a097c08f84850f3e1e5c3cd87e11d461ed475a800f001a0c248278abf06ea1ac4486414b802a052c179416381960bcc00a811902973d3c08ac7971d464b52065c0150036032c3d28799022a047e4e0825e822b2b7c065c0cb05e60054193819700364b541648b1d029a0dc40bc40cb85e6005404dcf0716e1005605f8359002a05aa034d2d11b35005625e80cb002a3d3c3cb879d1d463b0c0f7809b00d2528c7a7879b0f6a1e5c75181bf1e56065c01b8113018e0a840ad834322d60dc4007800d082204443ee812908a60452034cf4f0f361ed43cb8ea3037e3cac0cb80bf006e044c05380c7023e03cc09d829d00d212141b8837522d6413c007800d073e243208fc22b1e9e1e5c751879f0fc24fbc0df8197006e267c8b5922b029e0c64173800f05fa0dc433a811d079a0b7c1ba8163101d026e7a787971d42044c8f2840d03563a7c4cf822b032501a609d83eb024100560658f2b00360a9c00d8015025e065c13a8255037e12f401b8069090a07d41758623046a047c3d280cd22d60bf400791030cea008c7a7879f0f2e1f8479281b707aa46ec16f8375237a026a08fc03702261e641fc4015832e006c13a8113014e031c03484850029032e00d8263032e029c0638f4f0f3e21c439c811f019605f408a809f02ee11dc02b8113018e005208fc739001a015c0078f4f0f361ed43cf87e1037e065c01b8113014e031c15682c3022a121400a82bb05be2afc1ba86b0802b00548b840cb8c260b8c9da401b832e0d3c00d90eb02ed006e0cb834f017e029c06380cb00360532065c197069e00dc08980cb20aa13f454f835302362b2c2f585f11b2e48f40a786df07f1006e08f801b01e5032e0658037032e0abc1b78487069e0124aa584e102964bec2ed833a86df12f40ad92550f2e3a8c41781918b6e15240fa868d1fda48aa0a5c8270221032e15784bd032e0d3c01b836f0232046c05881bf029641540ce811124aa458c3cb81e71d46032c17e819086df05ac16f90dc86c3121c0bb414b837e00dc0a542af832e0d3c05f821725f643ac24380490bb602e4157954a869f0d3c1634357817e4b541ad434f817e0d649d882c704fe05ac82a84a32c221e6c3da878f0f3e1f84172834f02ee027c0b2878508ee0e8a1a7d055208611dc3c28176869b026410c4333a3720da2196c69b07910bce05f8358855f1384202408d820e0c34175938f233e513ca04808d031e) (ReplayFast.packedGroup 6 0xb405f862f018e03d405280b700a600b405f804d0066085c0a6813b023607d431a403380a6013417a80b7007e02fc02c803305460cbc05c81650712507a019c05900a6013401680b70896184c912803302fe545c0ce403380a6013401080c701ea02dc17a80bf03ae02f492895330066507420e820d02b20404001812102ca0e32080c02d03c60c0448240a5814a0db205bc0b700a600b4763834d04be0a9c066c301019902de02980b71d8e2b4413a40b785ea00c402984ab005a02dc92f941f08ee1e949ff87c523ce06dc0eb8897025e03fe174838b12d502de016862f018e097c05b810b1b3503be05f862f0609033e016813f29e5033657292d48193153c2c3407b805a0a7c03d87ee818707041ba897b016627fa04cc49f0c3e18843208fca80f305444e8402d80a600b41638069095a031c03c809905e2030ca3380f48183111c4bd40998132075c0ec8079017e0304125821b036a12f418082d3086607ac9f040c18472076404d82f10132075c03c80c706ea03240bf8f07018103261ba823903b2026c31182f10132075c03c84ad018e07ac06689ab11b203d482a80c9137208bc1fb872d1379033606382068193111c44d872d0cc226f41b183ed250626da060c2d3086626ac44d89fe813744bca2a81028133075c0ec81a900f202fc197822d0006366c18080fb25a101e60b580bf06b201e417b87e905e901e617b807901323d24131409984720dd4763809880f308e4228807901360dd404cc1d705ee3cac04b87e9095a0ebc11f8029046e02640818605225e17fc1aa869b07ca0f6c0fa89bd13560fdc4dc409b897a0bdc256952101863d54011910305fa0d1406691290c9501e63d287c500f20bf410881d70cea0f340c281fe80f31f6c228803d018e0dd403c81d705ee3cac04b87e9095a08e41d7823f005208a411b8099020618142ed912f06aa0d141268a2307ee288204cc2f70fd23cac8f0872f0e4e16042c4858b222a1acc047c3a50726060429f407983820dd417b87e9095a08e4a9080c3004602641c59103068a260a016c09f058e0054040802d00d3001413f402d85f201343f480bf018e01a4016814880d30be402693d71db612b4063818701e9015e28482330bda182cb0b8272808305940914033884247fc19240198c5e0c9c2af8737088e56bc812401185320e3a002c015010200440b5800505ea01048e38018802305ac0208011006647841634033800a05ac17a8019922a05da008c2f30c2615249c188490f12112c1314005800a07240b5400582d6001401982f2800b00440028041003250941614019800a16dc0fa801105e612f4a0f83f10f4a057c7d3845503ea16dca0f87a91f52088c02c804105e612f406381b3040e420c1ef82e9129d00460e9800505e6004400c81b30067184c0aa401980820bcc25e80c70a9607ac3e882e9040e16dc79288d704462124034401183a6001402082f301da00cc0c582c3019e004400c403383a6001417984bd00b200cc0d9854b03d6083c3e890830f4a16dc7d38a9a8067074c179805903fe006625e8139019d0016020804b2a4206a48ef82f71032478425682f3097a028c311823f046a00a41148231046e015c002819d0236152c0f587d1041e0164a4b87a522fe047400c85b70d0a4982002c041009612b48f091df05ee2064a9081a90c4608d411f8029045208c411b805705e612f403c8033031603bc2a581eb0fa20eb427b94970fb216dc0a7821f0d0a4b940af86050bb6051493e83730cea093417e800525a100ce0ff803300b20bcc25e80c70a9607ac1d690830fb20f3433a8345068244442ed824d07ba081c4d640798082012c25691e123be0bdc40c95210352188c11a823f005208a4118823700ae0bcc25e85491e0e01e475183ad20a2062a03cc8490f9e16dc111806987ee306202bc1131e560bcc25e80a3018e0c8419582c9029a366c08c805900663c1c10380c9077e3c9477187a50f520f341e787d9003203fc42c8675011e0d14185834103fa4444302917b0bb61b2439186b309ee051480d837305360a4c12687ff07be1eec0b689428083015c0a5804080af01e402b804105e6469c1de82b880af0104179809b0f4a3cc402b806929ee06ca034c0bf00ae0bcc020809b0f52216425e81fb011e0c1202bc2f30082026c0348365079a01041798079077a1524180804b022612f405f80c70f4a1eac3d48fa70f8a1fdc42c8d9b03f606f4b2183cf011e03e408080ff040e4854178878101ea093c2b3816302f64614a30832505a60f9c12f8057135a108c4a0816d07c626d43dd857309d2109a034c04105e60ef4180855f00d209746cd4069801a3194034404180f20bcc25e80bf0abe031c0ab82ad234e0bc4585854902fe03040d48f0708f6000c09891850fa21f6442485b702420a9c111804118321c3c1f183f307ee040c12e85db0279055e179861302aa000a067c54b0c2612f41f78395001a1f34a6b407982ae01e409080030436033c48a813b008607d414e8f2b095a0bcc25e855f01460bc48a881df02e645ac066800d05fa46bc12782a707b20d2a0b9c6230b6e15240e7829d1e561e943d4921d1f52216415394950b564bec1a58e5b0e7a476c386407982ae000c10d80cf122a04ec05f855f018e01e20b1c2f3077a04620abc16b077a0bca067c0cf02f9)))) (q (q (ReplayFast.packedGroup 6 0xee032808080530194040806b047201a416c8039007600a40058309015e1e6c40f87b50f3e20443f0863d27de01c413f807b06ea0eec1e284eb166e04a44be85e50bbe03f4a2a93e71336266438986d504420eca03dc02905e901c600580390c7a188c03482d9007600a418480af0f3a3ea43cf8855095201c4116824b00f61c3c39683e9047501ee6e58591082616c4a6981b480e301a4014800b007218f416c803b061202bc3cf88110f2e01ac254879d1f521e6c3da87f700c60dd40388dcb0b22165420985b10a8e01ec7e981e717aa039203dc3751d4200ec005863d27de112c050806300ea0c8419784b90a9a366c40190ab01f657ec30c81e703f20e8427780e50f7a0bf41f3817080e3002c758870f0e5a08bc203406b801600e431e806905b200a4184806b049602e4177807112e613ac13f407190ee0bbc10580d7118501ae03482d9007200ec014800b061202bc3ce8ec30f2e3a843cf88550c7a01ac08c810900e2528c13f40718952479c0ce85570b2a1c3c39683e9023901ae00580390c7a01a416c8029061221dc17782f512e6230c27580d7041609fa014c01504c601940408f4b03fe01d4035827f00d20b6401d800b1d620d9c057817b0286459c01480f90f2e3a840b584330c7a044c96481e905b200ec1b9880f079a1e041b493e706363f3c49f898d0d6e264a035c16b001618f40328f4b22ce03e4035830f00e23a843e7904703da0194a4a8d6505f501c6823919880d7002c31e8eb11e96459c07c80150076102c6b28307032501a60058eb102f901960058055007101660058055a4f618f2029c4b9023e0c1201cc263002b002c031804920aa00e400a805301ce423c34b8ed321de0964130802b012a063409681de80a7002c00a803921be3e5a00dc5b705710056024800b20aa121c2308497092a3d1401c90df002a002c7588e1b03ca014c0318049046200ac24393310bb61a2c13f8055021e291400d907b07b20cb406981a280370b5c1a8801b0591015600580630709014e0058eb11c3609fc188808b066a0cdc309833500023da201cd38520aa012401c8f45090e552c2eb800b1d621a2c182874d03321724398828480730204243816b013e00e4044804908ca176c0058147063e3ac492a879f0f2e21c441785b700a60ab49b785a880a73904005404d87fe070c11e40438c06240a005c005001501062af8fd11d6200c40898089008207948cf817705d64354260826d004e070c0b28289276e11d423b8529181624e405582df025d01068cf8027271e0224260944f083a1cd2018c01104c6426c17a402da09a05ac219809f05a604dc3f98338802300b40bb803105ea05f402d80a701ee01bc26080e105fa27043cf879d0fee3ea4020801102d501060448041023201bc26080df03ce16dcb274041898201bc070831712ca0bbc1188051057e587c03582a900e100c601682f500b600c417880808063016c18184c108a200c41628081234e1664873403186060bf4260806f011205dc3c08031011603dc18880eb01be16dc0f393a50fea0042018c623059a08dc3c082bf0982469c87380310e0203ca018c4c100de157434f82890d4500b601882f512ca3cac186815d058e4e3c175802d041100c602080310f3a4a547e8808080833f440e881c9062100ce02e8358806347c40b5402d81e202341ec8507022900960188040802b08c470d806304ca1df40f0400580a60054193804300ea00cc05f8005018e009410280f51da900960218015005a184c012873f064e03ba00ac015010201a40be90930065010e0218033000a014c02580550a0a4e140ad81d900990156002827f0066014c0258043097600b405f80a3018e076476a957f009a03b400182a302fe0a9c309854f0896201c42b952907c2396a026c4ab239204ea021c033000a005402184cd2b7e0a32021c043006600b405f8005002a0cdc1468313015645a418780c90621010e1938033000a031c2018327006600b43178005021a010c0fa83a903b9010e019804d00aa45a40214055809a00cc02c81d900a9016601680bf000a0814064819a80ab031c1938207005a18bc05f8059034a06bc3458958809b00b42258033017e00140ee832f298a0502021c005017e01641024033800a09fc01680b700a612ac17a80bf0066010c026832f0c2602f40eb93d72b6e0b44001807b019e08bc38785c700a901360fa8033005a02dc225805305ea12ec05f81c1009a2e7c1af8ad1054610cc16d93e105fa01940d284931e4a53943d887d9101a058405c4065805a02fc56882a305b610cc0e080430956031c0eb855727564f5c7d582c101720e2c032837512a2549c061404d85ea07d40298033005a02dc22584bb0c26124c026805915a212ac0bf94c902410166066802c809b00b43098ad1009a18d40bf404d85c208e49d580a50716171c1178447018500ce01680b70896014c25582f5097602fc019804d042e053430984930316075c44b80ff0235013617a80bf00b20cbc0b2941f0f4a1ea404387c50fb63ea48f3804c80b301640b540bd889612ec7838d9b063a434a052d26300aa1384387829480b300b430982f5016e112c25d8165283e124c3d287a9010e1f6c7d4804d83ea0bd405b803f08a2014c255802d0382087c2d881ff03ae498c44b84e1082a049c04f403380a6) (q (ReplayFast.packedGroup 6 0xa8421983430056002c13180d1007e00ec08884110052003c169853a8047469c1788022807700e4002803a80730e1c001402380560224005961302ee5024081803d0072026c433806f098223a423a854108ee149c2c78429004600fe018802d0016077412482a102ca09a201ec00b02ce034201dc11105320a8201cc031005a17240cc844701360fea018cfd1001500b60058fd1087100ae0058fb102ee002c074817d095a00ac86d85db1b4e460c23b802c8057013c90a800b1f6205dc0058fb10056455401c80b3007600c4124403b80163ec402780e9095a059c01d8a770bea437c02b84f50a06448c868913503e6198201dc00b01d23ec4ae882b506fe027c1ba80d913a100e60058fb101d2454cae882b506fe05ac17a8165038224dc4ae902d06ea2c144af402b80163ec4074802b20b64ffc0b5837f03fe11dc17a816501f602143c68087025500ae02795d2804700140b5401393d21d444f3400d8dda10fa000c177001a002c00480010046004c012c00b0982082a011c63d09fa098a009c00b0012004c07584fd04c618f431180230a020422011c1c504c64a543cb8ea10952479c0ce801f8982104a009c00b1d623f84062866324f604240ce805301710006004800b001a00040098111003e03ac93d863d0a0a098a00fc00b1d62048400484e1003d004e000800b00c608c4b2f801304c618f412d861c802701140058063046200ac0048133026a5822000c00b00c600340098d3f008e0004118806d29aa0c6c01181672421008e11880470016018c0048263004600e2000c00d0026011c00580631d620024073802505a208c413b80390bea000415682e50115009600580e70102002c758817d0016039c0f28021001a004c023800909c210cc01d879d1d8600944b789c5007a098c31e8b450bb6280201ec00b1d6210cc010896f088e1d348758f970609009600580e7004a43ac00484e100163ac47cb827f29de0c12012c025001500ee05793dd006e0922012c26300470bbc31e4013801213840058eb10242044400980e701d6007e16c85788027002c75881210866044408481c3167602c400981e501d6232cb03800b1d62258c7dc82d1068e46dc04e826308ee50aa009c03b0221003600f800d0a0200240bb400d82ee002c00f905504c618f493d800d038a070411e400d8016007c82a82630c7a004c0ed800d0c46008c00981db00164154131863d0952104c06a80d700164154131863d0026076c004857f1d62009419983cd007a1004408879f00e100f60058eb10195004e005905504c618f411c800927a6018c75880230026126c2be85570aee25fc01e897b123e08548598950807b3fcca0b913101ca25443c382131275007e13f8177003e00fc01e82d1001213842bc403f801214141318059010100f600580090a0a098c31e96130102002c75880090a0a098c31e9613004a018c0e484e1145211dc7758291088205f200fc1770076007c040403b801600ec7d8826280771144002401f82ee09fc00484e1003d00860e281c90519003600681c503820c4c8b4823c801b05dc005905504c618f4044916920aa098c006802100470dd417a4021847245a400484ff07063ac401285570026008c010402585be0b4c04540218012155c009858b00c6037447b82bd034e240c0108602804700242c585571d7e036c0c7824f06d2008c0214013816a08bc060400d820a016a002c00b000a098c225800d00aa05dc01d81c309d605942a485b72946213c424884d0bb61ed48638025024a004c07e91b30ff6486435f83750652054a01dc55f00aa0042006c00504c600348f28080802b0b4c1e2400d801a157c026823d252a1e74761855f219e13840048030801b016c02e82c6800b157c131800d00760012006c26309d600f400a800d02ee0f44a198336801b005403784c109d600fc0e181650a9216dc867884f109a214c2ed878f0f6a1e84012812524ae00341b9833720b201fc0f382910486037c05c82711b0900f61318089001618f402d8177062a05947bc81e720b100ee12580890c7a004201cc02b09b20a02007c375038200f4169829902ca00a409282450f6e003c3c8807e805305943ef87e10f6e1e4c901800d048d00760898030800b001400e4015800a34d2004c0150012002c044806a801305ac005806300ca00a400481e503c201a401d82d9020e01140bd814506e601d413f8015035210cc1bc879f0f3a1fdc4088fa90802101c37b83cd08660b640f0818303ca044c0d485b72c9e089c0f381f703e24c0c1e9849b101603943df82fd02de0ec4198400980520024032800b1d62044c0ed8557002a098c31e923d085e045c0b4400982d600a40328039001208f40ea830e801300a401c801500ca01a4004800b00c601ec0ed805f0212011c118836a80bf01a401481a9002a095c94a879d1f5200e402f879f10aa1fdc032800903b6155c1298225086648f411d85bd0e7e0fa4a4a87150de61104113876505fe0a5c7cd407b83aa07fa02fc24b03aa069201cc06500d2005401480090306076c02f803880e34a54040405f80160b4c16c80eb00be187201cc03b007200a40d492950f3e1fdc03280290306076c034843306720a4441240098352002c31e826f195e097c10c80ab04ae184c0ea84b9015a06dc3cb947500120942035c63d04c5) (ReplayFast.packedGroup 6 0x54014874d005e001c0108039008a3eac01d904d007e01ac4f24045800e0054014874d004200bc026803f00d6247201cc047000e011400a80290e9a0084017858900c20134497892d0ea600e2030c0450b12011c003801500521d340108013034200fc5a34047800e004c27e801500521d3401792c3056e107c9978f0b27e6372c16582cf004e011c059804c808b0054014874d000e01141da84fd00250116022801506b10116014803d086a001c00a874d00421cfc01f8a5a805b00b4048875f0eb229ca016c09114b61d4452c4015800e016c13184a3008a00a43a68043002900a6016802f0052098c763804c805b00a413184a3000e017c03c4029800e016a00ac055001f1d1c77a8052800f003c00385c70085001e0b380150aae15541eb803d0016020416c802f0052098c0258007013d00a600a85531e5612040144015801e3cac03284a9002a1282008d04d0021003e0b5806100c601b401e8001000a000c01684a90b8e0a9427084fd09e613fc1318f2b0c9244dc2ed865f05a21174020800f0d3203aa030c06d005a05ac00280030002013404487770b8e107c030877a80db05ac01e8433000a000c000804d007300fc48e402d8e5a00b40b4400783962a343cd87b50f1e1e7c3f08375053201dc00383c108a63772016c0930e5a16240368005000600b401f806b00720134465406d8e4e1cb404487450b06045c03590df000a000c01e803f00da000401d904d009a23aa036c03f00d60cbca5381fc80571204015406980020c42026c075009900ee03a803a809301240bb4031806205da014c4a50051019624c809880af157cab14051800a1042015c02b00d9008e011803c8097001417a4041800a08f2012c0050459002e00280028013000415c40058016016c131800900160094002804d00ae01c43a6804100f1002e84d8263004a044c017800b04fd00be000816a801701d40054025807a00140b5800100ea013400a8025009602240378051007656f4017801500d2019421988ea80df0054ade80728097016c8308262804b05ac000904d00a20094037402385b20c42002c0050096008c037c05b239e098a011d24b000b044c011800500de05da002c02b04c601d403d800504fd01ee00581dc8047016c26682628027016c13140098a0a0022008c013087500360068022801700440054079801a0c12039c083001501c6006850e80df0f44005406d87ea002a035c00d045d01a6898800a80cb00347f94063801a326a02fc0e30015016e005800d00b501767ac800a80b340fc0054057a502002a02ac8150015014e448800a809b003407b404781ba002a022c4c30015010e006842e80830c7c005403f801a111a01ec00d02f900ee00682b4806b034c005403381aa002a018c0e7001500be037800a804300343444017a03e002a006c16b002e00340ff4017802e02240188358802f0b1c01a803b013e002c01081ad1d6205dc01780a90f2e3a84a32840b002e07b43ce803304c641848f8827e8077002c01081ad1d6205dc01780a90f2e3a848f382f4806b4a1c01d4033801600843c18eb102ee00bc054879d1f521e7c3f082e30bc6093474d807d043900c60058021014e017416386651e56002c104800d80620204005800d1d6205dc017816b038a02a43ce8fa90066079ca4a81688067513c00540218062020200fc36700420c4200dd53f00361d7c3ad8a56803729643b08a6e801b00c4005801b0b8e3ac400f826309fa0eac047800b003e098c00d800d0e561c94795848104f62b2c90688e8803f05ac04081670016007c00d8f2b058e00cc3c184c3062a11dc01a938d04f601ca006c01f001a1a0c019816a801b020400f801b0aae00f413185c702d60034163800b00de3cac02e878306b211dc19181ba807b13f42519192803f002c00d8f2b0d0a12a404b86490c8a007a01ac00b07220e74100918c8037006c163800b04fe01040b5401b803600c4040800b1d6205dc131803502d609fc0e385b70079006e00580311d6205dc00d816b04fe1614040403d8a92520a00dc15d003605ac01dc03100670b1c019800a8037059c795801b001612942608481032a145428c85f908bd006e005801b02ce129479584c10902065447485170a2a19442fc865d2232117c375855b21a2080c305803a8037002c342868300620a3c01e801b050500f600583671d6205dc017839b0f3a3b0c01e8fe727060cba01ec6cf0015006e005835b09723ac40bb82b90036495c0ca85d50f2e14440f38f5c80770e9c21e86ed0e1100e601c8d55038a31b201cc1c10396323a016c00103f9004e009875f0eb227e2014c4fd067e117a011c44714b100760b28fee802b130400540058016000c00080750039000e002802b001649ec1788fd12812008c04d8003005200542198001005a042429a819c805b10cc000829905a600b40da81ed0072274c4d6926d204e0ac201ccf371fe6505c4d4402d86ea030c79b89d080530004090817f04360ddca6087b08047188c00584ad2b963b6a00ac26b06c6067a001c00b1fa20bc4311927b095a000c116814d023200e41ba82d3056a01e2002c02b0016098c016803100461c3c0028003059207742a491a7045a13ac0e7857310a221343f087b524f603440bb803b002a0462002c02b0052469c0024029a34e00b412480010062))) (q (ReplayFast.packedGroup 4 0x1c006c74d0b9100263a68009003e001c00a800d001200cc01a803d0e9a004c00085c9033200c42538067001e0bb400840098e9a008477a80530e9a19e40104001802a00f4006804d00d2000416e8008802b00140068003009a008a000c007000200540ee8311039a0092010c74d0042010c02a4021802e0082013c043005900860038023001a1d3402685c9001600840164023800e0014006800104fe00c4188802300ae005200fc3c327d1003e00782b6802f1d3401f400d800e006400b800500061d3400680230b8626542e495f6801b00343a680070b92066447d4019800e09fa00bc00700320a0c01e801f051a0b74006874d11fe005c0104019803200343a6801700420d6c39f892f1dea4fcc96182ca8033007c01e801900822aac01240198e2e007c00680050032008c188803700ae3d8c3098017065d006601e874d0031005e00b802700b9007e0068ed300250036006801f00163b84009401f803e0034467874d0085007e003801e801b001c006800503c90036003803d0e9a002c17680bb00be1cdc0108435001a001c005873700b60014133828300a2574413c8a38801b1c6c0064015800e1d3400a800100d200940ee90810a921e745b18b671d861c5c131856f001201241b095f8802b0664003c007002a128c0094015807a) (q (ReplayFast.packedGroup 2 0x129c02f400d8102001c0178019001705ac02585b7003900260098001005e01e402680590055001e0b584330079000e00180808003001c000874d002a1cda000c74d007e001c006800700121d340078ef5000a000400581990026244c02784a713024392007c74d004d002600480170e9a003c021801a801f) (ReplayFast.packedGroup 0 0x1780070032002c0028003000201e40098009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37208 : (runProg 6 (evenMask 217) (s37208,get4 s37208 0) p37208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h47 h52 h56 h80 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s37208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z5436,Z761,Z761⟩,⟨(R u30 Z1521 30),(R Z6791 u80 80),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2592,(R (R Z7465 u80 80) u104 104),Z2592,Z2592⟩⟩,⟨⟨(R Z163 u8 8),Z3839,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z964 91),Z5962,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6934 u80 80),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2889,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z424 1),(R Z4811 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1158,(R Z6262 u104 104),Z1158,Z1158⟩,⟨(R u108 Z2156 108),(R Z7080 u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z612 u80 80),Z5121,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1357,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1357,Z1357⟩,⟨Z2365,(R Z7271 u104 104),Z2365,Z2365⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z5510,Z800,Z800⟩,⟨(R u91 Z1596 91),Z6842,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z7525,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3999 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1014 u52 52),(R (R Z6016 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6974 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z480,(R Z4857 u8 8),Z480,Z480⟩,⟨Z1193,(R (R Z6320 u80 80) u104 104),Z1193,Z1193⟩,⟨(R u108 Z2254 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3179⟩,⟨⟨(R Z666 u69 69),Z5177,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),(R (R Z6697 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2398 47),Z7310,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z896,Z5661,Z896,Z896⟩,⟨(R (R Z1653 u80 80) u94 94),Z6881,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2781,Z7646,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u69 69),(R Z4752 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1073 85),(R Z6070 u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7024,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z507,Z4922,Z507,Z507⟩,⟨Z1235,Z6377,Z1235,Z1235⟩,⟨(R u108 Z2273 108),(R (R Z7184 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3233⟩,⟨⟨(R u30 Z683 30),Z5259,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1426 91),Z6732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2450,Z2450⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R Z5798 u56 56),Z922,Z922⟩,⟨(R Z1760 u97 97),Z6907,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2804,(R Z7745 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z349 u69 69),(R Z4778 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u30 Z1113 30),(R (R Z6156 u52 52) u116 116),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2117,Z7051,Z2117,Z2117⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z566,Z5079,Z566,Z566⟩,⟨Z1254,(R (R Z6480 u52 52) u116 116),Z1254,Z1254⟩,⟨Z2335,Z7212,Z2335,Z2335⟩,Z3283⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5352,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u30 Z1503 30),Z6762,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2558,(R Z7409 u80 80),Z2558,Z2558⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z5452,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u27 Z1558 27),(R Z6798 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u99 Z2632 99),(R Z7476 u80 80),(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z173,Z3858,Z173,Z173⟩,⟨(R u91 Z977 91),(R Z5970 u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1878 37),(R (R (R Z6942 u52 52) u80 80) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2907 u116 116),(R (R Z7839 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4826 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1175 85),(R (R Z6278 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2160,(R Z7087 u104 104),Z2160,Z2160⟩,(R u121 Z3144 121)⟩,⟨⟨Z642,Z5136,Z642,Z642⟩,⟨(R u27 Z1377 27),(R Z6620 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,Z7282,Z2371,Z2371⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z5591,Z830,Z830⟩,⟨Z1606,(R Z6857 u104 104),Z1606,Z1606⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7540 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4239 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1026,Z6027,Z1026,Z1026⟩,⟨(R u101 Z1939 101),(R Z6993 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z484,(R (R Z4890 u8 8) u56 56),Z484,Z484⟩,⟨Z1202,(R (R (R Z6335 u52 52) u80 80) u116 116),Z1202,Z1202⟩,⟨(R u108 Z2258 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3195⟩,⟨⟨Z671,Z5193,Z671,Z671⟩,⟨(R u27 Z1396 27),Z6714,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 Z2405 47),Z7317,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R Z5721 u56 56),Z906,Z906⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6886 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2791,(R Z7661 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z322 u8 8),(R Z4756 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6085 u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7032 u52 52) u116 116),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨Z511,(R Z5008 u56 56),Z511,Z511⟩,⟨Z1239,(R (R Z6387 u52 52) u116 116),Z1239,Z1239⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z7192 u80 80),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u30 Z687 30),(R Z5294 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1430 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R Z7384 u52 52) u116 116),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3810,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z926,(R Z5847 u56 56),Z926,Z926⟩,⟨(R u99 Z1799 99),Z6914,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2827 u56 56),Z7757,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z382,(R Z4787 u8 8),Z382,Z382⟩,⟨(R u85 Z1124 85),Z6196,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2134,(R Z7060 u104 104),Z2134,Z2134⟩,(R u108 Z3090 108)⟩,⟨⟨Z579,Z5086,Z579,Z579⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6553 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,Z7232,Z2345,Z2345⟩,Z3294⟩,⟨⟨Z725,Z5372,Z725,Z725⟩,⟨(R u30 Z1507 30),(R Z6771 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2565 u52 52),(R Z7428 u80 80),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3603,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z5463,Z783,Z783⟩,⟨(R u27 Z1572 27),Z6804,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2700,(R (R (R Z7484 u52 52) u80 80) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z186,Z3866,Z186,Z186⟩,⟨Z989,Z5981,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6947,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7851 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z455,(R (R Z4834 u8 8) u56 56),Z455,Z455⟩,⟨Z1180,(R Z6303 u80 80),Z1180,Z1180⟩,⟨Z2170,Z7093,Z2170,Z2170⟩,Z3166⟩,⟨⟨Z648,(R Z5144 u56 56),Z648,Z648⟩,⟨(R u91 Z1381 91),(R Z6628 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2378,Z7291,Z2378,Z2378⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5606,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u30 Z1618 30),(R Z6862 u104 104),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2758,(R Z7545 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z285,(R Z4657 u56 56),Z285,Z285⟩,⟨Z1036,Z6040,Z1036,Z1036⟩,⟨Z1958,Z6999,Z1958,Z1958⟩,(R u121 Z2943 121)⟩,⟨⟨Z491,(R Z4901 u8 8),Z491,Z491⟩,⟨(R Z1222 u8 8),(R Z6339 u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2262 108),Z7161,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3205⟩,⟨⟨Z675,Z5216,Z675,Z675⟩,⟨(R u27 Z1402 27),Z6721,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R (R Z7339 u52 52) u116 116),Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,Z5736,Z910,Z910⟩,⟨Z1712,(R Z6893 u104 104),Z1712,Z1712⟩,⟨Z2795,(R (R Z7674 u52 52) u116 116),Z2795,Z2795⟩⟩,⟨⟨Z332,(R Z4765 u8 8),Z332,Z332⟩,⟨Z1095,Z6090,Z1095,Z1095⟩,⟨(R u57 Z2070 57),Z7037,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),Z5060,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1244,Z6391,Z1244,Z1244⟩,⟨(R u37 Z2296 37),(R Z7199 u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3267⟩,⟨⟨(R u30 Z691 30),Z5314,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1457 30),(R Z6749 u80 80),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u121 Z2516 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3816,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z931,(R Z5870 u56 56),Z931,Z931⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6922,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2837,Z7766,Z2837,Z2837⟩⟩,⟨⟨(R Z402 u104 104),(R Z4793 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1131 85),(R (R Z6218 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2140 u44 44),Z7066,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3105⟩,⟨⟨(R Z590 u44 44),Z5092,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6558,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),Z7251,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3311⟩,⟨⟨(R u47 Z731 47),Z5401,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u30 Z1512 30),Z6777,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2584,(R (R Z7445 u80 80) u104 104),Z2584,Z2584⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z793,Z5492,Z793,Z793⟩,⟨(R u91 Z1586 91),Z6823,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2712 37),(R Z7504 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,⟨Z1001,(R Z6000 u104 104),Z1001,Z1001⟩,⟨(R u101 Z1892 101),(R (R Z6955 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z466,(R Z4847 u8 8),Z466,Z466⟩,⟨(R u85 Z1187 85),(R Z6312 u80 80),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2250 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u30 Z3173 30)⟩,⟨⟨Z656,Z5162,Z656,Z656⟩,⟨(R u91 Z1385 91),Z6666,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2385 47),(R Z7301 u80 80),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z5648 u56 56),Z883,Z883⟩,⟨Z1626,Z6873,Z1626,Z1626⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7561 u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z290,(R Z4737 u8 8),Z290,Z290⟩,⟨(R Z1040 u116 116),Z6047,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z7013 u104 104),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u57 Z2950 57)⟩,⟨⟨Z499,Z4906,Z499,Z499⟩,⟨(R (R Z1227 u8 8) u56 56),Z6362,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2267 108),(R Z7173 u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u30 Z679 30),Z5236,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2443 47),(R (R Z7358 u52 52) u116 116),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z916,(R Z5748 u56 56),Z916,Z916⟩,⟨(R Z1734 u38 38),Z6899,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2800,(R (R Z7683 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z343,(R Z4771 u8 8),Z343,Z343⟩,⟨(R u30 Z1109 30),Z6114,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2100 121),(R Z7045 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z557 91),(R Z5069 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1250,(R Z6464 u104 104),Z1250,Z1250⟩,⟨(R u101 Z2320 101),Z7205,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3274⟩,⟨⟨Z715,(R Z5323 u56 56),Z715,Z715⟩,⟨(R u85 Z1493 85),(R Z6756 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2537 u97 97),(R (R Z7403 u80 80) u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3488⟩⟩,⟨⟨⟨Z151,Z3824,Z151,Z151⟩,⟨Z935,Z5955,Z935,Z935⟩,⟨Z1831,Z6929,Z1831,Z1831⟩,⟨Z2853,(R Z7806 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z406,(R Z4802 u8 8),Z406,Z406⟩,⟨Z1140,Z6238,Z1140,Z1140⟩,⟨Z2148,(R (R Z7074 u80 80) u104 104),Z2148,Z2148⟩,(R u57 Z3116 57)⟩,⟨⟨Z605,Z5115,Z605,Z605⟩,⟨Z1347,(R Z6606 u104 104),Z1347,Z1347⟩,⟨Z2358,(R Z7266 u104 104),Z2358,Z2358⟩,Z3315⟩,⟨⟨(R u47 Z737 47),Z5417,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u30 Z1517 30),(R (R Z6785 u80 80) u104 104),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2588 u116 116),(R Z7451 u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,Z5437,Z764,Z764⟩,⟨(R u30 Z1524 30),(R Z6792 u80 80),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2593 u116 116),(R (R Z7466 u80 80) u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3840,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),Z5965,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u99 Z1848 99),(R Z6936 u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2894,(R Z7815 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z429,(R Z4815 u8 8),Z429,Z429⟩,⟨Z1167,(R Z6264 u104 104),Z1167,Z1167⟩,⟨(R u108 Z2157 108),(R Z7081 u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z618,(R Z5123 u56 56),Z618,Z618⟩,⟨(R Z1358 u94 94),(R (R (R Z6615 u52 52) u104 104) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2367,(R (R Z7279 u52 52) u116 116),Z2367,Z2367⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),Z5519,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7527 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4033 u8 8) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1016,Z6018,Z1016,Z1016⟩,⟨(R u101 Z1936 101),(R (R Z6978 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z481,(R Z4858 u8 8),Z481,Z481⟩,⟨Z1194,(R Z6328 u80 80),Z1194,Z1194⟩,⟨(R u108 Z2255 108),Z7135,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3186⟩,⟨⟨(R Z668 u69 69),(R Z5179 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2401 47),(R Z7312 u104 104),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z898,(R Z5689 u56 56),Z898,Z898⟩,⟨(R Z1654 u94 94),Z6882,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2784,(R (R Z7648 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R Z297 u69 69),(R Z4753 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1077 85),(R Z6072 u104 104),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z2000 101),Z7025,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z508,Z4926,Z508,Z508⟩,⟨Z1236,Z6378,Z1236,Z1236⟩,⟨(R u108 Z2274 108),Z7185,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3246⟩,⟨⟨Z684,Z5261,Z684,Z684⟩,⟨(R u91 Z1427 91),(R Z6733 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R Z7374 u104 104),Z2451,Z2451⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,(R Z5813 u56 56),Z923,Z923⟩,⟨(R Z1761 u97 97),(R Z6909 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2805,(R Z7746 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z350 u69 69),(R (R Z4780 u8 8) u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1114,Z6170,Z1114,Z1114⟩,⟨Z2122,Z7054,Z2122,Z2122⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z570,Z5081,Z570,Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6538 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2339,Z7213,Z2339,Z2339⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z722 u94 94),Z5366,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1504 30),Z6763,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2560,(R Z7410 u80 80),Z2560,Z2560⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5457,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u27 Z1565 27),Z6800,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u99 Z2636 99),(R Z7477 u80 80),(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨Z178,Z3859,Z178,Z178⟩,⟨(R u91 Z979 91),Z5973,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),(R Z6943 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7840,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4827 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1176 85),Z6282,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2161,Z7089,Z2161,Z2161⟩,(R u121 Z3150 121)⟩,⟨⟨Z643,Z5138,Z643,Z643⟩,⟨(R u91 Z1378 91),(R Z6623 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,(R (R Z7287 u52 52) u116 116),Z2374,Z2374⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3661,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u1 Z833 1),Z5596,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u30 Z1609 30),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4297 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1027,Z6030,Z1027,Z1027⟩,⟨(R u101 Z1940 101),Z6995,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z485,(R (R Z4898 u8 8) u56 56),Z485,Z485⟩,⟨Z1203,(R (R (R Z6336 u52 52) u80 80) u116 116),Z1203,Z1203⟩,⟨(R u108 Z2259 108),(R Z7150 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3196⟩,⟨⟨Z672,Z5209,Z672,Z672⟩,⟨(R u27 Z1397 27),Z6715,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2406 47),Z7333,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5724,Z907,Z907⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6887,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2792,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R Z323 u8 8),(R Z4757 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6086 u52 52) u116 116),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7033 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z515 27),(R Z5038 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1241,(R (R Z6388 u52 52) u116 116),Z1241,Z1241⟩,⟨(R u37 Z2285 37),(R (R Z7194 u80 80) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u30 Z688 30),Z5297,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1446,Z6745,Z1446,Z1446⟩,⟨(R u57 Z2490 57),Z7385,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z5848 u56 56),Z927,Z927⟩,⟨(R u99 Z1808 99),Z6915,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2829 u56 56),(R (R Z7763 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z385,(R Z4788 u8 8),Z385,Z385⟩,⟨(R u85 Z1125 85),(R Z6201 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2135,Z7062,Z2135,Z2135⟩,(R u108 Z3094 108)⟩,⟨⟨Z582,Z5089,Z582,Z582⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6554 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R (R Z7234 u52 52) u116 116),Z2348,Z2348⟩,Z3303⟩,⟨⟨Z726,Z5383,Z726,Z726⟩,⟨(R u30 Z1508 30),Z6773,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2573,(R (R (R Z7430 u52 52) u80 80) u116 116),Z2573,Z2573⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z784,Z5466,Z784,Z784⟩,⟨(R u91 Z1580 91),Z6805,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),(R (R (R Z7485 u52 52) u80 80) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z992,Z5990,Z992,Z992⟩,⟨(R (R u37 Z1888 37) u38 38),Z6949,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2918 57)⟩,⟨⟨Z459,(R Z4836 u8 8),Z459,Z459⟩,⟨Z1183,(R Z6309 u80 80),Z1183,Z1183⟩,⟨(R (R Z2194 u35 35) u44 44),Z7108,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u30 Z3168 30)⟩,⟨⟨Z650,Z5145,Z650,Z650⟩,⟨(R u91 Z1382 91),(R (R Z6657 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2379,(R Z7295 u80 80),Z2379,Z2379⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z866 65),Z5607,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1620 30),(R (R Z6870 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2760,(R (R Z7553 u52 52) u116 116),Z2760,Z2760⟩⟩,⟨⟨Z287,(R Z4659 u56 56),Z287,Z287⟩,⟨(R Z1037 u116 116),(R Z6042 u80 80),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7000,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2945 121)⟩,⟨⟨Z492,(R Z4902 u8 8),Z492,Z492⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6342 u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3206 u94 94)⟩,⟨⟨Z676,(R Z5218 u56 56),Z676,Z676⟩,⟨(R u27 Z1403 27),(R Z6723 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2437 47),Z7340,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z911,Z5737,Z911,Z911⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,⟨Z2796,Z7675,Z2796,Z2796⟩⟩,⟨⟨Z334,(R Z4766 u8 8),Z334,Z334⟩,⟨(R u30 Z1106 30),Z6094,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u57 Z2076 57),Z7039,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),Z5062,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1246,Z6394,Z1246,Z1246⟩,⟨(R u101 Z2307 101),(R Z7200 u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3268⟩,⟨⟨Z702,Z5316,Z702,Z702⟩,⟨(R Z1473 u21 21),Z6750,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u121 Z2519 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3817,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z932,(R Z5871 u56 56),Z932,Z932⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6924 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2839,Z7768,Z2839,Z2839⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4795 u8 8) u56 56),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1133,(R (R Z6219 u52 52) u116 116),Z1133,Z1133⟩,⟨(R u108 Z2144 108),(R Z7068 u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z593,Z5093,Z593,Z593⟩,⟨Z1307,Z6562,Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R Z7253 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3312⟩,⟨⟨Z732,Z5402,Z732,Z732⟩,⟨(R u30 Z1513 30),(R Z6779 u80 80),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2585,(R Z7447 u80 80),Z2585,Z2585⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z796,Z5493,Z796,Z796⟩,⟨(R u91 Z1590 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),(R (R Z7508 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨Z1003,Z6006,Z1003,Z1003⟩,⟨(R u101 Z1895 101),Z6956,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z471,(R Z4853 u8 8),Z471,Z471⟩,⟨(R u85 Z1188 85),(R (R Z6317 u80 80) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2251 108),Z7115,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u30 Z3174 30)⟩,⟨⟨Z660,Z5163,Z660,Z660⟩,⟨(R u91 Z1387 91),(R (R Z6689 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2386 47),(R (R (R Z7303 u52 52) u80 80) u116 116),(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R Z5649 u56 56),Z884,Z884⟩,⟨Z1631,(R (R Z6878 u52 52) u116 116),Z1631,Z1631⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7562 u52 52) u116 116),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z293,(R Z4738 u8 8),Z293,Z293⟩,⟨(R Z1041 u116 116),Z6053,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z7014 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u57 Z2951 57)⟩,⟨⟨Z501,Z4908,Z501,Z501⟩,⟨Z1230,(R Z6370 u104 104),Z1230,Z1230⟩,⟨(R u108 Z2268 108),Z7176,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3210 u94 94)⟩,⟨⟨Z680,(R Z5243 u56 56),Z680,Z680⟩,⟨(R u91 Z1423 91),Z6729,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2444 47),Z7360,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z918,(R Z5749 u56 56),Z918,Z918⟩,⟨(R Z1735 u38 38),Z6900,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2801,(R (R Z7684 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z346,(R Z4772 u8 8),Z346,Z346⟩,⟨(R u30 Z1110 30),Z6145,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2102 121),Z7047,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z558 91),Z5072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1251,(R (R Z6477 u52 52) u116 116),Z1251,Z1251⟩,⟨(R u101 Z2322 101),(R Z7207 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3276⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5333,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z6758,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2541,(R Z7405 u80 80),Z2541,Z2541⟩,Z3489⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,⟨(R u27 Z938 27),Z5956,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6930,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨Z2855,(R Z7807 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),(R Z4806 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1147 u94 94),Z6245,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2150,(R Z7076 u80 80),Z2150,Z2150⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z606 108),Z5116,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1354 u94 94),(R Z6607 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2359,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2359,Z2359⟩,Z3316⟩,⟨⟨(R u47 Z739 47),Z5424,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u30 Z1518 30),(R Z6787 u80 80),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2589 u116 116),(R Z7452 u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z5441,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u30 Z1525 30),Z6794,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2594,(R (R Z7467 u80 80) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z166 u8 8),Z3841,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z970 91),Z5966,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z6938 u80 80) u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2900,(R (R Z7837 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z434 65),(R Z4818 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1168,Z6270,Z1168,Z1168⟩,⟨(R u108 Z2158 108),Z7083,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z639,Z5125,Z639,Z639⟩,⟨(R u27 Z1362 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2368,Z7280,Z2368,Z2368⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z802 u8 8),Z5535,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z6845,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),Z7528,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4035 u8 8) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1018,Z6022,Z1018,Z1018⟩,⟨(R u101 Z1937 101),Z6979,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z482,(R (R Z4864 u8 8) u56 56),Z482,Z482⟩,⟨Z1199,(R (R (R Z6333 u52 52) u80 80) u116 116),Z1199,Z1199⟩,⟨(R u108 Z2256 108),Z7136,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3187⟩,⟨⟨(R Z669 u69 69),(R Z5189 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z6702,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2403 47),Z7314,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,Z5691,Z904,Z904⟩,⟨(R (R Z1655 u80 80) u94 94),Z6883,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2786,Z7649,Z2786,Z2786⟩⟩,⟨⟨(R Z298 u69 69),(R Z4754 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1079 85),Z6077,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7026,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2975 121)⟩,⟨⟨Z509,Z4937,Z509,Z509⟩,⟨Z1237,(R (R Z6385 u52 52) u116 116),Z1237,Z1237⟩,⟨(R u108 Z2275 108),(R Z7188 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u30 Z685 30),Z5262,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1428 91),Z6734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R Z7375 u104 104),Z2455,Z2455⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,(R Z5834 u56 56),Z924,Z924⟩,⟨(R Z1762 u97 97),Z6911,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2806,(R Z7747 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z352 u69 69),(R Z4784 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1115 30),Z6178,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2124,Z7056,Z2124,Z2124⟩,(R Z3074 u52 52)⟩,⟨⟨Z576,Z5082,Z576,Z576⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6540 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z7228,Z2341,Z2341⟩,(R Z3289 u56 56)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z5369 u56 56),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u30 Z1505 30),Z6765,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2561,(R Z7424 u80 80),Z2561,Z2561⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z5460 u56 56),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u27 Z1570 27),(R (R Z6802 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2639 99),(R Z7478 u80 80),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨(R u91 Z980 91),Z5974,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),(R Z6944 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2909 u104 104),(R (R Z7849 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4828 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1177 85),Z6286,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2162,(R (R Z7091 u52 52) u116 116),Z2162,Z2162⟩,Z3155⟩,⟨⟨Z645,Z5139,Z645,Z645⟩,⟨(R u91 Z1379 91),(R Z6624 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,(R (R Z7288 u52 52) u116 116),Z2376,Z2376⟩,Z3352⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u1 Z840 1),Z5601,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1614,(R Z6860 u104 104),Z1614,Z1614⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7543 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4299 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1029,Z6034,Z1029,Z1029⟩,⟨(R u101 Z1941 101),(R (R Z6997 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z486,(R (R Z4899 u8 8) u56 56),Z486,Z486⟩,⟨Z1206,(R Z6337 u80 80),Z1206,Z1206⟩,⟨(R u108 Z2260 108),(R (R Z7159 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3198⟩,⟨⟨Z673,Z5211,Z673,Z673⟩,⟨(R u27 Z1398 27),(R Z6716 u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2407 47),(R Z7335 u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5728 u56 56),Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6889,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2793,(R Z7664 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R Z324 u8 8),(R Z4761 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6087 u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7034,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z518 27),(R Z5053 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z6389,Z1242,Z1242⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7196 u80 80),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3264⟩,⟨⟨Z689,(R Z5299 u56 56),Z689,Z689⟩,⟨Z1447,Z6746,Z1447,Z1447⟩,⟨(R u57 Z2493 57),Z7387,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,(R Z5849 u56 56),Z929,Z929⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6916,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R Z2830 u56 56),(R (R Z7764 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z391,(R Z4789 u8 8),Z391,Z391⟩,⟨(R u85 Z1127 85),(R Z6203 u104 104),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2136,(R (R Z7064 u52 52) u116 116),Z2136,Z2136⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z588 u44 44),Z5090,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6555 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),Z7236,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3305⟩,⟨⟨(R u47 Z728 47),Z5388,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u30 Z1509 30),(R (R Z6775 u52 52) u116 116),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2574,(R Z7431 u80 80),Z2574,Z2574⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,(R Z5477 u56 56),Z787,Z787⟩,⟨(R u91 Z1584 91),Z6819,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2706 37),(R Z7486 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z995,(R Z5997 u104 104),Z995,Z995⟩,⟨(R u101 Z1889 101),(R Z6951 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2921 57)⟩,⟨⟨Z460,(R Z4838 u8 8),Z460,Z460⟩,⟨Z1184,(R Z6310 u80 80),Z1184,Z1184⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7110 u104 104),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u30 Z3171 30)⟩,⟨⟨Z651,Z5146,Z651,Z651⟩,⟨(R u91 Z1383 91),(R (R Z6658 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2380,(R Z7297 u80 80),Z2380,Z2380⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5634 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u30 Z1621 30),Z6871,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2762,Z7554,Z2762,Z2762⟩⟩,⟨⟨Z288,(R Z4733 u8 8),Z288,Z288⟩,⟨(R Z1038 u116 116),Z6045,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1961 37),(R Z7010 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z495,(R Z4903 u8 8),Z495,Z495⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6343 u80 80),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2264 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u30 Z677 30),Z5221,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1404 27),Z6725,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2438 47),Z7341,(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,(R Z5739 u56 56),Z913,Z913⟩,⟨Z1732,(R (R Z6897 u52 52) u116 116),Z1732,Z1732⟩,⟨Z2797,Z7676,Z2797,Z2797⟩⟩,⟨⟨Z335,(R Z4768 u8 8),Z335,Z335⟩,⟨Z1107,Z6098,Z1107,Z1107⟩,⟨(R u121 Z2093 121),Z7041,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z554 91),Z5066,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1247,(R Z6461 u104 104),Z1247,Z1247⟩,⟨(R u101 Z2310 101),(R Z7201 u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨Z704,Z5320,Z704,Z704⟩,⟨(R u85 Z1487 85),Z6752,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2525 121),(R Z7399 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z933,Z5953,Z933,Z933⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6926,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2841,(R (R (R Z7804 u52 52) u104 104) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4797 u8 8),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1134,Z6222,Z1134,Z1134⟩,⟨(R u108 Z2145 108),(R Z7070 u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u108 Z595 108),(R Z5098 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1324 30),Z6564,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2355 u38 38),Z7255,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3313⟩,⟨⟨(R u47 Z733 47),(R Z5404 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u30 Z1514 30),(R Z6781 u80 80),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2586,(R (R (R Z7449 u52 52) u80 80) u116 116),Z2586,Z2586⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R Z5495 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z6827,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z7509,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z192,Z3883,Z192,Z192⟩,⟨(R Z1011 u52 52),(R (R Z6013 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1896 101),Z6957,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z472,(R (R Z4855 u8 8) u56 56),Z472,Z472⟩,⟨(R u85 Z1189 85),(R (R Z6318 u80 80) u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),Z7116,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u30 Z3176 30)⟩,⟨⟨Z663,(R Z5174 u56 56),Z663,Z663⟩,⟨(R u91 Z1388 91),(R (R Z6691 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2392 47),(R Z7304 u80 80),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,Z5656,Z887,Z887⟩,⟨Z1641,(R (R Z6879 u52 52) u116 116),Z1641,Z1641⟩,⟨(R Z2778 u38 38),(R (R Z7563 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4747 u8 8) u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1070 85),Z6055,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),(R Z7015 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z502,Z4909,Z502,Z502⟩,⟨Z1233,(R Z6371 u104 104),Z1233,Z1233⟩,⟨(R u108 Z2270 108),(R Z7180 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3211⟩,⟨⟨(R u30 Z681 30),Z5245,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1424 91),Z6730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2445 47),Z7361,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,(R Z5770 u56 56),Z920,Z920⟩,⟨(R Z1737 u38 38),Z6901,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2802,(R Z7742 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z347 u69 69),(R Z4773 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1111,(R (R Z6153 u52 52) u116 116),Z1111,Z1111⟩,⟨(R u121 Z2109 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z560,Z5075,Z560,Z560⟩,⟨Z1252,(R (R Z6478 u52 52) u116 116),Z1252,Z1252⟩,⟨(R Z2325 u111 111),Z7209,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3277⟩,⟨⟨(R Z719 u80 80),Z5341,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u30 Z1501 30),(R (R Z6760 u52 52) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2547,(R (R (R Z7407 u52 52) u80 80) u116 116),Z2547,Z2547⟩,Z3491⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R u27 Z941 27),Z5958,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1841 u35 35) u52 52),Z6931,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,⟨Z2856,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z415 1),(R Z4807 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1148,Z6247,Z1148,Z1148⟩,⟨(R u108 Z2154 108),(R (R (R Z7078 u52 52) u80 80) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z607 108),Z5118,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1355 u94 94),(R Z6608 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2361,(R Z7269 u104 104),Z2361,Z2361⟩,Z3317⟩,⟨⟨(R u47 Z742 47),Z5431,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u30 Z1519 30),(R (R (R Z6789 u52 52) u80 80) u116 116),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2590 u116 116),(R (R Z7462 u80 80) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z5443,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u30 Z1526 30),Z6796,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7475 u52 52) u80 80) u116 116),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3854,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z971 91),Z5967,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1859 108),(R Z6940 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7838 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4822 u8 8) u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1174 u21 21),(R (R Z6277 u52 52) u116 116),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2159 108),Z7085,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z640,Z5127,Z640,Z640⟩,⟨(R u27 Z1368 27),(R Z6618 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2369,Z7281,Z2369,Z2369⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),Z5587,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1603,Z6846,Z1603,Z1603⟩,⟨(R u101 Z2740 101),Z7529,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,(R Z4175 u56 56),Z247,Z247⟩,⟨Z1021,Z6025,Z1021,Z1021⟩,⟨(R u101 Z1938 101),Z6980,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z483,(R (R Z4885 u8 8) u56 56),Z483,Z483⟩,⟨Z1201,(R (R (R Z6334 u52 52) u80 80) u116 116),Z1201,Z1201⟩,⟨(R u108 Z2257 108),(R Z7146 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3192⟩,⟨⟨(R Z670 u69 69),Z5191,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z6713,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2404 47),(R (R Z7316 u52 52) u116 116),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,(R Z5713 u56 56),Z905,Z905⟩,⟨(R (R Z1656 u80 80) u94 94),Z6884,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2790,Z7650,Z2790,Z2790⟩⟩,⟨⟨Z300,(R Z4755 u8 8),Z300,Z300⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6078,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7031 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨Z510,(R Z4948 u56 56),Z510,Z510⟩,⟨Z1238,(R (R Z6386 u52 52) u116 116),Z1238,Z1238⟩,⟨Z2276,(R Z7190 u80 80),Z2276,Z2276⟩,(R Z3260 u111 111)⟩,⟨⟨Z686,(R Z5264 u56 56),Z686,Z686⟩,⟨(R u91 Z1429 91),Z6742,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2473 108),(R Z7376 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z925,(R Z5839 u56 56),Z925,Z925⟩,⟨(R Z1763 u97 97),(R (R Z6913 u52 52) u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2821,(R (R Z7755 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z380,(R Z4786 u8 8),Z380,Z380⟩,⟨(R u85 Z1122 85),Z6194,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2126,Z7058,Z2126,Z2126⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z577,(R Z5084 u56 56),Z577,Z577⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6546,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,(R Z7230 u104 104),Z2342,Z2342⟩,Z3291⟩,⟨⟨Z724,Z5371,Z724,Z724⟩,⟨(R u30 Z1506 30),Z6767,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2563 u52 52),(R (R Z7426 u80 80) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z778,Z5462,Z778,Z778⟩,⟨(R u27 Z1571 27),Z6803,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2642 u116 116),(R (R (R Z7483 u52 52) u80 80) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R u91 Z982 91),Z5975,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),(R Z6945 u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7850 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4832 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1178 85),(R Z6295 u80 80),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2168,Z7092,Z2168,Z2168⟩,Z3158⟩,⟨⟨Z647,Z5141,Z647,Z647⟩,⟨(R u91 Z1380 91),(R Z6627 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2377,(R (R Z7289 u52 52) u116 116),Z2377,Z2377⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z859 65),(R Z5604 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1617 30),(R Z6861 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2753,(R Z7544 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),(R Z4355 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1032,Z6038,Z1032,Z1032⟩,⟨(R Z1957 u104 104),Z6998,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2942 121)⟩,⟨⟨Z488,(R (R Z4900 u8 8) u56 56),Z488,Z488⟩,⟨Z1212,(R Z6338 u80 80),Z1212,Z1212⟩,⟨(R u108 Z2261 108),Z7160,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3201⟩,⟨⟨(R u30 Z674 30),Z5215,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1399 27),Z6717,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2408 47),Z7337,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5734 u56 56),Z909,Z909⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6891,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2794,(R Z7665 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z326,(R (R Z4764 u8 8) u56 56),Z326,Z326⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6088 u52 52) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z7036,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z522 27),Z5058,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1243,Z6390,Z1243,Z1243⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R (R Z7198 u52 52) u80 80) u116 116),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3265⟩,⟨⟨(R u30 Z690 30),(R Z5309 u56 56),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1450 30),Z6747,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2497 57),(R (R Z7392 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3814,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z930,(R Z5869 u56 56),Z930,Z930⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6917 u80 80),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R Z2831 u56 56),(R (R Z7765 u52 52) u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4792 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u85 Z1128 85),(R (R Z6217 u52 52) u116 116),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2137,Z7065,Z2137,Z2137⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z589 u44 44),Z5091,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6556 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R Z7249 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3310⟩,⟨⟨Z729,(R Z5399 u56 56),Z729,Z729⟩,⟨(R u30 Z1511 30),Z6776,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2577,(R Z7432 u80 80),Z2577,Z2577⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,(R Z5490 u56 56),Z789,Z789⟩,⟨(R u91 Z1585 91),(R Z6821 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2708 37),Z7502,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z189,Z3876,Z189,Z189⟩,⟨Z1000,(R Z5999 u104 104),Z1000,Z1000⟩,⟨(R u101 Z1891 101),Z6953,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z463,(R (R Z4845 u8 8) u56 56),Z463,Z463⟩,⟨(R u85 Z1186 85),(R Z6311 u80 80),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7112,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3172⟩,⟨⟨Z654,Z5147,Z654,Z654⟩,⟨(R u91 Z1384 91),Z6662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2381,(R (R Z7299 u80 80) u104 104),Z2381,Z2381⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5636,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u30 Z1622 30),Z6872,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7555,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z289,(R Z4735 u8 8),Z289,Z289⟩,⟨(R Z1039 u116 116),Z6046,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1962 37),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z496,Z4905,Z496,Z496⟩,⟨(R (R Z1226 u8 8) u56 56),Z6353,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3208 u94 94)⟩,⟨⟨Z678,Z5235,Z678,Z678⟩,⟨(R u91 Z1421 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2439 47),(R Z7354 u104 104),(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z914,(R Z5747 u56 56),Z914,Z914⟩,⟨(R Z1733 u38 38),Z6898,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2799,(R (R Z7682 u52 52) u116 116),Z2799,Z2799⟩⟩,⟨⟨Z336,(R Z4769 u8 8),Z336,Z336⟩,⟨Z1108,Z6106,Z1108,Z1108⟩,⟨(R u121 Z2096 121),Z7043,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z555 91),Z5067,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,(R Z6463 u104 104),Z1249,Z1249⟩,⟨(R u101 Z2311 101),Z7203,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨Z706,Z5321,Z706,Z706⟩,⟨(R u85 Z1488 85),Z6754,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2529 121),(R Z7401 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3475⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,⟨Z934,Z5954,Z934,Z934⟩,⟨Z1818,(R (R Z6928 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2845,(R Z7805 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4800 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1137,Z6224,Z1137,Z1137⟩,⟨(R u108 Z2147 108),(R Z7072 u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z600 108),Z5100,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1331,(R Z6605 u104 104),Z1331,Z1331⟩,⟨Z2356,Z7256,Z2356,Z2356⟩,Z3314⟩,⟨⟨(R u47 Z734 47),(R Z5414 u56 56),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u30 Z1515 30),(R Z6783 u80 80),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2587,(R Z7450 u80 80),Z2587,Z2587⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),(R Z5505 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R Z6840 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R Z7523 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z193,Z3891,Z193,Z193⟩,⟨(R Z1013 u52 52),(R (R Z6014 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z6972,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z475,(R Z4856 u8 8),Z475,Z475⟩,⟨(R u85 Z1190 85),(R (R Z6319 u80 80) u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2253 108),(R Z7129 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z665 u69 69),Z5175,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2394 47),Z7308,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z5659 u56 56),Z894,Z894⟩,⟨Z1650,(R (R Z6880 u52 52) u116 116),Z1650,Z1650⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7644 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4751 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1072 85),Z6062,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z7023 u52 52) u116 116),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z506,Z4910,Z506,Z506⟩,⟨Z1234,(R Z6372 u104 104),Z1234,Z1234⟩,⟨(R u108 Z2272 108),Z7182,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u47 Z3219 47)⟩,⟨⟨Z682,Z5258,Z682,Z682⟩,⟨(R u91 Z1425 91),Z6731,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R Z7371 u104 104),Z2449,Z2449⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z5785 u56 56),Z921,Z921⟩,⟨(R Z1759 u97 97),(R Z6902 u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2803,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R Z348 u69 69),(R Z4777 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u30 Z1112 30),(R (R Z6154 u52 52) u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2112 u97 97),Z7050,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z565,Z5077,Z565,Z565⟩,⟨Z1253,(R (R Z6479 u52 52) u116 116),Z1253,Z1253⟩,⟨Z2329,(R (R Z7211 u52 52) u116 116),Z2329,Z2329⟩,Z3280⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5348 u56 56),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u30 Z1502 30),Z6761,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2551,(R Z7408 u80 80),Z2551,Z2551⟩,Z3493⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),Z5960,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z6932 u80 80),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2887,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4809 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1155,Z6254,Z1155,Z1155⟩,⟨(R u108 Z2155 108),(R Z7079 u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z611 108),Z5120,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1356 u94 94),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2362,(R Z7270 u104 104),Z2362,Z2362⟩,Z3319⟩,⟨⟨(R u47 Z744 47),Z5432,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u30 Z1520 30),(R Z6790 u80 80),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2591 u116 116),(R (R (R (R Z7464 u52 52) u80 80) u104 104) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37208 ok37208)
