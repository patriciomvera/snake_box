import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s23705 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1135009370343440442) (lf 1106053) (lf 1106053)) (node (lf 3825541145) (lf 990899679288393736) (lf 3825541145) (lf 3825541145)) (lf 193522637217886) (lf 9482770506746634698944)) (node (node (lf 696373) (lf 9372062976718496792620) (lf 696373) (lf 696373)) (node (lf 106115691323553) (lf 129757137289324) (lf 106115691323553) (lf 106115691323553)) (lf 1925347) (lf 3440993)) (node (node (lf 12148121769) (lf 12013797530) (lf 12148121769) (lf 12148121769)) (node (lf 876635) (lf 891809488611885104) (lf 876635) (lf 876635)) (lf 2056371) (lf 1135014318682636312)) (node (node (lf 16040452263) (lf 1062957276212330564) (lf 16040452263) (lf 16040452263)) (node (lf 15101255881) (lf 120959567265862) (lf 15101255881) (lf 15101255881)) (lf 141304224719037) (lf 131954818703432))) (node (node (node (lf 10134560903) (lf 1144031962760986710) (lf 10134560903) (lf 10134560903)) (node (lf 105016045559963) (lf 1062970467466182664) (lf 105016045559963) (lf 105016045559963)) (lf 15772475619) (lf 3490073)) (node (node (lf 1261038683667218440) (lf 1080987068756918336) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 565315) (lf 107764757299268) (lf 565315) (lf 565315)) (lf 9298240007368016167084) (lf 3424633)) (node (node (lf 15503532199) (lf 16577429664) (lf 15503532199) (lf 15503532199)) (node (lf 129757137707204) (lf 8781713125362212110384) (lf 129757137707204) (lf 129757137707204)) (lf 16980549861) (lf 131954482937896)) (node (node (lf 106114751783057) (lf 129754385449040) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253227720) (lf 130856648556624) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 115457138711704186634747966) (lf 1035951072684589152))) (node (node (node (lf 110512261111941) (lf 7822176178857304195102) (lf 110512261111941) (lf 110512261111941)) (node (lf 9298023808194401697964) (lf 130852622385262) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407143526599) (lf 3391803)) (node (node (lf 119859250946194) (lf 9372062992111659581512) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412634141899923931268) (lf 120959567921222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507191861423) (lf 3539327)) (node (node (lf 12550791341) (lf 98418102501424) (lf 12550791341) (lf 12550791341)) (node (lf 1513262256791076936) (lf 122058407919696) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17249018101) (lf 1135014320159031342)) (node (node (lf 483379) (lf 84671522799624) (lf 483379) (lf 483379)) (lf 139103322218709) (lf 70927023841377) (lf 139654084452478))) (node (node (node (lf 95668115996806) (lf 9150611973642008690728) (lf 95668115996806) (lf 95668115996806)) (node (lf 17114341567) (lf 107762474942532) (lf 17114341567) (lf 17114341567)) (lf 8120999977) (lf 3227975)) (node (node (lf 14966841503) (lf 1144046262183510118) (lf 14966841503) (lf 14966841503)) (node (lf 4899528773) (lf 1071986464424575084) (lf 4899528773) (lf 4899528773)) (lf 140753663541424) (lf 136352529252472)) (node (node (lf 130304812916909) (lf 122058408124510) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443416773) (lf 8707755023276515573828) (lf 16443416773) (lf 16443416773)) (lf 9372081034554964132026) (lf 1116999922454822970)) (node (node (lf 2023609) (lf 7305703361494888349704) (lf 2023609) (lf 2023609)) (lf 105785658228184424664186958) (lf 141304358904033) (lf 131952670801960)))) (node (node (node (node (lf 1597575) (lf 131954818285640) (lf 1597575) (lf 1597575)) (node (lf 12416622761) (lf 9445615746041636225032) (lf 12416622761) (lf 12416622761)) (lf 123710025212065) (lf 3318163)) (node (node (lf 5838725143) (lf 9371846808334429126708) (lf 5838725143) (lf 5838725143)) (node (lf 106115557105825) (lf 1071978767440527454) (lf 106115557105825) (lf 106115557105825)) (lf 1639378441399517284) (lf 3309929)) (node (node (lf 15369412781) (lf 16577429658) (lf 15369412781) (lf 15369412781)) (node (lf 1794253) (lf 8781541988576371720240) (lf 1794253) (lf 1794253)) (lf 2007157) (lf 963877533244899358)) (node (node (lf 35737416622125) (lf 1153057307447263300) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430052505) (lf 1153030364848586822) (lf 14430052505) (lf 14430052505)) (lf 139104664527069) (lf 1008922877850550356))) (node (node (node (lf 1368199) (lf 1135030261064368224) (lf 1368199) (lf 1368199)) (node (lf 12819325083) (lf 8781650052977196253192) (lf 12819325083) (lf 12819325083)) (lf 7852564549) (lf 3457321)) (node (node (lf 101715631349897) (lf 9371909869724328706120) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 122058408460382) (lf 1728707) (lf 1728707)) (lf 9298240007367613317292) (lf 3539321)) (node (node (lf 1384489) (lf 14765416608) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 120959433932868) (lf 7449747535) (lf 7449747535)) (lf 16443547829) (lf 900827139401121836)) (node (node (lf 132503030833321) (lf 140749501890640) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867253129368) (lf 1071986461069115472) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358985919) (lf 1144037463741677664))) (node (node (node (lf 110512261243017) (lf 7822257249148155150376) (lf 110512261243017) (lf 110512261243017)) (node (lf 1135012671898681516) (lf 120958091477040) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1108016365720846534) (lf 3350935)) (node (node (lf 88521357615255) (lf 1144046260975550548) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630687899719) (lf 1153030366996463686) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762366017742) (lf 107214061830190)) (node (node (lf 15704998060) (lf 1112519961656279088) (lf 15704998060) (lf 15704998060)) (node (lf 5839167571) (lf 122060556173406) (lf 5839167571) (lf 5839167571)) (lf 8523849851) (lf 954870335466537012)) (node (node (lf 1482805) (lf 1153006176130039816) (lf 1482805) (lf 1482805)) (lf 1008927827197329612) (lf 70927023611969) (lf 1035911486843437080))) (node (node (node (lf 113261375897734) (lf 1135039058768003112) (lf 113261375897734) (lf 113261375897734)) (node (lf 12819226783) (lf 1071964473789366340) (lf 12819226783) (lf 12819226783)) (lf 1621351947657871400) (lf 3293515)) (node (node (lf 106113677910161) (lf 98416626565128) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528713) (lf 103365904826416) (lf 4899528713) (lf 4899528713)) (lf 958515) (lf 878297595049787416)) (node (node (lf 11879702695) (lf 135805659480174) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 999906875724660804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1711438235534573684) (lf 1008913531800387648)) (node (node (lf 1564823) (lf 8707655911099364409352) (lf 1564823) (lf 1564823)) (lf 140202833862815) (lf 141304224751841) (lf 900814493138354220)))) (node (node (node (node (lf 13221568645) (lf 1008922874427998292) (lf 13221568645) (lf 13221568645)) (node (lf 12953526425) (lf 8707754990291166740488) (lf 12953526425) (lf 12953526425)) (lf 17248821469) (lf 3211529)) (node (node (lf 14429659287) (lf 1080980471284400186) (lf 14429659287) (lf 14429659287)) (node (lf 141300197695649) (lf 882802294725836848) (lf 141300197695649) (lf 141300197695649)) (lf 139104396091627) (lf 3342701)) (node (node (lf 125355869667460) (lf 16577151056) (lf 125355869667460) (lf 125355869667460)) (node (lf 1925327) (lf 1071953475720052784) (lf 1925327) (lf 1925327)) (lf 8121131061) (lf 1144021518340046878)) (node (node (lf 1369129474381430828) (lf 1062958375723958342) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239449) (lf 1153042464174506054) (lf 15101239449) (lf 15101239449)) (lf 9445872513900345131228) (lf 1117009268907638868))) (node (node (node (lf 1122313) (lf 1135032460087623780) (lf 1122313) (lf 1122313)) (node (lf 106115557187765) (lf 96767761924144) (lf 106115557187765) (lf 106115557187765)) (lf 15369789637) (lf 3391797)) (node (node (lf 828750302635278472) (lf 8486529204579442917448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459212463588810818) (lf 891820489096872004) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13503516619794991923246) (lf 3391869)) (node (node (lf 11879653543) (lf 135805525033068) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 1153029269363884100) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1116999921515298860)) (node (node (lf 106114751733905) (lf 135805525524588) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846135515) (lf 1071978771869712478) (lf 16846135515) (lf 16846135515)) (lf 140203773386943) (lf 1135032463510175844))) (node (node (node (lf 7379454317793297612932) (lf 1080973873006575656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8523358271) (lf 107764757250116) (lf 8523358271) (lf 8523358271)) (lf 9076870067985174806694) (lf 3522881)) (node (node (lf 10805829783) (lf 1135039062526099552) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 130852622024784) (lf 127008023060679) (lf 127008023060679)) (lf 141303419363565) (lf 109964250185800)) (node (node (lf 1450157) (lf 135802840907844) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 1062971570467471454) (lf 14698602707) (lf 14698602707)) (lf 17114833147) (lf 1035935128759353396)) (node (node (lf 1098981675520925874) (lf 891800696276959240) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1135030266232471756) (lf 70926620958785) (lf 1008893187614048286))) (node (node (node (lf 97317584773257) (lf 1080966176693501996) (lf 97317584773257) (lf 97317584773257)) (node (lf 11806492703664705568816) (lf 999907979262935110) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 8255299691) (lf 3293521)) (node (node (lf 123708011454617) (lf 806241099449761800) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436416009) (lf 1153024870512066608) (lf 5436416009) (lf 5436416009)) (lf 2056437) (lf 900827138058944536)) (node (node (lf 11879702695) (lf 1112497972765573188) (lf 11879702695) (lf 11879702695)) (node (lf 14967038103) (lf 999920076709412932) (lf 14967038103) (lf 14967038103)) (lf 141304224768237) (lf 1116999922857476160)) (node (node (lf 2023575) (lf 891816089439748104) (lf 2023575) (lf 2023575)) (lf 9371954918371161194702) (lf 141304224555201) (lf 131952939237420)))) (node (node (node (node (lf 2617319431) (lf 1008923973939626070) (lf 2617319431) (lf 2617319431)) (node (lf 16711622809) (lf 1062924286098538504) (lf 16711622809) (lf 16711622809)) (lf 1153045214564941984) (lf 3244301)) (node (node (lf 14429708439) (lf 1135039059975962682) (lf 14429708439) (lf 14429708439)) (node (lf 9445602264933595545760) (lf 999895885037682736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104396091565) (lf 3391859)) (node (node (lf 3154452519) (lf 135805524983916) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398220994) (lf 1071977669405294640) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16980582645) (lf 900827139132686376)) (node (node (lf 132503030849709) (lf 14765416528) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 9445795924111591833670) (lf 16711950537) (lf 16711950537)) (lf 9335178535360133824700) (lf 1035945575126450262))) (node (node (node (lf 1188989886728962057) (lf 1135043455203901560) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 106115557138605) (lf 10738679888) (lf 106115557138605) (lf 106115557138605)) (lf 16443547845) (lf 3408183)) (node (node (lf 120409073868947) (lf 9150620998433449492552) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 1062957274937262148) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735783) (lf 3359103)) (node (node (lf 11879653513) (lf 882803945067020336) (lf 11879653513) (lf 11879653513)) (node (lf 1827023) (lf 1062958376327938118) (lf 1827023) (lf 1827023)) (lf 2023655) (lf 1008913530592428078)) (node (node (lf 7084346957107568115856) (lf 792718205939744776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070875) (lf 9445804944504986124382) (lf 14967070875) (lf 14967070875)) (lf 9445881518900173848766) (lf 1135033563021803622))) (node (node (node (lf 11745239175) (lf 9298167911833444024360) (lf 11745239175) (lf 11745239175)) (node (lf 8523341855) (lf 129754989805676) (lf 8523341855) (lf 8523341855)) (lf 8121016393) (lf 3293509)) (node (node (lf 122608365609119) (lf 1080990369707769956) (lf 122608365609119) (lf 122608365609119)) (node (lf 8486430125394151096454) (lf 130856648966254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140753663541484) (lf 125357412974692)) (node (node (lf 1941677) (lf 16577429584) (lf 1941677) (lf 1941677)) (node (lf 14832804051) (lf 1153052359108067438) (lf 14832804051) (lf 14832804051)) (lf 17114816747) (lf 1144021519816441908)) (node (node (lf 1515699) (lf 1062937482117349384) (lf 1515699) (lf 1515699)) (lf 69825498701911) (lf 141304359002305) (lf 1144001176435408926))) (node (node (node (lf 945853788618670227) (lf 9371846803936382615596) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1441222253865271344) (lf 129752707727440) (lf 1441222253865271344) (lf 1441222253865271344)) (lf 1941739) (lf 3424599)) (node (node (lf 1008911880453079192) (lf 98415418146824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490495625) (lf 8191237171017337569328) (lf 13490495625) (lf 13490495625)) (lf 2056439) (lf 1026927927625547800)) (node (node (lf 16040452263) (lf 999906875724562483) (lf 16040452263) (lf 16040452263)) (node (lf 15101255893) (lf 8781650085962545086532) (lf 15101255893) (lf 15101255893)) (lf 139105067180221) (lf 963880284506996808)) (node (node (lf 8120639541) (lf 1062952875280138248) (lf 8120639541) (lf 8120639541)) (lf 9371954918370892693662) (lf 141303419248833) (lf 1008908580776837178))))) (node (node (node (node (node (lf 1204357) (lf 1144016569598197818) (lf 1204357) (lf 1204357)) (node (lf 8120639529) (lf 8191237149027105013768) (lf 8120639529) (lf 8120639529)) (lf 193522637217872) (lf 9482770504547611443392)) (node (node (lf 2080579607) (lf 1080966176827719726) (lf 2080579607) (lf 2080579607)) (node (lf 141300197744801) (lf 130856648917102) (lf 141300197744801) (lf 141300197744801)) (lf 2056427) (lf 3490145)) (node (node (lf 11611218053) (lf 16577200282) (lf 11611218053) (lf 11611218053)) (node (lf 1486246157188972610) (lf 990900781484392496) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859795) (lf 1144021517937393688)) (node (node (lf 16040583343) (lf 1112518863486812228) (lf 16040583343) (lf 16040583343)) (node (lf 16711950551) (lf 999907975236288582) (lf 16711950551) (lf 16711950551)) (lf 141304224653533) (lf 1117002671837872200))) (node (node (node (lf 11208302727) (lf 1026943870007279712) (lf 11208302727) (lf 11208302727)) (node (lf 12685107355) (lf 1071977666720940040) (lf 12685107355) (lf 12685107355)) (lf 1053968771944571074) (lf 3408159)) (node (node (lf 88520954929289) (lf 9298167925027583557696) (lf 88520954929289) (lf 88520954929289)) (node (lf 581699) (lf 108864268927046) (lf 581699) (lf 581699)) (lf 8855504637150434525356) (lf 3449251)) (node (node (lf 11745419399) (lf 135802840678468) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 9445804919216218685488) (lf 1695823) (lf 1695823)) (lf 16980549845) (lf 1116999921246863400)) (node (node (lf 132504104607919) (lf 135805524607056) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008923978503880856) (lf 1062971565098647632) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634616894) (lf 131956429316192))) (node (node (node (lf 92919001391241) (lf 9371846796239801221150) (lf 92919001391241) (lf 92919001391241)) (node (lf 1135012671898730676) (lf 103365905432624) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 131407143526567) (lf 3440955)) (node (node (lf 981886983952621714) (lf 9372081006510169096264) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412670170696942895236) (lf 999907979665588294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773485287) (lf 107212585435160)) (node (node (lf 12483674284) (lf 135801497845808) (lf 12483674284) (lf 12483674284)) (node (lf 184723389923400) (lf 129754989428816) (lf 184723389923400) (lf 184723389923400)) (lf 17249018041) (lf 1144021519413788718)) (node (node (lf 1482931) (lf 120956614934536) (lf 1482931) (lf 1482931)) (lf 139103322218701) (lf 70927023841345) (lf 1135043458626453624))) (node (node (node (lf 113260302041222) (lf 1080990365681238056) (lf 113260302041222) (lf 113260302041222)) (node (lf 12819325103) (lf 120959433654340) (lf 12819325103) (lf 12819325103)) (lf 6778593321) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 1135043461646352504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 1153051257717391468) (lf 40136939708425) (lf 40136939708425)) (lf 140753663525040) (lf 138551552508028)) (node (node (lf 15906349229) (lf 135804585738334) (lf 15906349229) (lf 15906349229)) (node (lf 134705007206597) (lf 8781541999571487998020) (lf 134705007206597) (lf 134705007206597)) (lf 2072701) (lf 900827140743299136)) (node (node (lf 1564851) (lf 792708306576998408) (lf 1564851) (lf 1564851)) (lf 105785658228184424664121374) (lf 141304358904001) (lf 1116985076229275688)))) (node (node (node (node (lf 1597587) (lf 1117002668415320136) (lf 1597587) (lf 1597587)) (node (lf 12416622745) (lf 891787498379329544) (lf 12416622745) (lf 12416622745)) (lf 17248821471) (lf 3514795)) (node (node (lf 10268893331) (lf 1144046258828066868) (lf 10268893331) (lf 10268893331)) (node (lf 141300197728433) (lf 1071986464021921900) (lf 141300197728433) (lf 141300197728433)) (lf 1639370194860933164) (lf 3195245)) (node (node (lf 15369412741) (lf 107764153270340) (lf 15369412741) (lf 15369412741)) (node (lf 1925325) (lf 120958090870832) (lf 1925325) (lf 1925325)) (lf 8389599349) (lf 1008913529518686238)) (node (node (lf 35737416622121) (lf 108863664291910) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868569) (lf 999920076843630662) (lf 16711868569) (lf 16711868569)) (lf 139104664527037) (lf 1026937276360065108))) (node (node (node (lf 1630343) (lf 1144037460319125600) (lf 1630343) (lf 1630343)) (node (lf 16845889723) (lf 8781713103371979554824) (lf 16845889723) (lf 16845889723)) (lf 13134604257418382426180) (lf 3408175)) (node (node (lf 10805780617) (lf 9150593976835685220424) (lf 10805780617) (lf 10805780617)) (node (lf 1859779) (lf 129754989854828) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 3187075)) (node (node (lf 2751782921) (lf 16577691808) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 999906882033008708) (lf 6375989319) (lf 6375989319)) (lf 16443416757) (lf 1026927928967725100)) (node (node (lf 106114751766673) (lf 140754065293392) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867118911640) (lf 1153051255569743952) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358887647) (lf 1035953271707844708))) (node (node (node (lf 6198790635083801870468) (lf 1080966176425066536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362592315) (lf 1062946279418331184) (lf 4362592315) (lf 4362592315)) (lf 1108016365720846502) (lf 3375425)) (node (node (lf 10805829787) (lf 1080990368768245846) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848834) (lf 14765260880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8855513644349823500462) (lf 107214464483380)) (node (node (lf 15704998062) (lf 1153019922709741616) (lf 15704998062) (lf 15704998062)) (node (lf 14430150867) (lf 129757137567852) (lf 14430150867) (lf 14430150867)) (lf 8389615675) (lf 963877534721294388)) (node (node (lf 1387172460663054386) (lf 792721504474628104) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 1135030266232520916) (lf 70926889590881) (lf 131951597060120))) (node (node (node (lf 10805715081) (lf 1144046258022760488) (lf 10805715081) (lf 10805715081)) (node (lf 17114325167) (lf 1153029267082182724) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 3178833)) (node (node (lf 123705863954577) (lf 135800021909512) (lf 123705863954577) (lf 123705863954577)) (node (lf 5436416069) (lf 120958896963632) (lf 5436416069) (lf 5436416069)) (lf 1007699) (lf 878300893584719896)) (node (node (lf 12819243183) (lf 140750106288256) (lf 12819243183) (lf 12819243183)) (node (lf 14967038163) (lf 1062957271447371844) (lf 14967038163) (lf 14967038163)) (lf 1711438235534573676) (lf 1026927930309902400)) (node (node (lf 2023615) (lf 8781442887394336833544) (lf 2023615) (lf 2023615)) (lf 140202699612319) (lf 141304224751809) (lf 963864887921655852)))) (node (node (node (node (lf 1613957) (lf 1026937272937513044) (lf 1613957) (lf 1613957)) (node (lf 16711688377) (lf 8781541966586139164680) (lf 16711688377) (lf 16711688377)) (lf 15101304993) (lf 3227913)) (node (node (lf 10671546515) (lf 9150539925943575281722) (lf 10671546515) (lf 10671546515)) (node (lf 141300197630113) (lf 891809493980594224) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091621) (lf 3211631)) (node (node (lf 125356406538372) (lf 14765416602) (lf 125356406538372) (lf 125356406538372)) (node (lf 1794243) (lf 1153018270220681264) (lf 1794243) (lf 1794243)) (lf 8389566565) (lf 878296496611885096)) (node (node (lf 1369129474381430824) (lf 1112518863621029958) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711852233) (lf 8707863110767084290118) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345131196) (lf 1135023667417153620))) (node (node (node (lf 1188989885655097350) (lf 131956831551590) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 106115557187757) (lf 12617777306) (lf 106115557187757) (lf 106115557187757)) (lf 134706081079493) (lf 3424565)) (node (node (lf 102815008776339) (lf 1080989268317077576) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459221259681833026) (lf 107762877595716) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 13503584176538449985582) (lf 3416479)) (node (node (lf 11342766217) (lf 140754065555584) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 108864268271686) (lf 16040714439) (lf 16040714439)) (lf 974935) (lf 878300895061114926)) (node (node (lf 132504104607913) (lf 135805659742318) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 1071986468451106924) (lf 14832853147) (lf 14832853147)) (lf 9445881521099734106334) (lf 1144039662764933220))) (node (node (node (lf 7379454317793767399558) (lf 9150485872852442087464) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4228341791) (lf 108864268877894) (lf 4228341791) (lf 4228341791)) (lf 8121016421) (lf 3547567)) (node (node (lf 122606352326807) (lf 1144046261780856928) (lf 122606352326807) (lf 122606352326807)) (node (lf 118210990497927) (lf 140748226822224) (lf 118210990497927) (lf 118210990497927)) (lf 132507192107185) (lf 116561319952468)) (node (node (lf 12685025453) (lf 108864269082694) (lf 12685025453) (lf 12685025453)) (node (lf 14430134419) (lf 1071978769722228830) (lf 14430134419) (lf 14430134419)) (lf 16980599019) (lf 131954483036212)) (node (node (lf 516153) (lf 87970057682952) (lf 516153) (lf 516153)) (lf 1826911) (lf 141304359002361) (lf 1026907586123563038))) (node (node (node (lf 96767761850504) (lf 9371783753541599313964) (lf 96767761850504) (lf 96767761850504)) (node (lf 1441222253865320504) (lf 1062958374046236742) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16040960235) (lf 3342673)) (node (node (lf 123708011454609) (lf 882803942382665736) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 7305793455477668479024) (lf 13490512069) (lf 13490512069)) (lf 2007267) (lf 954870333587488792)) (node (node (lf 12819243183) (lf 107764152664132) (lf 12819243183) (lf 12819243183)) (node (lf 14430036119) (lf 1062970471492714564) (lf 14430036119) (lf 14430036119)) (lf 141304224768221) (lf 1135014321366990912)) (node (node (lf 9076653869361316282518) (lf 103363220471816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8265145767599913156766) (lf 141303956250849) (lf 1116987275252531244)))) (node (node (node (node (lf 4764803079) (lf 131955757809750) (lf 4764803079) (lf 4764803079)) (node (lf 1414197357364863026) (lf 1071931485487497224) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 6913040483) (lf 3293453)) (node (node (lf 14429642887) (lf 1080973874617188416) (lf 14429642887) (lf 14429642887)) (node (lf 9445602264933595480224) (lf 1062946279820984368) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057627309) (lf 3252619)) (node (node (lf 6912598055) (lf 130853897453678) (lf 6912598055) (lf 6912598055)) (node (lf 14832738501) (lf 1153042462698111024) (lf 14832738501) (lf 14832738501)) (lf 16712114405) (lf 954870334661230632)) (node (node (lf 106114751783081) (lf 16577691728) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 9445804931310846591046) (lf 15101141145) (lf 15101141145)) (lf 9445872510601273245884) (lf 1117010368419266646))) (node (node (node (lf 84122371432583) (lf 1144050654458658936) (lf 84122371432583) (lf 84122371432583)) (node (lf 139101174472885) (lf 14765260954) (lf 139101174472885) (lf 139101174472885)) (lf 1099008066820260036) (lf 3424567)) (node (node (lf 102265185853586) (lf 9371981927318366765128) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111747289221) (lf 1071964474192019524) (lf 117111747289221) (lf 117111747289221)) (lf 132507192058031) (lf 3383707)) (node (node (lf 12416524425) (lf 1112496871911751728) (lf 12416524425) (lf 12416524425)) (node (lf 1958095) (lf 1071965575582695494) (lf 1958095) (lf 1958095)) (lf 2023639) (lf 1035935128356700206)) (node (node (lf 8855234388183685070992) (lf 103364428890120) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698569883) (lf 9408965512754617893054) (lf 1144040762276560998))) (node (node (node (lf 11745353873) (lf 9371954888128416448552) (lf 11745353873) (lf 11745353873)) (node (lf 12953575611) (lf 130854501433454) (lf 12953575611) (lf 12953575611)) (lf 8121016361) (lf 3342661)) (node (node (lf 10671579287) (lf 9150621013826612281444) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 140752253616256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1153054011731837104) (lf 126456924602470)) (node (node (lf 15906349229) (lf 16577691836) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785989) (lf 891820483728162884) (lf 121510330785989) (lf 121510330785989)) (lf 17114816731) (lf 900827140340645946)) (node (node (lf 1564857) (lf 1071944681372106760) (lf 1564857) (lf 1564857)) (lf 53332690001951) (lf 141304358969585) (lf 837761899331797032))) (node (node (node (lf 434201) (lf 1080980470344876076) (lf 434201) (lf 434201)) (node (lf 106115691421873) (lf 130852219371600) (lf 106115691421873) (lf 106115691421873)) (lf 16040943843) (lf 3162463)) (node (node (lf 1008911880453079184) (lf 135798813491208) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514207752328) (lf 8707746005082144538672) (lf 110514207752328) (lf 110514207752328)) (lf 2023651) (lf 1035935126880305176)) (node (node (lf 1564847) (lf 999906881429028932) (lf 1564847) (lf 1564847)) (node (lf 14430150857) (lf 8781713136357328388164) (lf 14430150857) (lf 14430150857)) (lf 139105067049149) (lf 1008916280780783688)) (node (node (lf 4362543145) (lf 1153024867827712008) (lf 4362543145) (lf 4362543145)) (lf 9371950412022486253726) (lf 9482770506747171700960) (lf 1026922979286351930))))) (node (node (node (node (node (lf 1597573) (lf 1008916277358231624) (lf 1597573) (lf 1597573)) (node (lf 8120639513) (lf 8707745983091911983112) (lf 8120639513) (lf 8120639513)) (lf 15101321437) (lf 9482761497348356702400)) (node (node (lf 1677910023) (lf 8412616113201252728878) (lf 1677910023) (lf 1677910023)) (node (lf 106115557171377) (lf 140752253567104) (lf 106115557171377) (lf 106115557171377)) (lf 1941613) (lf 3514795)) (node (node (lf 15369347241) (lf 135801498452016) (lf 15369347241) (lf 15369347241)) (node (lf 1695949) (lf 8191246178216592326704) (lf 1695949) (lf 1695949)) (lf 1859763) (lf 878300893987373086)) (node (node (lf 1450033) (lf 1112519962998456388) (lf 1450033) (lf 1450033)) (node (lf 15101255833) (lf 1062958370958999622) (lf 15101255833) (lf 15101255833)) (lf 141304224653501) (lf 1135017070347386952))) (node (node (node (lf 13355786375) (lf 131956428898400) (lf 13355786375) (lf 13355786375)) (node (lf 16845873339) (lf 1153042460013756424) (lf 16845873339) (lf 16845873339)) (lf 1876069) (lf 3440927)) (node (node (lf 10805780631) (lf 9371954901322555981888) (lf 10805780631) (lf 10805780631)) (node (lf 1614019) (lf 12617777232) (lf 1614019) (lf 1614019)) (lf 9298240007368015970476) (lf 3473785)) (node (node (lf 15503581351) (lf 135802974896198) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 891820490975920196) (lf 5436465223) (lf 5436465223)) (lf 16980549813) (lf 1135014319756378152)) (node (node (lf 132503030849681) (lf 130853897093200) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253227672) (lf 1071978764487606352) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304358985967) (lf 1117015865977405536))) (node (node (node (lf 110511187435657) (lf 9150539910550412492830) (lf 110511187435657) (lf 110511187435657)) (node (lf 1135012671898730668) (lf 882802294323183664) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 127008828350631) (lf 3506491)) (node (node (lf 1302559) (lf 1117024663211278420) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1062958374448889926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411994799) (lf 107212988088350)) (node (node (lf 15704899756) (lf 135804451422256) (lf 15704899756) (lf 15704899756)) (node (lf 184724396580942) (lf 130854501072976) (lf 184724396580942) (lf 184724396580942)) (lf 1153058410315284664) (lf 878307492533633076)) (node (node (lf 1532083) (lf 999883788799164424) (lf 1532083) (lf 1532083)) (lf 139103053717709) (lf 70927023808609) (lf 1144050657881211000))) (node (node (node (lf 113261375783046) (lf 9150620980841263448104) (lf 113261375783046) (lf 113261375783046)) (node (lf 12819325087) (lf 999906879751307332) (lf 12819325087) (lf 12819325087)) (lf 8120770601) (lf 3162443)) (node (node (lf 88521357598865) (lf 1144050660901109880) (lf 88521357598865) (lf 88521357598865)) (node (lf 5436416071) (lf 882808892869345328) (lf 5436416071) (lf 5436416071)) (lf 1007733) (lf 139651064135806)) (node (node (lf 1433647) (lf 129754990010476) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 9445624786226239815748) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14020102025499227619436) (lf 954870336271843392)) (node (node (lf 1466535) (lf 990888684171952136) (lf 1466535) (lf 1466535)) (lf 105785658228184424395685918) (lf 141304358772929) (lf 1134999474738790440)))) (node (node (node (node (lf 106662426886276) (lf 1135017066924834888) (lf 106662426886276) (lf 106662426886276)) (node (lf 16711622837) (lf 990900778800037896) (lf 16711622837) (lf 16711622837)) (lf 15101321377) (lf 3547567)) (node (node (lf 10671562903) (lf 9371846811632964010042) (lf 10671562903) (lf 10671562903)) (node (lf 141300197728417) (lf 1153052356826366062) (lf 141300197728417) (lf 141300197728417)) (lf 1639378441399517228) (lf 3244397)) (node (node (lf 98967590600836) (lf 135802840629316) (lf 98967590600836) (lf 98967590600836)) (node (lf 1695939) (lf 999895880608383024) (lf 1695939) (lf 1695939)) (lf 8121131109) (lf 1035935127282958366)) (node (node (lf 35737416605737) (lf 135802974240838) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239497) (lf 1062970471626932294) (lf 15101239497) (lf 15101239497)) (lf 139104664395965) (lf 1035944475614822484))) (node (node (node (lf 13355901063) (lf 131956697333860) (lf 13355901063) (lf 13355901063)) (node (lf 16845856923) (lf 9445795890026731372552) (lf 16845856923) (lf 16845856923)) (lf 130307497681093) (lf 3211569)) (node (node (lf 12416458905) (lf 9298167929425630068808) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 130854501482606) (lf 1613893) (lf 1613893)) (lf 69826438291503) (lf 3219847)) (node (node (lf 3288670217) (lf 135804585508958) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 1062957276816310340) (lf 7449731143) (lf 7449731143)) (lf 9298276040562678857908) (lf 1035935128222482476)) (node (node (lf 132504104607917) (lf 122060556099678) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967087323) (lf 1153052355081388112) (lf 14967087323) (lf 14967087323)) (lf 141304358887615) (lf 131956697751652))) (node (node (node (lf 7379382255801213173892) (lf 8412616109902717845544) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362592303) (lf 1071953478673088560) (lf 4362592303) (lf 4362592303)) (lf 1108012517094375590) (lf 3408193)) (node (node (lf 105014166282395) (lf 1080990369439334496) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 122056528871504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762365821102) (lf 107214867136570)) (node (node (lf 1417261) (lf 1153057306105086000) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 130856649195630) (lf 14698586323) (lf 14698586323)) (lf 8523833435) (lf 1008913530995081268)) (node (node (lf 12685090997) (lf 103364831543304) (lf 12685090997) (lf 12685090997)) (lf 1135030266232520908) (lf 70926889590849) (lf 837756401773658142))) (node (node (node (lf 11879456905) (lf 9298275998224501112872) (lf 11879456905) (lf 11879456905)) (node (lf 17114325151) (lf 108861986570310) (lf 17114325151) (lf 17114325151)) (lf 7449976939) (lf 3211601)) (node (node (lf 123708011454623) (lf 98417029218312) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 999902483181191216) (lf 44535120437257) (lf 44535120437257)) (lf 111830139851395718072385586) (lf 878304192119652376)) (node (node (lf 1450159) (lf 140754065784960) (lf 1450159) (lf 1450159)) (node (lf 14430134471) (lf 1071964470836330564) (lf 14430134471) (lf 14430134471)) (lf 1711436586065756268) (lf 1035935129564659776)) (node (node (lf 1368215) (lf 9445525674049088651272) (lf 1368215) (lf 1368215)) (lf 140202699579551) (lf 141304224686305) (lf 1008900884195442732)))) (node (node (node (node (lf 1105927) (lf 1117009265485086804) (lf 1105927) (lf 1105927)) (node (lf 12416524441) (lf 9445624753240890982408) (lf 12416524441) (lf 12416524441)) (lf 141302345474209) (lf 3326217)) (node (node (lf 14429642899) (lf 1080990366889197626) (lf 14429642899) (lf 14429642899)) (node (lf 7121298999747529801888) (lf 96767761317936) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057823949) (lf 3309935)) (node (node (lf 125356406571140) (lf 16577691802) (lf 125356406571140) (lf 125356406571140)) (node (lf 1925315) (lf 999920075367235632) (lf 1925315) (lf 1925315)) (lf 8389566549) (lf 878300894658461736)) (node (node (lf 1369129474381414440) (lf 1071965574978715718) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295834777) (lf 8781650087062056714310) (lf 14295834777) (lf 14295834777)) (lf 9445872513900345000124) (lf 1144030866671910996))) (node (node (node (lf 1188989886728839174) (lf 136355549151352) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 139101174472891) (lf 107762878201924) (lf 139101174472891) (lf 139101174472891)) (lf 16443613413) (lf 3522869)) (node (node (lf 120407194820755) (lf 9150611991234194735176) (lf 120407194820755) (lf 120407194820755)) (node (lf 1459221260487139394) (lf 120959433703492) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13503584176538181550126) (lf 3441021)) (node (node (lf 97318121824393) (lf 103366106939440) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695943) (lf 120959568150598) (lf 1695943) (lf 1695943)) (lf 2040055) (lf 878307492130979886)) (node (node (lf 132503030800529) (lf 140754066047104) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967070931) (lf 1153051261743923308) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106302) (lf 131956831969382))) (node (node (node (lf 7379454317793767399556) (lf 9371846801737359360040) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8523341883) (lf 12617728080) (lf 8523341883) (lf 8523341883)) (lf 6913040457) (lf 3195205)) (node (node (lf 12819112095) (lf 9372063005305799114848) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489772093634) (lf 122060555944030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 141303419363505) (lf 117660831580246)) (node (node (lf 15906250925) (lf 135802975125574) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 1153043563015045214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599003) (lf 1116999922052169780)) (node (node (lf 516119) (lf 120957017587720) (lf 516119) (lf 516119)) (lf 53332690034775) (lf 141304359002353) (lf 1116979578671136798))) (node (node (node (lf 10403111059) (lf 8486403088396713525292) (lf 10403111059) (lf 10403111059)) (node (lf 1441222253865320496) (lf 1153030366593810502) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 15906726115) (lf 3359063)) (node (node (lf 864779649745617040) (lf 1112496869227397128) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 110514274869385) (lf 882802289357127728) (lf 110514274869385) (lf 110514274869385)) (lf 2007251) (lf 963877532842246168)) (node (node (lf 16040468655) (lf 135802840023108) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 1071977670747471940) (lf 122609976631495) (lf 122609976631495)) (lf 141304224768189) (lf 1144021520621748288)) (node (node (lf 4362543157) (lf 120958896635912) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161194654) (lf 141303956250817) (lf 1135001673762045996)))) (node (node (node (node (lf 4764917767) (lf 1117010364996714582) (lf 4764917767) (lf 4764917767)) (node (lf 172631513325618) (lf 1152996279988125704) (lf 172631513325618) (lf 172631513325618)) (lf 15504023779) (lf 3326221)) (node (node (lf 7895918115861830975622) (lf 9150485886046581620800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9445602264933327044768) (lf 1071953479075741744) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590573) (lf 3375481)) (node (node (lf 11745435815) (lf 135805659201646) (lf 11745435815) (lf 11745435815)) (node (lf 15906480325) (lf 8707863098672456384560) (lf 15906480325) (lf 15906480325)) (lf 16712114389) (lf 1026927928699289640)) (node (node (lf 97318524493969) (lf 122057803939920) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 122060555403344) (lf 16711950489) (lf 16711950489)) (lf 2089087) (lf 1144031966183538774))) (node (node (node (lf 84122371432581) (lf 1080973871932833816) (lf 84122371432581) (lf 84122371432581)) (node (lf 139101174472877) (lf 122056529363038) (lf 139101174472877) (lf 139101174472877)) (lf 1892455) (lf 3522871)) (node (node (lf 119857371898002) (lf 1117024662405972040) (lf 119857371898002) (lf 119857371898002)) (node (lf 8412670172896167502018) (lf 1153029267484835908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203907735759) (lf 3408255)) (node (node (lf 101716705222793) (lf 891811144321777712) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412361) (lf 1153030368875511878) (lf 53331750412361) (lf 53331750412361)) (lf 2039929) (lf 131954482987054)) (node (node (lf 8855301943827497320592) (lf 882790198487318536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16846119067) (lf 2105473) (lf 136355549569144))) (node (node (node (lf 13892968593) (lf 8486529186987256873000) (lf 13892968593) (lf 13892968593)) (node (lf 12953575599) (lf 140750106083456) (lf 12953575599) (lf 12953575599)) (lf 6912811049) (lf 3162439)) (node (node (lf 14966579355) (lf 1117024664285020260) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1062971568588423262) (lf 1646665) (lf 1646665)) (lf 132507124990128) (lf 16107307075)) (node (node (lf 12685025453) (lf 122058407919667) (lf 12685025453) (lf 12685025453)) (node (lf 14832804037) (lf 990900782826569796) (lf 14832804037) (lf 14832804037)) (lf 17114816699) (lf 963877535123947578)) (node (node (lf 1515687) (lf 846773496096096264) (lf 1515687) (lf 1515687)) (lf 69825498701855) (lf 141304358969569) (lf 900812294115098664))) (node (node (node (lf 696345) (lf 1135039059036438572) (lf 696345) (lf 696345)) (node (lf 106115691421857) (lf 140747824169040) (lf 106115691421857) (lf 106115691421857)) (lf 16846282987) (lf 3318163)) (node (node (lf 8265006124671624741008) (lf 1071955126732570632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 647235) (lf 8781532981377116962864) (lf 647235) (lf 647235)) (lf 2023635) (lf 131954482806808)) (node (node (lf 16040583343) (lf 999906877402497092) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 9445795923012080205892) (lf 16711868629) (lf 16711868629)) (lf 141304224719085) (lf 1026930679290298440)) (node (node (lf 4362543129) (lf 7305793433487435923464) (lf 4362543129) (lf 4362543129)) (lf 1843297) (lf 9482770506747171700928) (lf 131953878761530))))) (node (node (node (node (node (lf 1204359) (lf 1035937875122503752) (lf 1204359) (lf 1204359)) (node (lf 12953526453) (lf 8781532959386884407304) (lf 12953526453) (lf 12953526453)) (lf 141302345490653) (lf 3252619)) (node (node (lf 5838675991) (lf 9371846805035894243374) (lf 5838675991) (lf 5838675991)) (node (lf 106115557171361) (lf 1062971568185770078) (lf 106115557171361) (lf 106115557171361)) (lf 68726792429613) (lf 3539301)) (node (node (lf 15369412777) (lf 12617932954) (lf 15369412777) (lf 15369412777)) (node (lf 1679555) (lf 8707755012281399296048) (lf 1679555) (lf 1679555)) (lf 9224480056518695862450) (lf 900827138461597726)) (node (node (lf 26941189365801) (lf 1153029268759904324) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868617) (lf 1071965570347958342) (lf 16711868617) (lf 16711868617)) (lf 141304224522429) (lf 1144024269602144328))) (node (node (node (lf 1237127) (lf 1117015862554853472) (lf 1237127) (lf 1237127)) (node (lf 138001394393243) (lf 8707863076682223829000) (lf 138001394393243) (lf 138001394393243)) (lf 7315693637) (lf 3490079)) (node (node (lf 10268893321) (lf 9371900862525073948744) (lf 10268893321) (lf 10268893321)) (node (lf 1630403) (lf 14765490336) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 3506553)) (node (node (lf 1035923583082487942) (lf 16577200208) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6376005711) (lf 107764756643908) (lf 6376005711) (lf 6376005711)) (lf 16443547861) (lf 1144021519011135528)) (node (node (lf 106114751766697) (lf 135805658841168) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117010369560772760) (lf 1153043558988234832) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304358985951) (lf 1135030264486920288))) (node (node (node (lf 110512261177481) (lf 1080990365010149406) (lf 110512261177481) (lf 110512261177481)) (node (lf 1135011022429913260) (lf 96767358664752) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 131407143297191) (lf 3522875)) (node (node (lf 1288081174635470870) (lf 1135039061720793172) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 1071965573703647302) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 107213659177000)) (node (node (lf 128655344124076) (lf 1071955129416925232) (lf 128655344124076) (lf 128655344124076)) (node (lf 184724396580936) (lf 140750105870416) (lf 184724396580936) (lf 184724396580936)) (lf 2056315) (lf 900827139937992756)) (node (node (lf 1466515) (lf 1062934183582466056) (lf 1466515) (lf 1466515)) (lf 9298167940976811344076) (lf 70927023808577) (lf 1144052856904466556))) (node (node (node (lf 113261375897744) (lf 1117024660258488360) (lf 113261375897744) (lf 113261375897744)) (node (lf 17114325179) (lf 1062957274534608964) (lf 17114325179) (lf 17114325179)) (lf 1621361843396968520) (lf 3244363)) (node (node (lf 106113677910169) (lf 1144052859924365436) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453641) (lf 891816092124102704) (lf 44535120453641) (lf 44535120453641)) (lf 958547) (lf 878294296514854936)) (node (node (lf 1360121175547961382) (lf 135805525262444) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1761367) (lf 120959433048132) (lf 1761367) (lf 1761367)) (lf 14020102025499227619436) (lf 963877535526600768)) (node (node (lf 1564839) (lf 8191147077034557440008) (lf 1564839) (lf 1564839)) (lf 140202833862871) (lf 141304224751857) (lf 837764098355052588)))) (node (node (node (node (lf 1122437) (lf 1144024266179592264) (lf 1122437) (lf 1122437)) (node (lf 12953526441) (lf 8191246156226359771144) (lf 12953526441) (lf 12953526441)) (lf 141302345490593) (lf 3178761)) (node (node (lf 10268893319) (lf 8412670162993851039802) (lf 10268893319) (lf 10268893319)) (node (lf 106115288670369) (lf 103365905481776) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399468076) (lf 3309933)) (node (node (lf 125356406571176) (lf 12013748304) (lf 125356406571176) (lf 125356406571176)) (node (lf 1794255) (lf 1062946276331094064) (lf 1794255) (lf 1794255)) (lf 8121131093) (lf 1116999920575774750)) (node (node (lf 1369121227842879528) (lf 135804451602502) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950549) (lf 1071977670881689670) (lf 16711950549) (lf 16711950549)) (lf 139104127525053) (lf 131955624009812))) (node (node (node (lf 13356032135) (lf 1117018061578109028) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150620029082) (lf 9445804897225986129928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906676963) (lf 3309873)) (node (node (lf 12416393353) (lf 9371954905720602493000) (lf 12416393353) (lf 12416393353)) (node (lf 55531042054213) (lf 140750106132608) (lf 55531042054213) (lf 55531042054213)) (lf 13503584176538450182222) (lf 3375485)) (node (node (lf 10920724719606218145800) (lf 129754385875052) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449862223) (lf 1071964476071067716) (lf 7449862223) (lf 7449862223)) (lf 991351) (lf 131954482970668)) (node (node (lf 132503030833297) (lf 135804586000478) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853203) (lf 1062971572614955102) (lf 14832853203) (lf 14832853203)) (lf 141304358756543) (lf 1117018065000661092))) (node (node (node (lf 7379454313395251101828) (lf 8486403086197690269736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362592287) (lf 1153018271965904944) (lf 4362592287) (lf 4362592287)) (lf 1108016365720617126) (lf 3440961)) (node (node (lf 122606352326811) (lf 1117024664016584800) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217785703672605851654) (lf 129753110380624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372022478413690945710) (lf 107215269789760)) (node (node (lf 7315267629) (lf 107764757454916) (lf 7315267629) (lf 7315267629)) (node (lf 14295916691) (lf 140752253845632) (lf 14295916691) (lf 14295916691)) (lf 8523833403) (lf 1026927929504596020)) (node (node (lf 16443220149) (lf 882793497022201864) (lf 16443220149) (lf 16443220149)) (lf 1135028616763703500) (lf 70926889394241) (lf 963857191340261406))) (node (node (node (lf 11879587985) (lf 9372080988917983051816) (lf 11879587985) (lf 11879587985)) (node (lf 1581121) (lf 120959567872070) (lf 1581121) (lf 1581121)) (lf 7449960547) (lf 3244369)) (node (node (lf 106113677861009) (lf 135800424562696) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899512329) (lf 1071960077219250224) (lf 4899512329) (lf 4899512329)) (lf 2023669) (lf 878307490654584856)) (node (node (lf 16040468655) (lf 891820490371940420) (lf 16040468655) (lf 16040468655)) (node (lf 14967038151) (lf 1153029265336959044) (lf 14967038151) (lf 14967038151)) (lf 1711438235534524524) (lf 131954483134528)) (node (node (lf 2023591) (lf 882808890184990728) (lf 2023591) (lf 2023591)) (lf 140202699514015) (lf 141304224686273) (lf 1026915282704957484)))) (node (node (node (node (lf 1543577607) (lf 1135023663994601556) (lf 1543577607) (lf 1543577607)) (node (lf 16711622825) (lf 120955406516232) (lf 16711622825) (lf 16711622825)) (lf 17248821409) (lf 3195149)) (node (node (lf 10671546503) (lf 1117024661466447930) (lf 10671546503) (lf 10671546503)) (node (lf 9445602264933595545776) (lf 120958091526192) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057823917) (lf 3482023)) (node (node (lf 1368103) (lf 135804585459806) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 1062970470150537264) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 878307491728326696)) (node (node (lf 106114751783085) (lf 1153057307581481030) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852185) (lf 8781713137456840015942) (lf 16711852185) (lf 16711852185)) (lf 9445872513899808129212) (lf 1008923977362178134))) (node (node (node (lf 9740205152083657170950) (lf 139654084034686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 139100906021045) (lf 108862389829702) (lf 139100906021045) (lf 139100906021045)) (lf 15906676933) (lf 3359031)) (node (node (lf 120409073901723) (lf 9371972920119112007752) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840344261) (lf 999906880153960516) (lf 125907840344261) (lf 125907840344261)) (lf 140203907735787) (lf 3539325)) (node (node (lf 12416589993) (lf 135802303938608) (lf 12416589993) (lf 12416589993)) (node (lf 16040845519) (lf 999907981544636486) (lf 16040845519) (lf 16040845519)) (lf 2089207) (lf 900827139535339566)) (node (node (lf 132504104607889) (lf 87971266101256) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846151899) (lf 8781713150650979549278) (lf 16846151899) (lf 16846151899)) (lf 9445881521099733975230) (lf 1117019164512288870))) (node (node (node (lf 2195500) (lf 1080980470076440616) (lf 2195500) (lf 2195500)) (node (lf 8523341871) (lf 14765490330) (lf 8523341871) (lf 8523341871)) (lf 6913040425) (lf 3227973)) (node (node (lf 14966595743) (lf 9372081019704308629600) (lf 14966595743) (lf 14966595743)) (node (lf 7896134315035445444742) (lf 129757137338476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 141303419347121) (lf 123158389719136)) (node (node (lf 1548461) (lf 12617932880) (lf 1548461) (lf 1548461)) (node (lf 1744981) (lf 1153051259596439660) (lf 1744981) (lf 1744981)) (lf 16980598971) (lf 1135014320561684532)) (node (node (lf 93696104730989123072213014) (lf 999887087334047752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332690034719) (lf 141304359002337) (lf 1134993977180651550))) (node (node (node (lf 14161240211) (lf 1080973873275011116) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568816) (lf 14765211728) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16846266603) (lf 3408215)) (node (node (lf 1008894837821472912) (lf 891811141637423112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512009) (lf 990899681972748336) (lf 13490512009) (lf 13490512009)) (lf 2007219) (lf 1008913529116033048)) (node (node (lf 1433767) (lf 120959432949811) (lf 1433767) (lf 1433767)) (node (lf 9076798001593970114710) (lf 8707863109667572662340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067180253) (lf 954873085252239432)) (node (node (lf 3825639449) (lf 999902480496836616) (lf 3825639449) (lf 3825639449)) (lf 9371954918371161129118) (lf 141303956119745) (lf 1144008873016803372)))) (node (node (node (node (lf 1122439) (lf 1135024763506229334) (lf 1122439) (lf 1122439)) (node (lf 12819341499) (lf 999920072682881032) (lf 12819341499) (lf 12819341499)) (lf 15772459235) (lf 3424537)) (node (node (lf 1253401) (lf 9371846814931498893376) (lf 1253401) (lf 1253401)) (node (lf 9445602263833815416992) (lf 1153018272368558128) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298240007368016167116) (lf 3408249)) (node (node (lf 11342766215) (lf 135801498501168) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 8781650074967428808752) (lf 15906611405) (lf 15906611405)) (lf 16712114357) (lf 1035935127954047016)) (node (node (lf 132503030849705) (lf 135804584968272) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 129757136912464) (lf 16711753881) (lf 16711753881)) (lf 70927023726687) (lf 1026943873429831776))) (node (node (node (lf 110511187370117) (lf 9371846792941266337816) (lf 110511187370117) (lf 110511187370117)) (node (lf 864795044787683500) (lf 129753110757484) (lf 864795044787683500) (lf 864795044787683500)) (lf 7449927751) (lf 3359035)) (node (node (lf 119859250970779) (lf 1144046260170244168) (lf 119859250970779) (lf 119859250970779)) (node (lf 7822338331541218279556) (lf 108862389223494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140203907735727) (lf 3441023)) (node (node (lf 828759099802173576) (lf 1112497971423395888) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513262256791076936) (lf 14765490256) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 13872528070710259515448) (lf 1116999921649516590)) (node (node (lf 434227) (lf 891797397742075912) (lf 434227) (lf 434227)) (lf 139103053766869) (lf 70927023841401) (lf 138554572824700))) (node (node (node (lf 13892968607) (lf 1080989266169593896) (lf 13892968607) (lf 13892968607)) (node (lf 12953575583) (lf 891820488694218820) (lf 12953575583) (lf 12953575583)) (lf 8121000009) (lf 3211591)) (node (node (lf 14966579351) (lf 1117024664419237990) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 1071978767843180638) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011731837104) (lf 16107724944)) (node (node (lf 15906250925) (lf 122058408616030) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 8191246189211708604484) (lf 16443482325) (lf 16443482325)) (lf 16846119099) (lf 1008913531397734458)) (node (node (lf 1515671) (lf 7231916385199915925512) (lf 1515671) (lf 1515671)) (lf 69825364418591) (lf 141304358969537) (lf 1008898685172187176))) (node (node (node (lf 5704687641) (lf 1144046258291195948) (lf 5704687641) (lf 5704687641)) (node (lf 141300197744829) (lf 122060555894878) (lf 141300197744829) (lf 141300197744829)) (lf 1958123) (lf 3375457)) (node (node (lf 1008911880453030032) (lf 1153057303420731400) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 876623) (lf 9445615768031868780592) (lf 876623) (lf 876623)) (lf 2023603) (lf 1116999920173121560)) (node (node (lf 1958063) (lf 1112511166905303108) (lf 1958063) (lf 1958063)) (node (lf 14430150809) (lf 9445804930211334963268) (lf 14430150809) (lf 14430150809)) (lf 141304224719069) (lf 1035937878545055816)) (node (node (lf 8120705081) (lf 882780299124572168) (lf 8120705081) (lf 8120705081)) (lf 70925010329681) (lf 9482770506747171569856) (lf 1116994971833925690))))))
set_option maxRecDepth 524288 in
private def p23705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e17f80570c3619f43478bd498d731a45c3832f170531a619483271729319e005831898cb155c0a54c638556141a630c20f052d317e14180fc98a331445994c5d862e052a62dc12d14213166324861c98af0d741e44c5582fe30da629c47f099931461948c4912f62ce2627c47f0631313603380691897007c0394c49829a2cec623c17f08fe051261ec01f00d6018a61bc47f02952de61dc80bc935b30ec338497b85fe08aa344c53b0a6e0fc2317c0e104d601a22d8c1e50a0a112a19ec68905650216042862f0b6200ac1838305186d0216317831b0b62021461e8327067a0ca41838305175e2ec44d6802b05e62b5462384e305ae2c54404836d06e6053c0358877143e0f14096897a8c5f16c41938329060a18bc5bc8ab700560b440658a64988f0c140378c4582ea0192317c3fd0c5e0c24182836f07e6037451a4c3785e62fa24bdc85102ca2ef408180cb00f118be1848305186d16c60428c3d064a0c9c19e832905fe0ff4184830512f62d845af8b6316ca2ac406b83f707e616c41b88c4500c601a4037816515e6053c02b861b0cfa1a3c317848d0b9e0642622c96f12e2000400a801f005227f40f980ad188a2bcc037828f01f931160a780570c36185c33e86ad0d1e18442458035084a04a46228b2492f70c94193831b17162b0406b897a988b0734089497b86362cd41848a6f0b57088c05f4085810a25ec2d58c44971f05b40a245ab86360c9419483fd06120c145c785ab07ee035c5604c4592f60214192832907fa0c241828b630b560fdc06b8ab0988716ac1b783f092f7021419483fd12f52f7e008805092fb15d42c0850692f70c24183830506de0fcc1f885ab0056035c5f482f3157514060ab8110845725f402b4085864a0c9c194808512f608ac015831b17150b660ae81b884570c6c1158b8a857705d40a2422b86360ff4183830505e60b5c16c853b06da0dcc11582bb06fa0d845d88441088e2dc428385a50506180c25d8bbd01961402141c283052207ca5b8c30712ff071c0064501860e140403c800c92fb2f24246422b86360ff45d88307060a0bcc16b837306da14ec16c8441088e08ac0e38013001908ae185830512fa25fc2a1854103e6141c115817d099908ae18583090bce08ac2b0497f875602b40f982830c0612ec6198bbc92fb16942d6850703e6150405683aa92f70c9c18d8ad492f3019425d8808878b04b45ef4085864a0c9c194830516f22d7c015808505a305fc0344085864e0c945af802b06522de461e8b770b7a0cf41828c4300ca0b4426a8af9029e2adc4bc897d00d610045018681025a015c351861b0c2e18ec33e86ad0c5e18440c78195006a00e40fe824d010a00640eb42d1860a0c9c1928b5f0056310c0328b7106522de418584cb099a110422385a50b5a00ac4bd897f07fa31141688ab7186603940748543074a0f143024c45860e0c1416b836d06e6141c0f9857f0a820d7c30282110755310e193832902fe2de2620c605097e17fa61fc17f00c930f618f831d16e30c9419383fd06120c145b88b5d186e2ad261dc67d0c5d30e606580bc986f0dbc61ac0d707e52f4618f8bd09867034406a81f2986319f434743f980260b0a1fac3f9061e0fd225ec311062e0fca25bc4bd096e0c62276c53704ce13b22dbc5370b6d30be00882f9058530b610b813e9857070c10581d0985310241e64c278caa19b2612c0570682308e30e86490ce530861308296983f015c30c8035183b1a6c309468b8d5a1a2a35dc2610bc60a7235cc6bb0d71151629a82170a89306e0f4829c982f305c02b46558d5a195260cc68d0565305e30e86490cb5194632886530d6d18ce35186328c7f1aec31f4c15841204fa090c12108990f9e29b83e70b6e07a41bb4c138a6a1512608c0ab00992fd629a8bf4981f0dbc1f94c0d86b2141a605c535042e2fd231ac20f04c206cc14b460d8c1a18d2604c5370aa216ca603c1c30476081c29281d097f314e45fc46a58c9e1a8635186a08b2b14842ca46978142182c35346298c521a5c3524c058c621a7a601c1af09c53006292859497ff18343284bf797ee028230fc6a30c3d2ff629a851b17f207742a24bfb8a6a147c106854497f3107422646318d6618c2276c55d0b6d0d261a484ed17852fde30f86a30c9d2fd628c854497e714040f9462185be23da04ec09d03e5182e305862097e3071429b855d0a0d19d635d867497df15442da463788f205122cdc3b30179165e2cd84f10b2d0a7e126827703ae18dc325429b853e076c14d4bed8a4e10ea5f5c215027d2fa61b782d68d13196423486098c121a22346c68d0caf1a6c32b4be783ce0a5a5f2c2a705b12f8e090844e97c3049420e844a97bf015c0c7862d8c2e1ab43164bdd80c60194027804d013209a410a8bc097b70ba45e74bd982de132a5ebc2a1084e0aca303c0570c32181c32b82b297ab109c2454bd38a42141a5e8c47906312f3e00d80348d3305b4032467784220a72276c4ed0cee1acc34c465d8d56197231bc6bb0c6d2f3609c804e90eb10fc43a45d784da15442eb4bcb814607ca5e4c68f0cfa186a5e3c5150ad11a0e3428682978b092c10dc1c104352f0e1a483688baf14dc1f485d70b6d2f0629c812103e52efe133855d045d2ef619d806888a3049422848df91be115c4334bbb8242112a081c1030019) (q (ReplayFast.packedGroup 6 0x31b2682c159022133e61d883b30c39335623c81550289305667c82dd1a0a2c9c59f8a5593e625644ab84131a0e063c67d8cd506ae0ac432d8c5914aa015c065859b0006305266acae9031e0c7c4ab895907920f4418b83b1075e16242c18507084611042708cd5029a128a683c02b066a01bc629806502e230cc14780ad01fd33ee18f8435085e33ea682c2f319f1335666a83c4982b05346618177022a30540884d03819601a2680cba517a133fe1dd850699f333e417d4cfd82fe330a641c5890aee2e94641850699f72e941e683c90aee303267bccf718f933e60c784370026328459f4cf78d5a015a67ac013086e3282219c159086533ce18e82f5086e32ca678c013086e0b12677c5510b7533b6133855d0b7533ae00d82e317870cb45e14ce9883a112a673c3050622128a672c063004e07ca671c00f00d6007c670c13919bf02ac0254cdd831e336e0b68cc299b30534219c013086e11e42198115022208240e84bcb81522f2a66bc2dd182133560b28cc299a7098c30e4433863a10cc2538523058910b621685068abf157c117409783e6024c04b800c99a3149c1b24ccf86fe0b5a65cccb9056533360558052999732540254cc9881a0fca0c7c18f167d330632782728c9b19043264c79886210e42834bdd8cfa12c25e1c43f03952d06258867d0cc525e6007813900950b4601582d0831f25e40c7832317ba2ba417e802b00d22f0c2048b409787063c191802b00d22f0c5a0cb41065e31e2654c14f00ad2d1619982d6968701bc0ba833b00cd063e0c7897981962952246c335005630fa0c7c41312f2015c65489791686186460e818f168a0cec61e89f302fe2ef40158c7d1665063e30d8c3108da123424585630a26063c0b28a550b360ecc00383cd060a01a20c7c67d187606440c784b304a207ec2e1854904e632463288568991f0cd4015806898d3185c02b4135826a04f40f94c53866a00ac0314c0f86622f0a5f4c025054e32b25eec32300de019c031817500562d141968b3297870eb460749799686053c654433d85420cf24aac33b12f11ace00f8bdc8d630c9464846ab864a323a351c2a112a91a6e0a7897a8ca7054466045a386622fa2158c2a105610ad615082b485670a8415943698a660da22d0c533178514fe297853e8a6314c42d142cf8a62168210ec1c104390b2e15182ca83970a8c16741bf837e072a166c2a305990cae329832a8cf70cec629462d867218b2329c32518d1191e329864683af1a8c0eb46698d661ac2320c6b30c81198634d86608c771aac31d46678d5619ea181c6670605199633483028c77199418141d78c76075a31cc63903ad331e15082ef183132ce00882c0985f0a9461741218a7204825f7c53717dd18d62f1863497c314e45f04be38a722f8a5ebc2ef17ad0b6e15382da85ab0a9c16a45b38a6e16ca2ddc5370b7516d629b85b486ab0aa41aa42bf854a0afa2dcc5370b7101e60e3807883a3070c0e8444d8a721132228c53908a1112629c8448977714e45dd444b8a72112a227c539089d0b5e15382d688470aac21142bd854a0af2162c2a505890b0e15282c285830a9416043778a760dda635c2a5196516c619d8c6a89ff13fc2d84cc58bce302a661c1590c6d3306037816d0196019c1888144997f0d5c1e44cbd80de1a6601583350d3132ee0a88144997319543084cb782a2044265ac3b3196132ce009831b06c610e41624cb18826315a657c33306312e961d88ba4995b003c0064c578636315a655c331181d32a65748ca912b2255c6524ca980de327a653c305061e0f22652c413194701bc065859b01f6001c03a8281051e018434ac17103e519f633e869499430c6c152835d0589327e0a8816d028605141888483045e019a64ec59f096530d619c83ad081230d2622c33b1889326e008831b054a0d7417c82be9933155c0a44c958042325264bc00f0272044264ac02303e5324e23684b28d1b0aec26c46498d1a122a30ac6490c2932461728342991f0b9c1a1405587fe0d12029c05300020152646c2a506360d7400982be857711fc15d4c6b805206040324ba5875e141a195cc6b06560cb45d24c8b8432180a31ec1d70ca618f2644c4810295321e0f9802902ee01a2316c3b901ba18b2642c12d00711ab630886178d5a185a641c2a9063131b6152801305812efe0e28bbe90df1da43ba85c50ee121b625f8c368c5b02f40038062832b04b402b862d0329216643688590b8a21ba628c42502251a3e0bd81f2845f0714132822e8d0b05fc5de461d838a08ba17ec68f064a1a145a18325029e25ec02b85630c3a192432d8b3f064a0c8c1958b4101ae30f44f9832d168a25644ab82fd08120eb463683cb164e0d5c6284c818c2e1ab43088c7c98ff0d2c2834c7d825a2f6a63dc5430bfd31e60bf8b448d0b1a3c1928aa48c4f1a143134c77829a311a628c2e305613126212848a92ab109c303468f8d1e2cd24a9c03502ca00545de43f9854a0fe2347cb33064e2cdc2028b33064e2cdc1d68329167631244a98955167231442b1832318da1a3c5924c6d863631b2309c69b0c2600e263ac165078930665ea8427183131b61528c6d078d31ce13685b698db0d8c1ad8c6c8d031a8434046798d4619e2638c4830902141a629c17f18a530a61d68c2898df10441e64c6d863211f623e847b0a0d) (ReplayFast.packedGroup 6 0x19ac33e866707c60f84062836700d20b6c0b2843d0969372603480eb00c902161a18085068d371e146828909c1371600882c29b870cec015844117c934ae336866b0cde195432e8c1d1a560aca6e0c329068931061de8227188136fe21a842f174935a61758d691b3d36f617682b08c770d7431d4dbb80de05cc0b88d3f186603f26dcc31f062e12441e74db78036072a6dac06301fa009c01482829b6701dc1aa4db181ae314a2d1c2a705e6168a69bc3ad063e34da66ec1f90a7d00b60168cdc9b5f010c10a8da91b5b07b409f4da9808608540584da1875a32c26cbc3251b45355660e8d549b0328141788b6a98c306c46304caf83420512656c2a7195d319e015833505ad310663380c0857b0bcc15e434185da0d025f5c1ab0535219e30b866d10230bac1a1463b86360af22c8c80510220abc411408b811601e2287c50f0a7d15fe1e085230b21110e1f4826d0b710efe29782050106075a10ccc7902f3004c16240a382be354a047cc410b0e15fc6d78da902fa086431d8317061e023c2ec85ef1b0213242668ba508861074220817917d60bec433408f8c7631042c3857f195a0efc6d4817d04320ebc1d983ad061e03ec051817f1b2e36b40348ba50882023c6d04cad8766157c62a40a3814600ec03c8cac9b5f0ecc18b830f02de135461b8bbf099936861bb82fb074132e665c8da49883086418b8da1051a31040ab81449b4308641d983b11b4231526d4c35d1b5136b61d98317061e36ae61b8bbf099d36a60be83af07620c2400982c518f205fc6cb4da785e632326d2c2ed0065322617582f111e5086629a85410c7608641d98317061e02941cb817d174a2f2c0c08c89177e13342f383ca9797161c1e5417d838a31520bcc17902fa2f2a656c3131959368e30b866d068536865df861d0bfd367e21382eb056536762688d529b3705640a44d998a7614d41d24d95812a003231dc63b02ae36526cbc317061e14e429b84ce9b2b05fc18b81449b27024c0064d9186be2e922d0c3d90b41363e1348265186d36360a882ba853f062c08c829e9b1336246c589ff05c2282a6c5c2ef05d22d6a6c4c2eb05ca0bc44fe4d69984e0d0a6a6cd690685219e4338d4c9b0f183435b489588b622526c2c63f0d5d305e60b82b09b070c941a14d81862e0c3c6bfc5390a6e1322303c31702910a8615086069aaf0bb46ab48b3884e22ca433cd7f10ce118c46e4d7f88ca117c42f4d7d992a01426a6c8511166118445e463b87620ecc0bf8d4d01f2187462a43e588da0ca431d43d1818a0d9c1f242d181ae0b421bec37d05ad0f2e1e5830907a135ee114822d0b6935e6026804f023a34726bbc3b9019e0fca6bac01105ea1aca6b9c479029135c620b828d01fd308e61183449adf0c2c6b6c223029135ae00d82cc9ad3309c1584d6784460302254cbfb02191286250830b0951359625d81250895155604180a08aa7154c2aa8318859f095c1674d63830603540334d61854a0c6c18c4d5f8a9e086a30ec25b0c393576015833500c922e62a482ce916b175413584bf17dd22c62ab861d04c6330a429c5c304a209ca427c4b90b71093e1278272909b22c4429884f08a62132458c8b508c2116c45848b59172115c45a4d5b849e35662e681ff0a7e1a9635282729aaf2f5c663865705fe355633783429aa711cc2524337875a0cdc18c4d5186520d0a181c2a30605353e00d8d4b178535362af8c36993f194c64f4d4b8cba19ac3554d37882234da6a4c311097a0fc413685b49a8f01bc06b80fc9a8b0eb469a4d4387660f226a0c317079134fe05680a503e534f60378d3b819603da69cc33901ae018a181cbc308da0c0a339c6150ce534ae69581ca9a6f160c1e346618cc219ba69ac33907e52f265e480569a671ac4698cc2300ad34be192832706522a8c59d8ae7166e035c5a14d2d80de2d0c0ba8c33051e04dc0dc4d2b88ae2f6a60cc2a1183119965ee866481bf037c031463d8c7a1aa2181c661060534a61b982d69a4f0bdc359c335004a2f9435982d69a4b009415382f70b45130e1d6836f080a0b6c26183f09a47157413385b48c1f183c32e8bc29a430d7417982be9a3f0c7c251448b88da122a68ec0af014e07ca68dc3ad17a11a56031869500c9346638c84610f0506060c0818303e5345e67e8b268d1f05dc347469584d21a525e6c00f003e01b45e64d1582ca0192689c411078d2a960098309077a0eec63c82c4831f063c5524d1196660c62684c2a71a11337601781f2967f155c117418f831e2cfa61fc0d7067230f260ac06b067616c46198c3c92b301ac00f8957867630fa0c7c18f015633740c7895712b23052687c41301ed3056035801f001e30540254d0b882a0f3260ac06b003e04cc09d8c3300c203d407b825d082a0a5a4bcc0ab12f12cce23b84750a0d2c9e18f8d0e95d30434088843503a12956055841301fe0a041478c9512f127ce5d2858906be0f42308cba50a0e11dc18c418f831e2cfa216c2a5063a0c620c7cc1513e610b40c78b331a162954593418f93e6305466e8ae9085a063c18f8c7d0c22185c32a8d0b164e0acc02b8425029a11e467e8d0f8946129c2c184e09a1730546854d0d877a08b40604d0b831e31b618e8c6c885b063c18f895712b20bbc593841319620d741e883b1075e0af42c4842c9a1311cc6574c6d886e))) (q (ReplayFast.packedGroup 6 0x9742ff4e41866a3902621c2eb05c226325e5c2e113150fee1fd838507ed1a4e2088bca87cb0f9433544b388da19b43498dc1096616746214d8f8446055c0a146398c8218e2626c4111b2102ce0bf8c37189a02cc6c780e29cab323c0a1826584ca02cc0714a0b85c20bbc5054e539b220f242c68ba49b230f346c883ca9ca3007c007897e9c9f042c0064e4d80060442725c1c30229037e01380de9c9314dc29d80d707f5391e15382fb0da1391614482489c870c2418b84a48d2b00a434a4e418a7214ec01582da9c7f032c05f4db9863e12846dc84a680830bdc0204a8d95120ffc546404180de02ac0204e3d80de05cc06a8060808301040294bb186520c9c5d84e3b86520c945094d93864a0c9c5074d319a620d0a563c329064a2b1a359c3e907da0e9209ec53905b501060368d5d02e6314c19a8c45003e04f4359804117ca0b5c27f809917811ace09e806d1aba05cc0b88c53066a0a9c00f897f0d66386416d85391b2538e60b08db68c230c7c3084e11860a384271bc32d1ad5051e23c816d028d38d60e381c5018138ce16f83429c630b7c6c1462b8cd218aa717c13b009538b62948c2a99ff0ef467f4e2b882a33ea714c57719a7052466981449163045445884a69c4f309c1a34e2586120c5c2534e238672035c0334e21800a043270fc3050622129a672cc3319c938761078bc09a2b005468a4e1b86b20f3a70cc53b013207ca614c31f0b1e30a264ec32f1939385e2cf88e09b27007c09a80411b2538562cf88369b4b1ac416f8da48ca3170c328429f83f60a7a702cc091c0937f62e68dfc99730bb465c4d5b8a16356a6a7c2f11a9d130e19884c281b3103c06c4d8b85e2362a047c415011d327e0378c9e93f7056c4fd4dfb83f237ea6fbc2511bed37ae12a8dea9adb055c6b64e13882a2f2a458c2371161357e12a8d5e9ac70cec6b146498c920aca317c3390c5d366e23c8d9a9c230c442524e0f85c20aca6ddcda5068536de18f8dba9b4b309c1594cbf87660f32659c58f14b9329617582b3184e3542608c31f0b1e11e42524b5985d635425abc52908752d3e20e8bba968f32fc1584b3d85da0d0a598c2f519652bc600d8da4955f0c941738db694bb0ecc1e7421f819e2de20b5c153043e05ac0a149fb88f2087c0a3496b968e25ac5ac89fb05d6383c598496d803e01ac608496b92d619b459e496b955e185c32a8b4f1c222cc44b58b5715e125ae4b6896b194a29725abcb5913f6003c4b6896b056632a402b842516ae053418f8cc308f2052408884a71162098c09d8133076603240f94e1196b227ec707cc9b169d347e21f883296b32d6459882ef168e2d645988b3d0cda19541598e0f16b22cc459e866d0caa36f41ab8aaf14ba2d3c1d98413063e0f225aac4791a3d2cf65578b4f06860c9c1928b55167a0dbc61a4e0f884e2d5a706c3b30632318e1548c629c17053c3514b5996b22cf41798c8d169d168e01585a296b3382c578818f05ce2d62705ce0b0d5a2d5a5accd8d1a9e2d62356cc7d0d5a32a22dbc3e90b6d0c0e17483029c1733d45a74cf1863a33c2690c01105ea0afa2afc31b1a4102de05b855e9c130ba45e14c45803e01b46224e07854e00bc00643f386e20fca15cc2b908760c7c1b24e058b7213b413082448ca3152432888529c07152c2b44e018a5630aa6ffc2050a1d2fde04181fd17ee093a6fec1ff0a16152c13986518ca2159a6fdc511037d33762888cdc9bf309ac2dc4df78b8633062a4853083af075c2e78cc09beb14fc6f9c5690cd21a7a6f8c11703ad35662858d589bdf25f42ff4ded8b0e0f326f5c54f0a61028e26980a29bd308340e84dbb8b1e12926bcc6d70019308610985df184116be1348d7881b316bc06c83f68ce7146c2a240af957202bc5028673067636ec61e4d6f801e073409d810c98870ff41fb40af815e2dcc5b58c4316c21aac336861700ae379c0a684df165a299c2c383b3044635bc1e685f90489310e5b98b6b0ce60bc40578de70c2e19b41a1832716ee0eb419984e30822310a6f3cc7700ad37961d98d669bc70b6c1bd8be49bc3163428345ab876616aa6efc02b001937761b9844703e5376617883429baf0c542674bdb823a04fa339c4dd015f19cc5b58dd70ce60b745ed898113060cd401582d706e637640368053015e1a521f1c02b0ce20f8c33e8301095d37666c08672999b01c46664dd785ca2d8269ec315001919ce6eb8ab90ce637646dd839b01ea0a24596467396d6377433983470cde307469e809f0066006c5b08c531b77032c5334d3d9a7a299a339cb6b1bba19cc6dd8b7707fe2df414980fe9bbb338c5024dd9957237645ed806f100a333450286731b9e2cb26ddc0d71a8e0ce40d180668ce701bc5b5809f1b762ddc69c8db1002a2d8401986731b0536ee0378b6b17b626044c1832707fe0d0c5be866d052602b430b8dbb00ae05340dc4ddb813e03e26eccb6b07fa375c4c08983068e19b430b8057029a2ae420b84d91a5b16c46964dd780de2ae244ec5c911393756000811096830cb45a08db6996f003c65b4dd3804a2f926e8c41d08912f6e0cf81b502522dac09c8a05179e35745b04bcf85ce1aac3398bce8c1f006c174860f17b5373e14480fe819301d406480bc9b9b05340a242cd8cc20b326e5c16308f235b225ac435085e141a1f1c3350ce2) (q (ReplayFast.packedGroup 6 0xbfc19f817500de3574324433f85fe010419f8a1b1a8a331a19fce7705ff053415d8041031e0a240a685bd00de121426c81bd82da06f2020c2eb184e0bfc61f8c4500820cac69842ff984e36344f48d5711fa379c60c8d9f14520bfc19f4c2799c605342de806f090a0ab465e82fb0d1a202219fcc27067d383e4c582e311f1379e0378e2302e6103406b8e8b1a7200a419c8d3f19ca0a3c6a34ddd8cfa19c46a84d4588d605b465d42d9993e0a2416c4d2b80de05b47114cff80de33fc64f433f87fe0cfa67fc28902da06e248ec0cf1955246e48d891d03e532de749861a995b04e465b4c818ac6316263ac413015601c46e74c73826205a40dc4c5b88da12221f2c3e51aa1316620983ca987b05440a445ad8a6a14dc30142d78666181430085430b5a00b416b8ddd17c9023604680fe928f05944a3408d811a03ea60ac5630c0930362368cc697ab33fc0614b9786ae35325a3c655168d2e4e1538cad099a0cdc1d88c72969f0f1c590c35f1819293606580fa85a3047461640b3803e01ac0548c1480eb02cc1688075031e25245234691884e383a059c2d1152a01d65908ca90c32195c1688075016629345eb8690963b0a3407c46919952186c618814f066a00ac348817f163a286a590c2d1149a063c4a48a78949b0b44567814f1952186c6188a4d163b11b45ea4a4d85a201d40598073159e32a430c865717ae293253dc0730919293601589571435286663a8d5c928f055c0a2830b079902ce059814f00ea0b44324469180d2032c4e0464994161a8a059c07505a228645c280b31752183e096860e81672e146408de680eb02cc03a82a185ee3a5203ac2a1016630fc168869106563a5416e894700ea2694324898a928f263432489a680eb053c055806b003e3a5400780a905ba012c0998c33187a0184186868f001a01d473b8a7a8d23256405942a185a22e140598c3f1746268c4d080ab00d6007c4ac84dd175210fc00780a900962f8c09987b518660184423868f02f6003404a88cb07be0f6c47088cd082e16e2059c2d1159e053c21380b315a2122c3488c59195102ce05982d1128e2afc0a7842705c20a82525c2ab0019289e1708b8693f30494227494785a22b3a41ec0dd045d0b4617582d08f970ca474642d1907a1f2c4a382d113f23a0c513832915de25245264a278f96251c41e8d6905a127e641e87cb128e0b4474f8d2b13d527a61948d3085a327a41688b2106520d0c698866d0cde053432a8c1d05620acc2128b1700fa27e2168c33b1cda2c1c513832705a22c72513cc771a6127e601c8a271495251e41e87cb00e6251c4fc8329153927e63e58d691535251e2468e9f13d239b458347cb9c161f2c41e89f9128d289e0948e4d0b3527e651389f91aa23a8c06b840d06de35145d949f993f204b4336866f0caa3074158807d00712ce62418144944f289c63b8d31064e00ac1e281651d22323c0658a86944f3a6c19a802b06860d1c19383fd144e035c1b78e7f1d21251e3e5883d128e2e5c4fc8e6b1672252453949f993f2254e4e3894981963a3a4a3c7cb107a31dc4a38e6d00ae34c430c8327183a2e4c06b8c5b12a60f124a3ce99142122ce10381f28f9720f4459807309ba27645708d510cda19bc32a8c1d05621f2c04f8c84916720f4039848d1d3920f600f883d00d602ac72a8947066a0bdc5f2805312ae2d3c26e88b2928f3954744883d015601ac00f800f009604a4099895909ba113c4a38e65129224fc21f84270679251e4a38e511d0e24f2732c0ab003e01ac054800f009604cc61f8e651866367c32b866f067e0ff407b4e899c16395641e806b1caa0bdc6ae817f1d11395641e8959172e02ac1a1866d0caa0ac403584dd0f9520f641e8e55153602cc6958a9c9cab382c41e8d251d420cd417b801f05ae0dcc72a4ea39aa20d0c5dbc327176d39561538e51001e390400f800d15c232946a884250cda185c02b814d1caa044409d868e9d4320f4059cd25016520f641e8a9b1d3e396c6958b089d3f31dc351483d9c162b1474e8e9f09ba36946c18809084a19b430b865500ae0ac40a6800f0222010c03e883c9d3f3a7426e8da51b06109433686170caa015c158814d001e044402380490f9701f43e54e9d9d322b1274dc66d0c2e379a433c86700ad3a66623814d1d2f365c02b4e95801e25b2749cc3109153a4619c80d700d13a3e6b68223062e02fa746c46d0961317e20b8c5e9d1714ec29b83f49d1313744044e87887e1ed26d5c17f1b56311a742c0d702fe323a741cc771aad3a065df8c369cff0b6c26383f497df17645f7459b8196166a124c2490282090a717ce0103a214941e540a9801e02a47174e7d92b2137273dc25d052d39e629a83a89cef11b460c4e7584c216e26d5c1571b55130e15384c29ce719bc6a84e7180560dbc16d44c389860cda737c01500c939b61928e6b80362f72695c3291ad107360ab81cd02292f7669586aa8c9310fc213846d0566192419e8659030e2f72734c0750019399e0e181129ccb0c941938b04972f0ca41928b969cc720d4419c45b1065398600f86849cbf04ec09981f29cbb02340f9426580ca0c341888339001a052c03080938126099272dc3251ad139660ab8c4697d30fb42ff41838306323a059c33517d205fc64780930165395e72b8c8f04be09b42ff4e5784d6) (ReplayFast.packedGroup 6 0x5c67e89808073005c01c806d15d90b2e175818e85630b7c74b40398072063c194801712ba258421f86b105ca19b4338866b0c2e195433e865d17860b2c00e8e97195205345a8863702ca12c4238846f016e2cac6d282b108520d2205bc2f918d900e600b8b3700722cac6798017166e00e459582f5004a2d440a7834717be2f242458425016d0d1e00b8b3700722cac17a84ab02660d1c6748c4a868f005c59b803916560bd431d8b48816f2cc46e28305199d00e60c78329007235a45a84039831e061419484ab05d632946988425029a11e45938b48802f27dc0c782f1169202dc1a38057029a005c5a8896312be00e418f84791986366c253805d0aae16247068bcc807300e43368655002e2d4421282b3086e2caa01cc039031d108e1798c6c868f063c30b866d0073005c01c8b5083af110421140399aa238ba00cc4d70b06390c6854017831e27dc00b814f15da15346c68b2b16a6004c6a78b370abe2d2200bc017016e01bc5544017831e27dc02b86170cda186460e895d12c22bb417883c5032a04b41a38d31049a307c01c869b0032005c0fe81d6816f27dc34c80b69c5f33f45a946998d322d440c7895516560c6c5a449558a9a01d234cc31f169102de0c780b715da27dc4aa8b531a9e1a6459b41b9852606e24aac0b71b1a2bb205bc9f712aa2cac0c782ed17ba391c59b8c53031e2f7459b8335030a01d46cd8479016e0c624aac18f13ee0614178897f166e0cd41798955101231b426e4c8585de3212713c4bb17c10ac616f82b09c33004417c804c9c23055c0a44e09897e09ac2da4de18006001c0274ddf84d23862451c5bf0b8a228a6dec19b041e39ea262c28701fd108626281250841342e2c18d0a98df160c6374db986ee0e926cfc06f0255360e06e83f69a9717d46094d459c221332211c47508450df61c9837c97bb006c19282ed17b934d6032826900c5346e21b8013022102561a9809500f133fe2088dec955f352c5574ceb84c2096c2b04c5b838a2402625c02b066a2f920e3c3b9038a071c62d4a0b8b1e0f2a4c8c1c7054e377a19bc473063e0cda11fcc27047d26060368074847f26444c0807502bb198c64f81c503860a240ae823e9323312c6138013054a071c006802b132218ac67581e503b2070c5054ceb829a34ca625c013028e0a940e3800d005626446258d3298b7033c0614c4b838a05340b6814292ab00ac4aa8be4977b0cec5de8c4b00cd309e0e28d9a968307146b94af1830a01d2505c13f021925fe0968bce92530bc4698490182a2050a0a3c1c5028d198e49485691201188617686208ca70b9447b462b803e25fa304c1d3043515a61d98e348a9b0bb404544218842112a257c5290a0d11a6175808a867f01b4177833e88cf336c510430397c6374408842e9984e198a0b3c20b1c5d04ae329806d13a6194c163806d0256282c19f8acf19d6057c32f8acb17b2163c0c7412b8ca60614578832d156610fc1748ccd0cbe198c345867d0c1233d4567846d06062d0425782570a9a32842128c5b08ce11a428585bf025615a431581669943004c6504af18ca62b2a477c3b901ba34d2329c6531a9e0b7c036833f19b62762476c66d0cde195460e8dbd00fa2bc2329c06d1a9e273c67f89d900da2754635831b11da23bc1ae8179084a10c45d282e51aa219b41e7868b0ca533fe678835d13a9306618f8c1899c719b41a04ccd80363822216c4790859332e19c8d1a891305b40a984888607006c196830280db04e416c806c84cb2ccc48d406d801e007c036816d04c925b600882f912d925fe152801112fd051e0aa8146998f19b46a846619b0619845e14c9985d60b845c240df8672037a622c41311a529762c7831f14b92f6632a82b317b20ac252eca5d071a3062613c67d095d30662c78cbe8af715ec6f04bf382a6051227cc4f917e5196621e8658826304dc09881f297b310941ab8db897af01dc0604bcd9932334a5e5ca1f07fe289250dc317079d28560d4819f028925e671382b29237163c18f84a69167163c6dc408b8116063c04580371b3e363432b8e7315591a8e13084cc81171a8c19f8485055a0534045488583860432045c06d0115196623f8bd8811704e40078cad02d635bc08681c3039e10ec27d85030556107c6658c95001a35b404546538ac6316a244c223028511ae0e188b2867f11ac01b833e88d711ac01b84271b1a32944ed446b82da00dc6c68cbb08d60c2c18b842717ae329432c8657186219bc24483470ac60ff41e68ad88c9305b4647433f831e05b46c78a38826b1ae42984037855a01bc01b82dd02da357419f801f1c7a018406881750156333409a853b09de13f429a83a70752104c1b2433f80de05b46ae803705ff0bac505417585d62f2a020c2ef05c2285201bc06f006e007c4bc40379b1a0bfc0ba804100de05b46ae82d9025204c409b833f0c9226944d38a1b170e30cc5eb801b00c2196c0138615006e027c62f464980de05b47118d5d065605d4698433f975a34cc5cd42d980de05b416c42ff9cee05d60a6817502da01bc64f8cbb19fe194c1888131026e05ac0328027123505d6037816d1aba053415682fb1c46121464f8cbb19fe05ac0a18311090204a40988137038a33b467284ef0876109c19e8885095a22da020c17505ba2f340ba8041197a282a0bacce30082)))) (q (q (ReplayFast.packedGroup 6 0xfc0b38833073608ec073828d015608c450d830f017e1f3408e8a429437039c014482d905a00fe01f8167041602c40248500807f082c01f80b0905b20cc3f4816701de0a3405589e5105a268603a8af6905b2c2c1798b0309c62f3c5578457105924d603a8afa9103172c2e0888091bb1fd43f387f30a16380a449c3130019205e40b8831055e2032419c1671066216e11d839110b608e4422c231029121062358539109920ce0b3823b0462200c1e6830b1c21200e18b8e108ffb04cc08847e982ce1f8e1188d9a869f025403c834f07411f6e0078dd5009d1a560f786948f9b270c5428a49025a1f943f185cb0fbd18761838315094d00a6014806282f30bb469841678c3a059c0bc811d0fd1113e18a844e82f3301c105883310822114105817902ce079c14a80ef0c3a1ffc105817902ce079c14a80ef0c3a1f6c105817902ce079c14a80ef01e218743fc861d02f2082c0b381e7052e0a5407780e70f9a16f43f786a70d0610041ee820b02f2059c0f38297052a03bc30e88030bc61ff2422c841041605e40b381e7052e16f442285150a96380c35a86af0d4218fc430860902f2082c0b381e7052a039c07787d490c3094c10d46098c12143a422c20b02f2059c0f3829501de1f940bc820b02ce079c14a80ef03a214a4418846110712106105817902ce079c14a80ef1c02205c105817902ce079c14b85bd052a039c30e8e011082211444982530a96086c32386b703a214247014841841605e40b381e7052e16f414a80e70c3a3804285884104061184430888f9c061ad4350853e90c338041058861111d21261ee825919812106420884911b7094c2a589a11c051a06340840090cb0c346eb48618a52074242cc01f00c1208635c8dea8fdf080c28747e98202050a2f8c7e90fe6117c3f744ef906220e422f880c82cf059c0bc80f1053617c4430861d1c022a9c42d814a82cf13bc12f88610c3a059c62e80be8fb30c1418483f68f9f216441087d907b21f3a410c3db07ba2082277c20b09dd2186105825d09df11ac27781d090bf039c12f80e282470974091846a82d305a469e814a82cf059c52b485d8256274242dc30b14352166415881907be1f420bcc20b02f220ce28f81d0892b0a9421d41798c3a05e40d081ab028505e630e849502f206b40a14629854a06ee249843a834f14dc130846a82f312540d381bb02f20424416412f840604bc314853e892b21640d381a3064220cc3f0432184ba14e4092846a856f125415b832090b305e46158529105d069e08381b1036620b40bcc61d02f2066c0d381429077082c058480b985e02c23eec04501610a4e46e87bc82f305e4105806d016105e630e8179061630f20bcc0ef0526039c14080f1084a3804105817910be06b40d18dd503a2301c27784f108d6049c64b880b0fba0e2417d84470b6a0fd441d846112d6063c00b885907fe16fc42d483b9072209c41d85c112d5202e231845f0fc51f7640584610fb9213642e884c90bf03bc212885f050214e423581250376057c700817901e2059c1a484271651217642e845508c6117c432485d90ba116422e886090bb217423288da91bf0c540a548dd88c21c8242fc85f11be237230ec20b04b6187414a8151126905c6014817100c1187607380ef0416096c0e884ef08d618740a08a438052018230ec25b04160744277846b0a5218740038e4d023a03bc073806093bb053c596461d81ce082c0e884ef09e218740e180bd062e1a3c0a2493787122f941bb4935841607440588529192d113e08f800c831309340c4405380a62b945478b1315d5014e0298a8f155227745738c530196290a029caff151e2aa4227801f015638640298ae505ee063c03a8ae716362bb2227c18f026604ec5478aa9126e24d400f80b318662bbc629806115ce113c21f896d15ca01d4591801712d613846fc8e169647105c5764b1b88262baa554caeb164624dc49a807316362b944ee807515ce0cd45548a42964701ac5474b1b993601cc589ccb514852bfe61f8a8e95db2bac5768c9b15c92bb61638d2f05be2bac18f8a4307662d1c3368e3293bb063c4ee86ab13ba23b40c743bb88f205646cd84a3094a10d42178bcd0aae318c28383bb06312aae0248215033e04fa326c50d0a7d06260c48bc50c9a09c254fc5590b6529660098cbb02a22ce4185848118f20864283852b0229293e16f808a91b3160c1e548638616350242fc8d910be114c43148d988c2116c46c49ed846e129a48ec40d077224724a5ca9f12962bfc58d8cb5149d253664d807292972c4c58d8a5913da2a7c03a831f05da104c4a5830f06762d1c6638b2292972c6c54f8075129625345278aa9863e104c1d9859b1a86002c03b835f1a21296654f8b1b149e01ac06580ab1a1d27de23c8cd28047014c02780231a3926866c2821a8adf04746ef456b8ad613942b74967838608240f9427984d633ba13ac27903a609d24b2c02b1aba258e748807292c3004417a802500a1228e2e388a292bf0c7c685495d83fa093a34dc9911a4d1a660a88c728c77092c6fe41d7885e075a258c2131a9511c63158d7488df0ce47244429847e26821f1c32f07c50d265558349165a296465a8b4a86932aac5a5841300ea259c4b28ca314b10d1e1ed8016807316c46b18ce4802f00e4595801719362d2201cc03916a6) (q (ReplayFast.packedGroup 6 0x121401d403f807e05345a080b102fa1372085c50509ee070c086810f002610ea058c147007e053428284f7038a070c058843b034e043a058c03f029a071410e403f821600fc66d8428807f042c13f81af033235740c3803f0162262a01fc10b04fe06bc0cc8d5d00da00fc4f482f10ca5061e242817d09b2042c0368187007d09fe242810b00da00fc0be84d904fe061e0c38c8913d1061e085806d030e25ca13fc17d056e09fc0be84ff021601b401f82b9069e23dc1c5c2f113d10d3e1728874857300fc16e89e884ff13fc13f42b782fa13fc058898b04ff0bcc62540b1821601b447c803f08da333432f868b189202c210ec013110a069e0cf8142830f00fc08584d711f2303421440b1802602c40d48e4a807f05f40c3803f11f9061e0be89a50cc6042c02b86170cda1aac65e8994807f05f44d2823f090a042c0c2803e82cf32dc02b41399b3601d2085c17d184e137205dc6e5016b171c37040b18026399a01fc06d007500f622c87ae8077260431589388047082c011803b01de02c201dc023041602c40b380e7106600fc01d803d016a0dfc1c4823b047208c4144828d020e02ec08581391d1e292209cc14f027220e440684650fc904e609c85cb0fbe119440241398ffe20542a5821d0a2a36142b6410b8fea1f4c3f940b5807a041c0b3828d01ce20cc01f803b046208ec05a80bb9d1e2a1205ac0b51052207c40084eb0fad02d605a88270fbe1fe43e888190a5e080c2df81c104a6152c044882b0436069c6f88642816b172c3ff881d09d61f52011c0ab02ce08c405d802300160c1c1898cff0053030451d4023803e059c01e810b007e00ec2948239046208ec006802309f613f403c8029057232fc495402989f614ec1d082f91ae610ea011c167047600fc105803d0216007c006813905ee0e2402280bb04fe11ac01d81070a52070c2d88dd1030e00a402f80b511de008a05ac39507960be4022885f00ee02d455a898116660c6415b8e630fc100a60b3823b046200f401f80bb04fe04e4022846b0216041c0e18029061e02fc011413982ce08c411c803d007600fc00f810b020e14a40e18139083e052209cc34f00ee013c28383bd017e016c0a140bb8272082c05d402394760f2c1ca8903004504e6105813902cd0c8615482a5060e0f341b24139846208e409c427b821614a40e18e4f1a7a224c09740bb80da02ec14e4187838611ac64a8126825f1584631403f807a041c09781670462200c1058167047203c401f80b1147608c41cd80c11bc204e60918142825f216c0b3412384ba068414e411784ba068c14e403f8b7a048c09c838b0a2a00fc70186b50d5e1a8431f85e50bf200ec08b8d5f11c9045e2de827a807f04e41c58515024600fc2fc816704fe16f4078803b0462082c2778539064211ac08b80b10062061c0978896830f061c44144ef912a225a1c5c5f902ce08c411d8899071618fc6af8167047617942fc88e6871704e409185f902ce16f401d823b0d3a1fbc471427b840614fa09cc5f902ce0e4411d88c70bf20e440b382311122048c2fc8391007623142de82030a16223a091c1390bf20e4409188568273041c01e412382ce08c411d85e50bf216f4425886b1abe153c32386b7178e21a201fc5e50bf2059c2de8391047208c411d887b10e221f443f803f1b0a357a01fc5150c0d00ee105803f02ce00f41cf8397073a02c4091803b04760f2c118827b147604e455a428b84c2177c14e427b82ce00f41058107073e0e5c1ce838b007e02c4091803b04f608ec1e58529096214d411c82310b22319c2178e4317f609fc2ef846b0516016c05f8a3a8517049c22484731a8909ee1458bfa8273042c29a81c3054a0afc5528e4f17f60c2c03b85df0ac231e2091c10b020e14d411c8231009e048c0a1403f8fee059a01ec03f072e00fc0b38239041600f4144827b01620b0c09c8395108113ae1ed82530112031c31286230cf219041b484eb10c10b0e00787fc807b059c11c88330fd208c410581c3007a13bc3f382c2807b00f401f839502ce08e42f847d38b961fb2304c5f909c5181e7018bc70a9221ca2c8c98100e500fe01f803d82ce082c0778da9016200f428040bb84be097442c403f817603c43ed803f1066059c11c820b0be21f4c0a780b1195a2a5a05dc7db007e059c11c80bb0be113be4a282c38d1e050a05dc03f10661fa42c880bb05861fac65687dc8177059c1188833007e1644277800301760fe453144ef8b221f6c01f88330fd2059c118823b0416039c277880b16e513be303848709dd181e411882f10261fec30488308b231f6c01f88330fd2059c118823b0b22205c30380e70fa6121c41788130ff618262e5850b0a96380c35a86af0d4218fc30447d390661fa456b4607847208c43e984871502181c05f47d3905e1fec3e985cb0a16236a3edc16704161f6c05887f7851a2fea3f5cb73029e2bda3edc03f02ce003c3ed80430a011f6e29a81670472070c3ed8bfb04fe397a01fc39f007e01b43eec167051220ea01fc20b007e1f3607787dc807f0e241cd883302ce00fc0d387cd01ce09f41fa87cf135e11aa3e6c167047608c411c839b071200fc0d387cd105a20cc3f4820b0162012472687e708d6097c1fa87cf017629fa3f3c14f13611f363f587f50fce1fb444088dd0fee1abc1ec8820807f) (ReplayFast.packedGroup 6 0x29a42398d531236051421a842f05a613046318d008903326c255890d090a08fc23c82d3123636dc25a84e1075e257a177cc9b148907360e682c385d612020e6c2eb082630fc00b83271a9a34c41ab814d10c638a41e5409794ee13ac52b808d13863a5405582f705f229bc531809700da292204bc2dd122a244c27e8da51d2e2a04212814d001e184c1618cc31b3614040e68097022a011c11880f485d3339469f84c4837b167c1978153887e0ba4666408d837a054c275818f082602342c783cb06ae0d74530847105de305a238c911121e0534238408d882624444878a790aee01bc14480371b9e03ec0468a61015a32c4619830f0d2915de488890f00ea075c5304471863e163c67d8e2507990d666c88e5306b215ea227c47902b636da16ac53b0a720b520deca7702a713ac0a981bd089e32f4537444f889e054c52b81bd02c21aac5e788ed0252346c53141bd82a611c453181bd17ba29ba0dec4eb02a615dc19481bc8aef054c2388a6305da29246a6834300fa19bc60e8c8488e3054c524844f12fe108c537444f85e2054c54084eb089e01bc238814d05762a0c65e8d4f14dd11c674b8d3114de0c9c6d88a7e889f054c2758a49029e3a5c69889e914de06f61938a831d0a29fa0a9c4eb02a606f4238844f14a111c6483890903af0c6c0eb41bd89d6054c4838909063e06f452881d799620d741d783b1043106f6275815303ae005c1d681bc83af054c0eb805309d6104c483890908e223b46838a5283af0bb418f84eb02a6104c483890912fe04b4529860714b6075c4f98d08837b0bb418f8413120e24245a383cd0cda15dc2c484711aa2318c00b833714b5054e275815306ba31642c7856319620ec41d783ad05e20c6c31b81bd029e08fc48c8218837b0bc4275815319620eb41ae8c590ac6163c31b83b1075e0c6c01d81bd120a086231bcd31064e25ec54341bd86ba31642c78e13029a06f20a9c2f109d6054c242858f185208fc2408a6508260c9c698831f079a24340a6862b99f63892240c485047e30a42c7831f08260f2c1e68357182e05347128d4d064e245c67d435f8cda05345ec415382a613ac03a8a4514ce053c4f48e971a6229a452f83271d0a29920a9c4eb030a00ec0a9862b06be161c0dec68d051201bc0de435f8c560bc46c6835f01162a2c1948b9718b10d7e1448245121a31641af8359044a141c2408b8e8c570a2418f81610b1e30a400c8e45048a13b431b8bfb05e218ac6a8866d17b22994535841307fe167c46a88d70b9a229231bc4d31aa518ae5348a89151a2f641938ce28c4f2e941ad847d1ac118962128dba8c4715e425246138af2058c30e458b828215822bec5710afa318a2bcc5790b16318a308c1770c6d181e1948d511a9a19bc03e86128be311e46b6831c8adb079c0ed813e8437024449b40c784a6086c06386270c89153e1268d5880c301bc2cd80cb000e018227ac3ad1bd913be1728660890705fc4b24471864e2cf2227c955069110de5e684a486eb01ac23843558bbe16d2166c54b10c1047e5f08c4a821f05340a7837512620d2449782d3059a043c00782c31ade04540e78c6309d635b41118d8f0902025c283807717a9043e1ba814f06920b340a689d9030a10dc562811f08fe043a08fc14500ea2ae400981cd17b61402087c2d3125e24c418883170902047c0008ad706aa141c2bd81cf021e2eec5f282db06be0e1c296411f89020c4416981cd0a02045409f8bbb039e113c08f850706a60b6a21bc60f188e2b821aac4eb04462f5a166c14f06ea2b3c1aa82cd086e2ae2166c50309ea0b3221bc37506aa140c27a82ad08750d560a7837506920b4c4978931030a31e403a8ab885a7120c1128e10859b2b5c00982a5125e24c45d2835b06360afc166807709d50b3616e8355001a0d9c00a82d3158a0c9416686b086eb053427784370ada0dd40c784790a9d0dd623c8145168210941758ca51b4a0acc32b866f10220c8c19386070be2184467e802b17c22b7c1ba82da8c2333f456345f19b3612d42f88225054e2a8a303ce41124917c621784351b3612d430885af844a2a9a2b6c4791542153e6b684ea8a0b2f8431b44ef829a13bc5538dcb147513be18f84791682129c48d84a30aee16244908c63028a2f341d98bd10982160c0c284e089d713bc2758a310a0a053c51f450589de053418e8a350a0a0bac51c450589de0534519831d146a11e4282866d19fa29045ac8a388a0b19541598425123628ea18ec479063a366c21b8013116113ee69a80e289df13bc51c402f805e111c5f244ef89de34cc51b44ef89d628c42778a3f09fa28d427d8c9b147513f61758e0a89df34cc51b84fb19e628d41758d31064e13ba27dc4eb146226dc0398a1889df349451e44eb89d601b44db44eb89d6336c51f44eb947228ec2758a370a9a369c51a44eb9472353c6c68a4088d716bc03144299b1a2b8220fc2050a1637d21a7c1ff049d09fe2e8827e8573084c60942b79922214a13fc1ff0d4a143a04bc269012d08761348e5c834f145c0df4199876e0fc20c3c087014105f628f8de88137026c6ca4147953e3024252410b85e23542058c43d0f9500ee0ae8941047e121401d80b1127a07940ec813f1a66053408540b1928208fc24281d903ca00ec09f810b029a23c46ab89390026264201dc941047e))) (q (ReplayFast.packedGroup 6 0x5540a440718f82170c3df4041854a1a5c15380ff00821adc4a587d112d6138c07f803f0d2201c430c82a90c2a1874346857912fe26aa30ac4250566196c30a8c7d11fe0bba35bc6b70fa31f4415380ff00821e0235bc7d1054e03fc020869100e20aac35b84d308921dfc21f8bad17ba28ba35bcbab17ba28b2348c0ff054e1a4435b804101151f4615282a701fe0bea348c94b0d221f44654469181fe0a9c0208e0b129501c61538071159103fe4b580710d22198c189830705560aa44998adb0af603fc59083ce8d2301c45694677800a00240058d788caf0c4c33b461980e20a9c564814d0d6e015c30c86570fa61a4457147d382b625aa3e8c2a5054e2d9430b866d0d622dba3e5c45b0dc111ae0028009061a016c23543fb86260c341fd46b7854a1a5e0388abc8d2b0484265444582421c5a07fc315060e0c3407f8c4112d501c603886970d6e01bc22286948d6f1a5c03780710d2e0a9c35b80570c2e19b40358445008235441588b9a8d6f01c403a894b029a25ac18a81490d6e053c11f82d3055212d4038844509c236dc4da46b7862a0c1c00289ed022901c634b82a5054e2dbc5b28071129601ac4bf8a0880e30a945b7869700e228241538b651a9e36345bf4697854a1adc5b787cb1c8e1a5c4a580050012338235bc697129600140048ce10d6d188e18a830702c2188a3e5c2a5054e1f2c0208b6505ce28223e5c0050012335a352c2a5054e36247234697854a0a9c34b86a516de261c5b2898905ca02cc72346a58d6e1a9436f46b7854a0a9c0208e468d4b0614271803f0d2e00140048cdf0d4a26ac154896b05de184a352c2a705d61b4402486c30d4a265c05946a5864a01f46a64697830a138436f469589c20a9c155844917123a1c5d6468d91fe184c516468b8a4210ea33cc1df18350af618d835d057919de00580bc8ceb19cc25441998b4e10341db80d903320dc41c38e5f1af90e8629a83a08cc338545b1421d99d2044a10ac215043916861ec86b90cea33040ea85a08c9b083c0d986ba8b3316fc2a48bc68a2308ec2f78207034639ea274c1571add139e2ab859889cb146c21d44b1821e2a6a243c50b1ab214fc0ea869680430084734434f87720ce46c1434b8a16172c29f429f84ba066c14e42778bd60ae2104c209096222fa13acd87037d082628e8209114d069e0fa81a68413147c04088888313062443c85111112230408084e710a9062610488c10a2222240c486a917fe1a7c334889f115e17440ff8277118609d42b5818d090e215408388b684ef082c0e1824f04e609d4421824d04960634443888d10aa203c10e823701ca2482104c20910aa22bc44f88c10a2222240c486a917fe17440ff827304ea0934125818d069e221a104c8af113e20fc4608511111206243548bff038617440ff820904e625741268843110e15bc1d44189913e22bc2e881ff0a1e229c0c4883f0a7e143445b8277020e215213bc1ff0a7e143445b850b118613a4272852b038614bc22d88bf117614e4713841d110e09340c5829f04ee021c32588a90c7e0d2c5e286610a0d062644f81ff115e174428788a71c02193442a84e710f2118445b81ff0a7e1394285845b117e230c45d82371c4e22340c488868c9b227c0ff85d1020e193445b4511918222bc44f85d119ba230444f851103fe1a7c31881be8cc3155c44644e78212118445b4369840e08e414a434f911a050443c408981120f6c2e8834f03fe193c350867906d1137e28d84b087970d741e5436986d2139c29f44b78a3a0ae224dc08100fa1baa1f5c1b70bc60fac25b84df097e2ef21f5c4b7046621b41f543ef8eaa0fb603d86fe87d703a413081b70bc60a741098645096e08f473a85b508860fbc1f583ed09e20c841d243ef8ab2156c0db85e31cea0fbc24d44df82b6137a329c4f10571191e0db85e30c8212da322c0ef0ced19060b184e28c6f1a8466e46078106031a25bc1b704c2178c5f580e9096e21b4270449b8632126c26f44b78aba13b45df85b516f20ee400584b70936138a2c4c20704720a5a262c539024a07ca260c4c9024a1332247ca4b089911c629d8e78888b363467e807482df05bc5f9421d823a0872132c16304c911061d88553079d0bbe16984b48587233c46885cd114107361ae8c58811b02340e681d79376025c27581d70b1e270462c835d058626f20ebc9c103ae271a15ac4151bd9075e47588e9056a26e401b81d713790ad627e89bd19620d741d68e13138a13044e441cd812e13ac07f81cd148e326c530844114f213140a784270c3618646188657091e0bbc15a444181fe13ac04b818f039a326c53084131222243c18f858f08e20f341ac8c59061e0d5c22284410c0e29b2220c2f70882374a222c58f18b20d5c209831f079a0c5c1878911121e0d642388c9b14c2181c536802505ee374c1be844519d2127c2708dc70b1217fa303c2e1182d1626614828d0b0e15de6768163048913165238ca914f103fe07f81cd830a00ec275809700e231d44848a5481ff073403a80fe85df0d5c64040ff85de073404b84eb098a326c20a8a51051a02ac03580fe898b326c5338a6b1952185c33686b114be349453284c1864e0ffc240cc2319510bbe0e6809713020bba0e6c09709d607342408c9b14a112062758097039a121411f831f0b1e326c486815b0902) (q (ReplayFast.packedGroup 6 0x1043b987710b7e172c3ba84430ed1202e14b8805846a08f40a448038e42083c3b748018b961da23ffc5cd0b9e1e923eec6ff0b9a1bba309c3151cf604ec14b442b80ca03a4034441b8ac212d4309413b84b6052a051c13b083610ac3ee84990926028c28847f58efe048438c45118556001415387b702420442051c41b0fba124c24c803f0276028c18a83070556001418687f508c2144429b8551190615e460081148ffb12e422445118926126401f80410fee171c22287fd0a2221942704511800a144408a47fd85560a9c29c844d0af21fee0ee8be68fef0aac15387bb02421c9a222c2ab054e11143b647f5892600fc02082ab054e1eac29c8449089a12e42bc81dd03ce1ecc14b85c70ed51f76215841b0276028c02082ab054a0a9c3ee81290fea112422684b90fee1fe43f582fb0ff611843d885bf0f651fee0f381dd0082001400487c30f8a170c2e087710f4a0a740798cde8ff3118c23287ae8fef0c5415382ab014604ec20d842b0fba1fd422484bb092e05123fac12900820a940028009054e1edc35b87b908ca16fc2e5877f0f761e84130839b05f60e3437d804b0f1a03cc14e807f040e1d423eec42b083604ec05180410fba1edc35b87b90e3e16fc2e5820f0f761e8435d80f30db51f7615582a70fba11223f9c2ab054e1eac090871c8fbb0aac153812109721c8c39285bf0e4d10ae1558005054e2fec215812117fa044a339c793073e187603f87008b2b1e5404087588857106c002842b0932124c605811088572fec09d875100821ee42ca87bb0b8210aa2cac13b0f72106c18a83070b2a1db426f84a70c8e1b6a2cacbfb0ea201042e7842b8f420e741c786fb00fe1e3220dc0410fba04ec05182ab054e1ed4090844d03ca07740f385950526106c3b7829d052e15e411dc61501e61b7a09dc13b085619cc30e813b0fba10ac339815f090a0a943d687f504761fca3fac315060e041425247dd862a0c346bf87dc8fe70c1c18685790775057e0af87bc8ce71654109876e885704ec020867317f610ac71087ef0f5a1c8424e845d0f7e1e042e783990f451fbe22b87208ce704ec20d861d88a61ef220dc41b0f7910ae10b8594883709bc2428041054a0aa429e85c70c321eb43e085370aa212d411dc23f12e504ee0208005007e04ec339841b0c3a0454605852504761a1c21584530b8e1ecc3f1c5370aa2318a215c13b0ce6106c30e8c0b08551a1e3b8860d88a61daa11dc13b083619cc30e8005022a10f4051823b0c6a138220dc673027610f405180410932058c20d84530f62173427086350ed5106e339813b083610ae01e87ed0dc1106e3f78163093204ec02082a5054e106c3d885cf0f3e2c940c7839905ca1df220dc6730a8a14243f78101093204ec2428041000a00240058455083610ac343860d0fc61fb41cc86e30b9e35e23f1c7e3034e1d1a3f7c43d0ce6058c05184e10c6a040409d87710ed611543f746359b7a18d443247ef81460c5418685450a3a1fbc6108dbd099d1fbe3a287630eca01fc1cf86ee8fc71ec422a87848fc3114c370403d8fc200f43be47e188aa1f823efc7df0f1519ce09d867308ae116c22e87af0efa2fec1c9874f0f160e7c3efc07f0df119ce38e845508a61c64391839317f61c5438d839f0ce504ee051813b09c11f4e03f86fe8ce701fc37341a988b611743c1413b998604ec24b8e210352124c0518041097e19cc10387e31cf519ce3e8845b0f861f4c3e2413b8fbe19cc249843d00820c5418687ef099e04ec37286e30b7e1b8209dc041054a0a9c3f687eb1b12116409d87c30f8a170c2e087710f4a03cc14f47ef897e330a3f6c2a5054e011c17d47eb8f061e142df87868fbf028c27042ef854a0a9c4b8843f1309055615282a715fa10fc57940a382aa028c177819e8fa31f4439247cb8f961b1a0cfc2a5054e2c9421f8b2e82ab1f7c0aa8493092e0a9c15580a30892067c66a47e985f60e6c02541a9800a12a20cfc041000a067c0d184a90d6d05563ef82a70556028c22482ef00820c540aa87ab035218745e68145029235ec0cf81a30f761c7c3b685c90b8e118c3d087b707321dfa0d4c1ad035212643b6871f0d6e1ee423185cf0efe0e643d04155862a0c1c3f48155094d1fa63ef8041062a12640a281a5033e068c45a87e90e3a1dac3d9845b08ba17243d7877d07321e7a3f4c2a5000a0024153845508a6115c38c87230fcf0bec3f2c39f00951f8622987828fbf061401d830701461f74177830d07751f7615382ab08920a944b88e87130919d600286748fb719cc08646598f7a1ed40afc45b0e41028e05184d317f6165410b815f1c41165618a830717ea304c28d849e89ef076427b8c1281470c34269865905de061401d830d062a134c6bf830705560a9c3da8121089a0a4c26087ad01460c5418382ab061a320c2a8859485df010418a82a5061a0bbc3ed898509a635fa3edc2a5054e25c429b85350a7210fc3db87bb0b8e1db4144812a8d6f1adc3dc47318e621cb422d87128faf347402547d58f061a4622d877e85df058418a83070d2200fc2bc84a705520bba3e9c5c30ee11f4638b85cd0e451ade3db85cd0ed91a5e3b187830b9a1e12348c1850076188a346c7c10f7a171c3b7465b862a0c4c1098ceb053118663df87bd0b9a1dba30ac7a30f7e172c3de40ff862a) (ReplayFast.packedGroup 6 0x1fd412d875504220a723fac31300160304275421184220fb23efc13b00e201040f885bf0ee2167440f87a7062a081c20d81170a56052a3cfc1b70dc114ae103825b04620a6220dc313001603b41c8c0bd011907c6020813b0b3a1e9c20d879303e20e6c29541f188361e4c03887730722081c020813b0b3a207c01f87a70146002400587eb055e1ec429485c30c3a03c4011829903e209ee118827a8c3b1e4c295c07d0e01106e09d80710ee601042ce881f083606dc371441b8b3a010409d881f007e01c43b983910a56170c3d3820708360a722e1c315062607ac12d812e883703cc371439182761f0c020859d05560a9c1c881210f721e9c20d8793071a11643f5439188361e4c09d80410b3a1e9c051800500120a9c1c687eb0722014417f441b8eae106c2e187b902761f0c22d8724883701c43b980410276167440f803f0f4e0c5418982a9041e06cc30e84e3053a0a6c0f5825b08351876078861c8b8704ec03887730082167440f87a705560a9c22686e303ce07740db823d81e60a7209dc59d027608f42cbc1c30b8508f6020823d0b2e0e3c3c788270ea51e3603f86fc8b2f1efc2e087a2847b165c11e839f07261c045fd879300fe1d5a11ec6750b2e08f43c245978cea00fc09d859d008217042cb879f0b860e7433a874f071e1f7a2cbc0410b82165c1cf839907261bdc5fd878900fe1d322cbc0410b8204ec2cb87f50f1a12dc3c4478d871e0aac15384630e36048422a878c8feb1dec1c787768b2f01042e080a3055e165c3bd45c38a6a0c54189851f18c61584118817c8b2f028c157839d17f61bc403f87468277167403880a30082165c1c7876f0eca19d41cc876b055e1d8a038c0a3008209bc09d859d0b86165c407807107320e3c33a87850ce71e4c15787b0827704ec33987c3008209bc3fa8697102611943e848138f86010434b82ab054e0484400c4590d6d1fd609d86730f86010413786190f8e1fec35b845b0fa21fb43714673827619cc33a87be8ce704ec5fd8757047a1e141c98672847b1ec405182dd055e1e4c28e854504791f765fd87528e931e1c3d982af0f2919d633a85d7892e13922e7c2a5054e36222e6c2ab054e1fd22dbc3151b99165613685b689371eb4157878e827704ec5fd80410ffe203c142808c84cf0a94154852b06c904ee02085cf04ce04ec10f839d0e9a02043c442678b9a09bc3ff875500f602043ee83910f21087e24d874900f61bca0b7c78f01021d4a09dc38f0d45028e020813b02de099c10f80a30b2e175c1c785948baf010405185d7043e170c3ab880100f61c02400c16f0082099c051813b073a165a2ebc16f043e04ec3a2807b01021bbc1cb87648b2f204c3ba87730b821da22c9c82b0edd028e2cb816f0a6a0aac154882902de146405183130016164c2ab881684cf099c0b7851909ef13dc3f1457f81021e4a133c16f04ce15ee1898307079a0e3c1e74267854a175c55a421f97f605be0058313102e04ec051804102de087c133880f0aae20e42bf857b1065099e020813b02de087c05187710eea16fc3b98557107215fc41f8744843f20b4437416f8276010415582a917e213b40b7821f0ffe1dc44008772843f0c4c18382a50016148c1e48097043e2ad20b7c2a905562fc41428bbf02de163404b416f850a2efc18a855d04ce16d40b7813b014601042718618850b0c4c00580c1050a02f2407c80f0b9a171c3e348418a6e154401f8c62907f02043b2457b80820aac15282a90ba2171c2bd852306ca0f0441687a30a6e154401f8b208af715ec2cb45d78626002c04b80c1043e13b22cbc0970146165c189800b1acd15ee1898307079215ec18982a5001616542eb80bd14a115ee189830707920aac15282a90016165429b85d70af602f4485483b80fa1bfa41cc5250aae08dc2c948338f2202043aa483185560a945ab44e585560a9427247db800a1f6c08a482f8f4617443de482d905a1ea42e387a4905b17442e487c490571f042e487a2905313dc2bd482780fe0e7437e48238f3e17443d7444380120c340318065097e110a410c51d06c912561558494903f1ef43e085bf0f7d20762e287bc8d470c4c28e832087d30c54402425d862a0c3412e86a2850b0fa4276413b82760a143fec1ad062a068c0a247fb85560a9c3fe42858146138c09d41cf8f961b6a09dc6df05560a9c0e7828503561fec22680a3103a1ed418a881f1b7a04ec630481f8fde057c3d6851b057120760d584e2850b028c1428819836e138a142c315195e073c05182a50e5e2774572423d8e4a1e1423187b0839f08f40518313060e0a9440c881d036e0a140d881cf05260ae45fa851d079e2ad2149c2930f59073e15582a5000a10ec0e7810c903b206411e8315103a207c41081230289208615582a703ba083c2268658903f028c271481d97f6084c5fa824704b60a7211ac041062a05140a48123097e08d410987a69033002c1898233102f0304046423d86260c1c00580e901e602f440b823d079a025a40bc00b062602f404b830706260c541e6823502911e9e40b88190f5216fc3d348198b8a172c3e348178f861f142e087a48c0f1c2c3af86070ded2056291836488a30aac15384bb08a1204e40987c70b921e9a409c5cf0b861ea23ffc7ff0f8617443d34811862a0c1c0b184a4901f1f142e187c2901b))))) (q (q (q (ReplayFast.packedGroup 6 0x15242de82ab054e048401f82a5000a002400582fb068e00c436d86e11af21b0c102834b0d3a1a9c35c860b04760d5436286c90ade061c36a4355895a0b3a1a3c2a5054e012417d431d8db61b440e4c4590dc105060a086e5061a00240318065007e14dc23586a482830a7c18e830d00120194031808303921b942ed85e1097e0b341d284dd0282366a16bc2d70ece1e6c31d875c85af061c37786ed0c761bfa108c77105ae1d820a0c315060e0aac1548bf10282084218ec0830bc61b9216bc54b17890b3603882a9054e02641bb840b17d101c603880830ee504ee041813b0f8d0aee27885b4853f0a7c36f831514290a7e14f86e105171a94002800905150a7e37180830dbe14f415582a709aa11240e7428b8fca013a142c3db0f390a0618b8d4884ef09842e1425b8b821682129c40709e908ee2e08848846b058c2f8420982b20c720f8c2130515072608e8aaa8347101460741978a3209da017c333005d05be1308bee8107158c041412786662e4a08bc5ad05ad03c61d78e1a80330c7c00c40e385d6289a06ec5691945030e04180710ee604ec3e381850076030c3df40d385560a9c09040c581061b8a061c2610a6e0a9400482a7036e068c0d984b9024e030c6c482fb0f09030e00280090fad020e061804101a6031430a8083036e038a041c0dd0082034c06286150f4e030c0418315053603c411a8d23029103c602080d3018a038e002800900161b842e58d7881bb030c02080d3018a18540418313060e002c0d6829b079a00a61198028818b037406280830cae13aa06ec0e3050a038c078816f0186020c09d80a30e22065c14d807501ba297420c40e382de030c041813b022e1c4412f81970cf2038c2028a3a832f06dc372411782de030c04181f1022e237a0b7c08302761f040b4c28509d504be03f878e82470c5409740f181a603c409187bc825f06ac0a2412381e21e0409184650e41048e061808302761f0413080710f0204bc0918299062a0a7c5f9412f818604ec3e08261010601c414e812388ca200a078c0d30186020c09d804105560a9c078864d02421f143f584590f7503c606980f10ff6048c391871908b21c7a091c7fb0faa1fec232845d0f6d045e18a8e090aba05241f5844281e3034c09d80410f8a1fac232872681a7030c041813b0146084c069838f01e219d41cc87490d7606dc07340f181a60e3c06182130a6a020c09d80a301e2196c14c81e304c2318c28d83990e9103c6069839901a60e3c061813b01e2165c3ca8759073a01fc38140f18106030c0698213051614d405181850076188c1c780f109ca039a078c0830186084c0698009061a048c03486530b29039e36c86d1055e1b4a069c0c3096e034c0738781010604ec3e08313060e0f1c078851b06260aac154800b17e200a2078c49b0145039e1cf839301a61f74069878d0f1d034e06180830276034c07380f104120e7c1c9870300fe1e52078c2130d7619340db86d1036e0a940028009054e1f9a073c0c30426039c09d8bfb0eb1034e061821305ba034c0738675007e14d406180830276028c18a83130e921d6428e852b025d039e0618083022e0c5413086bb17e60a62069c0c3010604ec15c81c905ba19d405180050a3a1d243268112818704ec038877501861dbc33a87fb0ed61db422a807101861dbc07886ef01a61d143b1839301cd030e0388771008204ec3ba80d30e8a18642e5876902d2030c34b416987360e3407386ee82370a9c56040d397f601c4020813b0eea18643b887fb0d6e1a1c083845b0fa1030e3fd88008107020c5fd80710106030c3b780d301e319d43b580a3072e1d94157839f0ec5034e3a2876f0dde034c073c07f0ec9034e33a876b0a3a0e4c2a2876308c61c5a061c08301860e3c0788bfb043d030e09d831305520c3415380c303d2098412f827d0f521c441fb8377068e1e72061c0c30106084c14b80d301ce030c32040e78106030c07340ed854a0aa441040e7862a052411d87da81a7030c0418213052e034c18a88450fb6020a069c0c301061624351816e8187030c09d87fd0f820a040418213000a002400580e706aa16e4069816909f1034e189830d01a60fca073c3150576065c0a580c382761ff43e082890626002c5df84ed019e02f2041c041018e030c07680e70b9604ec041867681db06dc07986148187031c02080e70b9604ec03882ab054a18643ba8769018620342ca84b909a613c435b843b0c19030e03880e70082172c3b480c3027601c408d8774818f010407385cb027601c406387750ed203b408dc40d09d903b602080e70b9601c40638769018603ac36740c380160c4c061808c818f010407385cb02760c4c00280090016020c3d386151af2098407486450e1602f437b81f10ebe07042a58253059a181c32183d3077e39d442784bf0f42046c39c40838626002c07680f301e202f436f86c50dca1b0c04181f10d99020e04182610dbe07042a5825310c2031c32183d3077e39d442784bf0db6046c36441f183e22efa11dc25b040e08c414b40e7827601c418a87710f8a09840738207047616244228296847701c43b880410f3e08ea073c75501ce0fb2108c527094d039e03887710626002c073839083e30c542ae82331c12051209dc0710082167409d87a7103e07c42df87710fbe106c02085bf0f3e) (q (ReplayFast.packedGroup 6 0x17d40cd40bb8f0a020c048c1a90bea1e02011c7850f0e152404185bd010e1dec094820f0f0200fc2fa85cd0f06142c05d80230d3a1ae41aa823b0e6e15bc383402399ba05043a386f10122008a05dc783010616f43bc80bb0d7e1a8466e803d020e1d1a05dc549010616f402583550176069639b805b0e0d021e043878082df00ec0c2829c817709641ef8cc0810f06ec38c80870f06080c05d85bd0bf217b42f087630f0a1e1c128850b0a7e1aa45ff8d190efa05bc13840bb8376021c3c180830f0a02ec3c1871908c21df2043c719009600fc15580050552002429a85f3073a0e0c04186f100a21de43c28201010e14cc28c87e30a0e1e1c2a385570eb6070412a81ef0ec609740d28737023218e45e2425d81061e1429a803f09c612642bc8729031a014a0f7c04b036e03cc03941bb83761e0c2f98cc501061e120ddc1290b9a14f40d680830f0a02ec01e41ad8252173402585bd0bf217b42f087630f0a1e1c0ff850b0a9214fc34e86a90d722ffc6fb83550e6e016c38383df0ef20e144ae86f082df02ec3c280830bf21d8c0c5873708a21a42073c48517d902ee025803f0bda148424980410fc61e1c2e38763036e03cc2c8404d816a1e42025c6df03de06b4073804b0da61b7c01f804d0a461f8c0b781ef01760102073c38f071102d63c182af0f5d012e1ab81ef0146012c0d681bb073a02d407341bb809606b40dd838304ba02d41ab816f03de028c02086d90e920abc2e3878284bb07bc0d6804d05520a9c2a883e6816b05bc0f78041016a1b7c026852104b906ee02583570dbe07bc0d68389074d012e0d683990736013402581bb0a421b620ddc16f0dbe07bc020804d05560a941e485c703761eba1e4c6df007e01343f183c90f65012e15582a5000a002415382fb009604843f086da87d31dc4343876b08c211121e4c6df009a0f06155862883df06b402685ed0dbd073e0e185250a0d06b60d6804d06260c1c1e4852303de01042c385730782073a14bc82f0edd07be14b86d682df05bc36741ad835a07bc1e0c03f0dbd07be0058005001235e40f78297008205bc367804d05560aa44be87e30a6a1b94370825104fe06cc369429782de1b3c02685c90dbe097642086e483df05bc367804d0b02146402085d10dc106b602683130016295c71a8d0d035a1b2c0e7852301021b4a0e7c00b000a00246bc804d06260aac154830d0fc6141c3728689039e005a0d6c00b000a00246bc804d06260aac154830d0a4a1f8c28386e50d12073c4d7416f809a301c0f7804d02de1b4c29181ad000a002400581b3078235e412e829703b6184a12ec00b000a0024026816f0da6148c0d983c11af21b2c2de85d90dca073c340825c852f07bc026816f0da6148c0d68041052e076410987e30dc2171437241ef87d201320d9c2a505520d920d6c04d03de0614026803b080e148c3f186e508861b7c0d981ad008200142e284a90dc1110e22186d688bb20743d144538a321f8a221c04d054a0aa420383c11029101e0b786d287e7148c3f1425d809a010466e85eb0dc1066e15582a707da11220b7c19b009a09740b786df009a154429b812905560aa401f84b90a0e1b6c28c87ca84bb1b9436f804d05560a9412e828b8a4206ea12ec35704ba0a2c36b80a3033604a4152800500120a9c3f480e68713028c33a839901cd0a2e020804d0b8a065c370425d809a07be2f786de839f101c1f9419b8d8e066c36f804d036617bc270419b8d8e013418a82ab054e066c09085ef100a18d20cdc6c707da09740cd820f009a0c542ec880a83370c54155830d054e06cc0cd8694818b1f0425687b480ff07bc0f2857c809f1f4c3aa404d809a1b1c36f804d0d4a0014004804b009e0e6c1cf80c500fe17fc3fd81ce80ff013400280090d4a012c0278389014e0e7c1cd86e3018a16f436f85e3004601fc221828b040614fc34e869f0cd2114c040874b04b61d62229c5990f51110e026800500121a94025804f072a1b4a20dc7af08b61eaa0dfc7170e4a1c8c0e481ff08a614fc38e869f106218c40df871487f71d0422887b885c70b8c1fd440b8e46114c38e440787a60f6410286d488030c54183849f021212921fdc2df13c50a2e14586e087e70f7436243ed862a0014004830d00160a9c260848f09910a2e026828a87231d4c3de878f03f237ec602850e868f0aac15481c3095d0c7629a85370bf904be37e812f0ea50a7e3de87b508a61eb2026c6df009a1b8a10ac1df1b59081615482a701320dda0e4c2ab054a1424285851308761eba0a0c2050a7d038e10281fd0ee101fe28b850b0ea9013604185bd000a002400581410b3a0c74026807f082e17fc1c983871af21b4c36a83d904b619fc200407f809a0c740a0859d01060c4c183800500120c34005807f0bfe35e41c98387078e1b541f883d915a901fe0a0831d0d9e094402683470d86020c2de829f062a0c1c2f9838d0dc21b4c6ff869d00fe1ae436588b90202041c25584a709b901360a082ab054e048401f859d062a0a940028009061a0a9c36d86d10d4a01340e48391042a133c36484ad01c60fae5b182e516d90e4636d859d054a0aa4004830d054e1b141fd821b0daa0b241ef8b5f05d62e0a0e4c53503910c7604182ab054e04842fa839106390efe01e87f30efe117c3db4391810617e42fa820f0282) (ReplayFast.packedGroup 6 0x8de0d2800b02de301c0a281f703321a340208313046e161c0608417147506661cd838d180e17b41cc8041033209342e3883a849b01f438142478fda012a0fbc1a502de0e6c1c68c070dde01f43b241cf88c21eca0ddc771031a1c8a0d2c16f073606920d9c2a5054e0bea0d2c16f071a087a0ccc7950f22171c3b241758a6a1464631409985520a9c1d280f901321acc1bb414580960c540ba85d5116a051424c8c0282eb05bc02587ed02ea065c0d28292832f0014004800b054e079401f848f0cb105d628c85d309ed05be01182a705fe05d40268005001205bc0288217009a146429a8c630046304c2ba82ca82df02ac0b7417582de008c02582a700d606ea076c16f032e02ac0d98071032e05bc026853500460aac00282a900120c34153857b01da014410b81750a82105c1d1850701f2066410241b382de06cc146804b01e60c4c00580e9017a0c1c1e68a56836705bc02580f3009a020c5fd804d0eae1a8c2bf41a7809606cc0d387590ea21bac2568bf70e66016c38241a78a2e069c6c3856683671d14377851703ee09d42b341b1836a04420b7c04d0a6a008c15582a505520a9c0b785190362179c0ba85070afa15cc0d9843b093506c60b781cf009a14640d8854509ca08f60028112839f01340b785190362001433181cf0a8a124c08941cf808201340b7851903621f8c07f8593073a0e3c10f40ff8a6a146415582a90a0e155c2bc80ff053505be02685350096073c11e813b00e2098410981f102de06dc3118298847b013429a8023060e0aac15482a70a8205d42838c4d0419073e0d8804d0a6a008c18382ab054a0a9c0e78c9902ea1504626843b036608f4213878a847b0abc040874e841b0c54183830d1476310455341cf809a008c02582ab0552020c09d807104c2084c0f882990356139412386730a3a2fc20d8c04d0a6a070c15582a9041a06c40e7897d17e9073e026853503860aac154851f0a0e0c541868307036231042bd8a3a836305f4026c2ab054a073c0d8823d03d60a2c02641eb809606bc0da84d704910136026823d039e00140f58075092e043208dc04b082e17fc077811a83d7073c02681b100460c541898307000a002418682a705fe310c0288347015638b46208cff14750136011823d039e0a9c0d880751886012c17f8043060e00fc026831506260aa40f58d130756105c25a85af0ac107ae18382ab054a0aa42938c4d06c9078e0f581e30af9092e0f18276849320c4710423d804608ee09a87bc84370024005827b1c4106c60e7804d00960aac15280410276148410d868d03ea03cc0b7823b0362083c11e829b03d615e421d423b809a010410d868d03ea012c07981cf0276148415582a508761274710852b1b3505be0ec81e302dd086e0e7804d0276084629083c083eb11743e041ef852e180c02041cf804600f615582a70ff200f41df87f30242117c39141c183821ea414287108383070438583d90e1107061ee83df0f2d06ee3108e0e832f173c011416985560aa40e7404d809a008c09a804d0f7904d615582a708ca116439081210f69048e2f2804b01e605a208dc3ab016b0c4c0fa404d804600fc02685e3010602d43fd81a50f7211643e140b5809a178c0418023016a1f0c22f87b0816b012c0268647062a22d40a2404d807e008c05a85e100e20fcc0d28197009902d60918023007e07bc0e080b5023604d40dd874c83eb149c19041bb8376337209ac1ef0046048c05a811b03fe00fc0e081350d4e1a0c175840283771a7c31881a682370c4c183803f038201042ea83cd054e1d540fa811b049e09cc387824d059a1cfc3cd84510f6e0b241248b348237193c31981a6816b046c011803f03de070402085d506260c1c1e681bb016a099c3c841bb8046065c08dc123004600fc0f781c10082175429b8313060e1fec1a385470b4e15741e6811b03fe142c0dd8df30269046e3d287610496046c37f80e30421046e3db804b0552002418682a704361e6c164811b171603941ed870e842309cc325863f0421048e011803f03de070402085d502461f0a0f7c0230ee21fec22c876c832f11940cb41c18ffe1f8c1f9852110460abc3c485d10f2106ee22c87a0834b14843f141978ff60efa09ac0410baa0d2c091c4590ff61ee2043c03f0269008e3c0803f0046021c0448123026b176c22980708247021c0118781011202463bd87830ec6174402085d50f0a012c6ad854f0349022601f87630ef60aac15287870b92094402080910f0617fc0ff80890de20eac29182730c9e11c4350857d0282143421d877c81131dec3c385c90082012c18982ab05520c34091877706fe0fc43bc83d90112005c383897d01ca24b2091c25104fd02462e480410bce1e1404886c117fe1af43348549178e1ddc42981fd072e1bc2048cdf704760f4c1ec8707040a1de2011c0870096008c048812304c217643228781007e1f8c29185190755048e01180870ef61e1c3c085ef008217140cb87828123012c0d0809080471e1404180230bc61e02048c1230095008e3c28083010e008c38c80bb01221dfa05dc0bb0f0a020c0dd87870ef61de41ec87850a92020c2de87830bf6080c228834b0e6e1a7412b813481771e143c38549010616f43bd80bb0efe06ec3c185fb040611441a587370d3a095c35c853104760f4c10287068377))) (q (ReplayFast.packedGroup 6 0x11243c08083062a0aa403880c7017901c602080c5060e038c0608023014603b42a08c630a860c4c68980710c02012c0d08315062615840e28225052901c602080c5060e038c0608023014603b42a082a7054a1e046c483131a260c541558005055200242ef8bf100e234740288149020203ba038c30701c601040628023014603b42a08c6305560aa45f885df054e03040268449054a1e046c483131a260014004811d00a203bc0be8811087601c2077c023054a090c59440ed84761e02071c78100460a94153896f05ca25ca062c53b074103063c080c118c605d4290803c81830aa401180a3055625f43c0804b054a0a9c2b98d8900d62a9a05ec0c50e79020e01182a5054e0faa038c2a7054a36240258043016901063c08023054e0a94038896f00820aac0028009026a362455887bd015614740288c630242020c3da8bed08aa1eb2038c2a5054e362417280708107008c0518315060e15c42528105093d0136011804d014501c6025806b00460a94559404d8b4a0fb2020c023054a0a9c4b8878105ca25d2011c04b01fe008c020804701d901060d9813a80530674168402380820134041802300520e64149402981fe00a4038804d063a010415582a70c0a18042a080b5089a11240f285a518c502d63d687ef0f69020e07f82dd01d9013607f804d01060e4c0764083816a00a402680870a6a00fc02080ff00e216f42a08c630a8e020c3ca878b0e361e4c3b2851303f60ada041c07d010502d6123813a81331ecc22a87ba810703fc0148071009a17cc04380410b7a03b41cf838707261c0437b87030df21bd4379851504b6152435784270ac90136020804b054a0a9c026824705f6011405a802900820fa40268247010600a407f80710bfe1fec01480e3009a0a9415382fb0062026406080410179030607f802900e216f42434099808203fc04c40bd828a1c8a041c04d00960a9415382fb008a091c0208083016b1bfc37c84610dcd026639281ab0f85020e026838d048e010403e878b0f22118438d4041808202d409d80ff005201c4041804b0c0a0e6c3f68099021204ba04cc315060e1294124404f809e1e42020c0ff005201c4041813b05ba02d40f5804b054a0a9c17d80450082105c1fe803f06260c1c6898425009616444bc820d086a266c6314041801603fc014807106260c1c68985ff0132010405e8a3a816b04ec16e80ff005201c40418313060e344c212804b062a001418682a70a6a150424a838707321fb405a803f010e175c2688c6307e20434195817d188236ec53b40b582760e6407f802900e2150424a808306260c1c68982ab055218044088bf100160c4c0604083854a0aac5f684850a4e03fc01480710b7a012c15482a701da0e543f682fb071a0e4c1bd80310bfe18140cb85370ff62fc46318547010602d4376841f0ec102d607f802900e216f42b586b50c3e0b5c07186ff0c761bba041c0ff024500a607f802901de02d407780f3010607442fa85e300520134025837b01fe0c1c0e082dd036e0d5c18a8591094e053460b41c186260c341f8804b01d20a340e0801683a300a407780ff016a04ec0d28393005103ce01480ff01e61f0c1c9813b81fe03b2079c0ff005214f402682470e4a03cc09d81ab88c21ec209dc2a505523342079c31301de03fc18383cc81df00a41c7838d0099031e5f8814a80830e943598204805300a409d80ff0082179404180ef0f7d030e08e84ca808304ec01480c70082177c2f185bd034a20c41c8404184c203fc02080ef0c2a07c415c80c3057503be40c804a818f00a407f80c7051a0a2404184e30f7d031e0258313001603a405e80ff060e03cc1e38a56805304ec07f804b035600a4063864701de204461040ef860e03fc09d8313009606ac01480c70c8e002c07480bd01e60f1c30a8041051a295a063c04b01de0c1c0d58315094a129c2f184df018e18720d5c04b062a0c1c0db81ab094900a609d81f1009a091c09d81f101fe00a42f187fb0106048e39287c308b61ee2014c13b03e2098407f831506260c1c2528123078e0c4c155800b054e196422681dd00520a5209dc0ff009604ec0e885f70bf201343f6819b0cb1074607f80ed00960a9415381d103b3011417d41d181fe0c4c18383c7038a03fc1898307078e07446cc813b0bf6091c01f831503b20784631856104620014119810c83c303fc1898307078e2a9a0ecc04b01fe04ec1898307078e07442fd81b7062a0764294820703c208e4253859083c3012c09d85fb036e0c4c154830d054e0a540f4825f07ee36e20ecc0ff06260c1c1e381d1027617ec296804b036e10d42c841d181fe04ec0e2854101fe04ec0d985f50096011c2cb81d1000a084c12582951022125408941d181fe012c18a8307000a06ac25284e50229071609d804b0626002c14680e9017a295a0d2c2ab054e0a7c090829283330aac152868a82df07142ab8174828b106c23084570f6d03fe07f816f130206ca07fc16f01fe091c24c80050926044207fc1a5033205140e881d90082198c07f859283b314d40d286630af907460d28199028a07bc0fa80410b0616140f181d112b615f20e8c1d90076061414a41a582de012c15282a700d60bea0ccc16f073205bc0a281a503ee06640058c070a4a0c4c3468041046e07440f081690aae15cc060c0c114ad) (q (ReplayFast.packedGroup 6 0x22e2048c023014616f40488549059d01c6027803d048e008c15282a7003a0bec05182ab0892135404e845100e10286020803d00960a94153804f003a0bec0228031000a002c004848f03ce008c05182ab0892135425587fb08a2091c2de80a10e461f0c37f87c50e7e08042a482cf0d7e187c2aa870f01d20da41f740a1807a091c05087b108c21c92050c03d00960a9415382fb008a008c05182470b7a142c050853f0282080c37340a1809e0074228803d054e010c02582a505f60aac2248045006212ac3fd80a1039e1fda050c6a70c161a7435c8023014616f42a488b9059e074c0ea80a10dd10106027801d08a200f402182470b6e0104288871308c21caa04ec02300960a940358a90803b008c152804f007a012c02182dd054e027439681af003a2bcc74b8af4803b010c3db80a70f72142c027809d007a091c38f82030a5e008c15282dd014616f41898307054e02f413785f90bc61eec1e68b5d16ce25dc19283430ce219ac61d865d0322072c29f811904ae007431e40bd8086029c025804f013a1cb40d7803d048e1c7c3b6818b0e7602f425f84dc817b010c3b687b90f6e1eec1288d58814f013c021803d048e1c7c1088144813b00f41238005029a0104088404f809e02741248292813b091c01e4083851a1812027c2a5054e00f417d804f0105021e0368af2810700f40258045008e0aac152829317da04ba027c1090349010e0218023054a013c05780a68087021c021843d007a020c12384970e61020e043809d010502ee18a83070a46149c24f404f887a010c0538087007a084401180a303d6121415282ab17da20c402582a705f6011405d82470b7a06fc22d804e8177008c0518313060e0a941538d13090a137418a830d04de178c267816515ee2d745b38191135a1ac2053c08700861cbc04ec10502bd0266392818b0ee50246393818b0ee9010e0218087887a00f40a282470815010e0a6802301460c5418380870252010c0488099094a36740f5815503760c54183814d094a008c05185e31b3a0bbc10d819e8133021c094821102bd024622d80868113008c0518585054a253c4a8857c810f053401e8023014616f402582a5054e010c041803f048e084426882fb0e4a1c8c17780450a161b9c0a0869f0cd2121401180bd0145020e01180a3062a0c1c152830d094a16140418d7f129e15f2041c023014616140cf4043829a010601e804b0fda092201ec0410046028c01e8043010617d42f980888107010415582a70106048409483bf0422020c020803d0f06008c05181ad007a1e0c041812900820aac1538121077e0a94083874703f21e1428580430f0e152402581b50046028c2de811b0a7e1a7c3348daf0ace039c1d54043807a010401180a30bc6176c2f08090807b010415582a701060484094803d0046028c02582a5055236241728043010e178c2ed85e10baa0efc1d581050a4e041c5f882411649021e01180a30082021c01f82a5054e00f417289710a82318c1698b24810f0a941538023007a0b944b880410556020c0908129007e028c1df80870afa0662043c2a5010604a415582a702420efc011803d05ca028c08d8ab0810700f4152800500120a9c04180871b120b9402880ab054a008c1538ab0810f010401180a30b7a0a9c38c8783035211843bf877d08a21fec6e887370f0e12ac2688257033220c43c28747117218dc35f40838082008c05185f5010e17cc0448023014601042f3803d06260c1c152800500120a9c6c482e500a20e5c6898b5c807b010401180a306260c1c152800500120a9c04c809d0ff600f42f385f50be602246c48051072e029a01ec099054a008c1538005001200f46c4805101562aca01ec041013a1fec2288099007a1214152802301062bd438c87830e6e11840c5877d0ec6066430480ba813b00f424282a50556026404e884d17da066401180a306260c1c053cd1316cd027604c8083008200f424284dd054a008c4ba82a7007e028c18a800500120c342fa80870be602242678d8900a2150c05381808133020c020803d090a137404e82a5004625d401f80a3062a0c4c155830d054e04a40908105077e179c2fa8087099e15042c58c62807b027401182a512ea0a9c5ad8041007e028c02582ab015e134424b857d16da112421f877f0f561ee46c4803d08c6144c2fa80870e3e1db404c80430df607f4328409d854a008c0418af5054e2d6c02080a30556027405784d116da112421f877f0e5a030438f8465031a1edc2fa876c81830a9c01182a516b60aac0518041013a02bc268844916da10fc3bf8d8b1b1225d401f857d0f720c1c18a84a70b7a012c02180c10f6e17d404387bb020e15240d340c1854e008c1528b5b0146010404e80af09a22db421f82ab0892012c3bf8d8900861bec4ba803f0afa1ee41838315094e16f428581410d3e19a401180a30afa1ee405ec5bd055212d42a38566813b020c0208485188e1372041c0230082028c0258005035e07ac0d840718e461cfc0c5877080831e0411d80e300821e0401180a300960c5418982a5000a002400582a70a6a15042a1839d070617742f48c631b12066c1f6856100a2020c05e811d00b6098c04e40418082008c05180c501c60304076854118c601c42d482770c0101c615582a7008203140718023014603b42a08c63009a) (ReplayFast.packedGroup 6 0x28ac03782df00ba0b1c21f82fb05622024403814d09b227e45f181b8816b336c0388cfd05be02d42c1832510ce13840aa407180e205d40bd80ed03162d0c06580968317353c5ba40ed82ea01c409580ec82f705d402e8a0082eb01c40c2803b05be022c0ba817b02de061e03789b11a9e34cc5d9814d1a5905ee66d807082eb0b7c038808b00ba119a038c07116522f74038805d13e901c602e807102ea2bdc0828a0082eb01c4242807480e30434071405d80da0b1c025896d058e01c402e8047811a2bdc1d98053008e012a0b7c2c70095017602e8169864a0b9408040719cb60176036804985ca012403884ab09ba003c19282c7009634c4035814d0606347a024c06d00920b1c046804b0766257c03882e500b9057e2098c1880bb0c94698814d076612ac00782c709c20c0c66180a300ba347a0aacda501df05342128b54809302dc038808d0092372c5944049801e12ac163832505ca34c40a6830309de005421f804b1a9a01f4035880719be01243e4407180da01c405b82c70692039e0468949009501c603880e716f6260c11f82c70166012a073c071021a33f4597407181de0554038808d01ce0d220aac2df064a0b1c6a6804b06ae0c7c04684131a8503be11f82c7009625640388b75001e0c94035801f19be02a409989b310ce30cc6d2814d00c610946738b4d01de387a0a4c31f196505161d784b4814f12d405341418d1e363a09dc01f001e3984006809318a904d603982fb100d008619d8020824711fc091412f846a10ca091c33b1b55048611380be81d311dc0744103858e040c046411d8822236208dc587079504662128c2e822730444f7411181ba0232052c0ad014a321a086cdcb0119042665a808c820f05ec06a8042820b0c941738100820732d40254101829e34c207fc41305d103ce25184a701df161427040ed9b1a2dd2074c3b70141039e23f8d6c81c701d45b940d3867602ea063c479014f056c48d409d875a02ea048c3ad06720282038c98116f501360958a2a8097012c02689d100da012c02689d100e226040488ab080e3012c549810f009a274456080a7013a2b0c1938070814f012c087804d13a22b1c038c86719362ac2025c0a70095008621880208097012c02680711396326c54b4021974a02ea002c0050041031600284408137001404d40c1800a332a05ec0051ca102ee0028c4e816300142a940a3800a2f42050c005063101ee0028102801b0014006404b809a012c03d8a4f00da273a03dc04b1cb62a44038c2e500f5012e0268071014201c4051806d009a012c26984731c722752038c071157212c4158407181460b9419280b10b1e02d40388a90816b02d40a682b0816b2f643368e30816301ec54b40a39542028c053cd8d0097013402540a385be01ec02940a180da276204ec005066d02661758d4c8123326c560407f88f210da026c07f009a363400d84ef155a0226244808c80ff01fc0488089009a02645488013123e0c9417386630d562f3c33581290cba014c6b582d30a020d9c63c808d075e0d6c6d940999cb62a6a048c089009a01fc5ee8cf515210226026897f152d01fe4bf804c80f7043c74b4071821e34c2026c04d006201c4549403d875600f41d4407180e6043c02b86170cda04b417883c51bb2307c0b283231cdd013e095804d954605b46c78a36809701b442e89da808f088c71f4045898e09e2021c06b10b101060878056807b149c63f402380ea2be200ec2e316020bb44f0400b8056357419a816501620b6a004c2f518cd0016002800902de00f40258315003a011c005401d8012008c05185d30bce066c05a80090a32022424a4005801214d401180a3062a0c4c00281c30a3e318c00e85db0ac20104113808c808305f4004401d800a070c00485350a3e318c026803d00120e4c1cc8313060e0f1c01182a516ea00f4004839307320aac153844906260c1c1e38023054a1ed421f8b5c801700a40a54005801600f41238e21007a002412380050bae044a005c009007a0e4c1cf812e801300f4021800b0012008c05180450bfa0a9c0208307062a007424f838d0a7237442d2839b068e04ba022c041003a008c05182ab054e134422440438082002c0048023014618143fd85fe8083002c0048043007a008c05185bd00960a9415387b70f721db428581ff05f614fc01880450d4e1bec3058555030e1c3416687988017022400e4009803a008c05182a7001217bc03f800b01a62fe4149400b8046028c00485ef00861ed2004c01d0046028c18a83070082178c252849f0012041432c40098082007401180a30bc6100429b803d00960aac002800900160a9c224848f0b4a07b40f281dd18c602ec3e6821e808300f402582a5054e076400e802301460aac1538041089213440cd40418082010c37d807b0ea10106153801d090a010c01180a30b7a0aac20084d108921edc3dc87bb0df6142c2a481410d3e19a42b3401d807a012c15582a5054e0bec0228041003a04245f6821e803b00f4123823d009e007429c807108a20c54632816880e3010c027803d048e008c15282a7003a0bec05182ab0892135404e80a100e202641fd407180e2013c01e824700460a94153801d05f6028c155844909aa027425587fb08a216f40e480910d7e1a8429f81ff07d1024601180a30b7a02443a1873504a2)))) (q (q (ReplayFast.packedGroup 6 0x150c616817d03020872022c605008a180a05fc02b02a901e6633837306da312c4c88335082e0a3406680790196044c58e80bf015a1312066cc6706da312c4c8802b1c82381c52581170895024e0498acf01262eac5cf815f031d00f621c8e41132200f2049c093019a04ac0a4818f02be2e243568a1c8293369c095c093025605040c7411792fa045a0a0c2f3002600ac633894902a904ae0668a170d5a2e02041c4150b0e020a066c96d012502fe0668221017d00f619a802b18ce312c1be837906fe10740a4803c812704ac0498073029e0cd4015806502ca0f144e9413788420b6a004c2f5004a0cd40048c4b06fa0dfc1b98e570c0a38744b0412b812605ec0a78cf713a5024e64d8aca80a3024c006402380a2008c095805100362c14009855f1629014602881370256006c0288175028201d419a8a03029e0f140b2819782262992028c19700a20d244a48a86817302e400641978256050400d814f0336065c179887702ae005a0cbc14f032e396417e810083370b741788c8d143d05060a08137028204ac00d8051054205d627e8b5e828325b4028413780ea2dda028cadd0256014427e8ab6812b13a40a0809480a304ac00d805100e604dc0a78197066a05d44eb4197941e0e2c5ca411f823e0af209bc33b02560144039801b026e05d60a7812d05e20f1468a8c1e826f1234507405199362b52016c02505f22d141b9836d06660b54016836106fe11f44b081371cbd00b617c833305aa00bc690830b00a204dc016414981620de42fd855902ea0282095c12b173a2e8c5d380170292057e2c381cc82932c340a78157129a1fc205dc08f017504ae03a8b6881e30bcc6334041808200d4566803501e2010467e8adf15322adc087832910cd03c60a4812b008200d44968017030a00ec0b080f0829300d4275414785da36ea095c03500822b52078c31f0b1e05246db84a101e2149c5994041808200d409585bd083204f467e8ad10b3e234c2dc8df913f6063a077ca9f0b66156c0504041806a03bc19383ff18460102077c03519fa051c0cb80ef02be2a72077c3ff19fa01b40af80ee82130cd4015859f064e0ffc08440ef864e276c176819d01de36ea0cbc03519fa2aec0afc59f064e0ffc025802b066a0d14084c66b02120f8c3338165087a323c1e882da828f0ffc01a85bd19fa10640a3859f11a639d460481970585051e01a8cfd15b100d601a810d002d00d60cd8147006a057c0c7419b828e0c7c03f844f028f00d40c78dcb14ed04ae227818e82130cd401583ff065e167c338866b07c619f4333843d193a0b6c1808108806b16f467e803501d733b454f8df9029500d60a3819f07fe167c0cd81a70b3e0ffc469812b006a006c4f840358b3e0ffc469883701d600d2095c12b1b81066e469832f00620bb41a088bf02560bea0a3c5bd19fa06a418f819b0b7237e40a380d5191e006c0b18b24833706a40cd819e835316f467e81a90b7237e406a8c8f0357006c5ae41a9833e0ffc2cf88d3003637045ae812b87c610f409541a580d606920d3c06b106d066e1ff819a834b16e46fc80d510b1067e0cf818f089e067c67e8ba0833f33f405a819e83430b7474a419f890a08fc00d896916760cd41dd831f169906761768c248337167c6224199913622f42e388be832f16e42d981db09e2304a0c8c36b0305063641288350b8a20da01cc33b007101fe0ac807e82a70cb40a941838672060a04dc0030135062e18f8c6e816702f4059412b866a04aa0c4c3290965061e62d8a588307035c664417b80962afa0bac5370ab6141c1a8834d074d026e1a9809a82df06240b788a3113905be45788ad0b7e22aa04dc09b06ed04f656d816b159501460ed81dd001e00945b88333027a0bdc68e805082d70ffc56a4169962a0ffc585402d805a34a40f940518666009409e800f00a22d1404d8e5e818715b410780c282ab02540064137866604dc0c1413d8a7604f209fc02b1bc504560ac811481870854061813e826f09b413484cc81872f04061413585e20bac504412b8056312c1c082da82370bac4ef411380563574681807282130d9c1f0410592c60192081c4fb00c5022e1b1862680e302ac6b8403382fe3a0433d401b80660b1c0258109003500ce0b7803300e2022c6a78d8d016a2d32045cd33011a2524026407180e200cc173801b064a0b1c5e78d310252053468d808d0096022c65a823f030e00ca045c103162d01c64bf803385ca00ca01ace8f011900ce019816f006a327a02ec411023500ce6cb8033006a015c026c14f00a500d616380e6806700cc1a4801b0066336402b403382de01744a982350037013417383251aaa05bc026803305ce006c01a812905b2041416380e700a500ce02682e7064a368c02b811301160d2402682e7064a0d0c0a6866f183a0134173801b0066027c01a812900e20b1c046804b0b36032c037800301ea0a3c5744113811604ac029408b811601c41638113011a057c025412b92fe0132089cab9016b2524046408b97ba013602e804d011602d4503812b1b3e23d447989ef01db0a240b6816b05b21a645f981370622339205acd8d0117013402e808b140a05a44ef408b99fa336c026805d140e23d44798071058e0b9421f8e97029a330c23c811313f22c9c2708e2b0269013616f805d016a01d40458d8d009a) (q (ReplayFast.packedGroup 6 0x400a813103e60a3c6a3809f0416314465c404d80de388a023c479014100860108cdb15ae006c65e8b8c80431534005c0510016277c009800b00a227944ef801b0abe2782005c05100422bdc023800b00560bc463b80571252185c193866d15f20214261400b804201440238af7127600ec57e8329021624a40a6800b15f602fc57c81091296160c208862b0315002e010805115fa042c0238af7090a13740058af90212008a005c96503460dbc02d800a80430144076804d18d6023c18d803b003624fc0108ca0811f0c6c015847f02fe255c069868500e6023c0218126809b03b402880f700362c2407183291252039c02640f79b4e03b2079c1591a2d03b602880ed01e62c541938c77125103ce028801b1606120c076c05100362c0c0768423162d03b60288b19065224a4026809712922a5a071ccf5160d033e00d89fc819b01bc0768c9e812b006c508408980362832028c05100360334044804b012a104c0884089997a022205fc31f066a02fa044c0891541033655a801b197a2d7205fc3ad01d2028423a840506de2c8469b8280817b09bc6ed40518076014405e80bf0095032600d8a72817f104c1ae816d10c632ea05ec01b131e2b0459a806f01d902de1948bb68017319c16e8ddd001502ce179811e80a3168c009802b02da192465e8051120102ae6768e050b0a0912054c0ad18bd026e009821918f20dec1604099808612e42a18dee8127056c0494049881e0122049c42117c203ca041c01b142501c619a802b06e60dbc081405d881a32aa01ac4a70b0a010a016c31b04a500164b68004801b139c61b4005987e024c035805d0106006c5af8095003e003c006809b020e255c0548035005a00fc0218cdf09ba10540998e5f00e2366c6198005177e1f3a041c06b003e255c01a802d0086020c26e4093812601ac02e8c3f00ea33f4195803508f2056468b81a10c49024e01a807519fa00b40218083831e01c618f8583082a00fc0b18c291b8e0ad41228ced07620ebc71285ff0a6a12d201ac2a1005a010c01a806b003601c459a407f829e0d2201ac02d006a16f4021c4e319fa138201ac02d007e02ac01a8b6f12ea105c035801f008500d615080348087003c0548cdf026630cc07b4035803e01ac01a800f19be04a40998e9505ba01ac00f80a919fa00b42708417015600fc5d08b81133610fc619833d1b6a03f421285ef02b2387a01ace7d005b00b405b802d008630fc01a407b87fe2eba016c96d005a006c4c08043054216f44b8806b187e02cc5af81a50cc100b60168413015601d4530806b1a7501260678b1c808b0a1c13e81f2808730fc01280b70542010c0228025003625ac6e58a748087009402280490b0a105c1468cfd0085012603f848500922cd2022c025008a26a44d58ba716de2e2467e8bad05c210fc007806b003e06940548cdf02522f8c099833d11c230cc212884700c6339c1ef807b0136232a03fc417063e160c65f807e808b105c67e818f051a1614021c5770c01008e0048023126900f61ab8098804b008c0048025161e006c5838da7126900960048b170047009401180430012012c54b8da7064e35a45484025808a0094004894b0126384c041803d00560df2049c045004a050400489a080f3293404b40458046010c0128009129601140af801b1605011600d83271ad22bca021c009152a0024012894b0086057c585404380ea2bd201ec305061e0ad2012c0530013008c004803d00ea00945be8ab916d60c9c1a48587082a0a3430080431b0234c40a682451cb233b2021c01b05422d82012c08d001201d4012803d029e024c55040258086008c1938025007a002402280bd029e01e205ec587082a0a343008e5919da055c1224079826a34c2022c08d008601d401e800912d6166c00383b3019238fc2b4841500360254065822d04521a142dd8b25066a321c1488c8b01f1010e03a803d00122dbc5598a61082a032c0c78e1301060e5c58e4025808601d40048079008a009204ace4112e1024e0ab8d8f0b56016c3f840258cc6003c491804b05ee00946338373012a003203cc07500122a84022c00900ea010c00d800f007a008c05e801f00d60a8405486dd12e22d9401c841516c62094006809b10360f540d083e48087002403a8023007a2dbc5598975082a01ac022805d01660bf45b6846d00d601745ad82a312ea02cc5b6801f0152003c4b98cdf087e04cc5f18c33119a010c423816507ae1992022c06b082a0a3407d80cb14c100f600480e3007a0114004807503550176007869a808b01d4022800905422ad2022c075004600f4004814f064e24a4500403d801200b603a8b66801300b40048093007a006c5cc805d069100f601680090126006c5c6402d9b4e00b40048ad6805b0dd40048bb515ae0bcc009803d061201e41a44009812602fc0258045012602fc011814f064e120433183fd193600b409e8ad900ae11b430d822b1862158c2458009023102fe4b6804581260114039804b05e620241798c8d05e22752022c093008a008c00d8327017e040416e8c8d172102fe009855f144a0c9c05f40458046024c02280cd191a0b741938100819b0c9c00d8a0d017f053c494404580260bcc01e83091896319c03c8044807b0bcc00982c1007a0afa022c37313220cd47208417017e044c0928283008a) (ReplayFast.packedGroup 6 0xf416e8d30807b00ac1998c4b0976340c4de4015800200340098015003300040058019005d0086000800b004200be000800d002600bc5018a070012002c0c28485002e00a2017c02f075a0cc4000800d0026281c004800b030a25940a78165139e035c6348188805f00040068013140100565018327007900360178013003600346c98015141a0c6c191809c805f369c00683270026168c50f400d8036004c0068a0d005e32d44df402f8026006c4e8800d85e6323402683fd002a0ccc17982d5005e0004005800900260614242802b0b46319c6258dc313aa2f2c1b9836d0b7a009401f84bb09720a0c0328c8f01ca30cc2a180990bfe0eac291800c802b0144000800b0036004c0c28009090a014c02a8057002a283a02bcda1141901561798c8d0b460004005800900a2004c0c28485179616f401440538036004c4e880010016061403980131aba02cc4ea40518026013419483271c76168c514404d800200f60058481001100ce1fb83f5076a00ca00ac3ff0051004e00480010016061400d8013007a36240a7812d12520f1460f8323064e059400a810516bd00f600480010016053c0098185066a24a41e2832702ca25940cb4033876e026a009c0130002002c00d8009030a04b4178814f12520f1460f8323064e059400a806900ca01cc06b8d0314e1004e19a82f10002002c0968009030a12142d182f318ce312c1b980331b8600bc0098991007a359421084c7004a21440618c2d033100f6000800b030a0bcc6338013066a00ac08981548067137427f802510a216f42b68bc10b72083c10b81988043061453d4019830a120a00bc32902120152004c0090032005c04a40198002002c004801705e2039c17e803c802f005c67a8001003600240738b24802f002400d80e7166900260008009047e005c50280130abe08fc0048a21002f0cd40158017009a10b200bc3351c82000400581851402005c6df80a2801300040058185066a00ac004895702fe1a1403981130856372406a80d11cb230dc0918033177e08bc59f8447008631ec27c40098032369c000800b0042061426e8053016e002403d83450cda185c02b805100fd014e2d1801880a3043c4a48a8080330084000800b030a0cd400c817f0226299a00cc0210002002c19a82f1030a2dec00c810b00a239c44b284211ada299a028c0af030a014a010c423004101366cd801301720822010c23f00a2000402d8cfd066a00ac6ae8d35014605dc1d9802100fa0b6c026807080a3000402d80010016061419a807319fa0144227807d09c204fc709405b9652372c04b405396ee0424004403d80fe34c200cc9dd13d22dea000c00115e20062000ccfd000200f4041803d00a6016c2c782ff00f1016e00d803d000227c201ec00119fa00f404289da807b000467e80850112016c2c78c2914520c9c01e8c58811333f40008a23010b014c02d858f19fa01e416e8c4b00fb056c28280c680f335441af89e880b70144029c10d000227d2028c3350043366c66180a304c633e200bc47901e5000600b800100360bb467e802100a2014c59d80c7018210941958dba80a705340c28329028e109423c8d1680a3005c67e8051065605e2028c0c10043005c010403782b2366c6618d05022a184413189668043006c0868b34802f00dc0008485047e33f47208335004202fc00b8327021e053418f82ed08260d0c6a6866d06ae2f645a38a0b1a860c5c5e64017802e031c05182d30289008601b8001090a08fc7208cfd017e0bb460b8357030a0ab40bc811d00f2008201bc051006e33f46e58a8280a30bb40008d510cde30741948d4d00fa321201bc00119fa00dc55682ed021e27a201bc00119fa00dc5a6802b066a0bb46a886710cde30ec60e8017021225ac20b808d0196340c0b2812d190a02f40c94037800206144b280d702ca24741b7805103060edc669814d07890066005800100a6006466d846913b10066042805b00a600040058089006e104c14482ad19fa05842c78c290032306472280ab1b120bec5fd816f139100de00d80371421021665e805280b7016c00089cc80b7327c029c0011396002c03a805b0002002c156811b000233f44f58329001602144f3809f12960ffc61289791a9a0534212835700a5021618f83ad0812024a02dc00113c900a626e8024800300040058075000233f402d80850052002c176808f013f2e5c08e40539166014a049cb47198d016e060802880a30ce4015836f026e323a014c001152e0004014894b00a205a400582ed162a0c9c1a0866d0caa0acc02d808f92960ab467e807989c2010202dc427162d0146000801b16062474524402980160004028805b011e1614146841719fa006c5818b19066a329421281630156389404b80790bfe30e408980291c99023e0008052810b0ca41938b1e80b7006c028800101ae103c02d8b03067233f44b28cab1ce20c24049405b881e035c00d805100022c0c1b7891d195612f41db815919a5014600080750015000666d800080430ca41938bb88003002c010800100a2012c2a6801b1326104c06e80c880a3153465e8add08520c9c1768b591a9a04241ab8ae30d260d22026c3351c8203fa000c021001600ec0a88001009a1224275404d809605b43248143167220f2000c3ad00de035c204846f009a34e406f817102e6))) (q (ReplayFast.packedGroup 6 0x27404c402186ba329c06282188037001c002801100a200640e1809b013e014c2cf835d119202044454019800a005402480050022001c2de8027080a0eb400a833900020c6c0188c8d007600641c3818c8023006c002805100aa0c6c00385bd08fe0244008401b802a001c2de801180860042003c007003600dc65a80208037001400d80150046001c18d802d0037001c0008005011e00c400e801b02f5001e002805100020024002802f004a0c1402a8029029e166c0038d0302ca00d2012c05700aa0054002802d0045006e0028d5d0b460bcc15e80251c4e312a008c67b09da3152000c00500a2006c18d801106ba000415f4005809600142088042800b00f401f802b000900fe04a803c805733f4007802b013100f602783af0762012c01f803d014e013c1d983b10191013e18f80a30b1e0f32025c44f014501260288054806300c4027400185f20002002c005000100460088000808f01ac000401f803e000201ec30b01d900ee19c80a0806b0f140044019803203ba016c33b017500ae3078008803b1ab4004401b80b20152009c0cb017d002601e808d0012014401584131832028a004c00901e6012a004c02b090a006c0238015005a0024011809d002600f46d38048803701240158035007600f400d831b0676166c1d980d10116033c0018077058a0f3c23d801c80b7014407c402980a201a2011c02300510026011800880b3008c066402580460092028c02300e9013e01180728097008c04440438046010a024c023010d011e0118084807b008c0414035804601fa016c023009500ae011803c8037008c00d40138046004a013c4db0047008c05980c7004e36340274027804e336c0474027812a01b4000818501a60154078836d02da061a00ec3c30039008e24480a2801b009c06d80628017053c0b34001801a002c000807500e20c6c011802b1a86075a015c02b0019008e0058001001a01d4011400b801a05b4005806103ad00ae209800a80470d7403840018016028c006831f016e000407280e6803b02c45e94015802a368400a80f7187e00340268d2b0b46020c30780168033037403340158032005407b80d7003a00ac31785b5076e017200ec02d01c2008c07b8c3f075a102461a83671a560214009808700ea007402340238046379c004402d802a03dc00c8d23006a00b2023c31f017a38da01ac409075a061400c859d01ee030403a806500a201a4196846d029e32a4115861b0ac619f40518947192500b60c2813900b50066206834f0119005600a80fb06fe023402480a2802b03ec06b840f1d1603dc61f8339006a33c4061836f1a561374016800d004600542ce85a718f20fe41c380190112024c05c4019808e0064009846d029e0654115826f1829011e07186ad0109008e0e38022805b00d401680a2806b34ac01a807501f100d601a80d7081e3a2c613802719861a3c02c80a8806b34e403780f900ea34dc03d80d7081e3a2c01a83390612036407d837106de30fc74880a50d1e150c06a40359a7201bc07c80750186035c2078e8b067203a40238479006a032207dc40f067235dc046403582c612d401a40e19a56020a033c5b501c2019a054c1df03ba02a2002c06d000901060208cdb008503a619c80e880cf09ac0334035806a128a045c08b063611ec067405f8ad2088c2d58c710296017c067400f9c82003a07cc02f00aa252405140f79cb2028a079ccdb025e021a06fc0df010601b400640df801a061400280328143037c05040ed862e11d423b8491169d039e209835881cb140c279842f04c9038e236815281bf0a041f880dd876e156405040938c1e024a04ec46d0379013e027809c81ab0bec1d540d3867e00f2004c005001103462b4831b1a86033c23d808a819f0ecc05040cd800a01c2064c15913ed031e0ae80cc81870ed40c840bf877a048205ecb470cbd011e1dc80468003000447c40b980022ea205bc00111f502ce0008910815f00044d140ab8002266a051c001031d027e000899c813b0004568409b8002269204cc001134d025e000899e812b0004493409380022e12047c001159d02260008b0e810f000457a408580022c42041c001161501fe000894280fb00045cf407b8002266203cc001173901c600089fe80d300045b5406580022d6a02dc00116cd015e0008b6e80ab00045594053800225ca028c00116d901360008ba080970004586403d80022a5201bc00115a500ce0008aca805f000453040238002243a010c00114f9006e0008a46803300045c3401780022e02009c0011601003e000898c801b000450b400b8002274a004c9e30003000400682f71c82319c62583730002003c0048cfd19862f8401b4009801600240098001030a001400c8017157500660008013030a00140258d250275005e004800100260614002804b1a4a2adc255801709ba008a009c0090002004c17b806d1d2a2a42009c01b0012021c000400b93020002004c00100260014004813b000234940008013001500563ec803280273634004c00119360024006c00100da002e002804a80130034005800915ad0036679800080170dd40004009801200040368a96801300245d88009090a061426e802502d61202004cd2500030004009800d019e00bc0008013001a00240058185090a053c010801914060c9c00a83ff004a) (q (ReplayFast.packedGroup 3 0x5c00e801f008e018a004cc8f18a6059401a80468007000c002801500460434051400781960232002c0010065000e00180b50145000e001800101bd000e01880010066000c2de8015014608d40204003800216f40518003004e0134046862d006601e4009859f0b6620da001c001014602ac03d833b0b6202340068033008a00e406580ad01e9000600280010636016a000c0a3000a0004209804906ba004404683b3079e00246f2858d000601dc162805f084a02bc00580988003006400880070b7a03ac0078001000a004400385bd004e315c00d83af0041003e002805a8003001400c8011000e0004057800f012e) (ReplayFast.packedGroup 0 0x20014001833b19fa31dc03e80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23705 : (runProg 6 (evenMask 217) (s23705,get4 s23705 0) p23705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h14 h38 h52 h56 h71 h74 h82 h85 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u78 := (R u14 Z671 14)
  have u13 := (R u14 (R u10 (R u6 Z676 6) 10) 14)
  have u16 := (R u14 (R u10 (R u6 Z682 6) 10) 14)
  have u30 := (R u14 (R u10 (R u6 Z688 6) 10) 14)
  have u46 := (R u14 (R u10 (R u6 Z689 6) 10) 14)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s23705 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4847 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1402 27),(R Z6842 u46 46),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3314⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z5507,(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,⟨Z1640,(R (R Z7385 u13 13) u46 46),Z1640,Z1640⟩,(R u101 (R u85 Z2745 85) 101),Z3760⟩,⟨⟨(R u82 Z920 82),(R (R Z6234 u13 13) u16 16),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1885 37),(R Z7652 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2941 121),Z4116⟩,⟨⟨(R u71 Z1193 71),Z6558,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2254 108),(R (R Z7770 u46 46) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3197,(R Z4576 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4882 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1476,(R Z6871 u46 46),Z1476,Z1476⟩,(R u121 Z2525 121),Z3437⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5734 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7434 u16 16) u30 30),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2801,Z3860⟩,⟨⟨(R u91 Z971 91),(R (R Z6308 u16 16) u30 30),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7685,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u121 Z2977 121),(R Z4300 u56 56)⟩,⟨⟨Z1235,(R Z6618 u104 104),Z1235,Z1235⟩,⟨(R u108 Z2270 108),(R (R Z7806 u46 46) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3233,Z4656⟩⟩,⟨⟨⟨Z183,Z5199,Z183,Z183⟩,⟨Z1548,(R (R Z7305 u13 13) u16 16),Z1548,Z1548⟩,Z2632,Z3591⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5787,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1761,(R (R Z7455 u16 16) u46 46),Z1761,Z1761⟩,Z2842,Z3886⟩,⟨⟨(R u85 Z1070 85),(R Z6462 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7707 u30 30) u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u108 Z3090 108),Z4416⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6771 u13 13) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2367,Z3267,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z5405,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1586 91),(R (R Z7354 u13 13) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2662 52),Z3645⟩,⟨⟨(R u71 Z770 71),(R Z5865 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u52 Z1821 52),(R Z7486 u16 16),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z2910 u104 104) u116 116),(R Z4040 u8 8)⟩,⟨⟨Z1136,(R Z6515 u30 30),Z1136,Z1136⟩,⟨(R u108 Z2157 108),Z7738,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3155,Z4504⟩,⟨⟨(R u91 Z1382 91),Z6820,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2403,Z3298,(R (R Z4795 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4864 u8 8) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1422 91),Z6847,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2465,Z3326⟩,⟨⟨(R u27 Z531 27),Z5616,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1646,(R Z7390 u13 13),Z1646,Z1646⟩,(R (R Z2774 u38 38) u56 56),Z3799⟩,⟨⟨(R u82 Z927 82),(R (R Z6252 u13 13) u30 30),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1891 101),Z7658,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2946,Z4224⟩,⟨⟨Z1203,Z6568,Z1203,Z1203⟩,⟨(R u108 Z2258 108),(R Z7775 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3201,Z4596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4887 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1487 85),Z6876,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2555 52),Z3512⟩,⟨⟨Z608,Z5767,Z608,Z608⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7439 u16 16) u30 30),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2805,Z3864⟩,⟨⟨Z989,(R (R Z6326 u16 16) u46 46),Z989,Z989⟩,⟨(R u37 Z1961 37),(R (R Z7691 u30 30) u46 46),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2981 121),Z4332⟩,⟨⟨Z1240,(R Z6626 u104 104),Z1240,Z1240⟩,⟨(R u108 Z2274 108),(R Z7815 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3241,Z4672⟩⟩,⟨⟨⟨Z187,Z5354,Z187,Z187⟩,⟨(R Z1552 u78 78),(R (R Z7337 u13 13) u46 46),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R Z2641 u116 116),Z3613⟩,⟨⟨Z751,(R Z5813 u56 56),Z751,Z751⟩,⟨Z1773,(R Z7460 u16 16),Z1773,Z1773⟩,Z2853,(R Z3996 u8 8)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6488,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u57 Z2067 57),(R (R Z7718 u30 30) u46 46),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57),Z4436⟩,⟨⟨Z1307,(R Z6778 u13 13),Z1307,Z1307⟩,(R Z2377 u78 78),Z3274,(R Z4746 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5413 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1596 91),(R Z7360 u13 13),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u52 Z2670 52) u56 56),Z3668⟩,⟨⟨Z811,(R Z5966 u13 13),Z811,Z811⟩,⟨(R u52 Z1828 52),(R (R Z7635 u30 30) u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2918 57),Z4068⟩,⟨⟨(R u85 Z1175 85),(R Z6528 u30 30),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2193 u44 44),(R Z7743 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3181 u30 30) u46 46),Z4528⟩,⟨⟨(R u91 Z1388 91),Z6826,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2418,Z3302,(R Z4803 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4869 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1426 91),Z6853,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2473 108),Z3352⟩,⟨⟨(R u91 Z548 91),(R Z5676 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1651,(R Z7424 u16 16),Z1651,Z1651⟩,Z2781,Z3817⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z6264 u13 13) u104 104),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u101 Z1896 101),(R Z7665 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2950 57),Z4252⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z6590,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z7786 u46 46),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3205,Z4612⟩⟩,⟨⟨⟨Z141,(R Z4892 u8 8),Z141,Z141⟩,⟨Z1527,(R (R Z7295 u13 13) u16 16),Z1527,Z1527⟩,(R u82 Z2577 82),Z3564⟩,⟨⟨(R Z612 u74 74),Z5774,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z7444 u16 16),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R Z2829 u56 56),Z3874⟩,⟨⟨(R u82 Z1016 82),(R Z6340 u16 16),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1995 101),(R Z7696 u30 30),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4360⟩,⟨⟨Z1244,(R Z6664 u46 46),Z1244,Z1244⟩,⟨(R u101 Z2310 101),(R Z7835 u46 46),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3257,Z4688⟩⟩,⟨⟨⟨Z191,(R Z5378 u56 56),Z191,Z191⟩,⟨(R u27 Z1560 27),(R (R Z7343 u13 13) u30 30),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2646,Z3619⟩,⟨⟨(R u71 Z755 71),(R Z5848 u56 56),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1799,(R (R Z7466 u16 16) u104 104),Z1799,Z1799⟩,Z2887,(R Z4012 u8 8)⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z6496 u30 30),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u121 Z2102 121),(R Z7724 u30 30),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3132 121),Z4452⟩,⟨⟨(R Z1356 u74 74),(R Z6784 u16 16),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R Z2381 u78 78),Z3283,(R Z4777 u8 8)⟩⟩,⟨⟨⟨Z396,(R Z5450 u56 56),Z396,Z396⟩,⟨(R Z1628 u30 30),(R Z7365 u13 13),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u37 Z2714 37),Z3694⟩,⟨⟨Z822,Z5982,Z822,Z822⟩,⟨(R u52 Z1837 52),(R Z7642 u30 30),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2931 121),Z4084⟩,⟨⟨(R u71 Z1180 71),Z6536,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 Z2203 108),(R Z7754 u46 46),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3186,Z4544⟩,⟨⟨(R u91 Z1392 91),(R Z6830 u30 30),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2429,Z3306,(R (R Z4809 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4876 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1430 91),(R Z6860 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2485 u104 104),Z3375⟩,⟨⟨(R u91 Z557 91),(R Z5703 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1655,(R Z7429 u16 16),Z1655,Z1655⟩,Z2794,Z3835⟩,⟨⟨(R u27 Z941 27),(R Z6284 u13 13),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7676 u46 46),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2973 121),Z4276⟩,⟨⟨Z1231,(R (R Z6606 u46 46) u104 104),Z1231,Z1231⟩,⟨(R u108 Z2266 108),Z7795,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3209,Z4632⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z4901 u8 8),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1537,(R (R (R Z7299 u13 13) u16 16) u104 104),Z1537,Z1537⟩,(R u82 Z2587 82),Z3574⟩,⟨⟨Z663,Z5780,Z663,Z663⟩,⟨Z1755,(R Z7450 u16 16),Z1755,Z1755⟩,Z2837,Z3880⟩,⟨⟨(R u82 Z1027 82),Z6454,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7702 u30 30),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4396⟩,⟨⟨Z1248,(R Z6767 u13 13),Z1248,Z1248⟩,⟨(R u101 Z2317 101),Z7848,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3262,Z4704⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5401,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1572 27),(R (R Z7350 u13 13) u30 30),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2655 52),Z3639⟩,⟨⟨Z760,(R Z5853 u56 56),Z760,Z760⟩,⟨Z1814,(R (R Z7477 u16 16) u46 46),Z1814,Z1814⟩,(R (R Z2906 u104 104) u116 116),(R Z4028 u8 8)⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R (R Z6504 u30 30) u104 104),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u108 Z2144 108),(R Z7732 u30 30),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3142 121),Z4468⟩,⟨⟨(R u91 Z1378 91),(R Z6790 u16 16),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2388,Z3294,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5472,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1632 u16 16) u30 30),(R (R Z7374 u13 13) u104 104),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,(R u101 (R u85 Z2736 85) 101),Z3719⟩,⟨⟨(R Z826 u78 78),(R Z5998 u104 104),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u108 Z1859 108),Z7647,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2935 121),Z4100⟩,⟨⟨(R u85 Z1187 85),Z6549,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2250 108),Z7761,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3193,Z4560⟩,⟨⟨(R u27 Z1398 27),(R Z6836 u30 30),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2433,Z3310,(R Z4842 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4848 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1403 27),Z6843,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R (R Z2461 u16 16) u44 44) u46 46),Z3315⟩,⟨⟨(R u27 Z518 27),(R Z5528 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1642,(R (R Z7386 u13 13) u46 46),Z1642,Z1642⟩,(R u101 (R u85 Z2746 85) 101),Z3762⟩,⟨⟨(R u82 Z921 82),(R (R Z6236 u13 13) u16 16),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7654 u46 46),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2942 121),Z4120⟩,⟨⟨(R u71 Z1194 71),Z6560,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2255 108),(R Z7771 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3198,Z4580⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4883 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1481 85),(R Z6872 u46 46),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2537 u81 81),Z3462⟩,⟨⟨Z596,Z5736,Z596,Z596⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7435 u16 16) u30 30),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2802,Z3861⟩,⟨⟨(R u91 Z979 91),(R Z6312 u16 16),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1958,Z7687,Z1958,Z1958⟩,(R u121 Z2978 121),Z4304⟩,⟨⟨Z1236,(R Z6620 u104 104),Z1236,Z1236⟩,⟨(R u108 Z2271 108),(R Z7809 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3234,(R Z4660 u56 56)⟩⟩,⟨⟨⟨Z184,Z5276,Z184,Z184⟩,⟨(R Z1549 u78 78),(R (R Z7332 u13 13) u30 30),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2633,Z3593⟩,⟨⟨(R Z670 u69 69),Z5788,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1762,(R Z7456 u16 16),Z1762,Z1762⟩,Z2843,(R Z3976 u8 8)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6464 u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7709 u30 30) u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u108 Z3097 108),Z4420⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6773 u13 13) u46 46),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2369,Z3268,Z4724⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z5408 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1590 91),(R (R Z7356 u13 13) u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2663 52),Z3649⟩,⟨⟨Z773,(R Z5869 u56 56),Z773,Z773⟩,⟨Z1822,(R Z7487 u16 16),Z1822,Z1822⟩,(R (R Z2911 u104 104) u116 116),(R Z4044 u8 8)⟩,⟨⟨(R u82 Z1139 82),(R Z6516 u30 30),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2160,Z7739,Z2160,Z2160⟩,Z3158,Z4516⟩,⟨⟨(R u91 Z1383 91),(R Z6821 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2406,Z3299,(R Z4796 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4865 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1423 91),(R Z6848 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2467 108),Z3337⟩,⟨⟨(R u91 Z541 91),(R Z5649 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1647,(R Z7395 u13 13),Z1647,Z1647⟩,(R (R Z2776 u38 38) u56 56),Z3811⟩,⟨⟨(R u82 Z929 82),(R Z6254 u13 13),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1892 101),(R (R Z7661 u46 46) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2947 57),Z4228⟩,⟨⟨Z1206,(R Z6570 u104 104),Z1206,Z1206⟩,⟨(R u108 Z2259 108),(R Z7782 u46 46),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3202,Z4600⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4888 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1488 85),Z6881,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R Z2566 u18 18),Z3538⟩,⟨⟨(R u108 Z609 108),Z5771,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7441 u16 16) u30 30),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806,Z3866⟩,⟨⟨(R u52 Z999 52),(R (R Z6328 u16 16) u46 46),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1969 37),(R Z7692 u30 30),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2982 121),Z4348⟩,⟨⟨Z1241,(R Z6628 u104 104),Z1241,Z1241⟩,⟨(R u108 Z2275 108),(R Z7816 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3245,Z4676⟩⟩,⟨⟨⟨Z188,(R Z5359 u56 56),Z188,Z188⟩,⟨(R u27 Z1554 27),(R Z7340 u13 13),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2642 u116 116),Z3614⟩,⟨⟨(R u71 Z752 71),(R Z5828 u56 56),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1786,(R (R (R Z7462 u16 16) u46 46) u104 104),Z1786,Z1786⟩,Z2855,(R Z4000 u8 8)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6490,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u121 Z2093 121),(R (R Z7720 u30 30) u46 46),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57),Z4440⟩,⟨⟨(R (R Z1329 u18 18) u30 30),(R Z6781 u16 16),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,(R Z2378 u78 78),Z3276,(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u71 Z384 71),(R Z5414 u56 56),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u91 Z1597 91),(R Z7361 u13 13),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,Z3689⟩,⟨⟨Z812,(R Z5968 u13 13),Z812,Z812⟩,⟨(R u52 Z1830 52),(R (R Z7637 u30 30) u46 46),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z2924 57),Z4072⟩,⟨⟨(R u85 Z1176 85),(R Z6530 u30 30),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2197 108),(R Z7745 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3182 u30 30) u46 46),Z4532⟩,⟨⟨(R u91 Z1389 91),Z6827,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2424,Z3303,(R Z4805 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4870 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z1427 91),Z6854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2474 108),Z3353⟩,⟨⟨(R u91 Z550 91),Z5677,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1652,(R Z7425 u16 16),Z1652,Z1652⟩,Z2790,Z3820⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R (R Z6270 u13 13) u46 46),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u101 Z1898 101),(R Z7666 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57),Z4256⟩,⟨⟨(R (R Z1226 u8 8) u56 56),Z6592,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),Z7788,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3206,Z4616⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z4894 u8 8) u56 56),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1528,(R (R (R Z7296 u13 13) u16 16) u30 30),Z1528,Z1528⟩,Z2584,Z3566⟩,⟨⟨Z656,(R Z5775 u56 56),Z656,Z656⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z7445 u16 16) u104 104),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R Z2830 u56 56),Z3875⟩,⟨⟨(R u82 Z1018 82),(R Z6348 u16 16),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1996 101),(R (R Z7697 u30 30) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4372⟩,⟨⟨Z1245,(R Z6668 u46 46),Z1245,Z1245⟩,⟨(R u101 Z2311 101),(R Z7840 u46 46),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3258,Z4692⟩⟩,⟨⟨⟨Z192,Z5379,Z192,Z192⟩,⟨(R u27 Z1565 27),(R (R Z7344 u13 13) u30 30),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2649 52),Z3620⟩,⟨⟨Z757,(R Z5849 u56 56),Z757,Z757⟩,⟨Z1800,(R (R Z7467 u16 16) u104 104),Z1800,Z1800⟩,Z2889,(R Z4016 u8 8)⟩,⟨⟨(R u85 Z1123 85),(R Z6498 u30 30),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u121 Z2106 121),(R Z7725 u30 30),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3136 121),(R Z4456 u56 56)⟩,⟨⟨(R u27 Z1363 27),(R (R Z6785 u16 16) u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2382,Z3291,(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z5453,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z7367 u13 13),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,(R u101 Z2729 101),Z3696⟩,⟨⟨Z823,Z5990,Z823,Z823⟩,⟨(R u108 Z1846 108),Z7643,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2932 121),Z4088⟩,⟨⟨(R u71 Z1182 71),(R Z6538 u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2205 108),(R Z7756 u46 46),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3187,Z4548⟩,⟨⟨(R u91 Z1393 91),(R (R Z6831 u30 30) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2430,Z3307,(R Z4810 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4879 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6861 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u57 Z2490 57),Z3378⟩,⟨⟨(R u91 Z558 91),(R Z5713 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1656,(R Z7431 u16 16),Z1656,Z1656⟩,Z2795,Z3854⟩,⟨⟨(R u27 Z954 27),(R Z6286 u13 13),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1936 101),(R Z7677 u46 46),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2974 121),Z4280⟩,⟨⟨Z1232,(R (R Z6608 u46 46) u104 104),Z1232,Z1232⟩,⟨(R u108 Z2267 108),Z7796,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3210,Z4640⟩⟩,⟨⟨⟨Z172,(R Z4902 u8 8),Z172,Z172⟩,⟨Z1539,(R (R (R Z7301 u13 13) u16 16) u46 46),Z1539,Z1539⟩,(R Z2588 u116 116),Z3575⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5782,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1756,(R Z7451 u16 16),Z1756,Z1756⟩,Z2839,Z3881⟩,⟨⟨(R u82 Z1029 82),Z6456,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7703 u30 30),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4404⟩,⟨⟨Z1250,(R (R Z6768 u13 13) u30 30),Z1250,Z1250⟩,(R u101 Z2320 101),Z3263,Z4708⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5402,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1580 91),(R (R Z7351 u13 13) u30 30),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2656 52),Z3641⟩,⟨⟨(R u71 Z761 71),Z5854,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1817,(R (R Z7478 u16 16) u46 46),Z1817,Z1817⟩,(R Z2907 u116 116),(R Z4032 u8 8)⟩,⟨⟨(R u85 Z1130 85),(R (R Z6512 u30 30) u46 46),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2148,(R Z7733 u104 104),Z2148,Z2148⟩,(R u121 Z3143 121),Z4476⟩,⟨⟨(R u91 Z1379 91),(R Z6791 u16 16),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2389,Z3295,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u14 (R u10 Z471 10) 14),(R Z5477 u56 56),(R u14 (R u10 Z471 10) 14),(R u14 (R u10 Z471 10) 14)⟩,⟨Z1634,(R (R Z7375 u13 13) u104 104),Z1634,Z1634⟩,(R u101 Z2738 101),Z3750⟩,⟨⟨(R Z827 u78 78),(R Z6000 u104 104),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7649,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2936 121),Z4104⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),Z6550,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z2251 108),Z7766,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3194,Z4564⟩,⟨⟨(R u27 Z1399 27),(R Z6838 u30 30),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2434,Z3311,(R Z4843 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4861 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1404 27),Z6845,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2462 108),Z3316⟩,⟨⟨(R u27 Z520 27),Z5545,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1643,(R (R Z7387 u13 13) u46 46),Z1643,Z1643⟩,Z2753,Z3763⟩,⟨⟨(R u82 Z922 82),(R Z6248 u13 13),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1889 101),Z7655,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2943 121),Z4204⟩,⟨⟨Z1201,Z6564,Z1201,Z1201⟩,⟨(R u108 Z2256 108),(R Z7773 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3199,Z4584⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4885 u8 8) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1482 85),(R Z6873 u46 46),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2541,Z3463⟩,⟨⟨(R u108 Z598 108),Z5737,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z7436 u16 16) u30 30) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2803,Z3862⟩,⟨⟨(R u91 Z980 91),(R Z6316 u16 16),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R Z7688 u30 30),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2979 121),Z4308⟩,⟨⟨Z1237,(R Z6622 u104 104),Z1237,Z1237⟩,⟨(R u108 Z2272 108),(R Z7810 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3239,Z4664⟩⟩,⟨⟨⟨Z185,Z5282,Z185,Z185⟩,⟨(R Z1550 u78 78),(R Z7333 u13 13),(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2636,Z3595⟩,⟨⟨Z724,(R Z5811 u56 56),Z724,Z724⟩,⟨Z1763,(R Z7458 u16 16),Z1763,Z1763⟩,Z2845,(R Z3984 u8 8)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6472 u46 46),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7710 u30 30) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R Z3100 u116 116),Z4428⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6774 u13 13),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2372,Z3270,Z4728⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z5409,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1591 91),(R Z7357 u13 13),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2667 52),Z3661⟩,⟨⟨Z808,(R Z5870 u56 56),Z808,Z808⟩,⟨(R u52 Z1824 52),(R Z7633 u30 30),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2915 57),(R Z4048 u8 8)⟩,⟨⟨Z1148,(R Z6522 u30 30),Z1148,Z1148⟩,⟨(R Z2168 u74 74),Z7740,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R Z3179 u46 46),Z4520⟩,⟨⟨(R u91 Z1384 91),(R Z6823 u46 46),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2407,Z3300,(R Z4797 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4866 u8 8),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z1424 91),(R Z6850 u46 46),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2468 108),Z3339⟩,⟨⟨(R u91 Z544 91),Z5671,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1648,(R Z7397 u13 13),Z1648,Z1648⟩,(R (R Z2777 u38 38) u56 56),Z3813⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z6256 u13 13),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 Z1894 101),(R Z7662 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57),Z4236⟩,⟨⟨Z1212,(R Z6572 u104 104),Z1212,Z1212⟩,⟨(R u108 Z2260 108),(R Z7784 u46 46),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3203,Z4604⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4890 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1493 85),Z6882,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2573,Z3546⟩,⟨⟨(R u108 Z610 108),Z5772,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1712,(R (R Z7442 u16 16) u30 30),Z1712,Z1712⟩,Z2824,Z3868⟩,⟨⟨(R u52 Z1008 52),(R Z6332 u16 16),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1970 37),(R Z7694 u30 30),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2998,Z4352⟩,⟨⟨Z1242,(R Z6654 u46 46),Z1242,Z1242⟩,⟨(R u101 Z2304 101),(R Z7817 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3246,(R Z4680 u56 56)⟩⟩,⟨⟨⟨Z189,Z5376,Z189,Z189⟩,⟨(R u27 Z1558 27),(R Z7341 u13 13),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2644 u116 116),Z3615⟩,⟨⟨Z753,(R Z5843 u56 56),Z753,Z753⟩,⟨Z1787,(R (R Z7463 u16 16) u104 104),Z1787,Z1787⟩,Z2856,(R Z4004 u8 8)⟩,⟨⟨Z1095,Z6492,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R (R Z7721 u30 30) u46 46),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3117 57),Z4444⟩,⟨⟨(R u82 Z1344 82),(R (R Z6782 u16 16) u30 30),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R Z2379 u78 78),Z3277,(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z5415,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1598 91),(R (R Z7362 u13 13) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2703 37),Z3690⟩,⟨⟨Z813,(R Z5970 u16 16),Z813,Z813⟩,⟨Z1831,(R Z7638 u30 30),Z1831,Z1831⟩,(R u57 Z2929 57),Z4076⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),(R Z6532 u30 30),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u108 Z2198 108),(R Z7746 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R Z3183 u30 30) u46 46),Z4536⟩,⟨⟨(R u91 Z1390 91),Z6828,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2427,Z3304,(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4873 u8 8),Z88,Z88⟩,⟨(R u91 Z1428 91),Z6855,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2477,Z3359⟩,⟨⟨(R u91 Z554 91),(R Z5698 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1653,(R (R Z7426 u16 16) u104 104),Z1653,Z1653⟩,Z2791,Z3824⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R (R Z6272 u13 13) u46 46),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u101 Z1899 101),(R Z7673 u46 46),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57),Z4264⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z6594,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2264 108),Z7789,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3207,Z4620⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R (R Z4898 u8 8) u56 56),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1530,(R (R Z7297 u13 13) u16 16),Z1530,Z1530⟩,(R u82 Z2585 82),Z3570⟩,⟨⟨Z657,Z5776,Z657,Z657⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z7447 u16 16) u46 46),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R Z2831 u56 56),Z3876⟩,⟨⟨Z1021,(R Z6450 u30 30),Z1021,Z1021⟩,⟨(R u101 (R u71 Z1997 71) 101),(R (R Z7699 u30 30) u46 46),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4380⟩,⟨⟨Z1246,(R Z6672 u46 46),Z1246,Z1246⟩,⟨(R u101 Z2313 101),(R Z7841 u46 46),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3259,(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z193,Z5381,Z193,Z193⟩,⟨(R u27 Z1566 27),(R (R (R Z7345 u13 13) u30 30) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2650 52),Z3633⟩,⟨⟨(R u71 Z758 71),Z5851,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1812,(R (R Z7474 u16 16) u46 46),Z1812,Z1812⟩,Z2894,(R Z4020 u8 8)⟩,⟨⟨(R u85 Z1125 85),(R Z6500 u30 30),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2112,(R Z7726 u30 30),Z2112,Z2112⟩,(R u121 Z3137 121),Z4460⟩,⟨⟨(R u27 Z1372 27),(R (R Z6787 u16 16) u46 46),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2383,Z3292,(R Z4781 u8 8)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5468,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1630 u16 16) u30 30),(R Z7369 u13 13),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,(R u101 Z2732 101),Z3716⟩,⟨⟨(R Z824 u78 78),Z5992,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1848,(R Z7644 u104 104),Z1848,Z1848⟩,(R u121 Z2933 121),Z4092⟩,⟨⟨(R u71 Z1184 71),(R Z6540 u104 104),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2207,(R Z7757 u46 46),Z2207,Z2207⟩,Z3188,Z4552⟩,⟨⟨(R u27 Z1395 27),(R (R Z6833 u30 30) u46 46),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2431,Z3308,(R Z4811 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4880 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1472 u13 13) u21 21) u30 30),(R Z6862 u104 104),(R (R (R Z1472 u13 13) u21 21) u30 30),(R (R (R Z1472 u13 13) u21 21) u30 30)⟩,(R u121 Z2516 121),Z3380⟩,⟨⟨Z560,Z5714,Z560,Z560⟩,⟨Z1657,(R Z7432 u16 16),Z1657,Z1657⟩,Z2797,Z3858⟩,⟨⟨(R u91 Z967 91),(R Z6288 u13 13),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1937 101),Z7679,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121),Z4292⟩,⟨⟨Z1233,(R Z6610 u104 104),Z1233,Z1233⟩,⟨(R u108 Z2268 108),(R (R Z7803 u46 46) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211,Z4648⟩⟩,⟨⟨⟨Z178,(R Z5017 u56 56),Z178,Z178⟩,⟨Z1541,(R (R Z7302 u13 13) u16 16),Z1541,Z1541⟩,Z2594,Z3579⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z5783 u56 56),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1759,(R Z7452 u16 16),Z1759,Z1759⟩,Z2840,Z3882⟩,⟨⟨Z1032,Z6458,Z1032,Z1032⟩,⟨Z2016,(R Z7704 u30 30),Z2016,Z2016⟩,Z3052,(R Z4408 u56 56)⟩,⟨⟨Z1251,(R Z6769 u13 13),Z1251,Z1251⟩,(R u101 Z2322 101),Z3264,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5403,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u91 Z1584 91),(R (R Z7352 u13 13) u30 30),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2657 52),Z3642⟩,⟨⟨(R u71 Z765 71),(R Z5857 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1818,(R Z7480 u16 16),Z1818,Z1818⟩,(R (R Z2908 u104 104) u116 116),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u82 Z1132 82),(R Z6513 u30 30),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z2154 108),(R Z7735 u46 46),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3144 121),Z4484⟩,⟨⟨(R u91 Z1380 91),(R Z6818 u30 30),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2392,Z3296,(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u14 (R u10 Z472 10) 14),(R Z5504 u56 56),(R u14 (R u10 Z472 10) 14),(R u14 (R u10 Z472 10) 14)⟩,⟨Z1635,(R (R Z7376 u13 13) u104 104),Z1635,Z1635⟩,(R u101 Z2740 101),Z3756⟩,⟨⟨Z828,Z6022,Z828,Z828⟩,⟨(R u37 Z1878 37),Z7650,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2937 121),(R Z4108 u56 56)⟩,⟨⟨(R u85 Z1189 85),Z6551,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),Z7767,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3195,Z4568⟩,⟨⟨(R u27 Z1400 27),Z6839,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2435,Z3312,(R (R Z4845 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4863 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1421 91),Z6846,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2464,Z3322⟩,⟨⟨(R u27 Z522 27),Z5550,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1644,(R Z7389 u13 13),Z1644,Z1644⟩,Z2771,Z3783⟩,⟨⟨(R u82 Z924 82),(R (R Z6250 u13 13) u30 30),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1890 101),Z7657,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2945 121),Z4216⟩,⟨⟨Z1202,Z6566,Z1202,Z1202⟩,⟨(R u108 Z2257 108),(R Z7774 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3200,Z4588⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4886 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1483,Z6875,Z1483,Z1483⟩,(R u52 Z2553 52),Z3465⟩,⟨⟨(R u108 Z600 108),Z5760,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7438 u16 16) u30 30) u46 46),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2804,Z3863⟩,⟨⟨(R Z985 u81 81),(R (R Z6320 u16 16) u104 104),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 Z1960 37),(R (R Z7689 u30 30) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2980 121),Z4312⟩,⟨⟨Z1238,(R Z6624 u104 104),Z1238,Z1238⟩,⟨(R u108 Z2273 108),(R Z7811 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3240,Z4668⟩⟩,⟨⟨⟨Z186,(R Z5303 u56 56),Z186,Z186⟩,⟨(R Z1551 u78 78),(R (R Z7335 u13 13) u104 104),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2639,Z3596⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5812 u56 56),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1765,(R Z7459 u16 16),Z1765,Z1765⟩,Z2850,(R Z3988 u8 8)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6486,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7711 u30 30) u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3105,Z4432⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6776 u13 13),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2376,Z3271,Z4732⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z5412 u56 56),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1592 91),(R Z7359 u13 13),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u52 Z2668 52) u56 56),Z3665⟩,⟨⟨Z809,(R Z5871 u56 56),Z809,Z809⟩,⟨Z1825,(R Z7634 u30 30),Z1825,Z1825⟩,(R u57 Z2917 57),Z4060⟩,⟨⟨(R (R Z1169 u7 7) u21 21),(R Z6524 u30 30),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z2170,(R (R Z7742 u46 46) u104 104),Z2170,Z2170⟩,(R Z3180 u30 30),Z4524⟩,⟨⟨(R u91 Z1387 91),Z6824,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2414,Z3301,(R Z4801 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4867 u8 8),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z1425 91),Z6851,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2471,Z3351⟩,⟨⟨(R u91 Z546 91),Z5674,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1649,(R (R Z7423 u16 16) u30 30),Z1649,Z1649⟩,(R (R Z2779 u38 38) u56 56),Z3816⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z6262 u13 13) u104 104),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u101 Z1895 101),(R Z7664 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57),Z4244⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z6580 u46 46),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R Z7785 u46 46),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3204,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4891 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1496,Z6883,Z1496,Z1496⟩,(R u82 Z2574 82),Z3550⟩,⟨⟨(R u108 Z611 108),Z5773,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1726,(R (R Z7443 u16 16) u30 30),Z1726,Z1726⟩,(R Z2827 u56 56),Z3873⟩,⟨⟨(R Z1010 u18 18),(R Z6338 u16 16),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 Z1972 37),(R Z7695 u30 30),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4356 u56 56)⟩,⟨⟨Z1243,(R Z6656 u46 46),Z1243,Z1243⟩,⟨(R u101 Z2307 101),(R Z7834 u46 46),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3247,Z4684⟩⟩,⟨⟨⟨Z190,Z5377,Z190,Z190⟩,⟨(R u27 Z1559 27),(R Z7342 u13 13),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2645 u116 116),Z3616⟩,⟨⟨Z754,(R Z5847 u56 56),Z754,Z754⟩,⟨Z1788,(R (R Z7465 u16 16) u104 104),Z1788,Z1788⟩,Z2858,(R Z4008 u8 8)⟩,⟨⟨(R u6 Z1111 6),(R Z6494 u30 30),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u121 Z2100 121),(R (R Z7722 u30 30) u46 46),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3118 57),Z4448⟩,⟨⟨(R u82 Z1351 82),(R Z6783 u16 16),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R Z2380 u78 78),Z3280,(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R u71 Z387 71),Z5417,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1606,(R (R Z7364 u13 13) u46 46),Z1606,Z1606⟩,(R u37 Z2712 37),Z3691⟩,⟨⟨Z820,(R Z5972 u16 16),Z820,Z820⟩,⟨(R u52 Z1834 52),(R Z7641 u30 30),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2930 121),Z4080⟩,⟨⟨(R u85 Z1178 85),Z6534,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2201 108),(R Z7747 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3184 u30 30) u46 46),(R Z4540 u56 56)⟩,⟨⟨(R u91 Z1391 91),(R Z6829 u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2428,Z3305,(R Z4807 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4874 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1429 91),(R (R Z6857 u46 46) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2480 108),Z3373⟩,⟨⟨(R u91 Z555 91),(R Z5702 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1654,(R (R Z7428 u16 16) u46 46),Z1654,Z1654⟩,Z2792,Z3830⟩,⟨⟨Z936,(R Z6276 u13 13),Z936,Z936⟩,⟨(R u101 Z1901 101),(R Z7675 u46 46),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),Z4272⟩,⟨⟨Z1229,Z6600,Z1229,Z1229⟩,⟨(R u108 Z2265 108),Z7794,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3208,Z4624⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4900 u8 8) u56 56),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1533,(R (R Z7298 u13 13) u16 16),Z1533,Z1533⟩,(R u82 Z2586 82),Z3572⟩,⟨⟨Z660,Z5778,Z660,Z660⟩,⟨Z1750,(R Z7448 u16 16),Z1750,Z1750⟩,Z2834,Z3879⟩,⟨⟨(R u82 Z1026 82),(R Z6452 u30 30),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1998 101),(R Z7700 u30 30),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4384⟩,⟨⟨Z1247,(R (R Z6764 u13 13) u16 16),Z1247,Z1247⟩,⟨(R u101 Z2316 101),Z7846,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3260,Z4700⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R Z5386 u56 56),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1571 27),(R (R (R Z7347 u13 13) u30 30) u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2651 52),Z3635⟩,⟨⟨(R u71 Z759 71),Z5852,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1813,(R (R Z7476 u16 16) u46 46),Z1813,Z1813⟩,Z2900,(R Z4024 u8 8)⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R (R Z6502 u30 30) u104 104),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z2117,(R Z7731 u30 30),Z2117,Z2117⟩,(R u121 Z3138 121),Z4464⟩,⟨⟨(R u27 Z1377 27),(R Z6788 u16 16),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2386,Z3293,(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5469 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1631 u16 16),(R (R (R Z7371 u13 13) u46 46) u104 104),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u101 Z2734 101),Z3718⟩,⟨⟨(R Z825 u78 78),Z5994,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u108 Z1853 108),(R Z7646 u46 46),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2934 121),Z4096⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R Z6545 u46 46),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2222,Z7760,Z2222,Z2222⟩,Z3192,Z4556⟩,⟨⟨(R u27 Z1397 27),(R Z6834 u30 30),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2432,Z3309,(R Z4812 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4881 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1475 85),(R Z6869 u46 46),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u121 Z2519 121),Z3434⟩,⟨⟨Z565,Z5716,Z565,Z565⟩,⟨Z1658,(R Z7433 u16 16),Z1658,Z1658⟩,Z2800,Z3859⟩,⟨⟨(R u91 Z970 91),(R Z6304 u16 16),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1939 101),Z7680,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2976 121),Z4296⟩,⟨⟨Z1234,(R Z6612 u104 104),Z1234,Z1234⟩,⟨(R u108 Z2269 108),(R (R Z7805 u46 46) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3219,Z4652⟩⟩,⟨⟨⟨Z182,Z5020,Z182,Z182⟩,⟨(R Z1547 u78 78),(R (R Z7304 u13 13) u16 16),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u52 Z2600 52),Z3589⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5785 u56 56),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1760,(R (R Z7453 u16 16) u104 104),Z1760,Z1760⟩,Z2841,Z3883⟩,⟨⟨(R Z1040 u116 116),Z6460,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z7706 u30 30) u46 46) u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R Z3075 u44 44),Z4412⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6770 u13 13),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2361,Z3265,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u71 Z346 71),(R Z5404 u56 56),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1585 91),(R Z7353 u13 13),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2661 52),Z3644⟩,⟨⟨(R u71 Z768 71),(R Z5863 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1819,(R Z7481 u16 16),Z1819,Z1819⟩,(R Z2909 u104 104),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u82 Z1134 82),(R Z6514 u30 30),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u108 Z2155 108),Z7736,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3150 121),Z4488⟩,⟨⟨(R u91 Z1381 91),Z6819,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2401,Z3297,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z5505 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1636,(R (R Z7383 u13 13) u46 46),Z1636,Z1636⟩,(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨⟨(R Z829 u78 78),Z6028,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u37 Z1880 37),Z7651,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2938 121),Z4112⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),Z6552,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z2253 108),Z7768,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3196,Z4572⟩,⟨⟨(R u27 Z1401 27),(R Z6840 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2443,Z3313,(R Z4846 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23705 ok23705)
