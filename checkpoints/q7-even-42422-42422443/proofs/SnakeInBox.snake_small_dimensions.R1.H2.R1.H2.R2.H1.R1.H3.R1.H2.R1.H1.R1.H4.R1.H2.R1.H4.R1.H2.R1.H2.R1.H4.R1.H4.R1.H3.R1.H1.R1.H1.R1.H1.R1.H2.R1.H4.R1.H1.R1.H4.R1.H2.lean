import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s23568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296783290396) (lf 57349) (lf 57349)) (node (lf 1342130966965354530) (lf 1112519962998456388) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15101206729) (lf 108862657576996) (lf 15101206729) (lf 15101206729)) (lf 8657903697)) (node (node (lf 11544002692) (lf 1135017070347386952) (lf 11544002692) (lf 11544002692)) (node (lf 93696104730989123072213014) (lf 8560172030501967134728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 114362497499206) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 84122707067016) (lf 8486403079600620503068) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557138605) (lf 8560136005003482988558) (lf 106115557138605) (lf 106115557138605)) (lf 15772442787) (lf 3326223)) (node (node (lf 1297089473536032792) (lf 9150449847353957941294) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8486466157489704943750) (lf 8560226080294565445652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7047028777) (lf 3260747))) (node (node (node (lf 1597575) (lf 878297596123529256) (lf 1597575) (lf 1597575)) (node (lf 129754989961380) (lf 15839158380) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879364) (lf 7305793462074738245692) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056403)) (node (node (lf 1204243) (lf 1144050657881211000) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 122054918258696) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 122059750096976) (lf 139103322218653) (lf 139103322218653)) (lf 1139548161054703836)) (node (node (lf 4093878299) (lf 7084387480700872769566) (lf 4093878299) (lf 4093878299)) (node (lf 4228341791) (lf 8560226076996030562318) (lf 4228341791) (lf 4228341791)) (lf 130307766132963) (lf 3293467)) (node (node (lf 88255274414894044227608580) (lf 9372063005305799114848) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 128106595147913) (lf 8781713109969049321492) (lf 128106595147913) (lf 128106595147913)) (lf 1117020816129196200) (lf 3178845))) (node (node (node (lf 1220741) (lf 878300895061114926) (lf 1220741) (lf 1220741)) (node (lf 532527) (lf 78074452492296) (lf 532527) (lf 532527)) (node (lf 52232641470535) (lf 8781695117560772362300) (lf 52232641470535) (lf 52232641470535)) (lf 16712114389)) (node (node (lf 46732801187861) (lf 8264925054926368129048) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 6051198666989325418510) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 127558247841886) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 14832345237) (lf 7084387486198430908456) (lf 14832345237) (lf 14832345237)) (node (lf 106115624304824) (lf 8781695092272004923406) (lf 106115624304824) (lf 106115624304824)) (lf 9003074085041039229124) (lf 3260715)) (node (node (lf 6912548903) (lf 990890333842407438) (lf 6912548903) (lf 6912548903)) (node (lf 1486246157188972610) (lf 8707745992987516633114) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13429788191944845590572) (lf 3408231))) (node (node (node (lf 40134926082057) (lf 1144021519816441908) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661720085) (lf 8707556831907562078216) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255168603) (lf 129755526299716) (lf 8255168603) (lf 8255168603)) (lf 13872496543863466164280)) (node (node (lf 5838725143) (lf 7822176177757792567324) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 8191048001141289992206) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8707908159957497610334) (lf 8657838175) (lf 8657838175)) (lf 3219847)) (node (node (lf 122608365592719) (lf 9150611973642008690728) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953868501719538221060) (lf 7305757411287486660628) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1908841) (lf 3277117)) (node (node (lf 7046766601) (lf 1112496871106445348) (lf 7046766601) (lf 7046766601)) (node (lf 6375989263) (lf 8560280126788628873242) (lf 6375989263) (lf 6375989263)) (lf 140203773255855) (lf 3506553)))) (node (node (node (node (lf 286727) (lf 878307490923020316) (lf 286727) (lf 286727)) (node (lf 499757) (lf 999913472794427443) (lf 499757) (lf 499757)) (node (lf 14430150867) (lf 114360215797796) (lf 14430150867) (lf 14430150867)) (lf 13577380159482921549904)) (node (node (lf 1216014783430647814) (lf 1144030866671910996) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515671) (lf 7674737322161552801800) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726983196) (lf 120959567364166) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70926889492541)) (node (node (lf 32437673631771) (lf 9371909845535072895004) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472877) (lf 8117450176030667472910) (lf 139101174472877) (lf 139101174472877)) (lf 55531981545509) (lf 3195157)) (node (node (lf 11208532131) (lf 7379562422871689527354) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 120956211920916) (lf 40136939708425) (lf 40136939708425)) (lf 128108608659625) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 1026927928699289640) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 385039) (lf 1466496) (lf 385039) (lf 385039)) (node (lf 117112149942421) (lf 8781532987974186729532) (lf 117112149942421) (lf 117112149942421)) (lf 9224480056518695862450)) (node (node (lf 82814444134824463330082835) (lf 6420169582758764707864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639541) (lf 9127854088) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 13959692368) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1139544861982818492)) (node (node (lf 51131384569883) (lf 8265096195010743402526) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114341567) (lf 122055320911886) (lf 17114341567) (lf 17114341567)) (lf 130307497681061) (lf 3244321)) (node (node (lf 125906229436579) (lf 882803942382665736) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 7674584209669826576410) (lf 128107132035209) (lf 128107132035209)) (lf 893035) (lf 3293533))) (node (node (node (lf 13221666949) (lf 1026927929101942830) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474180087848) (lf 8781289765007005958152) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 118211661586583) (lf 8191246189211708604484) (lf 118211661586583) (lf 118211661586583)) (lf 16980549813)) (node (node (lf 83418980840616371454885892) (lf 9371900836136794882072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 81373390077966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 129757942218856) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 1302559) (lf 7379562412976084877352) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 7231817312605183361044) (lf 12953567416) (lf 12953567416)) (lf 9003074083391570215076) (lf 3244337)) (node (node (lf 11745435815) (lf 1112503467102568468) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 891797397205205018) (lf 1794243) (lf 1794243)) (lf 138554371817700) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 900827140743299136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103916265447589) (lf 7231862342004387381256) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 8707854102468317904964) (lf 16846135515) (lf 16846135515)) (lf 1121531563521933496)) (node (node (lf 14429659287) (lf 9297915703657241051164) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 693632416530776078) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 1071984263253835880) (lf 8657838161) (lf 8657838161)) (lf 3547567)) (node (node (lf 999903581552459918) (lf 7084333445201925619756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 7674728321559367811092) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121032807) (lf 3547567)) (node (node (lf 101716168319113) (lf 98417297588260) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040730831) (lf 8707863086577828479002) (lf 16040730831) (lf 16040730831)) (lf 1144045712696787118) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 1026927927893983260) (lf 548899) (lf 548899)) (node (lf 7315365933) (lf 114361222824016) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 120957285662756) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 11745353871) (lf 1144037463741677664) (lf 11745353871) (lf 11745353871)) (node (lf 1466519) (lf 8560181037701221892104) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 130855172161606) (lf 123709890978005) (lf 123709890978005)) (lf 114852565098911132447113276)) (node (node (lf 10404369013426366930962) (lf 6862945487022662680606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971869) (lf 8781532962685419290638) (lf 139100905971869) (lf 139100905971869)) (lf 64328745918533) (lf 3326229)) (node (node (lf 1351717) (lf 9298167925027583557696) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 130851816718356) (lf 57729796874309) (lf 57729796874309)) (lf 136904835899593) (lf 3391829))) (node (node (node (lf 4630585349) (lf 878297596391964716) (lf 4630585349) (lf 4630585349)) (node (lf 7449468943) (lf 135805256335464) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 114361826410556) (lf 134704470204565) (lf 134704470204565)) (lf 8389566565)) (node (node (lf 14161240211) (lf 7822122132363240767512) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 990866693402886152) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 8560289163674697580624) (lf 69825498701911) (lf 69825498701911)) (lf 1148555360443678910)) (node (node (lf 51131384569877) (lf 6862963506918730334248) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819226783) (lf 9530507278) (lf 12819226783) (lf 12819226783)) (lf 130307766132901) (lf 3195173)) (node (node (lf 125906229502117) (lf 12013600776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 103364428267546) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1144021519413788718) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 81372987424776) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 114362363281476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 991351)) (node (node (lf 6641530511650192507012) (lf 6862900449926877265948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 8781316789903305113614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 15838740588) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241)) (node (node (lf 6375596059) (lf 7822320299542938452008) (lf 6375596059) (lf 6375596059)) (node (lf 581699) (lf 8707556838504631844884) (lf 581699) (lf 581699)) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 11745419399) (lf 81372450807828) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 8560226083593100328986) (lf 1695823) (lf 1695823)) (lf 138554371768492) (lf 3424627))) (node (node (node (lf 11342651529) (lf 1026927930309902400) (lf 11342651529) (lf 11342651529)) (node (lf 134702859460773) (lf 8117306057544056471560) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 8707863109667572662340) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 14429708439) (lf 8412499009715336232988) (lf 14429708439) (lf 14429708439)) (node (lf 95509714830349899516968988) (lf 90169483231246) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 123709958095056) (lf 3260681)) (node (node (lf 4362330137) (lf 7084360466799689891884) (lf 4362330137) (lf 4362330137)) (node (lf 56630687899719) (lf 8560172037099036901396) (lf 56630687899719) (lf 56630687899719)) (lf 57731273269289) (lf 3260741)) (node (node (lf 1044936279962468516) (lf 12617441340) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893165199) (lf 8781713113267584204826) (lf 13893165199) (lf 13893165199)) (lf 909421) (lf 878297595049787416)))) (node (node (node (node (lf 1335429) (lf 878307491057238046) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 14764925020) (lf 12684992677) (lf 12684992677)) (node (lf 51132995625029) (lf 130852890460196) (lf 51132995625029) (lf 51132995625029)) (lf 2007219)) (node (node (lf 1712271) (lf 1117019164512288870) (lf 1712271) (lf 1712271)) (node (lf 1368215) (lf 8191291192222633558024) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 990900778263347270) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 981886983818403986) (lf 7084324430306089467934) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298023808194401697948) (lf 891790800135438350) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 107598678076773038304280612) (lf 3162395)) (node (node (lf 55528894341157) (lf 9298113886230101524552) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 8781650059574266019860) (lf 114912455614661) (lf 114912455614661)) (lf 1117020816129425608) (lf 3408215))) (node (node (node (lf 1122437) (lf 1026927928967725100) (lf 1122437) (lf 1122437)) (node (lf 130854635823246) (lf 6051171642093026263048) (lf 130854635823246) (lf 130854635823246)) (node (lf 1098995421161226388) (lf 129754989428796) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7852564533)) (node (node (lf 46732801122323) (lf 6420241640352802766872) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526425) (lf 8781695088973470040072) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 127558113624156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658083965)) (node (node (lf 12684861595) (lf 9297933724652820332584) (lf 12684861595) (lf 12684861595)) (node (lf 532541) (lf 8781641049076476379150) (lf 532541) (lf 532541)) (lf 134706081079493) (lf 3457321)) (node (node (lf 8412490009117514285188) (lf 806229005224329230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 107762474844186) (lf 876623) (lf 876623)) (lf 16846282987) (lf 3391845))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 666607520231620616) (lf 1466515) (lf 1466515)) (node (lf 6241869907) (lf 936856483223175236) (lf 6241869907) (lf 6241869907)) (lf 2089207)) (node (node (lf 7822230220957683957892) (lf 9371657643955939688476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 7231817309306648477710) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 8781695135152958406748) (lf 70925010329693) (lf 70925010329693)) (lf 8657838145)) (node (node (lf 105014032031887) (lf 9298059825442386935848) (lf 105014032031887) (lf 105014032031887)) (node (lf 1859779) (lf 7674584206371291693076) (lf 1859779) (lf 1859779)) (lf 131407143297191) (lf 3522871)) (node (node (lf 2751782921) (lf 10335182874) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 127553684439066) (lf 6375989319) (lf 6375989319)) (lf 140203773485287) (lf 3375481))) (node (node (node (lf 1286277) (lf 1144021520621748288) (lf 1286277) (lf 1286277)) (node (lf 9002839869819446395028) (lf 7305793433487435923464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 1044942874280263748) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 10330428896601853558792) (lf 7822284264148849655836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021045) (lf 7231970431693979353102) (lf 139100906021045) (lf 139100906021045)) (lf 7181475939) (lf 3211535)) (node (node (lf 1297071879068287000) (lf 8265006130714777223212) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8486466157489772093634) (lf 891794098670321684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66527500738601) (lf 3211591)) (node (node (lf 3959808045) (lf 1044942877702815812) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 7674728330355460833316) (lf 1712209) (lf 1712209)) (lf 909393) (lf 1116999920173121560))))) (node (node (node (node (node (lf 155653) (lf 878296495806578716) (lf 155653) (lf 155653)) (node (lf 1342130966965370914) (lf 16577511494) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 123159329751240) (lf 8117459195324550135844) (lf 123159329751240) (lf 123159329751240)) (lf 1056873)) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 8707745983091911983112) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 8191291226307494019142) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 101165338640532) (lf 9150485866255372320796) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557138589) (lf 8781496933888400261134) (lf 106115557138589) (lf 106115557138589)) (lf 8634112179769926238370) (lf 3391763)) (node (node (lf 1335331) (lf 8412724199592309817390) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8707800032884510294036) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3293515))) (node (node (node (lf 1335443) (lf 878300894658461736) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 16577822828) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 107764756545596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1859795)) (node (node (lf 1812111379) (lf 1144052856904466556) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 127552476479496) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 127557308317776) (lf 139103053717661) (lf 139103053717661)) (lf 1139548161054703804)) (node (node (lf 6241361947) (lf 8264979101420431556638) (lf 6241361947) (lf 6241361947)) (node (lf 12953575611) (lf 8781587005880947834894) (lf 12953575611) (lf 12953575611)) (lf 128108474425541) (lf 3326235)) (node (node (lf 125905424130211) (lf 9372081019704308629600) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035269) (lf 1062930884510711828) (lf 128107132035269) (lf 128107132035269)) (lf 1117020815994978472) (lf 3195229))) (node (node (node (lf 1351813) (lf 878307492130979886) (lf 1351813) (lf 1351813)) (node (lf 368681) (lf 8117206978352254140424) (lf 368681) (lf 368681)) (node (lf 12618104422856248672278) (lf 7674737355146901635140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114357)) (node (node (lf 83417800140907063963435012) (lf 8412499007516312977432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9150449853405299277976) (lf 6936642382528994508814) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 129757271130206) (lf 123710025162911) (lf 123710025162911)) (lf 8658083937)) (node (node (lf 121508719730837) (lf 7379535391378320605224) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115624304824) (lf 8781713106670514438158) (lf 106115624304824) (lf 106115624304824)) (lf 9003074085041039229092) (lf 3309867)) (node (node (lf 6912532515) (lf 882803943187972116) (lf 6912532515) (lf 6912532515)) (node (lf 1695939) (lf 8781532969282489057306) (lf 1695939) (lf 1695939)) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 9740061028098481635332) (lf 878307492936286266) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93091568025198314593337380) (lf 8781343808202534502408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 130855037943876) (lf 6376087579) (lf 6376087579)) (lf 136905708437736)) (node (node (lf 10268893331) (lf 8264898035527627112476) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 8559982882616152113166) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 8781713150650979549278) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 855771350710796430) (lf 9298275998224501112872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 103364025614356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047274597) (lf 3309885)) (node (node (lf 89464347826474012186542088) (lf 936847139790258212) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449731087) (lf 8707854079378573721626) (lf 7449731087) (lf 7449731087)) (lf 1144045712696983758) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 954870333855924252) (lf 548871) (lf 548871)) (node (lf 892973) (lf 999913474472263760) (lf 892973) (lf 892973)) (node (lf 14698586323) (lf 8117504231320823922724) (lf 14698586323) (lf 14698586323)) (lf 958563)) (node (node (lf 1216014783430770703) (lf 1135024766928781398) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023609) (lf 108860778528776) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 122059079008326) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889361469)) (node (node (lf 10404224882845128286226) (lf 8412724189696705167388) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472861) (lf 8191237152325639897102) (lf 139101174472861) (lf 139101174472861)) (lf 59930430971973) (lf 3227925)) (node (node (lf 15235063971) (lf 8265006138411358617658) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 122055723565076) (lf 57729796874311) (lf 57729796874311)) (lf 136904835915977) (lf 3244369))) (node (node (node (lf 1089541) (lf 1116999921246863400) (lf 1089541) (lf 1089541)) (node (lf 909359) (lf 2023552) (lf 909359) (lf 909359)) (node (lf 134705007206597) (lf 882808889648119868) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 8191345235418162102280) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 8191345275000580702288) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2089087)) (node (node (lf 4093878293) (lf 8265105202209998159902) (lf 4093878293) (lf 4093878293)) (node (lf 12819325103) (lf 127552879132686) (lf 12819325103) (lf 12819325103)) (lf 125909316706469) (lf 3277089)) (node (node (lf 99517413531813) (lf 1112496869227397128) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747652) (lf 90170288537626) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 909419) (lf 3342685))) (node (node (node (lf 13221798021) (lf 1035935128356700206) (lf 13221798021) (lf 13221798021)) (node (lf 434227) (lf 639585922467348488) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 8560181070686570725444) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861)) (node (node (lf 83418980840616371656237060) (lf 6198817663272125448220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001394393243) (lf 8117234003248553295886) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 130857453863016) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 2080595991) (lf 8265006128515753967656) (lf 2080595991) (lf 2080595991)) (node (lf 12953551032) (lf 7305604288900155785236) (lf 12953551032) (lf 12953551032)) (lf 9003074085041038983332) (lf 3309873)) (node (node (lf 15503532199) (lf 12013699092) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 114359544709146) (lf 1925315) (lf 1925315)) (lf 130307833233580) (lf 3441009))) (node (node (node (lf 9740205152083657170948) (lf 954870336271843392) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103916265447573) (lf 7305649318299359805448) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 8781641078763290329156) (lf 14832853147) (lf 14832853147)) (lf 136905708339384)) (node (node (lf 10671546515) (lf 6641611578635998052380) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 6936714440123032567822) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 1071986462277091436) (lf 123710025212113) (lf 123710025212113)) (lf 3178761)) (node (node (lf 999903581552427150) (lf 7379481350381815316524) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1026930679425286276) (lf 107762072190996) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274537) (lf 3178821)) (node (node (lf 128105521160357) (lf 135800692932644) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448463) (lf 8707908122574102265882) (lf 14027448463) (lf 14027448463)) (lf 1144045712428351662) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999920441557020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4094009381) (lf 135803645722704) (lf 4094009381) (lf 4094009381)) (node (lf 14698569875) (lf 122056797306916) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 13892837519) (lf 1117018065000661092) (lf 13892837519) (lf 13892837519)) (node (lf 1564839) (lf 891787501600555016) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 13288603718) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 7084306415907579953182) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100905906333) (lf 882783600880680974) (lf 139100905906333) (lf 139100905906333)) (lf 59930162274341) (lf 3375385)) (node (node (lf 29140078370853) (lf 9371954901322555981888) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 9933160468) (lf 44535120437257) (lf 44535120437257)) (lf 136904835899561) (lf 3473749))) (node (node (node (lf 2483200005) (lf 878300894926897196) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 1112519965682810988) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364932) (lf 120958896275516) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 7084261376612771282968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 8560289124092278980616) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 8707908152260916215888) (lf 53332690001951) (lf 53332690001951)) (lf 1148555360443547838)) (node (node (lf 10537361557) (lf 7084324435803647606824) (lf 10537361557) (lf 10537361557)) (node (lf 17114325167) (lf 8191345238716696985614) (lf 17114325167) (lf 17114325167)) (lf 134705812644037) (lf 3227941)) (node (node (lf 125906229436549) (lf 1044933528968298504) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 8560136011600552755226) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726115) (lf 3342687))) (node (node (node (lf 4764852231) (lf 878307492533633076) (lf 4764852231) (lf 4764852231)) (node (lf 1482931) (lf 8191020976244990836744) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 8117504248913009967172) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974951)) (node (node (lf 7822122132367603810436) (lf 7084261378811794538524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126003273486450842) (lf 666610818766503950) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 15972958318) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658034785)) (node (node (lf 2080563215) (lf 8265042157312772997160) (lf 2080563215) (lf 2080563215)) (node (lf 1614019) (lf 693635715065659412) (lf 1614019) (lf 1614019)) (lf 131407277777123) (lf 3506485)) (node (node (lf 15503581351) (lf 81372451364884) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 936833393478991898) (lf 5436465223) (lf 5436465223)) (lf 1957999) (lf 3473779))) (node (node (node (lf 13490135177) (lf 1035935129564659776) (lf 13490135177) (lf 13490135177)) (node (lf 134702322458773) (lf 738665114269679624) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 8781650085962545086532) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 14429642887) (lf 7084360458003596869660) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187757) (lf 8117306060842591354894) (lf 106115557187757) (lf 106115557187757)) (lf 15101313232) (lf 3293449)) (node (node (lf 6509813785) (lf 9297969755648862617644) (lf 6509813785) (lf 6509813785)) (node (lf 98530627489893313900199942) (lf 8707745989688981749780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121032805) (lf 3293509)) (node (node (lf 1044928033423917192) (lf 936856486645727300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845519) (lf 7231970443788607258660) (lf 16040845519) (lf 16040845519)) (lf 909417) (lf 878300893584719896)))) (node (node (node (node (lf 1597573) (lf 1116999920575774750) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 16577691740) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327672045637) (lf 11006902308) (lf 64327672045637) (lf 64327672045637)) (lf 2023651)) (node (node (lf 14026924169) (lf 1135033563021803622) (lf 14026924169) (lf 14026924169)) (node (lf 2023591) (lf 8560226073697495678984) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 8707908146763358076998) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 981886983952621714) (lf 8264916051025648255006) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298023808194401632412) (lf 114358739402766) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 107598382910851810972958756) (lf 3195163)) (node (node (lf 88253503491431971867082756) (lf 9298167929425630068808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 8707908119275567382548) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425576) (lf 3473751))) (node (node (node (lf 10000343173) (lf 1116999921515298860) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 6936615357632695353352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 130854501072956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852433461)) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 1044909888931430408) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 129757136912476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 14832345243) (lf 8412499016312405999656) (lf 14832345243) (lf 14832345243)) (node (lf 8657575997) (lf 990869991937769486) (lf 8657575997) (lf 8657575997)) (lf 134706081079461) (lf 3162411)) (node (node (lf 8412526037914533249156) (lf 846775145766289422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745539) (lf 8117450182627737239578) (lf 745539) (lf 745539)) (lf 1941613) (lf 3457381))) (node (node (node (lf 13356032135) (lf 1026927929504596020) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 7674539163777948139528) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 120959433146436) (lf 8255152219) (lf 8255152219)) (lf 2023655)) (node (node (lf 7822230220957885309060) (lf 6862945485923151052828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026797) (lf 7674539167076483022862) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 1044956068419797084) (lf 6510338141) (lf 6510338141)) (lf 3162371)) (node (node (lf 122606218076303) (lf 8265096200508301541416) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 90169885884436) (lf 1613893) (lf 1613893)) (lf 9076870068535266394278) (lf 3359035)) (node (node (lf 2751766537) (lf 12013748250) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 129752707727386) (lf 7449731143) (lf 7449731143)) (lf 131407411994799) (lf 3408249))) (node (node (node (lf 1417349) (lf 1026930679290298440) (lf 1417349) (lf 1417349)) (node (lf 9002857884217955877012) (lf 7674728314962298044424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605909) (lf 8781713136357328388164) (lf 68725718605909) (lf 68725718605909)) (lf 17114816731)) (node (node (lf 84122774184073) (lf 8265006121918684200988) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399599773) (lf 7305757407988951777294) (lf 103916399599773) (lf 103916399599773)) (lf 15504023779) (lf 3244303)) (node (node (lf 1297089471254331416) (lf 9298023798844391161900) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 7896134315035445444742) (lf 114359142055956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731139051561) (lf 3227975)) (node (node (lf 1342104577880981538) (lf 1112516664463523908) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1513262256791076936) (lf 107763145932836) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 893033) (lf 1135014318682636312))))) (node (node (node (node (node (lf 286725) (lf 878300893853155356) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1112516664597741638) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8191246171619522560036) (lf 5839167571) (lf 5839167571)) (lf 860241)) (node (node (lf 1215997190170861574) (lf 1117009268907638868) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564857) (lf 8781532959386884407304) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 8560226107782356140102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 101165338640520) (lf 9298059818845317169180) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472885) (lf 7674728318260832927758) (lf 139101174472885) (lf 139101174472885)) (lf 1876069) (lf 3490067)) (node (node (lf 303139) (lf 7822284277342989189172) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 8781587009179482718228) (lf 44535120453701) (lf 44535120453701)) (lf 136904835916005) (lf 3342667))) (node (node (node (lf 1597587) (lf 878307491728326696) (lf 1597587) (lf 1597587)) (node (lf 385063) (lf 15973376110) (lf 385063) (lf 385063)) (node (lf 121510330785989) (lf 8117450201319434911804) (lf 121510330785989) (lf 121510330785989)) (lf 1859763)) (node (node (lf 5570207763) (lf 5829873772398985314328) (lf 5570207763) (lf 5570207763)) (node (lf 3825639465) (lf 129751499767816) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 129756331606096) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1139548161054572732)) (node (node (lf 33537051025429) (lf 8412553054010376405022) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575599) (lf 936826796409225230) (lf 12953575599) (lf 12953575599)) (lf 128108474425509) (lf 3178785)) (node (node (lf 99517413499043) (lf 806222407751811080) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 1071938083765469204) (lf 114912455598217) (lf 114912455598217)) (lf 1925227) (lf 3244381))) (node (node (node (lf 1613957) (lf 900827139535339566) (lf 1613957) (lf 1613957)) (node (lf 532525) (lf 8190993954647226564616) (lf 532525) (lf 532525)) (node (lf 12618104419007622332438) (lf 108864805060676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549861)) (node (node (lf 83418980732527781374738436) (lf 7084360455804573614104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 7305577264003856629774) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 130856782774366) (lf 140202833862863) (lf 140202833862863)) (lf 8658083905)) (node (node (lf 14832607389) (lf 8264979106917989695528) (lf 14832607389) (lf 14832607389)) (node (lf 106115624304824) (lf 1062927585975828494) (lf 106115624304824) (lf 106115624304824)) (lf 8707908163813707907236) (lf 3326251)) (node (node (lf 6912598055) (lf 1112496870032703508) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 108861986488346) (lf 1794255) (lf 1794255)) (lf 139104127639725) (lf 3506535))) (node (node (node (lf 9740205143286557491204) (lf 1116999922454822970) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593337364) (lf 693629117995892744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 13154385988) (lf 14967087323) (lf 14967087323)) (lf 1121531563521933496)) (node (node (lf 10671562903) (lf 8486258964412544385052) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 8707556835206096961550) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 1071978765695696990) (lf 6510321745) (lf 6510321745)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 9372080988917983051816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 8560136008302017871892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66527500755045) (lf 3326269)) (node (node (lf 92919941079177) (lf 1112503468176310308) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 990876589007536154) (lf 14027448519) (lf 14027448519)) (lf 1144045712696983726) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 963877533110681628) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 1044949474772582480) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 8191291207615796346916) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 9961593105864873598982) (lf 1117015865977405536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564851) (lf 8117459179931387346952) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 127556637229126) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727329235005)) (node (node (lf 10404368998033204142098) (lf 9371954881531346681884) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996946589) (lf 8560172033800502018062) (lf 103915996946589) (lf 103915996946589)) (lf 59930430971941) (lf 3277077)) (node (node (lf 15235080355) (lf 8265042170506912530496) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 127553281785876) (lf 44535120453641) (lf 44535120453641)) (lf 136904835915945) (lf 3260753))) (node (node (node (lf 1409359877) (lf 1135014319756378152) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 1112518865231642718) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 108864268189756) (lf 121510330671253) (lf 121510330671253)) (lf 8121131093)) (node (node (lf 10403094675) (lf 6862891440528599253016) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 8560280116893024223240) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 8560280156475442823248) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 140203773386943)) (node (node (lf 6241361941) (lf 8412724190796216795166) (lf 6241361941) (lf 6241361941)) (node (lf 12819325087) (lf 129751902421006) (lf 12819325087) (lf 12819325087)) (lf 134706081112293) (lf 3326241)) (node (node (lf 125905692598437) (lf 936847137911209992) (lf 125905692598437) (lf 125905692598437)) (node (lf 936859236700815496) (lf 8707601877799440515098) (lf 936859236700815496) (lf 936859236700815496)) (lf 876643) (lf 3162463))) (node (node (node (lf 1105927) (lf 1116999921649516590) (lf 1105927) (lf 1105927)) (node (lf 483379) (lf 7305577260705321746440) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 8707755023276515573828) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547829)) (node (node (lf 117108257235091) (lf 6420178592157042720796) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844221082) (lf 8191020979543525720078) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 15570305128) (lf 122610245099679) (lf 122610245099679)) (lf 8658067553)) (node (node (lf 2080595983) (lf 9150449844055423057960) (lf 2080595983) (lf 2080595983)) (node (lf 1597507) (lf 7674539170375017906196) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3375413)) (node (node (lf 11745419427) (lf 1071938082557026324) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 8117504225823265783834) (lf 1925339) (lf 1925339)) (lf 138554371817644) (lf 3482023))) (node (node (node (lf 11342520455) (lf 963877535526600768) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025301) (lf 7674584199774221926408) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070931) (lf 990899678751719492) (lf 14967070931) (lf 14967070931)) (lf 8389615723)) (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 95507501207548606221221916) (lf 7231862345302922264590) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123709958095056) (lf 3211529)) (node (node (lf 2080612377) (lf 7822203208151649861676) (lf 2080612377) (lf 2080612377)) (node (lf 1026937276495052932) (lf 8117450179329202356244) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66527500755017) (lf 3195205)) (node (node (lf 128104447385737) (lf 12616958003) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 8781695098869074690074) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710) (lf 878287699444989976)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 14764703795) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 127554355527716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007267)) (node (node (lf 927837191354310790) (lf 1135032463510175844) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564823) (lf 114358336749576) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 8191345269503022563398) (lf 123709890977949) (lf 123709890977949)) (lf 139105067180221)) (node (node (lf 837756402579759250) (lf 6420241643651337650206) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7084401006900703232156) (lf 108861181181966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 64328208785445) (lf 3408153)) (node (node (lf 55528357437477) (lf 9372062987713613070400) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 990873290472652820) (lf 57729259970569) (lf 57729259970569)) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 4630683653) (lf 878307491996762156) (lf 4630683653) (lf 4630683653)) (node (lf 104465350049934) (lf 135805658988654) (lf 104465350049934) (lf 104465350049934)) (node (lf 990909030104334484) (lf 122058407919676) (lf 990909030104334484) (lf 990909030104334484)) (lf 8389566517)) (node (node (lf 1220629) (lf 8264852997332330070040) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 999873892657643528) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 1062963869859545168) (lf 69825498701855) (lf 69825498701855)) (lf 1148553160883421374)) (node (node (lf 103914386186389) (lf 7379472340983537303592) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325151) (lf 8560280120191559106574) (lf 17114325151) (lf 17114325151)) (lf 134705812644005) (lf 3260709)) (node (node (lf 6641602578041397330052) (lf 1112516660436992008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249731208) (lf 8781496940485470027802) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16846266603) (lf 3514795))) (node (node (node (lf 13355786375) (lf 900827139937992756) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 8559955857719852957704) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8191291225207982391364) (lf 1794139) (lf 1794139)) (lf 974935)) (node (node (lf 7822230220957885309074) (lf 7895918118056491204636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 6051225688587089690638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8560289170271767347292) (lf 1843297) (lf 1843297)) (lf 8658034753)) (node (node (lf 6375596047) (lf 8412616109902717845544) (lf 6375596047) (lf 6375596047)) (node (lf 1630403) (lf 7231862348601457147924) (lf 1630403) (lf 1630403)) (lf 131407277777095) (lf 3522869)) (node (node (lf 15503515783) (lf 936847139119169562) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 120956614574106) (lf 6376005711) (lf 6376005711)) (lf 8523735143) (lf 3506547))) (node (node (node (lf 13490266249) (lf 1116999922857476160) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 103363220307976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 8707908145663846449220) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 1253401) (lf 7084387479601361141788) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 8191093037137563779086) (lf 106115557187741) (lf 106115557187741)) (lf 15101296848) (lf 3326217)) (node (node (lf 6510092317) (lf 7084387488397454164012) (lf 6510092317) (lf 6510092317)) (node (lf 98531217785703672605851654) (lf 108861583835156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047258185) (lf 3342661)) (node (node (lf 1044936279962468488) (lf 13154803780) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14966972559) (lf 103365099356196) (lf 14966972559) (lf 14966972559)) (lf 8657952849) (lf 878307490654584856)))) (node (node (node (node (lf 1204359) (lf 1135014319085289502) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 15570722920) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 8707863092075386617892) (lf 51132995510293) (lf 51132995510293)) (lf 2023635)) (node (node (lf 1712265) (lf 1144040762276560998) (lf 1712265) (lf 1712265)) (node (lf 2023575) (lf 936823497874341896) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 1062958372301406278) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965)) (node (node (lf 1286173) (lf 8412499010814847860766) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 8117504219226196017166) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 107598678058756990325784612) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 9150611991234194735176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 8781695095570539806740) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368) (lf 3490135))) (node (node (node (lf 11074084997) (lf 1135014320024813612) (lf 11074084997) (lf 11074084997)) (node (lf 3154485289) (lf 7231763262812585050120) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269653250196) (lf 12617515068) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980582645)) (node (node (lf 46731190542357) (lf 7084333434206809341976) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1062924287440945160) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 130856648556636) (lf 123710025195735) (lf 123710025195735)) (lf 8658083961)) (node (node (lf 121508719730843) (lf 9371729708147047514152) (lf 121508719730843) (lf 121508719730843)) (node (lf 8657575997) (lf 8560289127390813863950) (lf 8657575997) (lf 8657575997)) (lf 130307497435301) (lf 3195179)) (node (node (lf 8412526040113556504708) (lf 882803942785318926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 8191237158922709663770) (lf 876611) (lf 876611)) (lf 68726792478821) (lf 3539301))) (node (node (node (lf 7305658333200028598407) (lf 1116999922052169780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286629) (lf 84671522357256) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869851) (lf 122058944790596) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 5838675991) (lf 7084306414808068325404) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 84671925010446) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 1062970466929311836) (lf 70925010329681) (lf 70925010329681)) (lf 3187075)) (node (node (lf 122608365592731) (lf 9298113868637915480104) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042054213) (lf 8707601874500905631764) (lf 55531042054213) (lf 55531042054213)) (lf 9076843046387410583718) (lf 3178813)) (node (node (lf 7046766629) (lf 1112518860668239898) (lf 7046766629) (lf 7046766629)) (node (lf 5302181903) (lf 130852219371546) (lf 5302181903) (lf 5302181903)) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 1417373) (lf 1035937878545055816) (lf 1417373) (lf 1417373)) (node (lf 466983) (lf 107761266884616) (lf 466983) (lf 466983)) (node (lf 68725987057749) (lf 1062957272789778500) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 101715094446217) (lf 7822320292945868685340) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021037) (lf 103363622961166) (lf 139100906021037) (lf 139100906021037)) (lf 15369789603) (lf 3260687)) (node (node (lf 1297089473536049180) (lf 7822284274044454305838) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8486430125394151096454) (lf 8117504222524730900500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032777) (lf 3162443)) (node (node (lf 1342130966160048162) (lf 1062957276212330564) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027448521) (lf 8117450188125295378468) (lf 14027448521) (lf 14027448521)) (lf 1056877) (lf 878288799225069596))))) (node (node (node (node (node (lf 155655) (lf 878304192388087836) (lf 155655) (lf 155655)) (node (lf 368677) (lf 13960110160) (lf 368677) (lf 368677)) (node (lf 5839151123) (lf 891802894763343908) (lf 5839151123) (lf 5839151123)) (lf 1056849)) (node (node (lf 1216014782356905990) (lf 1135023667417153620) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515687) (lf 882780302345797640) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 936857582734803014) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889492573)) (node (node (lf 101165338624136) (lf 8265105201110486532124) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115557073053) (lf 107761669537806) (lf 106115557073053) (lf 106115557073053)) (lf 59930162520133) (lf 3178773)) (node (node (lf 319523) (lf 8265006135112823734324) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 936830094944108564) (lf 57729259987013) (lf 57729259987013)) (lf 128108608659657) (lf 3178833))) (node (node (node (lf 1597603) (lf 900827139132686376) (lf 1597603) (lf 1597603)) (node (lf 516143) (lf 16577839214) (lf 516143) (lf 516143)) (node (lf 121510330785941) (lf 8560172059089269456956) (lf 121510330785941) (lf 121510330785941)) (lf 1728691)) (node (node (lf 5570256915) (lf 6198808653873847435288) (lf 5570256915) (lf 5570256915)) (node (lf 3825639449) (lf 130851011411976) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 130855843250256) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1139548160517701820)) (node (node (lf 51129237069845) (lf 8265006123018195828766) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575583) (lf 120955809267726) (lf 12953575583) (lf 12953575583)) (lf 130307497681093) (lf 3211553)) (node (node (lf 125905692565667) (lf 806234502379896840) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 7231862351899992031258) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3277149))) (node (node (node (lf 11074183301) (lf 954870335063883822) (lf 11074183301) (lf 11074183301)) (node (lf 532521) (lf 8559928836122088685576) (lf 532521) (lf 532521)) (node (lf 122609976631495) (lf 8117459212916736180292) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 83418980840616371656237074) (lf 7822284261949826400280) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4094124059) (lf 7674512145478718750734) (lf 4094124059) (lf 4094124059)) (node (lf 123710025097375) (lf 14899216478) (lf 123710025097375) (lf 123710025097375)) (lf 8658067577)) (node (node (lf 990895282651873428) (lf 8412553059507934543912) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953567420) (lf 6051225691885624573972) (lf 12953567420) (lf 12953567420)) (lf 9003056068993060733092) (lf 3178801)) (node (node (lf 11342766243) (lf 936847138716516372) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 8560181047596826542106) (lf 1925327) (lf 1925327)) (lf 139104127590573) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 1144021520219095098) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568007182266614972436) (lf 6936714436824497684488) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 8560280149878373056580) (lf 14832853203) (lf 14832853203)) (lf 136905708437688)) (node (node (lf 10268893319) (lf 9150341751067296202780) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 8781343811501069385742) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 8781713156148537688168) (lf 8657838173) (lf 8657838173)) (lf 3514795)) (node (node (lf 999903581552459926) (lf 6862972516317008347180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 8781496937186935144468) (lf 125908377215173) (lf 125908377215173)) (lf 57731273498665) (lf 3350935)) (node (node (lf 128104447402149) (lf 16577232932) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966989007) (lf 8560289133987883630618) (lf 14966989007) (lf 14966989007)) (lf 1076488969238724782) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 1008913529384468508) (lf 548883) (lf 548883)) (node (lf 7315234853) (lf 1062963873282097232) (lf 7315234853) (lf 7315234853)) (node (lf 14698602707) (lf 936838891037130788) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 10671480967) (lf 1135030264486920288) (lf 10671480967) (lf 10671480967)) (node (lf 1466535) (lf 8191246156226359771144) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 129755660517446) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68726792364093)) (node (node (lf 10404369013426501156891) (lf 9150620974244193681436) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905971885) (lf 8707745986390446866446) (lf 139100905971885) (lf 139100905971885)) (lf 57731139018789) (lf 3293461)) (node (node (lf 1017911383462019235) (lf 9150593972437638709312) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 57729259986953) (lf 129752305074196) (lf 57729259986953) (lf 57729259986953)) (lf 128108608430249) (lf 3342673))) (node (node (node (lf 2483101701) (lf 1144021519011135528) (lf 2483101701) (lf 2483101701)) (node (lf 7449468943) (lf 1112518865902731368) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206549) (lf 8560181066288524214332) (lf 134705007206549) (lf 134705007206549)) (lf 8121131061)) (node (node (lf 14161191059) (lf 7084252369413516525592) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 8781641045777941495816) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 990906275821486160) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 6241624093) (lf 6420241649148895789096) (lf 6241624093) (lf 6241624093)) (node (lf 17114325179) (lf 130851414065166) (lf 17114325179) (lf 17114325179)) (lf 130307766132933) (lf 3178789)) (node (node (lf 125906229469349) (lf 1112503466297262088) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 7231970438291049119770) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1007723) (lf 3277151))) (node (node (node (lf 1006706695) (lf 1135014320159031342) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 7674512142180183867400) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 891820486949388356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443416757)) (node (node (lf 117108257235077) (lf 6641539521041959993372) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004373065261234) (lf 8559955861018387841038) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 130857722298476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658067521)) (node (node (lf 4228112411) (lf 9371810772940340330536) (lf 4228112411) (lf 4228112411)) (node (lf 565315) (lf 84672327663636) (lf 565315) (lf 565315)) (lf 61029942616135) (lf 3391797)) (node (node (lf 15503515811) (lf 1071938083161489428) (lf 15503515811) (lf 15503515811)) (node (lf 128657491869890) (lf 8191291202118238208026) (lf 128657491869890) (lf 128657491869890)) (lf 1135037413930598572) (lf 3391859))) (node (node (node (lf 13490004103) (lf 1008913531800387648) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 8560289157077627813956) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 10671546503) (lf 7822203199355556839452) (lf 10671546503) (lf 10671546503)) (node (lf 95509714830349899919622172) (lf 7674584203072756809742) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15101313244) (lf 3227913)) (node (node (lf 4362330141) (lf 6862999537914772619308) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 8191237155624174780436) (lf 1630279) (lf 1630279)) (lf 66527500754985) (lf 3227973)) (node (node (lf 828755251310133384) (lf 12617932860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714439) (lf 1044919784536080410) (lf 16040714439) (lf 16040714439)) (lf 7449976937) (lf 878296495538143256)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 14765416540) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 129753378816036) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 1171593) (lf 1144039662764933220) (lf 1171593) (lf 1171593)) (node (lf 2023615) (lf 8117504215927661133832) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 8560280150977884684358) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 981871590655615122) (lf 6862963501421172195358) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9298023808194401697964) (lf 8191246159524894654478) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 107598678076773038304280644) (lf 3490073)) (node (node (lf 55528894308389) (lf 8265096218100487585864) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874249) (lf 8560289130689348747284) (lf 57729796874249) (lf 57729796874249)) (lf 136904835670185) (lf 3359063))) (node (node (node (lf 4630814725) (lf 954870334929666092) (lf 4630814725) (lf 4630814725)) (node (lf 130853629116558) (lf 5682236760618164142088) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653364884) (lf 127555966140476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852564565)) (node (node (lf 29138736029715) (lf 8264898033328603856920) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526441) (lf 8707908112678497615880) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 122060555403356) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841401)) (node (node (lf 121506572230805) (lf 8264916056523206393896) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 8707854072781503954958) (lf 1581121) (lf 1581121)) (lf 128108474179749) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 806225706689396750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 7674728324857902694426) (lf 745551) (lf 745551)) (lf 16040943843) (lf 3375461))) (node (node (node (lf 13355835527) (lf 954870335466537012) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 8781316786604770230280) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 8560226106682844512324) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 7822230218758660702340) (lf 8264852999531353325596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 6936669404126758780942) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 8707908158857985982556) (lf 53332690051153) (lf 53332690051153)) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 9150485872852442087464) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 7305649324896429572116) (lf 1728707) (lf 1728707)) (lf 131407143526599) (lf 3408183)) (node (node (lf 1384489) (lf 1112503467505221658) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 122056126218266) (lf 5436465167) (lf 5436465167)) (lf 7449927727) (lf 3252619))) (node (node (node (lf 7379454317793297612932) (lf 1135014321366990912) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759956) (lf 8560136001704948105224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 8781695121958818873412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 1677893641) (lf 7379535384781250838556) (lf 1677893641) (lf 1677893641)) (node (lf 103916399665325) (lf 8781388847497343172622) (lf 103916399665325) (lf 103916399665325)) (lf 6913040483) (lf 3162383)) (node (node (lf 6510092313) (lf 9297996777246626889772) (lf 6510092313) (lf 6510092313)) (node (lf 127008023044231) (lf 8117459186528457113620) (lf 127008023044231) (lf 127008023044231)) (lf 7047258153) (lf 3162439)) (node (node (lf 1044936279962452104) (lf 16577495108) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040714383) (lf 7305793448880598712356) (lf 16040714383) (lf 16040714383)) (lf 1056879) (lf 954870333587488792)))) (node (node (node (node (lf 1335431) (lf 878296496611885096) (lf 1335431) (lf 1335431)) (node (lf 15906349229) (lf 16577790056) (lf 15906349229) (lf 15906349229)) (node (lf 64327135043605) (lf 1071946879858491428) (lf 64327135043605) (lf 64327135043605)) (lf 2056419)) (node (node (lf 13959807112) (lf 1135043458626453624) (lf 13959807112) (lf 13959807112)) (node (lf 9076653869361316282518) (lf 120955406614536) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 120960238452816) (lf 123709890928797) (lf 123709890928797)) (lf 139104127525053)) (node (node (lf 1946378261) (lf 8264952079822667284510) (lf 1946378261) (lf 1946378261)) (node (lf 9298023808193998979228) (lf 8191291195521168441358) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 107598678076773038304034852) (lf 3277083)) (node (node (lf 88255274414894044026257412) (lf 9298276029010826690656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035271) (lf 1044916486001197076) (lf 128107132035271) (lf 128107132035271)) (lf 9150634525732254580904) (lf 3539287))) (node (node (node (lf 13221568645) (lf 1144021519279570988) (lf 13221568645) (lf 13221568645)) (node (lf 385065) (lf 7674485120582419595272) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 8560280145480326545468) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 46732801155093) (lf 7822203197156533583896) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 5682263785514463297550) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 14764998748) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808609)) (node (node (lf 12684861589) (lf 7084360464600666636328) (lf 12684861589) (lf 12684861589)) (node (lf 1056833) (lf 8707908115977032499214) (lf 1056833) (lf 1056833)) (lf 134705543946405) (lf 3244331)) (node (node (lf 8412526040113757855876) (lf 12013649934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 8560172040397571784730) (lf 876635) (lf 876635)) (lf 8389501029) (lf 3359079))) (node (node (node (lf 1122313) (lf 1135014320561684532) (lf 1122313) (lf 1122313)) (node (lf 33538930286613) (lf 8559982879317617229832) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376087635) (lf 127556503011396) (lf 6376087635) (lf 6376087635)) (lf 2039929)) (node (node (lf 5838659603) (lf 7379454319987958022172) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504365) (lf 8117261024846317568014) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1071977666184069212) (lf 6510338129) (lf 6510338129)) (lf 3195139)) (node (node (lf 122606218043535) (lf 9298167911833444024360) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910847266882) (lf 7231970434992514236436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9076870067985174806694) (lf 3195197)) (node (node (lf 57727112224777) (lf 882803944261713956) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 10335813658) (lf 7449862223) (lf 7449862223)) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 11611119749) (lf 1117002671837872200) (lf 11611119749) (lf 11611119749)) (node (lf 319511) (lf 8117450172732132589576) (lf 319511) (lf 319511)) (node (lf 53332555767837) (lf 1071964472044535876) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 828746454143238280) (lf 8265042150715703230492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 8117414147233648443406) (lf 139100906021021) (lf 139100906021021)) (lf 15504007331) (lf 3293455)) (node (node (lf 1297089473536049176) (lf 8412580084404233699374) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8486466154191170060422) (lf 8191291198819703324692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121032745) (lf 3195211)) (node (node (lf 1342130966965370924) (lf 1071964475467087940) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15101206735) (lf 8707745998485074772004) (lf 15101206735) (lf 15101206735)) (lf 893009) (lf 756690503801831452))))))
set_option maxRecDepth 524288 in
private def p23568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5960b2829502d134fe3f287269a7b187c3504d3b8c921a923e1c32906911e6e3cd87cd0f8534e632b863f1a6e0a1c3324d218cae190c15a86648e27348438947158e9e1c5269bc4fb0ab91d3e3f3874e8f7f19f435947178fd61efa13cc64d04f11b9e37387169a5f095432c867d0c5134b6129827484f3094c13c4d218fd61e5a11cc6710d6108de11b82930471346606287710e1b1f243864cff881210e2354c46b022d1a9e35486130d4d24fe46e893f05c22502515c2550cee0b4a074c65d01d21024227494f8cae18fc334454b84aa0b322a2c65b039e13fc2ad434b8c26188421b41078a8a18542a54101820e0a24080434786960a141a3494d929e252c35f894c927b0ca435947c78f8e1dbe3eb876e92770a4c1a1466b857619aa3bcc04506d50df61aa837c8e7b195c21ec2bf0cd510d621a861708791cee3098621086507de074810483e707cc14381f68cd30afc33446dd8c7e198a1d4c38f1a4d071e3f1873a834f0d3c285803106c5060e0e38cd1034e060c55483a90e85060e0d383830dba1cf40c1806500d601440f08c93073e333239ec1c719a2069c0188c6507461d0a36ec1a70dba00c4632873d0732324a36ec6dd009e346236ec183034e0e0c3bc80668307071c66885a90416060c37586dd0e7607f41148d188ef3069c0f08ccd073e324c39ec1c719a216a41058183013234b459886f904521b86370873d03f91d0e2fd8ccc892f0abc1a243eb8f921e9a0e6c34f0a2600dc1b141c7834e009c00c8a291456071c1cc83a30e86334c1f485b107d6073430a861f09fa0db42e585c9092e087c35241cd8b6207340138019031e157429e85e306da172433d8647081618a20e6c1cf039a179a3a1c1a7038e0e6464983db074a2aa4028838306a20e8c666854f06ea1de4370873d030633fc692472f805e077c03346e58dca1d0a1f5c02707d209ce2d883ce838f24ec0c1802719fe071c1e783d107d20f941f58cd319262cc402982310b5634ba0e3ccff04e6306c6328a29145616d428085b1031e334c14981c7039a1ac41a781a70706060c692822b0e761cf436e86e10e5e1de46908ccd073e0ea46498aa900a20f6c1ba81db0baa24f249dc273145228ac1e283cd1276119c2348d370b9213f40c78629039e073429685e7199a17cc6694d3788d62f7c2348467183628a451586990d3e126c3148c3d031a02741698aa9058e076c19c812111b623d415b81ee927733fc63283cd078a09cc60d8037069e069c1c18183145224ec2e4850509fa0d8c0c7876b039e073436e85e70e763494669493b98ca09cc60d8037069e069c1c1893b0a0a13f4322854706c60e7c1d4876d19262aa437086ed1a5124ee33a83cd078a306c51485cb043e1a9430a863d031e073c0e381cd0b36179c6668cd30a1e0774115893a9a6b00dc1a78363033e34ce3b987378f621cda698c46d0c5109ce1398c649a1316c42e54273834e0e0c0c1801919fe0874040809d01322aa45988031009e08a468486dd0dd6019c03281d703c203dc6668b930a62050409f85cb0ba206fc2da82730d4934be04485db03f9347e3f2873c9a3b014c689c22f011133ee681872e92d702242edccfb0e79069e013801f1452069c0c88d1f18ca25ac27e85db07ca34741be45db8bb6344a695c471079d176e6498d2b0dc21bb402881a7005e076c033838f0bb63332696c0510046026459880f707ba021c5c9814902aa05346638bdf08e204cc08b45db9a3e31944b584fd0032009c1b4864b034e06445148a2b031e176c14386669a57069c0178d1f18ca25ac2828cff03061cc40ed819c9a3f069c04e809915522cc468f8c931a520f7437586dd0dee08a46884d1f834e0644013801f14520f9468f837c9a5300dc0ed83891a4f01440334d258b5608ac0fe4d238c7a199a690c03703ba143c0ce4d1f89fe34760e7818e9a2b0afc0f7493985720d223bbc4430c1e1e643f387ce8d1f1f8c3bb45db834e0644514818f039e071c2d041a799fe060c00c8c1b0bb614140d181a7013a02640408aa91662013c1148d090dba1dac347893918ca0d3c1b1839507123334649853107ca334468a85f119a524e629b853d199a17ec668468f806200b46328b930a7e14dc29e813f028233346688c3d0d5232fc0f0868f1271346e1c48c928bb7176c68cc0991661345e11f80669a2b009c00f855506f9341607b817a8bb734546828cd10b5233fc2ed496b804e00641b545db87d2060c0138023003e00641b5809d18ca2aa4114804f03fa1cf437086f9011202141ee83e1029205346498cc717be0df42aa8471022e33341e7807d072a176c4b54d159a0a33442d48cff0306334c04c8b3107c608c40fe873d0dc21be4044804f1a2702745544d1180a60222682ccff0306087404e809915522cc4114804f0b9616c46828cd30e7a0f8c3708d0f8df20222686c4031a170cd43388cf69a131cec37b8d0781120ee40fe4d058b4a16c40fe823119a5340e3f186f699ff081400c8081013a02645548b31009e33fa680c7e30e3133fe08e8209045230f40a2813f027232fc5c98bdf08ba028c0a6810d010a33f638d8cfb8fca1be2399c7d70e6533e6202844299ef196426486b285a30cbc33e82d099eb0fdc04a41038572040a679c6590bbe074c2af4cf18ac613dc28c4cef81d2113a676c4f70aa1) (q (ReplayFast.packedGroup 6 0x1a142e44e11809614f41b647d98a5a1f62707c4fb0ab51df628c87b10ef938361148d109c170f1c2e54e098d0a1232703c409089d37661f18dd89c0b11740884e0388ae121a700c50f072a0d8a6ffc19506c537f629c85cf0c8e0db26fdc6470d4937e634786ea9bef173c251836c8e331c646f94df5808203626f9c0a3024e0432075c0eb01de00a26f8cd03010d37be38f86fd010d37b637c80868e331c6467c4deb830a07f26f4c6230a91379e2aa83789a570fcc6954de58c96150a6f1c0550051343e1148d0f1bc3347c2d482290eae00440fe4ddf9bae0d8a6eec0d30c9a06c41598d2c92d708a44b5867c8e8b1d140fe4ddb8f42121a3a2c7450f0937660278d128a4b062c2924db9846207f26ccc4570f09361e22e810e9abf10a43144d5d80920db267cc41d06c9153e2a7837499db02b408b47e7809210b41b647e587de15542f347e3809e021a3eec3ef06f5149629285530a051f5e1f88057012919f62d4822903fd0cbe33e832f059d1f561178d108fa7001c04347d18aaa0df23e7c00901191f3608f8d9882d318bc0b447bb825e36e23dcc6531ab91ed63298cec8aa3194c2a84361869e0d821b2c34f06c90d7e1a7835e86c70d3c1b144438caa110a330c65519f119463288660888b1954222437586a20dd2131c24b04c5099e125826686e70d441b9477f84aa361a3b3c7dd0efd1d963b387648e8b1d9c3a247238ece1c8a388c7670e211c063b387008eaf1f943ab40138fca004a398c7e50e6102a63da80a88f3b1ed43ce47958f6a1e523d8c7cd0f751eb63f387ce8dbf1f9c36f47838fce1ee23b1c7b10ec51b8e3eb86e28ef71f5c3bd47038fc61c0a36dc7e30db51e063f187ac8c1f1f54307477f8fa2183a3bec7d30c1d0f063c083c08eaf1dfc1e047058f060f02381c77d07810a063ab828081531c1405446df8e0602a2009c6df00251b8e37180128db71b6c0094d1187ba34426a3c03f06d50b2632b82c89a73196c6a346b388221aca11cc659047116162c28d389a6f196c69b493d8cb224f236ec6570db919ae32b866a834f0e540d3438186aa0e021bcc35506f11abe32c86ae85ab095416a42d384aa0b4a358c6590d6110561ab84148ccb195c33246638cae198a35ac6590d6902ce12c80b284ef094c13b455d8cb615722afc65b0abd156e32d855a86ff0d541bf437b86aa0dea281c3590a050db61a9836c86d70d4c1b5418f84ae063a677c65d19dd113632e844c889f197422744538cba114a4a7c3531abd1f262c9894e8ef30d4c3bc47af8f921eba6ebc76d0dd937561f783ce9b4b11a46d24dd38a4614cc3144dd186a60ecc1b54dcf8a9a167237ac7670de9373632286a287730edc1dc41bf83d60a7a0dbc1bf003206da6e5c40b08ed369623386288ed31b94390475985021da43ac471b8fca1c6a395c181000236943954dc9856e0d0269fc1810f4734fc3d14dc7875a16721b4c35306d137160d681f29b870d5c1e74dc186a6012c1b54dbf867e30f2615cc250d0e30aa168c25505a11e9e3d387c90ee136f623284a692cb19ec13a496392c6257c35f89649b770ae46d180fe9b730edc34584e7091509362678331049936de3148d9106b20f3a6dacd7f02f136ce07b8b909b6310243144daf83c20ea23e7c7cf0c1d36b60208133015a03625e6c121025e2f326d5c2c714b51d76680875c953b025c54e42ef82420bba6d4c353074e357a6d3c12102562d326d2c7c90de11c266be87888ddf1bb4035c7e50e1101a63eb86ef000301ac00080689b470a541a04da18dde1f5c3a44d9d8706100a252c3531b3a12926cfc42b084a36426cec42b084a364a385c7d70e15366e05181108e331c643f1876a859f09541674d9981ee353c6cbc1791b2b1c643f187248e5b1d9c3964d93879e36462dc85b70c51363e4ba807d11e9363619c817c87730ee416387410e3e043a6c5c025079d362607a80d29b0f19dc1674d8586b218a26c1c0f700c51d7e3f2875e9af7096c0d043b9877235ea6a7c3b71a9d36061a983a51abd0bbe16382ee8ec31f243b04d7f8f921caa6bec7e50f45114632e84509af70b1c0ff4d798c8e1a8a6bbc353008a14dc1b54d75815a1aa26b9c0ad1ae311c408b4d6f8cba1964267471f8f921c7a6b6c055073a0df26b5c2350bd935a612c82570051359e2728cb69acb001c086474b8f621d2a6b1c78f0f560fec1db84869ac30e146494d5f809210b41b44d5d838233b23dfc2bd02091ace076844e859b196419787be84eb196435941a584aa0bdc13b8275059a011c0d280ad00511bde37b87e30dd51e163c283c09ab71db43c446678cae199a21ec657087935663eb86ee9aaf08d40e985e29a47195c69142c98582348a126c0f102c50426126810905913556144828502c519a632b86689aa7118c0ab810c9aa30a541a44d4f814604326a6c6f90edb1f943b6443d8b2e10f26a5c77b0fae1bea3f5c0bf04c91d6e3f5875a9a930cc411a4d47839615720e4c32503911f6629086288393072411a41698ca20aa40b447978666179a3aac6510c5a33e433087d90f2d1ba6374875484cb092c1324d458cb219c435747918fce1e423f0c7e101f1350e1298305055e192413b47d98fd61f6239cc7cd0e71350632286a48fc31b9c3f0427b84a609ea155c2ab0ca2092c317819302d31984131874f0fb5) (ReplayFast.packedGroup 6 0x6406b4423880a108a47cc78d07f5231619f88f9118a02f405d8984918b231445748c786aa3752455c0f704c222aa462c8c50182231a794c05707e20dea6f3c3ef1bcd39ae14a82850209362e6c5811892f70e4c1fd4977802a39aa4bac3dd1df923e645788f3017e23e2034c38300d125ce0ab87e28287050c06a46b589920cd435a40cf828a0202066c0cf019a00a24b8c04b06d925be0278df100cd0ba66478c61070a329216ec2dd12f625cc16c897685bb0b744ba82e312e10b7616e82e912dd3c9e7938c8107263112793c389071a3142073cc61191e0e2455240e381ce038c0144f25872600c40324f1587ae02226fac25304b237d2621cf15188629ea0d0c1dd04c20682791c73703353c86399871c9baf14846d243a99bae0ea278fc0ed00513c762ab83809e37196c32c85ec9e33013c0424f1787ae022a046c05307ba0232621c395071e310a78ac39107160e5c53c4955806a0d822b9c9550ae536866d082489e270f341e28f118cb619642f14f0f805e3c3602780669e1701641be4047808e03426a9c3c9052201746b4499d871a2a8a4b0ce4912af33f46a949558afa16042ba89608aef154c6d245738ae615dc2bf899c8ae7255c2b989549e130fa42014f0782921342782c7d302193c0e77b83850f121db470b4f018672092277fc05306e937b608f8dec9dfb014c1b94df388ba37ca77dc7a709191d963b287aa8e471c8c3d54ef986c21e9c2434ef7870a3afa77ac5a90401353e02883728e0f03dc08f80a3018a1c1c6818d011a9d1c56133871501f119d61c28389152919ce3398675079d07fe11581fe87430e8402a87d09de70e141fd4ef18ce21a82777c62f0ca1187618183448c23184430e84389ddb16c42e64eeb8ce209d26b9c15708c635cc0434ee988ca0fcc1e74dd180963742773c5a51d071a142e6445b9ab2116a22cc05108ae116239cc7390ea133b67418cec9dcb396408b4ee3879a172a770c46b094d3b7e1e684a69dbb01040a080809cab00b472a4edb8862357a76cc4711daf04cc6764ed58dbe0fea769c2c51da311ac08c4df19be21baa767c6570b353b3629787e69d97350c0db4ec98a5e3422763c5b50b6610ac21286289d8b06140094ec38e021e3a27fc0a309fd3b060a680869d7f13941fd46df8dea1e3a140c6df0501374629e8dd09d7b06140ce4ebb8ef61e2a384c709091d3ae622e87569d6f340c3a34eb586aa13f427d802906fe0df41f686b29b270d546c94eb388e205aa758c1b101a93abe37286ff010925ae10583dd12d53ab62d885e89ae71c043c24d4d80620f741c487e31a9a0d8a0adc15b1ae53aae1e2809319d937760228ddc9d37193474d4ea986c61dcc3ba87370dea0674753c00900cd377e1c480311bbd3a961d987789d470b3c33f83ce9d4314143bc4e3b9a6606721edc3db1c753a7e37a80669bbf34a42898dde9d3b001c0314e459c8a172a749c71b1a3e3a4c0864d8988de11b42934365806e144c1b2477780a60f74043445b80620d846c4806488b3116c22c803107120dcc03280dd0eed362620b8d888eef0d841b1837306ea106c27b87769bbb02b46d68ddd01013a6e0d88d2c9c970e9c7254e998766253a74bc4b9087e0dea6c9c3ef1b253a56117808a83fb08a42d481fc9caf046472b81169d2700340fe4d1387c6344a748c41d1c2e1e9c7014e8d8ee21dd438686f51d1a0312744c03500a20e247444e8f8952129c32386730c513a3600380648f33028c3cc4e8b809e00d4744ce551d0f375c70b4e8582d63a0e19681189c2f00d470b4e8182aa136c7334e7f88ea11cc293c5270a7218a26fcc051005a0e3c2a78df91ca939f67018e5f1cf71c043d54d4f809e353a6f6c02d009e395437686eb0e36340c6a74ddb829a1f8a27fc35100a605340098dec839f073c27f818e81e303c4229470388ba1e6426d8d011bb50f7e1ef87028e231c443d54e7986ba21c273bc4271c89057e0af8161053d380e26d8e029ceb04dc739c0ad023139c61e781190cfe0b3a737c1a900511e660a884630219153e1ed854e8f2739141e74519880a13dc21185190f621e4a221c4050886108c3c8879882f711740a6810d1b2a05ea736c45d029a37bc0864e6b803e06ea3cfcd911a551d663ac879e9cd3176c0454e4d86aa3932733ce5f02f639966bf86fc9cc7016c14f4e5f87c2397a6a7c14d1a9e021a730c0a30189397e0aa80869cbb1a6421784aa9cb716c46954e598956046472bc32d0efd395607b80649ca70dd46a580868fa30fbc3e84e518a5e1de2683c229030a341a05bc185040e066c05b86e28b3b15542ce4e4f843a010c0404e4d8b623752718c6431c61392e2978d469c930f840ab808a9c8f034432780d29c8b16d42d986289c870344069864f1a593906326827a9c7f0dd4111854d0bcd36e62d581851b7135ee20b835d1af6035206dc0db033538f66d286290b6a0f3a71dc5ab0ead38e628283629c6f0d4c1e74e3583ae019a3f2c5b10fc938ce6ec86f700c538c615a86669c5f008c0dc4e2d8a7a370206dc25b01ab036c00b80d49c57149c29c83671b4a12ac2e1c5c3079d38a623986289c4f1f043c185189c4b1724711c6991b871a4c6d28dc30c513886195877e9c3f340c7064e1d883a031270dc39d0a7a351a70cc50f06c5385e20e83609c2b103c265844e9c27))) (q (ReplayFast.packedGroup 6 0x36547f54d9782a2365c3cc500381ee2dea753c031039a144c10a81db0eea38ec37a8ea69d1b00c407b8e17083a04b474647658eca0bc2800c43f1a9d19fe33f82d29fff15641c04ffd82423efe1638fbe817302e40cd41f78d66036406982b303ed3fee130819a9ff317fc7fc48f5858e048447a4ff98c0e33420ecc1d90f813fde09081809feb04fc7a74ff3861e0362739c1410955389e0998e728f8313dc71385508f5b1eb43e085668f2b1e543e24fe18f163dfa3b9cfe10ee53fc60a28bf49fdf094c12b81ba84d717e466740fb806e3862055c03b01f602ac06940fd81fa09ac0a14fed83d2079414f4135826a04623cec79d0cc13fae0a88fe49fd316a41078dea878311741e04fe78bf218146734d6789be359a7f2c1211b1905860b087d784661f5a7e6c3f11f993f8610a85a91ec93876091803101ee028c70e4f658dca1cdc75e823f1bd51e8e22e8fe08e4306043d1848e833b03dc3cc87210e3a1cdc6ac819c9cb336b4099846b1dba3d9472c4fe3801a03227f0c123090d3f7e19c826105e106fe0f381be9fbb04ec7edc46b09553f661048121058e07fc3b48fbe878304841e04e8f825a3a3a7ebc0ad0266034a747c41d1c05321674783ce951332141c3839515113216642838915353f560998f7c9fa73f041c98f5187222a8a73ac46b1ea139be2358e74867b0cf40be41b3836639ba717c0171c5d3f46129825703793f3e1e685cc9f9b196c32e805707013f2e26b84e315693f262878fc7830a38ea7e2c65b070117d655385f515513f0e7d58f7e9f83328c1ca8a9487bf115c2d583de9f7f118c0a8810e9f7b096412a81189c5311d47144fbb879a173a7a8cd75026e3d427dcc3b506f93ede00d802703693ed6309861f0a8d3d6e27984a89d9f196c7674f3d8db61baa78ec6450a8d3bf61b18d5b9ab60fea137c26f036d38ee01b8e3a9d6b0f9479e41a18066068238ac2a70e29186e30d8eb49ae70f846b944ff87ba13fa736c1231cd91c6601a871882f7048c0bd4de184163782683c2071a0d39a61188e689def08247ad496f87c225ba700c3d31ded37766ee8dd492d7014c4b5470382461c0a6b2c3dd1df90eee22e8d64802300441dd499d87162672383c02d0e0d354e1478d528c3b0abc30e4cf9805e3802054c251015119f6105867c849700d467c4169849605a22ebc5630bad3bfe1ee8efe9ddf0fbc78e47b985523bba2b3c5670f713ece02283688a4b16dc29246b38cba1aca7d8c3c70b993ebe36d86eb00cd3eb623588c69f57356c1b14fa981ca05aa11dc32504753e9e15783489f4b1b8c37d47978f2e178a7d1c04501013e8607b80c29aeb04dc6ba4d47873a351a1d2c3a51a8d3c960288f249d230f4c1c68f329a9704b47484d1d80a60f746a58d1c9f3f14c40dc4f9d8582199a1f6c3ed079d3e6e1c281cc9f331ccc39f449389260f3a1fdc3d509ae0fea7bfc3d51efd3e5e0278e5e9f2b115c2454f93879e36161ab8d849f230e540f08e21034d39660a080ad08d6396476b4799823e1e627c7c21d0b9d3e36099815a9cc3047c7304f8b8c82198a7c4c7050dd50676031800903391d2639987489f0f0e8c6bb4f85874614bc1b548f9890e0f541f588f89d2f0f8474b4f83807e0e741b44d178ed61dd468186f51a2e022271dce3b06c53e060ed8207009e00bc68380669eff137c1fd4efd87123bf21dec15507c2136c22b83bc9d3f0f5c75f4e6780820202683c6eb1a061bb468f8d069c433a7c3ba454f871e153a2f5c1551ccd0bf617e8e208bcb17ac1e385e49efb02b408a45e18bba17841e74f7b8966398a2ebc1c50bae1ed27bcc32b04693dde31a82649a5b19246964f758576348a7b9c4a109e93dc619585e89edf38c439e81ba9edb048c0424e6987c639a46dc4f6b82aa2f5a7b0c39f0fa104367b0810c9ed30c9c1a24277856a09da7b3c2b50c8634b2382c3dd0e093d9618784aa9ec706140cd4f61876e021a7afc14d02a22ca27aec69f0b99352e6a5854e89730a5422743bd877a12e23d9c7010f653d6e22e82c71aca1da40ff4307860e0d1a7acc1451e9d3d5e09d80809a4b06146924f558d3a18a2269c46507ce134a7a9c0570051134e27584d28f9b04940a6833901ee1f324b9c3e112e53d3e0218f4e8f9b1f340bc8e650fc53d460ac80ad1ce13d3e10c80809a0b04b468241ff8b5607fa7a6c2bd03dd3d2e14c81ee9be30f2c01440659be2019200fc01f0a8a0df27a4c05506f90ef63d98701010d0eee1dd800f077a359416387210dca08026b2c2c702520442042c14d02fa1c9c392871b1a06022c04283b71ac93d1e0978d8c9e8b08a40444f438a7614a43144f4186121a9a4b7c15512dd3cfe1fb80570aae0df26c5c4750596362a783c3dd1e0d3cf61cf84030982379a79dc5b11dd225941e74e3f8a621c7e10e8d088e0b014c681868f1c7e0222138c1b9036e062c1388628878316a410882c707821c1438f86e50222003477a4f3988ba048c0864f3780620e4c1b04f35874e351a74bc4570f02340c26d8e5f02aa013474b4f078d1e340c0298efd010e10fc7834f3380a20dd2242c7a709093cc629885d09e5f0e641b44f2d8c8e10da795c24102f9398e070866080b301647314ee182763b8207fc071057a03fa76ac07302013756022836c930b3b54032402380a20e2403240198046) (q (ReplayFast.packedGroup 6 0x3cc2294bef987a0b1c5f7457b8af63d52733c13f1ccd3b5e149828503dd3a8e0188f9099f700bc67d479386a636243c9415d88e23b5c713815d132a3a8a864c21d0a7a384421484311c89431e1eb87d31d3d3f260ef8fc8a00313443479000a18b1ddc7618ef2a18716c41f98e36a18317a42f181d30ab9116e3b6845a9c570f1471550bf80a642d24c2c0511309420e6c89082a17b0f3438250bb89d642e61f3840299ff191c67f4cf5846633d2733c21f1ccd33e678686ed0eda33e285bc2b11a5904161438299020942d67bf8ec31cbd16f601f85bc9f5f0d44028838d1f5d349e01781db1a4d421601f839d00aa01da533ca67209f076c80fc1e11829299e53b81dd14cd264636089909ea3413c7a84f1d86a63c727f3c5ff1fcd2a2680f8a889bbb04cc6ee43db86a20f6a692c2071a4914a629490849fdf02643074ced815a33b2507ca29141d35ee01b8d7a9c570d4c71542719fde09c2687c20b1a1d429e33c83ce99f7383467d90a692c3028c0938960a16710a46e94f65840e3d92858cd030f5942be1d38d768fa71e243e98786a15b053446b50ab805e076c0334e3d8a4238f2854c3630f4e122a842c18b0aae4212853d07703b6081c1c18ea11d793c3e0ed8f0e9bff00c46ac876f1bfe3c324c2c3d3071a26122a1c6230a85429610e85caa1471e5c11a50a18aaa393484fc5e30f2e259284ecd2907123e2284dc0451f0942661c48704a12f188c30a8436a12b1b747c58d5ca1270e8c7845091885a0124797508f873e3c2274ac3e31d2936d66da86fca11b0de4703cf0b1c0d422e7958c750c0631f2795c5fd0bf631e269ec6451a7a15224c8c6b70d7e264275bccbf18ca10745c94e8184523adc7a24e59825a3a026a3c42d1cb1186e2358137094d04d623a81348b7b351c1ce80550c3616f23d5c15509ae115c24387a10f56340c3968f2b011542266ea8fa30b8e12aa1f6c47106aa0fb2101c5db0405421e10f80ce8fa71c6c68187d29b3f005402d8e0f06d51df67d9866d9b3e420a2decd471bca3e0a27cc4f90b7a19b43be499582723d3a3d6c14d0eed1e5610387948e730aec31f866683c7098c39c81e28ca7194c27b87ac874b14f41d2498fa10e26544c786c513410b7610982dc932b1b0c36c8994a10f1b5436986bd1325136626c8cbf09ae32a226cc4d909ba327a271ccc71942138c65b50858b66140a841c3531dd1131626284bf079d402e027814d1cda000c032441189ce402a076c41101da02ca840c6410ccd41fe51489f2a0fb0ca41918682a0f7015c1f8837ca0ef076c83b4257851e0a0c83a82570a6207d283cc6190c4e094c12c843301b125ee1c98fab12f5095e12b8253043a393c03c81bca0ef013c6838f0c8acf07742b3507584ae094c021821d0369107e20f87c09ea7095c12c83551ea541ce2d88ee8a0e310dc6ea506f872e1cba514c607145141b629785c89d6f3adc124506b809e3d12834c05320ad3c0e1e98f02a0cf171c2a4408f84aa096408a8fbd011e0f246b448cd80fa2332832c1391d653fa62ed8fe89dcf3b9c2455063871a3952476c07d11d937d62168df4a0c30d4c0228d68833f00cc0cf505f8072378a759c28d0522095412c81151d663ef282acd7d090d378e12b825906aa378a6fac1411be904f609e9054a0bb0a0c1488104a0b704140685059843e020282bc0a31cd941562358fbc9c7b14b471e504f8726413a7a8cf5114f9414e6778380826b02b41658134a0a31934314504f872e317a6ebc52d1bad371e0dc81890abe371a826c38514f9412e21f8414a093253c3f385370765153e20b8fb2850301442a740df81be0a02054c0df0151411e0568134a08b192413d48399066065c41c50438c421a8a820c03302560984061419f84c2067a81fc7310e4d083e1078ebc8ed31da4085501d806e083c80e4f1d86b20f2c2e68f1d0b9540f60728e429f271a4c34c85c51f2540ee24d85ce8033151c326864b00313d560cb8c148d2f1a5c7aa410f8216043c00683bf0401158e2b18efea073013c72a50379d66046279cc41d19751f4e0a687d31e7140d61b185050ba13bce1e98ef2a02713a46494fcb87ce13ac8094aab9f962aac26e8ab0a0671cc40cd503189aa100a817c3cd0955373e2828dcea05b0f840324dbd89d636f2815c14d1e7140a634f85cea04f05543bb5025865217a2811c25304ae06d2810cd230cce1904255444381ba110a77ac2c71dea0034085501f87220e141c98a90a03b144c7f48f991d79406e1728c3ca03311dc1e7501795420e2464550158cea0d6c7938a8a9a37346c55449b5872a32e21c3c9b5202a0e1c5455015954626d61ca838919190dfe02a837e936726d44d9829e80b30164225838080cb013c03247c58cb21792285c5130a1630523cec79d0f8916761cf859ca02711947835011993e10745bd500f96360e1458a4fdb826e3f6a803d007089d036e00480daa01b15342cf460f9ff232942fe860e9f2b136c7ca460f9ff232a20adc13702b502a6054860ea0170cfc0c0417f89c20cfc0bf50098a1e38ea38cc45d0e3107fe16381fe875300c40d381e10751177e2ef859a8e473f1c3918df2a00f10240694fc788ba107409384868f2b08ac2d581850e89159e28782071f8d108e21187950acd1f1e19283428b831f1c2e0500589e63b827dfc1211f7e) (ReplayFast.packedGroup 6 0x17e451a85ff0c0a28a41e5835906ae0f0c6e18ceb19d238943b787d90d2617326e1c1910bf228d451483cb06b20f0c8868e250ede3c74776852d1b8544362ff8cd08edf00dc2fc8a3514520f2c1ac83c31c4a14141b1876f0f160f0c1e48f931de6135403e84a8946b0f2c1e18a3490071fbc40180bb106528d67888a349ac30d4c1aa8d6118c9442e1aa8353075544260f08baea20f0d4c63251059012218c172887693370d1c727899b181e0cfc882499b840a0d1c61882c5013e266c1a991071609266e61882c5040a266c883c185220d266e012835500f6403c592833f10d221dc039899b01a1441e1aa8229011a321c19d910590f2440e35c88769c1f0fd42378e0e99f3077c1ca8cf89aa30a246a8510188d63932821c61720850f662d883e90bd1021e1ec805302aa021c7328d8c9dfb00c4228c3931df90fb622783ed08a143fe0e98d370bc5121620e8485049543f677d824aa023404462850fb88da3d0a87cc46f1e8515162a28c50a1ef08a458850f583c225ba879c2930aba1e5a878cd8906d543be03885a0a1db0f8422b8d0e9df300b420e83951df143ae1cd8de68f7f01c43df50e98ce218f435150e7894637ea872c2191f45438e42786cb10991f8615687e10c5933c620584328c5b18b4328444584c611146785097a12e37927bbc30f03552d1e23284a88fe70a9c7bb40bd818202f43f9471386c2255401b8b57168e1eb456044bf897e1c4a408c801100a065c40850e1843e3fba86fc2af06020d0a7b4cd551ed1074e2f181d30bd13bd629e85ca8f671ecc25d4db78b62178a305c427085e36da28fcc691dea2ff228dc51b0c16147a4b0c22912c142f684682728fa31f446f3801503ed42b636e8f8b06d9321601f83a71e6a0da42918533084a369434b84a89347369464249a18cba196c1bc49939342268c36589929b2336942128d911c6d42a6144828502d509960608264a11b119c1e28e3c9b1336248615047855e0adc0dd4e3b830a091c71d50378796087c7ffcfc10b990c867e0821f064128ae72b8a2a9fd3191c219499b843a3d9c197899b10e93f0634a869b1b093ee619c84e511f53d2e1c98ea980623aa276bced71b913c7e1e9838d1d7d35e63398d789e2b0a4c14281f49e0f2cac71f8ee78bf22cba761c5cd0b961a1428290a89d3f0f5c0438ec31d3d3a8e6be8ee70ead23e626b845711f11e361f5878d07f539de1f9876b217a351272ecd1f1a4937fe1da8f3e9a2f013c1eb80310726345a6f5c40f099611da4b9c6071879255e4ab897286970d2c6ea4d45870a1dac3b78f070f1613547794c4b888e0e02621c3e708da0f3a61fc3cd1cba39da318c63109f130ae1c9804f1bfe1bec78a4c25873238b25f1c03906ed2eee0278ea286fb016c2ac837c89330fdc24c4bb38c8e102c21b4baf809e3c3437b8d12894b15548464499893e126425184a495130e8c1b54a07876a3ca23d8c6950c511d4615d90808e270ca44b246438c823e7213bc64304ed03ce0798f1e888b1ec43a840f981ba03e2202c0dd080a02fc222871301f119e633c8d450b9926ce30c8627134f1274219496387123cca0bdc0a302f51e162d383e30f09153e6f6854f0e0d0fc602b83f11f7125364a689630d761b2c36889a093371adc43c49999a4a1b9437f87d4932f28a4503495d87321de24adcd1f1bd5243e827828f051a0a0c14889b303ba269a486c2291fd238323c9c5390f25242614981f0920f11c482348e986a617342a447df864a0d223c8c3690a8d062601e81888c1b048c856456f84523db228ec123025a2d2223fc47f0add12c62588a891885120604d860e88ff1204241847f133512064cc8481132d10863ef87db0f621e4428e860d0841138e1058bfe88fb23a4271848108fa2382474c95d12be11fc47444e389c6238a482c3c9005106260f28188920700e40404901883a2d3a190c3cb0b9d04261908108896b017c04f44b3896612d247fc8ff025e30e247fcc3902422f8a47ec18b0c51239e473812f02422eea473cc2502462eba472c0090e892366618813102522d32271c95b0906257a26cc4d909c5235e02d83ef1ffd06260c481b891ab0f24253458382462b5a2a2cf511f810dfe1bf837b07de15122b8c571185630e22b8c68b0d1231a22b7c8fd120a11f447f456d8ada2ecc0918c3e89632a242588c4b071a315a2b6c12f02422f8225bc32702c512ce259856d0b062392259c8df0ade24020b1c4b302c512d648188e70ae2243a259d037022912c65448a80857b0af42588907096e2432258c4b50966242215ec8d711aa12c446c40ff857a03fc0388f4a8a9f0e0c2a750dd9e0e1baa707c5b9079d07561bc837b09f607543148e0f08ea16e446350db84423e8a6e6c46506a605043f3842d211239cc3398dcca1b3013c1de50d78e023e5a816c155205943563cb8eeaa1a7198c36e863d0b9143460aa8e94835706ac85b50cf893a10d233cc6790d5d3dae1a783de84e70fdc139470989ca1c2475f4f5f9ebe3dac56e50cd805e018a80fd0cd203e29c2866c1dd03b62ab277ac5130a1a319a2edc71b1a3e3bd2046c08d0bb607ea5d3cbf3058e2e9a218c4311ba903c626180f08c47188c30f8476a033184c30f85488a03009c0c786230c3e140480c50cb8c4618542194f918992059a229c58d1a710dde359802906ee)))) (q (q (ReplayFast.packedGroup 6 0x29c43b88750d6e1b2443c86b510dd06ae0d78b19014e06ac2cac30305b70f2c2c985c88357029c0d781ab04aa0cbc3bf8677052e361431e83208357165485b80a7035e0d4c0d582db0d060cfc41a42db85b60cec43141ab814e06ac053835314e6210c30382291862026457c4803857e348a0d5c33b03551a0e1038bf28b2b33a458c458f86b20f0c1aa855f0b1e343475641af835e0d1a27cc3cb0786179c2c485c8835f200c58c8b4509f2165417982b707960f241ab8349051a0ca434181ae90072d1415b8297069116561e585cc89f32d1415b8b19014e2de41a1830b060a0c245ca869f07960d4c00d85cb0a6216542c484f91f820a3c4ef9079138607bc10390ef100513e61a9865913c2081c27c4b958796164c2e54b79852e0a345a94b4596f220bc5a280a70d7a3dd44154b7996f22d141a9801b0cb20ca41a18fc10612408c4ef8207103d2de65a28b5585160a0c5a9cfc1068d2d16053882d0d8e1ae4415882f164b0aec3e14abd957a20b2368c6cb0da2223258cca5906a6317a55ec6c7105524ee143893a95630d641aa88731a72209254ec34910e929ce19f80a6889b13042264a6587960d641e1835521e5296630180a694971b540534a2b8cb2284e3388d84942302fc5aa49eb86a60d5403a83ae93d308ac87b49d3a1c6210a4e8c63f0a8d266e42686c7109d20fe0538d3b1ece1dce33883208edf139c2748c528d270f2c1e482bb20fa0d1229ac535111a1b1c4474569902a1b1c40945358d9a1b4c44f44f9907e1af441d432186421b1436a88a086571b1436788a2864321e435e887486070c0c43b86c710e90c0e36a86cf113d0bfe36a888c85eb0f2c7ff42b1856e1f7a0d8cfc71cc205cc6f941af8fb217220adc5690ad620aa053c3c9004a0d5434980a7190e056c65a8fef164a06c403e81af187a0d1c19c880902422f4c08c81f9858a25aa0d7cf4f035d06c61aa8693014e321c0ad8fef164a014c1ee801b010206c4067813f027232bc5c3905717a506be4868c0e82b71a4c05383c9004a06bc10f807d187a0d1c19c8809024204bc0958bd3195e2e1c08c81171cae12a4197814909e6056c4cd41af835e06c661e834706721dba0d7c01b01021a4c0538a111426441c733908702720c845c38caf17a6141412587190ee205343868b251c3a2a72053c3cb0036029c0d881af068e087c82c830b0b9906c605381b1043e2d120d8c0a700362d14733908707960d4c1ab85cb0b9a191421d82451d6e20da0d7c0a707960d5c0d88c3d035e33a40fc8255056220d42e585cd0cee1f6410989ea856307e405381af19d206c41e583c3065e13e442982b1104a08fc4218099046e0cac6ab42b1a16e0ac474d85c883f306c461e886303f20bd441281ab80fa218c404910505c206ac42942f5814e218c0fc81b1187a0f241e18025047e210c04c807d046e202408c9105183e0b844298121025e094c7c98be483f3029c0d78ce9036230f41e588350b9a0b6c85b8cea835f06c461e80a707960bd441a81f910c6172c78e82db048606bc41242f5814e027410e81f3104a413c5398aba83f3095404e80a707960d5c41a85cd0cee172c78e8f4304860a2c14d81f5104906c605383cb0036087c82c81b105fe17320d8c0a7043e20d404c809d10c6081c0fc8843046e307c81b825713d1029e04e80a719a21dcc17a8303013a1dcc17a8cd1014e0f240128c3d042e20d403e85350232395c1a6887710a606c42df88708a6b02743b982f5014e334461e8217106a01f4404812117bd13e661e807d069b0f24012880905d628ac43b43038432082c41a42f587960f24013801b068e3d3c10c830305ea0c2c7db81bd056e0d2414b828d06523c5434185351b09029e04e910706aa1dcc0538339187a3fd47ac8fef1579029e3b98191013a441c1aa8339187a3d3c4ca8ff51eb204747f780a7152629945588a4b14b2028c1ee80531cd9029e1a68355014e2de458c8c9917920ea620e8706814f0e2402883a917462b4c4e889d316a62e541ee87ad029a11748058e6d0df235340bb80a71afa1d5c28884f909152e8e7468be51bda2cea5a2c33918792af655e8c7d19ba2d147458ba288b71be422d86fa8ee70274883877306aa346a63ecc9d07122af23b9c09d220e306c01b8773157a41dc04c8b448ee700dc2898773039929ce0f081dd14e50b7e73c886a85b70b6c41a82df10a50b6e16d82d91065307e1e583c3146b196c14b829b0cb235aa3b7c20910691a4e6b085f9146a17fc3028a2907960f241ac835307861a4c63c8c7f18fa40dc60f8c3d068e084c19c88351c7621a2349c5f9146a17fc51483cb07920d641e183550d26327481b8c1f187a0d1c3b782130672337c7128f9300fa0614282887710120bac69a46938d26443460fc5f9146a181451483f906a60d5481b8c3d068e0ce44348c1f075e305403a821d104a370e1218834983f28a42fc8a35206e0d1c61e833910d20f2c1e48359078633a460f8dc31c77337c03e8e251f26161c882832f1b6d370e1e585cb106a1654675c243104933a61e5853121491a4e3498ce91ff2337e51485f9146a40dc1a38c3d0c0a0f2c1e483c3004a0ce4434807d101204840978be519be336c08c8e57065e17242c38db699d317e451a8a2907f2183c3b7c3cb206e172c61e83470a0a084c71d88348d27) (q (ReplayFast.packedGroup 6 0x38c413e42fb804e006c7b74239820e13e404a809b014e128443786c30da621e48748874836b041c27c80950136029c0da823909421914351886f0ce2098e36188788473025404d80a710ee0d4c6308689184506d60c8810708f213e404a82d7036a0c4c18682fb035a21dc4298863104a18d433782a504c61ba43f486910bfa029a0dac09501360d4c11c8834820f13e404a809b014e009c00d8a73020e21dc35383110626138c0da81bd0c8a1f243b986a089c70254083887701361a9c18988350622214c1a98d3d10e206642714107812a026c05383530b2a161408388710a3e1a1c630458586a6029c04d85950b1e16142b880950c72146c4388371104a065c0ca85de86e316342cb887310d21b3435c837110de21e4226886c8c73029c34280950605177e41a830d10a516560538685012a0c0c053809b0b0a1a1404a86cd0d7221bc43c844d10da38c404a809b06a6422c13ec0a7004e006c2ca827d10d2165c0dd4595804e006c13f837103761634439458f97fe1a1c5fe458586a60d546268687188d11361ab83550899138e1a984e28af70c347b3451d8c8210ca28dc35906a618fc2a4451786b20d4c2a085490b263eda27cc517102613e4718880489f3145c40984f9012a202404d80a70036009412d851b0fda034428e88150c7a3bc42aec6c5102d147612d8517102613e404a88090136029c1ac835306ae1a1435d8571102e0c646308d2f0d0e19045b680bf1015146e28b8813012a202405382c90d9e205228bc0951496202227cc0951012029c27c86d5102513e604a8809014e13e436c880e89f3025440484f905921fb424e880b004a006c06983531c62201405f8b6a89f3029c1e4835300360d5c012881509561b2c40986431c6219040d5449793861a5a182c305092d0bd61e583c3047b0c9481240958136029c1e48353003600941a3823d060e0c041798309023202541a482bb057215a406885fd1782047c5b9409587960d4c01083c3064a0ca419385e9012a27a442886b9109d08f604d80a707960d641a9802107860d5411e834905260c9419483270bd202544f4855f10a2212c2ea85fd18f508f61a380a705760adc27c8abd05d60bd411e899a89f3006c17ec30b01010bd61a3801b050a0a1c06782f5013208d2175c2eb10790bd605382bb09ea14d2175c6c710750b3626482cc84cf20b444088950af6217a120c35306aa438428e8f4f17fa2c24623890d18d108e61058c608357034421c409b814e0d4c52c82390136181c62b409b8136099c192893914b208e40d580a7068e0d4c4fc89fb03ae006c0108fc105ea090429a821b0802413c03b8a8084cf08e404d826707960d641e1835514ca0d24143855d0bcd099e11c80a714b20d4c2fb8c76847308e41e585cd0136087c1a34239813608e45aa809b0356090c11f87df106108e604d8f7501360c2449d81ab03ae171c7678a590b76029c1e5835907860d542cd82390abe3ab419287c721be0a0c15082b91c4613e413388970d7a224a133c35306ae065c31c851b0f7a1e0c37487db04ce02d417582fd0877191c21d44f990ba1af443042fd910a1af444442eb817e19443fc42398356075c2e38ecf01360c241e5835907860d54194867119e6437c1a181af05060ae47118dfb047e006c01280d706a6212442087f1108e065c508409b94e606ac0eb80a706a60bac17e84f901360c8432c8303047e17dc7e085c71086177c4ff409b8cae0bac17e821b14e606ac1a9823f1086145c7e08239051a0a3c04d907e8a2f29cc27c82eb05fa086c0d581d7014e0f2c1a9801b00420d542e4852d04fa164413f8f9d17ee01dc0ed8a7889f30bac52c80a706a627ec4fc8fc104820c0a17eca731b8606aa175ca730356075c1a982eb106a0bf427c82090d0513e6013801b1f3d0bf653982eb106a29641a98209184d0bae53981ab014e0f2c1ac835306aa087411f884300fa202427c885305fa172443b83030c7e151c13e82eb04fe308217ec3c906a600942e382fd1cae21c44318197174d13e605383cb06b20f0c1298f6706060c842e3883f0cb2389227bcc31058e2eda199c8390326065442d427f90ee029c1ab83550606161436686b910e621bc43c8371089a21b213ec8690b220c0a120c3cb06b20d4c2e685c90436274211cc35304723f044d581db13c108e64d481db13bd06be013801b0a6206ea04dc09b046906ae5398241035e2c6405383cb06a60d5c41281ab172a20d419086590ce2172c29887d9040e277a0d5c1af104a090405381ab10060c820d5c1af048220947bb88530b8e21c431c81ab14b216ec053835906aa33cc199887304723bac27b85d30a2e1edc38b855104fa09fc27c880310e913e6257835306ae1b4c43784c110da1d5443582db8c8e269a120c1af1632029c2ca81af014e2094367882c835706bc0d58825048220820d5c1af1632029c0d584f91086163c16d89d28b1f029c36288510cb20f2c1e18fc1051a08e42f386d50b1a213227cc1ab035e2c6405383cb06a60f0c27c858f0642195c7e085e9045627fa2c7c35300420f0c32c858f1f82025411489bc8b1f0f2c1a983c30cb21ad47e085e7051e163c83f46b5866a08e227cc1af1632029c1a98021078613e416d89e9012a1adc364889f0dae1b0444786b511451b2605386d10d961aec35a88a08d6f) (ReplayFast.packedGroup 6 0x24e46a88815059a1fec0b68f9110390cae29a80a6860b018442f82eb06523e9a171c077202908fe3228a2a8377137c65140bb817621fc0dd88830d7a029a0ddc1bb017621fc05386d510d20adc3e140bb8176220c030832b110102ee0dd82bf0176348c44040bb87860f2c0dd80bb0d56178c43e85d50d0a0b8c43d85c90b7e333a0ddc1bb00c222020ddc1bb10fe209c053832b11061b1443482bb0fbe08fc42241bb904e009c00d865f0afe0df42d1887b00c2220405386d50d7a21a44418329060a21540dd8f5486fb029c03086d50d7a2204434888306e319141a6c32914560d1614183488667221443f835d11250cae31e8327832a28aa18cc1ad20cd0c5612986490c5108e611c886f0da621d2120c24106290c3636186bd11190b6e1a9835705b50c0e3238a2a85ff0e2454c42fb8d7a1b4c4484163864e03940b142f586b20d5c129905085c7164c17142eb94e6018443b426580c2099445142e387960d641a982e30c7e06b42e6854085c70d641a989d080b30a4402c424189aa090215ac63f0a2d008e018802283ff08240ff42ad86ae310a153c2a70fd50a9602a837e84ff0ab4316427d80823f5a0f1c3ef06f90186342806083430edc22c419d805a067205bc733016d065e2338f5a80b30a2402c4193805a3e8200cc4fd0031056e08f8d968213084c0d040bb86b20d542294061814e065c0308534812301cc1d6406184fe029c0cb8061054a266a030c19700c2029c132827d0652196415a834706920a0c048805f0802027c81b8fee8123065c03080a704ca09f41948349055e217431a835506b233cc44c82b7157a070415c87f902b60a841a382d71aa200940f1819305d60c1c179881310ca02ec33787f30e9a1d6c084881b012212da15ac19700c2099404a80a706b2006c010835504fa0ca413f887f06920adc15c8077054a213467985a1070d0a960cb8061014e099413e832906920adc11f8abc84ff1b1c053427d8d8e22820cbc27d0356018415d865704ca02541ac835504fe1a4c1a2828d05260ca419182f51b0a38c443088670abe18ac31f82e3036a10f40cb427f84fa018415d826507960f0c16b827f017a10f42c585911c62199c3158613032e0ca435887df0bcd066619988291046066440f4197905e227444b88610b7e0a940cb844484ff09f40d5806104ca025413f8739036909fe592806084fb018415d8265014e1f0c13e406194e6029c03086cd10dd01861a68a73056a214c31a80a700c221a405e843d0b2215842c5882510e221cc0cb81c10b7e17dc3e0406194e6099443c844d10da06ac435809506ba21c43e4863f04fe20947ce82a50fea018420242b59c620d3213ec6cd1121099605382650d7a1ae444f4265812a029c013801b04ca09f40d582fb1c620bfc3358739112a0d7415a888085ff1ae405342b5887a162c0dd82b485f71ae444342b58d560f0c1e585e3014e1ae444a885f105a226c0cb85d5183109f635c86c3111d09965399103014d098e443835d112906ae1a9801b06ae009432186412102041c15a81aa836b220c44b835d1111041e1a98357093e1472060c33519ed02f61a9835508020eaa04dc0bd10ae02ec3fb4095814e0bec0da832b020e047413281b5061a0c0c17f80950136029c1a9887710a631843438b6d017603043fa864310d506d617d8095014e06d418c824184fa098a0dac24104ca195c1ac8357036a090424e8265059218f418682ff020e047404a809b014e0f241a980250d4619dc08c837116be04845a44371823a231218cc2fb012a029c18ac27d10dd0906132863d061a0bfc083811d012a026c1e583c30d4e1a846c5867704820c52186c2ff04ca041c08e801b004a0c3217dc2ff04ca041c08e801b004a0bec186c0d90c86034217dc095061a29cc429887704ca041c08e809b014e0d641a98357060615c418c8d2f0c8221ac24182fa861b0994083811d01360f2431e867114561a84141902086070f241a983570956190421c42ff9c62099617f8a4b012a029c181809510ea10ec186809b014e0dc451586450c9221c413285790aca2ac221dc0a7012a0c82186c095061a0d3618180a6859b0f240128119059a045a186c56105fe099404a80a704a61924515832084cb041c08e8095014e006c012826501b2191c186849d0daa0d4c43786bf13ea27dc5098878861b041c08e801b004a0364168c64706a60d5c2194265820e025404d835306ae292c42982a90c5e0b4435382d70f721f6c3a78265087621aa168c0a7013602540838371023a0d4c16888790d7e21bc24e886b01820c345af82e1069a218a1b8c3530bfa27f2168c6710cb204741e4835906a60d5c01286971b0a191c43584a70182342c5af811705c20b44431430d86b20d4c1ab89c5092d0bfe0538095067e21d217cc6490cee0be435142fb81822db213ec6d90d8a224211cc6d905fd06d634b81958506348a083c0a7067e025404d80a706b20d4c0da81070a92146c3228302820f025443881b5020e13e404a809b014e0d4c1aa823910ee0c0c2df8c4d17fe09f44128197032a214c2bd883484fb025405383710e7908e6250886f0d861b4c43c8875028a43a20dac4f9004e006c0da823904fa0c4418981bc847308e413ec095036a21c443b809b014e0d4c1aa83030d9a1ae42df886f10f23134226886d05f6))) (q (ReplayFast.packedGroup 6 0xfe43c487870eda1a3c1b18e91075a373a0d6cedd085a050475887e68357253c21681410fce38ac84441a18d1e35640d041a58dbe0fea0cfc01b0b620fdc85e8e248333185c23b4195843a38b476483b282e3093c12886da82db072c2c48d3681df192c6d840e582823b7423580c6819709847f1819e818f006c05680411c4e045c676816b215203940778e47034a0342001c0cb0006031a0a1c30f028503c600d813708d602b472b8ced1aea010473884a91d56131c070d0a9207a05aa05fc01b12ca429c13a40bd871a349a04ac3e507320dec6cf8378804317e4631401b812a008400d82ea81770f4c7798ebb06e9029e64d8b3f19c242fc6594091960204fc567406180a60ef2013cf6b0f0d006e030801b0042009c3a8889e804f008432f832b00361d440138401012200841328751014e018427a84f30ff6127c264856902da207200dc02101760ca400d8561017e02f41838349068e029c030883d055e0adc55e82d7113e0aac42f40dd997617fc64f40918802024205fcb250175006e05d83290042006c05e830700c2221c05f885f0c3a020205fc0610cd600841a98355004e227c22684010122222c1d789eb0ff6037402f882d017e15fc3f040bd817600840538b250a6902ee010826481373ce45c740478512368a012caa501ee2e3a010c021004a009c20080a7047203841a68047004200940138401014e08e434e8346808f008401280270802029c11c80f100361a9c7a082fc804b3dd431e83271c620d64012865706ae18f433382830d2e0b4405380f10042090420081b50a36086415a4025817618f4078802107920f0c01286a70cc60b247188667057e02f42c8851b080612840d581ad0232011c04d8107969e04845b140bd8c7a38c416480f10d4e029c8748021020e128405e410786a6006c1ab802501a210e446a8401036903c601080f10802009c31e80a70356041c515819505760afc0da85c702e1065601080f10802348c0134171848e20bc3628824820f00840788401032a009a078c0f10ce2041c0ca82cc820f029c078865904720c145a940f980ea07d205dc2550cee0b32010c021017603c605380e1017b3dd41204021817a38c401080bb017a3dcc012809100360b6c0698d4305bd02f67b9802101220d4c00d802506aa098c0d780d1017a19dc867880b100a20243f6863b047e0a8c15380bf0ea61b9c083805f02e203e43fe80f1101902f61a98021004a006c06890cf04c602ec0cc80a701360f0c19085fd0bee02f45c18b850b1636da0d7c02106a6006c01282e305ce034486782f5013606ba17ac0250036034440588050fda28a405f89c685cf01cc82e42e384c602ec16682df8642029a166c6570c7a3612131c60f068e1a7c27a40bb8176183a11fc2e705b2201a0d7ca29138d02ee010835306aa02ec03a83ac817702ec4cb8302820f0d541a983ac81230d4c1aa8090817700841a983550122196433883090036009406b80bb020e08fc2e38a29138e081c41b8833017e1fba083c1070333181c05341078cb219c418480bb004a006c06b83cb06b20f0c0838e250d3e0a0c14689c7014e30c41a182610676214a083c6590ce20c240cc80250036035c03e88110136271c5be8d851f82236431e80a7059a041a05dc659017619c418481af0582098c6c242c19452278a131c63d0d321a6c05384f5020f0d1c11c40bba216008601382fb061a0bd416083cb004202ec2e583148177008405382f5004e06d408382408043098c01380bb003600841aa87c905c50b06053802706260d1c16f82c10b8e1a9c87484a104810b7e18980a7020e439c338824085830c4c1a380a701760cfc16f426380c2009c16086430cce009c05d863d0c7e098a17fc2ff070a0e4c54742ff85fe320a18ac0a7004e0bac31e8a2b0bfa283a186cf75004d0bd617a860e836b02ec16f86c503690bd617a80a70792006c1828a291f7a275419f88090242416461842f5814e009c186863d05ea195c05d83cb07920d6400d8357078600941aa862914563f04711867702320c541208f9d0356034418c82a901360e145a58b7702522d8218cc55d10110c5632b8b52861b009c17dc265164a0baa17ace31004d0aa65e68c3084cf04e482c4247848e370a0d6c801048e20220b4c2b71b9206b44844027804e006c053826502d20c82070c30d05f62282060c5f11995009e07080c105d60ca41a482eb00c2009c00d82b7055e411c2d1826681c30d4c15480e113660c0a070c0a701c2030436a83328553038419b8239014d038632c86710612030405d82a901c2216c1ae8857062a0bd4053431586060d4c4d9430986b20d5c18a42f58da62162154c0c1066621d4182830281c3030405d801b01c20c0c16f8169868e0c2c184808081c30aa414682830176029c1a480e0818305a45258319017605a4060823f0cb219c417a88530552029c070c57d051a19c41a9823904ea342c26084af103221b40708755136621aa18cc37101810c16146834482d3030411f828d05062a74322835906a6091c122882b063220ea038c0711e99030605d830506560bac030889f068e0184194825b07960b5c18385cd06fa24f4060816910390df61ac83530c2640642a08fb703d60d220b4c2a90afa0f2c1ac84af0982222c07081690eaa0644443864b11d10c1e0308329060e) (q (ReplayFast.packedGroup 6 0xa2c04f41ef8a5e07ba0cbc21f00be28a41fc81350282027c14585c5205e30fc2fc8a00804306bc1fc802109e6065c33c82dd008a42b48438347131e333216ec60718f1065e76e8051071a065c022852f054e37547d190871eae09ec6fb84a3068e19fc16e8972832f0fe42798edd145204d434f81450952065c25683c51f761844181402180be28a41fc83730766119402f83f9004201147528fa306d2128c24f84251f6235bc3c9437380be28a41fc8021013e0a2c1fa8465077906be23c8373095e06bc77983c389d217e4669428b88ca0fd416841ef9d8e0a2c14d81ef1d9d0ef62978fa31baa3b1c24f8d6e86e711e42fc822709d2137c6724227805e01441c683d3130a02ec77980f70f121e1c3c581af0eda1a3c6ac8fc31e6e353c0338515084504d6303802f187a17e40ed90ab04262e94376818504c240ca015c69f043e421c015903481bf01441c683d300623bcc05d89850f121e1c07b876d0d1e3cdc1b183730c6e146206ec0df0bfe0ef406e83c3044e305c09a8cc88687081c114895b0df104d62fc808309ca0f4c51483a71e6a3ecc20b8343079e115c0aa90270f561bf4096812f0f5e0f2c61c84bb0d5604d432d8297053608d42f24135826a2e3a1e7ca29074e3cd41a18fb3082e17e41e78033025a14142728e0d0df21bfc6be8487077e3d921e7cf350a660e9c7d983cb171e10a451182df19850f2e5198ba1026604d486d434389ca3ecc20b8bdb0f5a39ec3d14227877a0f0c1a18c6100a613941c28227006e380486280bb216a1e243c381530eda340c34783611a2225d43ce85d68793014c2728c7b070a3c0c86290b5218e2e840a48ce31db22fc21a1c05309ca2ffc1c28f03218a42d4863814906850f0e06e83c1812e2cb209ac429026a374a1dec3bd1976243460842cd8f5a053416640cb8066084c06543bd81ba025c59343ab87f20d7e041809e86872d745d68ed9183903762ff80dd154a17fc1a1435d82660d660568ced05c50d0e1a18c16819704ac065435581ee40b21a9cdd50862357a06ec3f901b90d3619c8ff6867716bc3ab425d823a105c1c18354844f0e1470080371f55068627283d306a23c0c7008a57139e27343c487870f161db40d08ea2844b0fcc1758358835f00c4028838507a61e243c3878b0eda1a3c6ac8f3706c6353c7928e550a2a110a06fc1af0676037c1128227045b181c66642279c96181c632422589ca0f4c1fc8225182a0ecc4ce835d06be1de47d983c91d7e14e420b840b0f121e2c21b8d7d1ab2399c243812f017a29da112c5b107a60894022852f1d9241b41b68779043e1a1420b838312e604bc384422594fa0d0c5fd40df867606bc1168cb90b620d4c836852f1d921a143bc8205043e0e0c60883d31432285454f8973005e02f40ed818506721bb437986eb1f5e1cc43af874b0d1e066c17782491a9e098412e8227044a101c06f433b835e0df419d80211c960ef219dc34d06760e0c1c68e5114f90cee1e98ebf070e1e2468f83431a4a2a9a116cc5b1c9632e20d7c1af07823804781838507a608b473383ab16b60d0c528423f812e2caa116c23f012e38043c4876d1afa1e1c2728f030b62174c1c283c3006e0d8c1b08505082e1724116833a87872bc402990b50e0a0fcc609423f9c021e243b68d7d0b620e141fc83c908aa13944b983c3025e08fa1e4c273013d0f0e018803714dd0f063038cbe835f06bc1dec5f919950ede2fc8cd887571e1c68187890eda399c01c821f0102025c09c871312021f4c56441af835e0df41c380971c021e243b68385006e0d8c1b08d1f1a4a08b459743878bf230620d7c37d1c0217d43c58d59070a0d6c02880311c6a06ba1bfc3391b7d0df62fc8cbc86ef319c5b88b0d20d22efa1bac12d025e2d921b8c4df010d0d7e22a845721860d0c559435d98ce0d0c540435987e63c4469882d086af04bc3b28f9486ab1a1438443538c0e31b21a6cc1506860d162fc8ab886873c7c36f80bc86771a1419b82db04fa2b34561812f1f290cde159848b08aa117416883f31f2a2b82159c12f0b0509f613e8dad056634b2116ce010f0e1a3c681838500a642d474f8d111dfe08b44ba41c1870a01447488067038217e43e043338bf22aba195c3911c310c9e17584768037006c70743218036170a18cc01b13450c5600d8d788627006c24940eb803603aa079c01b01e50c3e00d8be282bb006c0ae40e38036038a139c01b04e50c3600d83768613006c72d430780361312182c01b20e50c0e00d8e3c8367006c0d942fd80361782066c01b01990bee00d8f3a85eb006c6b442eb803619ca173c01b1dd10b8e00d8e7085bf006c3cf42db803634aa168c01b079d00a600d8028859b176c37c42c9841a36e2049c01b1cea024c6ba42bf9df60d7a15dc229022502c609d80b11dc90a9e21585331ba9044e163846302ae392437c871b1a3e0a9c08942b7870a39dc7cd422d9cc608b43cd87b4856b107424342ab9c3e1e1a127c217049d00462d5822b04123bdc22e8011001a1d12153c00d03f50a8e6f78d8684cb3c8c3d44263803609cc0cf846708d2149c75242558d020b4a128c45709ae122a127c0110781091e2098f42833f006c2d8827307ee41cc0cf908d0aa61724120d0d51b6d08fe1b1848b0473141470941cb8cb61f120dac3291dd506be018838d00be) (ReplayFast.packedGroup 6 0xfe410e809f0a6207b40c481b90316157c2fc821d0a6206dc72784e507a60d440158b1113d2344437c8d0303421e1c5e18ebf026626541c182770b3d00ae72784e507a60d447818e010f121e1c0d08d031c1a2b440998ae6804f00840af85ff0bf200ac01380bd0176339a05ed0af154d00ae013837d0bf2014478f878b1ab2418c02f83f900563744673402b871a333c29b8971082e393c0f3811d11f22e62013c37d038200ac05e82b7012e38040138ab2817b0fe40e0860f09ca393c298823f012e3c0c70087890f0e35f406e80bd02663dac529402b89ca06441a883f91e3e1e1c30781ef07be00ac63741ef87a63c7c028878b1ab2418c3c48d7d09ca06441a8821d1c9e14c408e81a1054e07bc7ca42a780562ef40998b6e83830fe40e0860f054e025c55c42a789ca0f4c1a88e4f0a6208fc04b8f031c02295c3c481330342298a0e0c4e503220a9c78f87870d1e1e2c6ac87891afa06441fc860f1c9e04747018f95066618cc63b803103823bf2199c0511e3e1e2c6ac90630a622e4478f878909ca0f4c1a88e4f034204cc5ee42a7805631ca0f3ce4f043a14dc4b88ff50b9617442da90e682bf00842ff815f03ce0a9c15b8cc901770fe405d8e2c856f025c54042a780a2017c1fc82a719723c7c3c4878b1a3e35648318dd119ce2e6c7fa8f8d187207fc5f542a780a20fd463b8c671e3e1e243c583db1ab211748318bbf02ba2dc20f3c1e709d2139465f41e783ce025c2fa423f812e17e454241e780a20e341fa83d303ce14dc4b88417047e32ec75f87890f1635f46ac87a320c62f6c0ae8b8e847f0e341e9821d1c9e04741be870903df1a1479841e783ce17e463d41e780a20e341fa83d306a2087429885cb0b4a079c75f87890f163ae46ac906303de05745b541ef8bf22f0a0f3c5f918d506866be8e4f023a3ae422e85a509161a147c7415f82be0edc272809703223bcc015878915722ab47818a551f1a16ac05e415f87f2025c51481a109aa13943078a9f07f2025c1c2835b07a600c4028804307ea087429885cb1dc616cc6b78dc703ae07ac0f3806702be400437541a187f2025c1fa81911de61e246be802b0c1e08747278531023a037405e815d066617e40d040dd9c9e04741df85a51f1e1a1424585ab155d02f61e9835106663ae42fc8a6280573bcc3c58d590f0e1a3c3c4876d070a00c406f8f3706c6106c0e0402181ba00ac01040ab81ee2b22015c5ff015600ac0f782a7056e28a41fc823f1986332451190270df21bec035871b0e62356405e8aa5074e36a479a8fb3171e141420b879917b604ec0658c3909e6321211fc045010608fc8438cc1186e137c81386fd1afe021c7f5812b17b203945c642b78106317463084df02aa409c37d86fd1ab235fc05e8a7d0072421c6118d8d1fd604ac5dc80e516d50a9e60a8bfb182e08fe51483f9077a392c04f41ef805602ac5148443047e0fe40f78b2b1992287c04b826283df08fc51482a703de0ef47258a40854f0e341538cc3087a02f2153c05f14520fe41e5423f9452318458383bd18bd02ae2ff80ab05ce169411f826b86863832055c5ff060a00ac51483f9047e02ac63a8b3f145e1df405dc097076502ae51480ab017508865878097150502ee182846507a60d445118b8f18c200cc0c2877d054e0e0c1d39083154a109402890630dda1bac009868f0142412c6a740ab87e60c145118c61054e420c212804508ca050476e8dcd015e3fcc739402b805602ac05d838500a642d42e9826b09d2331a0a1c2050106330c7af8bd71cce1ddc61a86f9058e048407ec71b1a3e043a05dc38500a642d460940ab80560c140558c15056e3322055c02b0bfe0fcc2328d45070a08fc01b83630a0a0d8420b830500a6174c05580bb1dc2135413540bb806e2f6c5c7818509fd02ae1828465070a28a40a08edd044e39cc1e7822109aa02ac07e81430176348c03987bf201908fe1828c16805717fc015422787e611946b782e70b7205043058ede8057111422984790ba600ac113838507f2183c21c8e67047e024c072423f847e101a113c22709be3302015c037070a28a41fc845900562ca47bf87890eda0d8420b900480570e1451483f908b2059459484df1efe1e243b68b2d005613cc1bf83471ebe249a22cc3bd0c1d114e182844d9fde2cb2222ca290887305460b83bd15e10b3609082cc887b35647f0443b94aa1e6452f4439806e0c142118039210e025c59e8acf16023dfc109833904c204ac3c4871b0ebe1db43cc82f106c22b8c34284171fb9108e52a8a47156609cc7bf846b0f12297c38d8798880f2adc52f8ab31cce137c7df8a76879f28a41fc860f0797027c1dec5b1033e0fdc78840218bfe00821c3c3831d410c0e19c815a804303740108303199e266460b43739cba1be2181c0dd00420c0c2fc83f918c60d7c7258cca8607037401085f9183209ac2748cd284d70e1402990b5006e431477980bb02a61e243c3876d1a061a3c1b083631a2225d428481c5838a19843cd85508043008413541ef965a06be04b8aa4804300841c3419789be3efa09ac68505dd008601085f5012e3b9a010c3f900be0e3402881af0042087c0cb83b305ba253c09a4197843e01441c6819703de3b3409a41ef80a20e3409a80f118ba318c6118fd91771065e02f8a2907f2065c2978dd503de))))) (q (q (q (ReplayFast.packedGroup 6 0x847ac80c301220e140a5813b1c1a1be468f80dd1845052e7278c6081bf025c2fc8b1081870244015838b004e0dbc06f802104ee030a048c02b07160e141c1802701220fe41b78143145200847ac814b012e053c1828e3f1c9e2c346138c6f023a0dc20a7c3f90122009c01583830716050c1b78a290042052c2ff82e882973d647d990af143e2e3461b866d012e04ac6608b2b0376021a0a1c02b071a413406fc38b07060dbc4ce8d770041030e8578fe68057009c015813b03ce393c7fc40238dd6008a05dc03119f100ae2ff8027028600ac0f38f5904ee30e419c8605004e3d6461c8051042203dc831812b0de235fc0c084df1992011451480df0a6e330c511866d06d900ae302814303ce3fe40138f5900be0dbc0488e4f023a08fc01580bb0bf22fb205dc0bb0bf2310205dc05107a60d4419c826f014600b407b80bb20c61bb437586f100d6004c34781711afe030c6a78e91069a05e412f86550386053c0a587591ef509be2fc8b9c847f0fe404f821d1c9e3d6451483bd04e609bc1d7846708d212541bf83471e8626342748a308287009c11f814303ce09dc5ed41438c0a009c0f38f59047e02441458a6116a22f0461c848115ca42fc2fc8be917e20b9c2d28e0d045208240a186f9001a1b82145c0270516025c15382ab0bf22b9a155c027054e3d642fc8bb5067208747ac8237068e08a41048968854f0c1471f8ae3217e2f9a145ca5f1c7e037a11fc027047e079c13b8605154a42bc66442779c9e384429e821d0946174211fc605047d09be2d8903b04e5097619c820905dd08fe013823f03ce0fe412e860f1452024404b826f01be0d12137c3bd060a108a12ec23f03ce3c1c596423f86de009c11f860500423d643d686f90e3617e43cc80a31a3e08840a18c3918520c1461a423f86de1eb468187870df2347c38d8027012218140108f59044230e47bf85f9186a0c145b342218412043a108c091171d07e6534850d150507be0198ec483db16c403383f30b9e0b44188869b08da23f40de4187824a028c0c282c70dc61c746cd4143806a17e402983511c1a1be437d876d00261dec4aa8363030a061c77f8605083d024e70681851f4902461b7802702860e0c1c2838b129e00847fa81ed0122024c73781f9160d0246013814307060e141c6838b06de00840f68ff5129e41345dc8c23012e024458341ed8282393c4a78c60835f1be438d8d1f021d06b607e86f8828717fc01381ad1a8e050c0f68c60835b17fc0d6805f028607b401383f906de027c0d78ff5209230e40a083f917820484163819718e20a2c1d6867f11ed06be1b781ad00be050c0f6802707f200842b08e9918c106b62ff802703da050c0f78211035e025c0d68b0e835f0fe40d7809e84230dbc0a181ed004e0084110894f078215841fc836f076507be2ff80530106050c0f680271dba08141e983f91c1a1be437d871b1a3e1dec77f809f03ce3fd461c83391d0215ac0878bc11b522faa087c14d058e048408741ad929e01cc0d6414383da009c7f7814103ce3fd40a1846b01ca02b46ba815d1cae131c254414383da050c2ff844c8287009c51481ed00a617e485a8e0d0bfe340c3c38ef309aa050c1138cce8287050c76e41ed804e050472781e786de181401041d98b620fdc1398f1108aa019c23687d91c121722013c36f0c0a009a0e0c56714e106e66838d2883433e0460b41958862062e352806787e6019a0c4c46f05a102ee028802d01ee02ec83140df80563fe206ecbb903fe318a015cf59043a393c1a3837f12e60f0c104897909423cc2013c0210056009a05ec21b04dd029e1bf88fa81230844166402b8bfe0f4c01580bd01be029c0488cc8814f037c01580bd09ca020c1fc80dd18ea0e1478180a7218a431c5cd81491db22faa06ec0df005602f4272808307a6393c08e80dd070a06241bb8309132a31bc0438c268313393c7338133184e2efc19c856e81bf00ac06f90af0755037e71f802b017a03741c28c6081bb0f4c1558ebe817b02f466b85b1043a037477a8c6681bb014c1c290b519aa0c245f08cdb029a13a4862406788de16e4168402b87a600ac06e806701be2cfc048c5b11c9e14f47168e1104ba3e3a033c0dd005613942e9819101be2cfc58685b11c9e3c0c7008067023a024456787890f1e0b5c0998d7d0ebe1cb4571833704120b1c1a68fe502961a3419c871505d9037e71f8b2c80cf38043c58d590f0e1a3c3c4876d070a01440188f371d220d8c033841b03b10376514802b01ba037c664815f8b62087477a40df87ee38fc8578aa50a6e375420b84e507a635dc1c18ebf0f1235f43d1878b1ab2149471f805120c6037c61c90e5027e04e45a840df9baa105c27287a3025e121c47c845505a216e45c78353145a05744ee40dd8056037404b83f909620f4c75f87891afa13947fc85b104e608747278455023a3a0c24540dd9c7e3fe2015c02b166e38fc59a402b812e00ac1fc80bd032a335a05ece3f197502ee3778e6080573fbc04b81911c7e2ab463380df09d2336a013c5ff004e008401580dd017602f42728e4f1c5a384408e8383082e358c380815f0faa2caa0afce0d168103760158cb901770fe4857809e80570df401580bb017b17e467340bb9c9e17e463b8b41070a3c0c8638b9d02662fb2015c02b0bf20f245a1402b8086) (q (ReplayFast.packedGroup 6 0x19d454a8bcb03b60b1c4a18ed71311014600980871cce010404982cd0b6202a40108013010e399c6188093059a0a8c2d88051014214bc836819f1aba0fdc1398429064d02860108c310196028454c8cfb181902a6099809f011e0fdc1398f1108ea11cc3ec82110b91014600980870546024c0108e6718620dbc2d882a9041202a454c8c0d18aa0bfc5e7805103b634a419c81710dda14143af81350b9102a60108209017202a411f8bb6817308fc5d440a9804202a40ed83891a523aa437685051afa02e2054c23f14b502860108c31014200841b78c0d1412282c62a82ff015102860108c31014204a402983dd02ad024e00982cd1c96021c2d88e670126025c09983091d66240c063847508e63c4c3ec85c91fd209f2049c013010e399c15180210552024c0108bcb00a60f74010833b1861067e56d823f163d00ae03387d91a11004e009802b08d609cc137402b802600841b785b1035e0b9c0158a6d13c627945778c0d17520ef41318c1517f200c46d786ed0e361e647fe8b591cce30c2015c5b105ce0084650836f004206bc009826f03ce07bc0ed827308d20b4c618802b0282010412983bd03e6067c5e5425384b2094c148828320b5079e34f821f1dd9067e16381878242236a015c36f004206bc04f81ef03b630c4109802b13ae2754131819f1b4e07cc25883af11be01f449a402b86de00840d7809f186207bc028802f04e611541a88187138e27247fe819f0e3a00ac0f341ef84e611a41698c31135e26b452d8263033e0b1c0f981f503b312c41d7894283730cfc0ad41af80260084049c0971635004e04983090026014c1ee808300420d440728c09152a05f45bd40138042302401c8f57040a008409d80830612039400982a71945004e72580128127020c049809e819700840658113841206e2065c0cb0213081c15d40cb8042296c67d80a18042032c5db4093804200e48438c310126082411481131795024e0108039210e30c42d882e7181a2f3c10981af06850236699810880270084009803700662da2009c05306a2024c3bb86f9030a08a4009808d01423b4a049c05306a2052435480a1012506e615d8ba88363087c7ae417d805e0292065c0530042296c0dc8ba8816f02dc6ae40b99c263e5205bc2eb1db502960ed8f451a0e029437d4087854602e4043835e814b02dc031408781720b34177808700a60f7401090571795021e01c8e4b00420c241338c31026202940438c54814b00840298e3f061200e41338c31026210740be85bb083a04c402985610ba639f4098805307ba00841a88a0914163d1413585ad0b5e032c37c83bf09ce18246be81ef0f961234052868d0ecd05f673e8c0c824f0cfc273817c8197014c1ee8f4504d61be41df905481730b342d8802101722df458e8e3f04e6302c1a6803318a6025c54b83891a52076c37687310eda38e401985cb040a087c0c28ffb186102e60108345017206c412e80cb16360b342d8802106a209cc1748033069a29ec5db80510146076c0f786ed1b05032e12e802101962bbc1b88a3e81970b34010837706e216c41fb8f1104e610744d68a5b024e028c3818a99003611b40ec87d90f42172c680821f01950dde0108e8914d9097616685b100422b1c5278b4d04e609745b4834d8a5e3754205837c84bb00845ac81db00a20e2469481710dda14143af85c90b961a1410f825d186106c6166802106de392c1a681b1012e2c120d8c097201e06c2065c3bb186102e61a280cb05de008458d8309059a16c4010835107ee09cc788845508e611d41bb82e906fa29ec4f98c5500a2076c3ec85c90b961a141028185006604b407b84db00c61bb46be8731091202e40f7437d8a5e41b47968dd486ef00840968e89135a29b454c87d91d1e17242e587a90d0a081410f87631fbe30c21b8c3891d0e34a2065c345059a16c40108e4b069a025c5778b050072099c20e830918622c7c130833904263a3c1ab87a90f4a1a1439b870b0b921414065434d812e2b1a1a2ce3f05990a8e0108c9e82af0b1c0ab82a28687014c0108e5f0f5a2f3a19dc2c7066f0534151433386723a02177c02116f50a9e01082a70c0600cc5c342e9804230220fdc4db1e8d02a6109803700a60f741a88f45045209ac0c286f90df616b42d780131a3e1db43bd81fb06c2385c4ba82c70836106405442cd8042328c01086031951096e12d82f080773ed401d408789b6021a037c4770a02104c014403b8c4611dc30b8546803300ec0378073003200a215bc0af015a11da155c0ad00510a9e0ee805307ba3d1437c86fb0e621dec75e85750ac50a2e2b58efe84ef428c2f341998b920bac0cc86a484df008458d41b19c2e1dc41f5870d0ed6340420e80351a9606c458f830915b5097e73f82d0847f136c7df409b81363182108cdfb04f907d682781f51535070e0e18dd483eb413c0ee8a6c81bb37542e4864701b9079e0108351182a2a6c5c08bd103b600cc028818501ee028c79e90cc82b31404014841301650456184827502b233d400e811483872ecc2e441bb85060a3c0fa9022831309cc00d90fa82e300c47108362829f0a4c69b879682973a345c041438c0e336a06fc6051559037617586a4818710dc32385c88123118419d402b9ab236ba013c5b50311008601583850122030c0a180df0bfe009c015838b06de) (ReplayFast.packedGroup 6 0x6e1f78a290212011401b80b902120fbc5148fcd006e362400d8e4d00ae16c41a980b78aae3bbc26585e2806f042405b8e4d006e015c022806f0d020fbc175867b0c2600340b481f30b62074c2f4850102b208cc14480eb01e60d040a384ed0cca359c086898f057a331a05bce4d006e015c084800d02d207cc27680b6821b15b40ef8945129a406c4af40b7808a0fbc726805700de0bac33d862302d23f3451485b1016e074c2f185cd0a0201f41868f2906ce076c23e814280df0fbc0374109801a393401b805702d216c40868e4d00ae04240b4c3ef0aaa36dc1c0867b1bd504360b0801b0a9604c4102810d11ce15b41c98fc88263172c6a08fce821b07cc827807d068e236c46e8605067e2fba084ce4d07de16c401d819881f70d1c07d40dd808204cc04040899f9a015c1f7808901b903ee1bf894a811311cc23a8471056e01047238905039e414a01bca29014a0fbc2d88f111c9a11cc23a800d011200dc28287d903e6042409886450c9a192c2e68dad040a043482780fb072e05a47c08b0882d30ed44ac848312a104c60848e4d07de16c47888a29006e38a427d8e4d08e20fbc2d8847304ee044e14c844f11ad0426726847507de16c47888a2908e600dc3ec8505014a022408986450c9a192c2e68dad040a04340844113801a393423a83ef0b623c445148473006e1f6405280dd9bfe38a201bca29014a02241f785b11e22393423885c91dc6081406e818d1c52191c13e90a1006e042630280fb984e319c0988b70806f04342878143072600dc0988e171a2e2c0201bcacf006e2e5a06ec5b10b92393423883ef02d2191c13e819f0c0a0dd40a140a587de16c4788825f01b902261f785b11e223934239847508e21154514800d014a172c7e785050fb219143428e2909f6179c1118dff011204240868c2b04262bfa052c3ef0b623c44726847308e228a40068205032a069428280fb1b8a09442ab8e290c9a192c6d6810d00fa413c08983d50ffe18140178b0d16e2013c052425187de09dc14c83ed11ad06960ca83ef0b623c447268471145200342e4818d1c52191c13e90a103e601f4302814305ba18140ed860711c210745cf418d87de155c281818d04ed0656726847107de003403e84f1032a067e3f28555046625946db419583e606540a1c60502850656272904f11c505a623a86a482271814637410da09e3d2a044c5b11e2228a412f84731c521f6427d85e7044604341eb804f01121be437d8d7d1ab241bc637825118cd04365848b0d16160e5c3c68250821300bc1c983630ee20fac34282bf04a2105c20e827d172e33e456640fb87de16c4788852d0a42032e7148e4c816f02dc2e440a7872a159a01bc1a51e1d003604b800c8033181c649400d814e067c00691010072421c1828c3100322bbc0898c0c8033032c0cf800d014e44041d08019006e0c1401c908718622c840848cb0806f029c1d0819f001a440418280cb003200dc01c90871862143c07d8b1f0426077475e8f211ff903ee06580a70742067c0069101060a00640b28e4d08d200e4843814d0a1e30c41698213067207741638921122224940b48916803300dc01c908718622b6c5e882130672143c0ee82291d7a1d24124400d833e327c053819f0742328c01c819f003203ec0068c0881f7047482c82a8801b032c28780a7032a00642d888c7033e015458d8bcb029a1c640ee8b7b1cce30c4109800d07061f7426684bd01f6139c65440fb829a183403e891a801b03ec804876b001200346818d010219065600c80a70b62231c22a803901960d6c0cf83a100aa065401d8c3104ba2ea4577822d1819097627681650a1e13647af892c8033067c604819f03e230c418480a70b62231c22a80cb07420fbc287801884af143c0468b7e803304bc1ad84ed1942136458d815502ae36345bd8725026602b474b80191215032e0cf80a720be032c628422d824605341f084db044a3faa046c08d0495089639387250e36340c782419f814e0e84302822c832b087c2d888c707de00ec2e782eb00dd032e01c80cb07de0e744d090f0819716c446383a100aa3e0c1ce840b01961f720c5c0370722356c19540a78186004c0538b14819f246c1228926814f00e45148257002616c40538e67043e07c40678d091dda14b429082250329029e12b8013031630b418280131916137c00980a7033e04845e2419f82aa36343928d0304523c5a053c305002603c409d80a702562dd20c5ca29002616c412e83f305b6019c78882d105a611b401587d90b92062c324834720260dfc27a89871316067c30382e1187909766168c89191608a4097815504ba322c0aa84df1b1909be273814d0e4509767328f1684b30a1c1a04257802608460d78c8083e300e413341ef8c0a30520d7c0130c0a3232053c34709e6029a0cfc34706fe01f447d406f80de11dc20788d6832b322458a8bc516ea2584645415784961e9c15a4135883a43f2065c1e301d242140f88289089d030e0098c80817316c47888e371b1211b4061836c8153172434283568143103c23b409388d609ca043c4e1067901b61ee8053066d0146021907504ae01b417a4013868a004a010c2091231004e00980871cce024c16680210b62014403382db05a602a40508c088153399c2d8852f032a41b2050c02106de0eb46288c310672))) (q (ReplayFast.packedGroup 6 0xc41ca896e80df30c40fa81f3076a15140868f8115b500de00c8c31001a006c0fa81f30b623eb47268255006e2ea410482c700f100de00c8c31001a07d40f98037041a0dfc1a38932806f00bc72685b100363eb412a8019186200340fa81f308aa081403780370c32189450689d50a8e143c163894680df30c45db84f7030a01bc5b48261014604940cd8f21022101be0a08186806f16c400d8fad00ae00dc037838303c63cfc794818f01da01ec014406f9c9a16c400d8fad04aa0064618800d03ea07cc037801b0b623eb400c800d03ea07cc1da805703c63cfc79488df031e03b403f8028806f00347e9801b028239342d88fad04aa0064618800d03ea07cc01b806f876a3f341f785b11e7e250c71182e512b100de1da88de8037006c726806f02d2015c01b406f9c9a11c40c640698a1e023200dc00d00322a5400c800d03ea01bc00d8c15013e00646078e6716b2302c1608e4d08aa04b427380f71df210445fc8729016601a4066401b801a027c0378e67003200340fa81f300ae006c83080b309e2040426c9003116d006e00c80a700de023c10f8e67001a07d40f98e4d07de022401d801b1f760e0c17580a11e5102267e6821f1c9a0034033846d07e2155c0448628811f003404f806f0032099c02280a71c9a11c410f8e67001a07d40f98fcd00360e0c79f8e2901131a6c7e7401b89e2081c49b801b0ede3162037c019011e302c618800d03ea07cc7268089175204a45d48c3104aa0824163806e811300640478e4d08e230340448aef07c2013c618800d03ea082419940898032023c7268c0b058230c4006812f014a11c46068c0b09b6305422a8bf901123be45ac408f801a027c047814b00ae41847e68019001a07d40f98e4d0552024c033846d01be0dfc1a3807d11b9024e276809282970064726808f04aa00340fa81f302960dfc1a389411fa613da0a5c019001a07d40f9837f068e0ed44a440a7a0fe029c506408f8172393400c8c31001a015c04790610149024e1bf834709b2252a047c47103ea024c02080890266023a049c02f0126052c0ac8c5304122da409784db0672061413080f7030240fc0cd4159805e0e546568b811d1e0614106826104c9052e049801b18a62da409784db067203dc395401b8ace006a049cc551956095c658401b829632b200cc019003600341e7401b83de00642d881b10036003400980930c0a2a42049c0b90c0a09cc00c809304aa0034009801b03e628a45028c2f178e098c16381db03b1006e00c83051c9a062c00d414384120aea00dc01b03dd01e6498807d030d006e00c81e70032003400d85b11f5a0c143028a771566065c52f401b8032079c302801a80570b1c4a0401b9c9a16c400c8fad04aa00340f981db068e0dfc4a0860717dd0066514800d0026006403c8e67043e006c6018a6b16ae00b40a18c151a1200ac7648505180a11445fb41438c02301a00dc079043e28a4726801b0056062a08ac12d02ad01e600c801300f2181c60340b78d020b3a03cca29016e0c2400d8079006d037e2938d08816f063400d40799c9a015c08a8168803707bc00cc0791452006410f801b005606ba03cc00d013e003400c801b145202cc10f802b0b620fcc168846d00ce01e2015c5b107e60b442368f11005502ce2d883f305a211b4033821f1cce00340228dfd013e3f34293907080f33f341f885570c521a6c2e6401b8032087c733800d0026006c5558079151a2a3c5268a9308ae18045488ec91a123bb453c85050d0a121203cc00d003639340c580df001a0064726818b03e6006c555821f1cce02cc0228267013e13c4066838315420fec3c4871b0876077403c40b39c9a062c30381588037006410f8013005e02dc00d8c9519320f5426e8601192e3b246848c470a0a25ea00dc0b70032087c00980b31d923424282814300363bf43038c4e8287087c7648d090b620fdc139909f09e213940b685871e4e076c4a940eb81ee013c72c40b381660062066c057008a099c7268e6701d502de726818b02860064726818b0167003427884e5043e07cc8278079840e24da00dcc4907263e0458b40198026006c00c406f91b601f4498401b80f201bc00d800d061200dc3028aa280f339340378fcd00ce28a42d880791b1202cc1a981c28167393402b83ef0b6202da03cc00d003601bc726830900ae05a40f981611f9a11b40338a290b6201e41f885590aae073c314834709ea3d441da8f2908960a7c09890d300f601f448280b304da0b0c066847f0b8e15cc55140379c9a0fbc2d880370fc90636726818b87de16c42aa909e80df01bc05c4159950e2aec0c58ab481f70cbc7b882ce80f329fc5568391038101be02b801b1c9a0fbc514800d00f205a40f98159008a01bc309867b05d613b46b380fb203e299c1a38663031a264c3458991133d06360ee8aba81f713b46b380fa82b3393402b81691f9a0fbc006803b076a078c794907b0a02103c18684770c2601ec72240799c9a28a400685b1022a029403c41159c9a11cc23a8fcd07de1f942aa87d904663b8c6db82cf00fa045203ccd6709da11cc0f98f51076a078c79f8f2920f6254c0c783ed061a407c533804700f204bc7dc408982660222086c2c71285042602d827681d70fbc0f187dd0a0203cc0ac401b803602e6006809e806f15540b481d104ed) (q (ReplayFast.packedGroup 6 0x84619c823700dd080e017804f03b638ca0f6c3e30b5608c40c28203011507ae13d86490c9e3f72037c2d7029a04840378f6901f107a674986f883cb07ac0f681e50be62a8c6ec86f90e36347c1088bd90276393c0f442119eb2088461b420180620e5488441f581ca0f9c0ac41ef9b6a3a520f5c1eb03db17cc59541eb83ca17cc60a81c3154507a62f88cc883cf17c460b41e5813a17cc0cf41df971e2f6c6308aa5072a37b20ecc3e3037e16ac02a41d387ca0e646e0804b012a3cbc2958409089e0a642ad8f0a83a313ac5a341cb89d636f418a8b4683870dcc6ec40e981d213420b0c161202107060b08c30837f05845e541b382c232920d7c161194106ae0b08c50835305845bd41a582c2329a0d1c1611951067e0b08ca283330584640419782c230220cac161152906360b08b228313058458d40fd80622eba074c6b5099d01de0b08c9e80df233448a4055824203f201ac41d006900fe20e8b5a80530fbc6b6855700aa0e743ee83a1007e1de47d9806f0052019c07484b900ed061e2318a5c830311c4168416d845205b20b9c22b165d05b610482c712cd05a62aa83ef1bce3c2c227416182c23fe2078cd1f0cf902e609d8e4f01e100060ed90ab017200020b3c6f720d505862fc860707f20034669415988d604dc1ac414b858e234207ec2c7029a03f437c8ec10012001c3b48200826308347344129829a39a2092c0f716b50446359844f08e6045a086caa101bf055406f40a787361de42918fb321d6029c033806e820711c41ae4035814600d422e812302ae092c38c81731a3103e6476896881a7391c67880d281df365468240ed81ee2daa06fc151146d036e1f08463024208947f240d985220a3c02e82f4815f0de478580ae814b0d3c05290d081af1be404540cf87de03ea066c01d01b100a602a840d08120a9401440cb81ee056a061c6170a8502f602790ec817303d406d40b3829a3f92058c42f084e0c62057c6b3200d029e1cd855507de381c87540a58e021e12050c5390b91025e1f18dda8127048c15a87111c39021e0aa8f971cca021a047c505214902363ae82ec803318f400c80a080f319fc03c4089878a427a036c12300d901fe22e822c80eb119c058406f8cba03ba02cc6370841004e14d8058801b003471f801280b30a5c11a81ca803338c469181eb036d004e0098019042100f630a861f0d4900660068019007a265c1f785551b6e19c42d887971e2214c4294806f00b206fc2cd8e310c7a25dc625862880df0fbc2d88555048100f600c85b1001a14c42e44019801a024c01e8de30032003429483ef0b6201bc711800d003216c47c7800d00de14a429d8da51c9900de11e803680df0a5c1f785b105363f3411a8f1a8033023400c807f00ea003401e83ef00aa01bc10d8fd103da393a03ac08d00fe0064044805500ea1f74047840f1c99023e006803d04363f441f78529011d02261f7800d011a086c044807f1c5e02f400c805500de00f470d8097086a174434a82711dc6105204bc2950b62113c20788c68113023403f8019012e003401e821b1fa20fbc02a806f1fda14a403a80890fb9025e006807f011a086c0db85d10622393a044c449011d01fe00c807f001a0fbc02a806f0b62417c02b88c680ff003400c83ef0b6201fc04481e903460ac41a483290bda07940f48055061e03e41bd408980fe0fbc2d8823d001a023410d8019007a408c29d807f09e214a404483ef00aa01bc70d801309b235441a482a104d20ae4726816700be02947a1840f0816025a052c16700be188439d844f012f025c7af8929116a24ac202891e80ff0034046821b09e200641f785b109b2029400d807f007a14a429d80891ebe033a052c3ef014a3bac2d88097006d0296052800c811f16c478885d10d361ec200cc00d011a086c2d885cb00320034028809f1f9a062202bc46d21f1006600c800d011a086c727830b1dd90066006808d043616c42e5800d011a02bc29e8e4d00321a540538476803302bc726800d011a086c04f80570032188420981b3011e0c5a00cc08d001a086c0578e4d013e015c733853d07de11dc3408317036603b400c408f811e0b52057c00d132a0232053c40f140e027a052c21b1dd902866908669036d023e19687d6811b00340498e4f1c9a08742d8808d028e11d4098408d801a417c10e871f1dda0fbc02a806f1c9a0bac0478f430352023420780730fb9024e006809300a2027c0068fcd0a7a393410e83ef0b6217341758f43081e281a049c71f0019023e1f7805500de00f46f18029048e393203bc3ef00aa01bc01e80770fba068c0798fec811b00f405780d708160c82044c3ef00aa01bc6f180ca808f011c081407f87de006c3eb4079865e3dc42a5406f8cba3f1201bc1d3046a17a200dc335066217a200cc3b506f5003600c80c30b620fbc00d800d0aaa36dc3cb82fa801b006c72684690b623eb40068e67043e051434f9029006e0b5401b8285064609e418f4037863a0c6c1578278801b0064618800d006e29b400d82130b623eb452d81f503e6393412a8dab00f100de01b806f017101ee6fa81aa80df011400c8c31001a006c0fa81f31c9a119c23485b11f5a3f347a981ab0a4e09546ea837f068e1264215827b127d00de00c800d003616c47d683051c9a00dc12a806f03ea30545fc8aef181a) (ReplayFast.packedGroup 6 0x17f45ef40bd883a017c07b8e8b025a08b468d406584d2099c03a856100ca02f41cf90bb0bfa32fa05ec26700be040403a8c8901ee42ec1c18ea702ea086c6004065895e174c1c483dd006203dc81c80650dda1bac0a9876d1a061a3c1b183611a2235944b18507038901d60888b8b022201d413380bd171108b6273824682730e54746411184ce01d40888cb7083a017c21a810101ee04b438388b117ae04e403e822d1869008e84c8022822301d4133811101d62eec65c411184ce01d430780bd02223e5c37c871b0f322f52088c031047604441c4835482230fa420184d5009e020c64480f70aaa3d840b48de70bd63c2c00e840f023a3a14088423b87060d5203ac07502cf17f45c9407584ce2eec03a8cc1177605fc666407584ce09a40b380750bfa331a03ac3e9069e013c02f808304e615547b0839f0476078c02d81691eb209dc044904300ea16942558d73023a2f7c0438bb084e705fc649416784ce0f741c48167207109c6288865284db0e24018835484d3099c04184b482ff03dc0aa8f971cca05fa133c263013a183a132c5fd0345078e0c2839f2176078a131caa504bb17f4554414f8bf6067a05fc00d07d216c429790ff029e02fa0dac1b5006d095600683e90b6243542f142539f161b746ea424d8cfe095416842418b5208a409e410f858e043a107cdcb1e5d078e0b486171bd106161cf81e30aaa167468a859882f308540c2820f1f3207f20b5c5b107d238dc0228f1107323cbc20190f102260962053c95d07323ecc3258241086e189c053410987d215541cf83790bc63c2c70a40fb87d215540848f60819b0504020816b013a094a058c0410162033407d824c81630334058415988d60b4206ac0d502b1044e2d8800d07d23c4403d84ee81f7036400683e90b620b447888dd70b921a640bc40b1801a0fa42d882d100823c440a0846704a6044c13b85571c4602c425640cd801a0fa42d882d100823c440a0831308ce11a424884011c9e094c0fb80890b921f6427d80fb0f221f7432680cc84b701140e185b1001a0fa41688f1108ca09646ea8f2f1aa6362212cc40b014109462d8800d07d20b4424d807d1dd909361d8812882f33c4416880d90aee022207dd0ff04ea02241498d3681433cb40508436803716c400683e905a211d418480ad026603ec00d40e187c2340c3c0808b0976088c355817880373f5400d80e084630c1c26085d906f1089e02081f482b30fa40ac41f583ea04cc118808083f308a40aa83e108ae022c6f086f8815f424405380ae82df013c1264163827e0104040809d1fea02b44838d7105b60b1417b81490b6e0344082818f1be20134087c2291d5e19f2038c13f0082020404e8ff5010602b40b180c701a611cc735810500e23ea411a8f7d05ee36b48658433031e192c02e859d02de142c087416f845224744bf816f11e104f61f0846311ca35ca087c1f9150103561f4846b027a0354113810e82c704cc056830105e603440b18fd4849b076c68390cc836f096c0db411b9a923de408d417581060b9c126820b0452095c0ba424d89d611941f485dd049a134a0bac4eb08ca0fa412884d1099e355435682fd0692230445481751179095e03e88b884a336f467f81d080ab07041048054848f0cfc3438720844f13ac6b7416b89d6089a09bc39f04761f4206ac3e908d604dc0568d751cde33b4171816b05963ea414e860b01aa0be47ed423b87d20e7c252410f89d60fa411d402980520e842de40af87d201144ae839913423cbc061864b1bca364c31184fb0266043c67780ae8093004c0244241808a257484b8f2e847b0b1c036404980920e8c54490b306d1040e1f981028477019c235860b0c35038e29580e28467037405c8e67013a08c41f38210846302b40998041018e034c7358fa9016d08b610b88ba81e303c437c421b9eb2072e09d81ca8423399c081420380923e120c0c33f1ed9045e1f3815c81e70f9c0c04095846e22fa00fc0451f0a25741f283991e5e025400f842901e61e4c22740b7826602b408b80b71fa907ae23984751e863b8a02ec05d055507661f382ad0f25075675c86f91d81012e7c3804b03a50006017800083970f9c0e540c78266031a049c45d012500a682f802881130f3404440b99cce02e20e1c09d0019064e01c8db68307060c0d1417987b20032094cf090019043e4d081d481c710ac6c8405d81c60172025cf8700960e6404a8f2f1b82111c29f8436812f1f642e5406b8a7210c201cc3e90019005e0f2803900d6025c0e1809f012e16ac1358017151605541f2839f154213ac201410b8672084c12440978bee306a035c03900d63b7410280970216399c2f8812917b5042e1178edd040a042c0ed8dd90dfe1d2c1bf8248821708bc76e82050ba629d41088a5c812f3b741028bab14de025c37c871b1a3e043c5fa8e6703cd01ae04f806b0216070c528410b821629740a683731d29042e07b820280d72eac5ad8a6f029a025c07b80a30e0e047c37c86fd12ae105c035871b1afe304c0c9810b02f236f416c8ff0807302740cb803903d607646ba41eb845e065c2e981a903d607c411641eb827607040f5812b04c20ce4479821b11d507660a48016807300e40ec9087045b17c40d941d9832e070410981d8802f04ec73481ed040a0b147ab80171da1086e11d832504b1)))) (q (q (ReplayFast.packedGroup 6 0x25bc0478c1281b733045ec807f186d03560188cb9020e32da069caa114ba29d403f8a9e81232a946618cc90062041a042c09d00d9005600e806d000a008c1d08555073e005485d80d1211e3ad426a81930bca32ec5ed8cd104460602038ceb503250056002806d073e379c21f8f61002a0e8401181690812103c0fb8e4d154a330c0a090d9197501b600681b280c30d9407a8d7a803b01b4048801c80b7413c55181dd14dd007601180610026082c00e80cd00b6082c11485a9029a09745dd8f1919721be422e81231d25016e52e8bbb17b100761a785a9045200745dd8bd9027a330200eca5d027a2a82009c023008200140418f610aaa0e7c84780fb0026007402d8de709aa16e42db80711d6a111c2f28223046a0a3473586291c8e047409f811106fe0212038c005211e008c09b814109dd0186030802302c6040a030c023000a034402081330102020c03080ad0b7607d406380711fea034c5dd8c1501ea05ba068c133073e423c09b8de709863b62048c09d00db020c04f80050742053a032c3e121ae0382030c3e901aa11ac2d882d0800b00140ba8023019a0194030802302ea06840368c89178a30b40a68123021101b603383e907ba02442d882d1055a115406880db029a048c0368225024e0b1c61e40db87d2020c2d88a351772276c09c8bab213a027452e40d197aa30cc0a687ad02420b1c10481ac81232f6c65d823d1871019600281750046020c02e4061800a020c011817500ba03340308c89178a1174091814d041608a42d48153013a2a2a030c023019a0f7403085fd187a32fc1278bde80c33fd404e8061121a2fea030c3dd06a202440a68061153e377c608405d80820fa409980ad08e205740798103013a020408c85b705ee0344082818f00b9018622e8064800b001407581750046020c0308c6118ba316c1198e6702aa136c5dc80db1845018607581750046020c0d081a700c230b46458c8900fe2f12030c0831ebe008c0ba81a10eee1be438d8d1f00c230d41108bd680c3020c7af87770dfa35fc011817503420fa40e285b105a2115404e806103f6050c5ea40618eee1bec6ac86f91afa1c041ee8c33176227c44f68a7509b601840708123006242746a68daf0916110431841c5997630e411f8bda834f010404e81f48343399c7fa809d182e2a940738f8081d705d4011808301ca02740588cc3154a31840738bdb006225bc0ed8c171eb2050c61c4005800a06840758c5d03f2316a0d0cc8b03f23222075c005004603ac0bdc05307ba32dc4b58d0f058a115422e8e2717ad03ae02983dd000a055472f86f901d605ec0fc8bd481d7001401180410b7605d40418133015a02740758071044d0016011808301ca00146228c5d1772050c4868c231eb22fea002c0231dba081404180e5069e0014645824117890016041802301ca3d7c76e8175013a174c002409194ba377c5d540058eee1be43b68053040a001480b8bd7039a043c6098219186900163bb86fb0ef6356437c8d1f00a60f741a782411a1e07f404889d914ba117c00283891e663c341388d4c82f7118c6f04175801a183a0b3c3dd00a6394a0a9c1e91e3104e67a190a4821308a410482c7077206b404540eb809e0e2422d877681c30d3c6cc401b9cce010406e821d003501962d4820b045237843a286f90f9d008e03280eb0612008c5dc8b6b01c216c41738c5b01da37b40a9817a81d7008c62e8b6b01c205d40758c5a81c3008c0b38a7c810f136c3d94023810e0194011830901c22d3c4e585b1001a0fa478882e705a22e2422a81a116ea04245c680bb02722d6a0d0c123029a0f741128127172504e602b90a4810f01940708023061200341f485b1060a0b440438ded1d1a2f52043c00d0b620e0c1ca838902521354043810917b2024c65c40879912024c5e24023804603840188065001a0fa42d88b8b07c20b4422a8f9702aa1bec37e877b0f5e021c5c484db09761aac2f1854d12c62dd40848b8d020f0e5487a408780ca00341f485b102b206c45b18107010e2e4a011c0e100ca00341f485b102ea0b4400685b101ee008c0d08109034e32dc09c8cc0834f00c407589b506a9068664580eb191105d60418065001a0fa42d881591ebe059402f810103620d1c07b837f1165008e00683e90b62008a070c0e100ca070c528415389aa0e0c09440e180ca0384184800d02a6027454f8a5d04de2aa20a9c30500c903860328175038616c45508a9f02aa136c096845701c2054a0bac065001a0fa42d8815902ce2a8452e81b1028629d20b3c1c300c9054e20e876b0f42092c11c848e823708740f5406580ca318403285fd18c901d686e903880cb01945c78153023601d4032826700be33240ef83951d1632ec10d81a082a701945c7811b00ea0194133805f004a04040a990391bda3a2c3758bdb19763f2c10d81e3191d054e1f4838301ce42e485d823109aa334421a8cbb1e72232419f812d0d721c8208dc065171e019413380bd998605fc6684075836601960b3826700be04040328479083a10d407b812d116201f410588ba80cb02f4032807504ce046c0d383950eea1bd481c411b84ce32e407b816f182a3d6410d8c370f9a2f6205ec06504ce2eec0cf406584d201d41f982670106019405e85551ec20e7c8478eb506f2007402d84d5097a179408d80930223) (q (ReplayFast.packedGroup 6 0xfa423c80830b62096c16882591e5e02fc6ea401580aa004c5538b9101ee003c0b78c1880270134007800b002600546ec86f91a3e34945fd803f213617cc60a403f9bb21be468f8d25001e079a00ac01500aa098a00ac0130016027453e85f321362a8a009c01300aa17dc554401386b6020c2e982370b5608bc1f1800f0016376403286f91a3e34946098bab002608cc0458c168027017c1ad8479007e10d40928101117d003e0098015001e3fd402a804700fe2ee452e8bb10402376409783390be22f6437c86ff17b614c43af874b043a3cc407086850412075c0db407f808e013611783e30b56035a023c00b001e3fd400a80050026020c5ee8c3b00fe33141f38047043a009c169823702d9011e00a800500262f740078ff51876053402a8aa7009e043c667400f8016027400a8479086a001400980830202011c0078bb9169e297448080f7045e0252007c047029a003c0038104801f011c1f18e6d001e0132023c015000a004c0758b91154e0ea45ee40158026002c23c8047011e00542e9801d01aa2f6c2a7809d1549005623c800b0026011c0478f870096027400a809101e217bc5ec409197222a9c2a78bdc811f3e1c021821d1c9e057c716853d1c22051c20083fd1dc60d2c2e88f2d06160c4420481bd04a603a40c186af131d011e0058f87008e01440af8c251c5a43241c18a27143e347450140478026002c7fa809d011e0244097801d1f0e0ce42f88aa71996011c5ee4091803a30ec0788bb0811f002c04e8ff51f0e004c23c8c3919922f6c47f8aa50672011e0f0814d009e00961148209017500565c78ccf01222a92009c00b132a004c04f8015010600940028c2301d608dc4f48339041217c407c8c61008e393c12b809d01da29f2012c013132a023c0058f87010608a4012801d0416027411b810104ae17ec5c680f715450096114800b1f0e020c0128b8d186e3324104821d02be38b41d282371daa2a8c07b88b8804b002c23c80250096026c2f98c3a8137014c2f98c90804b08a400585d302be027406a8c39154a009401683390412013c0f08da100c5023e0058f87132a004c04f8083013a393c0808229011e30e4552802519920ce445481e1115e0724453408f80163e1c00e85fb0181004e0058995010604cc04e8e4f01a202b40798ddd082e023c61c8aa5198604bc009408f80163e1c23c801d03f2074c0bd8c8a802b0d6c00a800b132a11e40418237015a10d404d808f013a0f8c5c88101154e08a407a40ad932a045c0d3409b81060d6c00a8237001611e421a8229013e02b404d841d0be22e42056c8ef013a01f4080896d117e082c012409f825e04b45b1408f81060d6c005899504660d6c23c84350016087404e8083002a08dc114808f14ea2944104841d12d9023e114800b013a04041ad8479086a020c00a8237009e03d45b1808f172217cc5c6408f843a14c4798807384520ce41048e8112d2075c7654055813a002a026c5ab03a9002e043800b07c60154026808b035e07e4026c1b301060154005808f013e04cc0438e6701ba393c0638197078a070409980ad008216ac164813104d61b940a486ff016e344c142804d1c860aac03981cf1e920662047c133015a021c2388ed9036604640a48e4f019d0156005808707c6023c0d981bf1cce16ac02a408f810e169c11783e301ae06fa005c26901f60704043806d08f2020c117800b032e087404f8237011e082421a816112d9002e07d81c1010e06a4005870f0dca0b22005c339025e021c019826104260f8c16487410dca1d8437f82f11a26001c00580c908f61e5207dc0fb010e020c0d981a9020606fc051814d020b40ac67e8e94820707c404f40fb8be2021a078c5a7045e0f8c06bc0d70016003c736408b845211c476c8e2702920b14078808a81af053475c80d681eb03dc20e88be80a708a468886fb0ef6014c1ee820906723a042c0828a81d7001463140d5972200745c740d1878e0f341ac40cf858a07b40cb40cd9306230c0bb897e812333246fc8c8e811f392c0cf806d034a38b470d83831a3a0662043c1a500db0074036408585ae0b1c12688ac800305044a7842d07060002038c11f02a22292015c1a50bee068a014c3e102aa021c7cb402389223eca00ec01d0046001404e825d005217f460d4029805e076c7c0838702f1008e00e85bb000a065c2d4835f005209ac0cc401d803a00147c385fd0e850076041809f000a42bc0a74013809e39f2002c015000a06ac0098071003a317c1848bb90b6216ec4fb89f5004602147338a7d00ce0ab4611834703c2033c09c833903e600aa038c01518ba004c0d58023010602741198e6701622ee4611807f18b5004e00a8c611e5600540d58023000a02740688012803b15540384015803a01b400283ef004600540478085019a019c04885b10422399c78882ad068e16c406a80db006207841ca8f0d0de61bac3a58d0301c205341148f1881c32ec411482091e01036e16989b114ba29d409c8339058e07cc02d894081ab2a8c50e8bd90ada30dc0278139029a0ce41148209209e02ee1dc8e808123008c047801d002a021400283ef154a332401881e1072a02ec7868c170dda3fd40ae871b1a3e30e41108bda811f005400e806d0046020c04280910b6208cc73380b101a6013c01880d501b607841ca80bb02e2) (ReplayFast.packedGroup 6 0x290a052c0011475027e0008aec813700045754095800228e2048c00115e1023e0008ac0811b000459a408b80022cea043c001159d020e0008ad080ff0004564407780022cba03ac001167101ce000818c80df000457e406d80022bea033c001160101960008af880c30004583405d80022c4a02dc001147901660008a4480ab0004585405380022cca027c001165501360008a468097000457b404980022bca023c001148100fe0008b08805f000457a402d800226ea014c0011349009600089c0804700044df401f811a381200ec001031100664978ed701f1003e016800e802f0004594401580020ce457e401380022cb2005c00116610016593800180460054002801d0016004c7ac8c3b0672085c0418229046e00040378bdc8003001400e81a50016004c7ac8001198a16ec0e5400b800a00740d2800b028204ec0a2809d007d002e0028215003a06940008cc507ce119416885a503a236f404e8685082e2a9c00580eb085a36cc0b7400b8a2617041b24001800a00741f080190016013c01181411dba055410287e30df21bec398876d1ab2005400b801303b642ac017800100c601846314017800a007400c84af0106008c072801517ba0554005804f1eb2043c61d400b803e0064005802500920094002801d1b02005c55340258016021c03b81951b5200a200fc00504ca027400c84af000a00740058083153e29f455380e5030e029200bc083002e3e1c0144019803e005404e8019000a0074553817f19a5008e002801d0049007e132800480330054002801d172100562f880058032008c023801f078e06c41bf83d1000a027400a81910106005c5538c3b009e076c1098e80804700140118019013a011c00a81910106005c5538d9d1f0100160118019013a011c00f80150322020c00283e90b620c1478890931c6e05640d881f308d2119c0b28f5f068e0dfc06d81db1225008e023801f00320ffc200804b000a16c40118e368097011c04180150322006400b84eb09aa027400f8aa7198a334c0ed8f9702fe1bfc37e8b910e9635fc73380b901c202cc61d4047808e00640058049813a2a7a023c01f00320054005802f004a00141f485b1142e426c0b58cb9191236bc1c78f88804b009400585f7197d00960058cbc803f006400a81910016020c65d8017199e001404e8aa5008e002c65d8019010600540c88017199e001404e8aa5144628841cc90910efa02f45c74019802a002c03b806d034a020c0c88016802b006400a81b30016010c10e80771eb23d5c0e081bf010601b411b83390452007a00cc015004a012c0058019009232f2025c15f00090126005809d153e286c02885d31bb21bec3bd8049197208041408c5b1912432402540498016027454f8e4f023a01246198e67132a2e245ea8cbf01ee053419f81ee8093002c04185d3046e087479885312136027454f8dd90df2347c1f1804f00e607fc1198bd48033393c08e809d043a010c0418f591dba3d5c1288101046e00fc01485610a623cc425084a300320d1c1bf80491c163672024c00b045e25f44c080f9117a033413f85f70486016407e8aa8807f2a9c61d8b910f9a2f72014c08303c9009600580251442288c65d8c8f0052333c2fb8cd080530f94021800512ba038c7974025813a00940058cbb1eb2014c61c4025954a0dbc005802507ce33247c38005199e32ec0738dd91eb2119427580750df230e45c78d1f02ba07fc5ed4025998633240058cbb1f0e3d6461c800501063184667826d171e03947ec8bda802b005460b800b18220c14009401f841201ba00ac197182e0054022801f210e304c4f3801317ea01ec1f481c30b620ce45ad815914de032c0bf8bde803f002c6084015800a004e00580831822005c60c400f81ee0312005c00b002600a4007809d154d003e0148013002a333c005800f1832076c017890d045205e4648901d0a0a25740754015801600540098029004a2f740078c19144a289c0418233003e33ec6484025802600a40078c1903b6013c091814d007e009461d403f829a048c22e8013002a00a40078c191cce333c10a85a90452054a014c0150082002c23c8083000a0fa401f801b038616c484d8e671e2200a403382ad068e036c027804906de03646c48dd51bf61722024c00b007e11e400a8e67000a070c84d80830036003c026816b13b627bc4878048809b002c01f80151cce00140e1909b0106006c0078bc5185a016c024c123029a009619c80248053002c1f4803f0b620b4422a80052136020c00a801b08f2044c311812907324304355804d00520124645404d802a00fc73381c30106006c23c80d2809300fc00583e90b62005400280830036044c09483831ebe059c2a685e704461c143a382d108f2188c84d839921821aac22a8e67001e00a461a8c13209e042a01fc005003a002c00a800f182e288401f809d015e2a94023ccfb191d00fe005809d003a002c0028a2101060054020806700923324511800f154a07cc01f836b1f66334484a80c30c96379416f84fb17b61174091814d0966049c09f8727044a30e46be87ba807f013c00e800b000a2884041801500ce0124664800f182e0e0c1cc872f00ba323c37590b117b50056009800f001611e402a8015003a001401f80a701aa2a9460b8c8f009e0d441ee817c807f005400280450016))) (q (ReplayFast.packedGroup 6 0x6c05280c3015e005c032401f8012001405a825a8037001400a80090072006400880b50b620b9c0a38e4f003604ac13080210176029c051833904260b1c00f4021800a005400480390032004405a85b105ce051c727801b003b0984019800783b6001a00dc0b5012a02dc04d80f7023e0ce40428dbb01c5004600c8015000a02d400d80111c9e1414720801d012a02dc017809b01ee0c0a00ec165016a00740958261119e0404455810c803b02940618c3503b603dc0ce824502b5004600d8165003200242d88015000a02d468490a500220404048801d014a030c61a80f700e100760b2812b04c23d7c467401b8032002400280b504a2051a00cc0230042002410f8d090a0a3bb434a85b1036200e478880050002003400d8019055a00743ec80ed1d1a022c301808c803b02e401a80248033008c00d835b0042001407b801d0012087c68485051dda16c40d8803905a2115412a803b0b0e04a426a81150031008e004821f1dda1a6c68480390b620b4478882db20ca38a427d82548037002410f8eed0d2a34242d881b100720b447888001001a006c012803f03b2372c011401b8012001405a801b04b6018200dc0210012087c77686950b6206c401c82d1000a372c00d80238012087c6848001001a011479780be8043002410f8d090a0a3bb434a86850b6206c4000800d00720b4422a8f11002a00140538029025a04d402d804503b2097c10780be803b002410f8d090a0a3bb434285b1036200e416884551e2200540028e4f008638fc0af81bb0236047402b801d00b604d4053401d81ee006409a801b8182039c02a401980a6022c0dc80d2802f3a34049838320610056000809d001900462d8821f043a411472085c8800b0004006809d0022002401c85b11e220004006800505ce009c18482ad019a009406981391cce012405782130672048403c82c7068e363a002c011001200e42d88f11000a032c029807b016100460088005002d00460048001001a11e4008825b1cce01ac01185b1055a00e40138f111b1218a401e85c880230044000800d001216c415683090072009c788807f01b6008c7338097068e01bc19c807d01c5004600485b1000200341568039004e003c0308001001a004404e80ed008d00460488567009d003e01c85b11e22014409c4005800201dc002807f00c216c401c82d1095e006c788807b0c46000400682030386044c09483992182010406c867b017e0d4a002c005001e00e42d884af002a03341288159036203240b280c700f20484008401586b600040068015013a12bc05880a6802b399c1ad84af00be008400c801d00be006c1ad812100290086257801b02ca399c01c85b11dda3b7405780d3067205440da80208033017c2578e670032007605880ae803301f401c8e67003601e402f84af02ca004400ac0b101a500460a8814a801f12bc000800d00ea020c76e8e6701ca050410e809d018a059405e804b01aa0ce4090815103b6234c76b88ca800b000403b84af09b6003c002807f1cce16c401c82d1095e0004006801b02ca027406f80a5067202ec0528079058e248c49084bf006d003e0978123001e038400d80c6801f16c401c82d11e22087c7338eed1a12033c06480890c8a13ec71440058062136c2d8803905a2115c2578005043e399c7618389072a02b40c58086801b0034039400580fe136c004801b000900260008076800b036c7df806e8003000404880eb00220014004805d03b600c469282070e7e356438587331d7a14142e885f70d3e0344045841d025a003a008c0050002002407480eb0ba608dc008809b018e076c10380f7045624bc07f88b88023174c11b822b04120ce44b48ed71b7624bc45c81db01ee023a002c005041208ac00480eb01d201047338081023a00042e98237067200640ed8090800b00240208081023a399c00085d3046e03a4075809b03b608ac10380150031000600480e901d6001406e8edd1cce0004298806f0b9619fc2e98237045608244b382c701b500062e980150002174c11b80ab01ae00740f08067011a0044059401d803a24ba06bcf151b9102ae4b4801d8be6082403340058ba608dc07480eb045600141a3810106fe02ac45e4005800a393c08e8009003a03ac02e8f5901de14c42e88e0b0d0a17dc04580d101ee3a3420e8383080613540498721067e035a077c0eb00ba01fc0768e8d0be60232076c395009d0016727800900ba0d6c4ca813b086a08ac2e98237000a0824037400592da01fc20e80048023082400882c707a209344b340eb81d2011a02ec5f30bee017400e909b009d002600e809d008e002469281c70e8e08ac10281db0492087c00a4009843a0242003c0070011003e01981db01ee3a7400740e9813a0072031ce8f005d00261068f628007098409580330426076c07b80070006066c38680090de2018a003c0f70e6a1cdc38686f32082001c86640e789b61e640a880ee81c7093447a402b82ea00aa000c00102e502ae00080aa81c3000415940db80022b7206bc00115d103560008a4881a7000456f40d180022b4a067c001136d03360008aca8197000456640c980022afa063c001158503160008b028187000456b40c180022b6205ec00115cd02ee0008a36817300044dc40b780022b52059c00115c502be0008afe815b000456240a78002) (q (ReplayFast.packedGroup 3 0x56423a8473000e000c052802d186a02bc032813909b604b46a58ef902ae0e240338505030a01b2003c009007216c4168801108e6056400280b50142011400480390b620b44008847308ea3c4400a8001001a375479780d90a4d000e00480390b620b44008847308ea003c00480390b6200440ac8015000a000c053801d0091000e19c8005025600242d8801105b600540018095005e027c03180f709b634fa001c015000a00cc1308003000e016a001c213000a098419c8009007216c4168801108e611d416d8f11002a10740348003009a00a402c87d90151004600c8009007216c400a80050002003400882e7003e) (ReplayFast.packedGroup 1 0xac04c8001002617f40054001800200340028015001216c401c8f1105a2115400c801105b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23568 : (runProg 6 (evenMask 217) (s23568,get4 s23568 0) p23568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h70 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4128,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6564,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u72 Z2055 72),(R (R Z7532 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u56 Z2876 56)⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4584,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u27 Z1377 27),Z6844,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R (R Z7769 u44 44) u108 108),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5152,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1537,Z7124,Z1537,Z1537⟩,(R u121 Z2532 121),Z3390⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5539,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1817,Z7268,Z1817,Z1817⟩,(R u56 Z2666 56),Z3666⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z6642 u44 44) u108 108),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),Z7688,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨Z1394,(R (R Z6864 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2371,(R (R Z7798 u44 44) u108 108),Z2371,Z2371⟩,(R Z3205 u128 128)⟩,⟨⟨(R u16 Z674 16),Z5247,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1565 27),Z7148,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2568,Z3447⟩,⟨⟨Z909,Z5851,Z909,Z909⟩,⟨Z1854,Z7290,Z1854,Z1854⟩,(R Z2698 u120 120),Z3742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z6741 u44 44) u108 108),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2181,Z7728,Z2181,Z2181⟩,(R u121 Z2975 121)⟩,⟨⟨Z478,Z4972,Z478,Z478⟩,⟨(R u91 Z1430 91),Z7039,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R (R Z7823 u44 44) u108 108),Z2414,Z2414⟩,Z3271⟩,⟨⟨(R u70 Z715 70),Z5352,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7168,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2588,Z3522⟩,⟨⟨(R u27 Z945 27),Z6146,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7359,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2778 u38 38),Z3786⟩⟩,⟨⟨⟨Z161,Z4468,Z161,Z161⟩,⟨Z1324,Z6776,Z1324,Z1324⟩,⟨(R u37 Z2290 37),(R (R Z7751 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u27 Z531 27),Z5079,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,Z7063,Z1506,Z1506⟩,⟨(R u16 Z2445 16),Z7843,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3320⟩,⟨⟨Z770,Z5405,Z770,Z770⟩,⟨(R Z1734 u38 38),Z7239,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2647,Z3602⟩,⟨⟨(R u24 Z1008 24),Z6364,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1973 37),Z7384,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2852,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4148,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z6609,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u121 Z2093 121),(R (R Z7539 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2880 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4620,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),Z6848,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2352,(R (R Z7776 u44 44) u108 108),Z2352,Z2352⟩,Z3173⟩,⟨⟨Z621,Z5171,Z621,Z621⟩,⟨Z1541,Z7131,Z1541,Z1541⟩,Z2551,Z3413⟩,⟨⟨(R u65 Z859 65),Z5653,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1822,(R (R Z7272 u44 44) u108 108),Z1822,Z1822⟩,Z2677,Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4292,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2152,Z7695,Z2152,Z2152⟩,(R u121 Z2945 121)⟩,⟨⟨Z429,Z4907,Z429,Z429⟩,⟨(R u27 Z1398 27),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),(R (R (R Z7802 u44 44) u108 108) u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3210 u128 128)⟩,⟨⟨Z681,Z5278,Z681,Z681⟩,⟨(R u91 Z1586 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2574,Z3471⟩,⟨⟨Z918,Z5990,Z918,Z918⟩,⟨Z1863,Z7312,Z1863,Z1863⟩,(R u37 (R u21 Z2710 21) 37),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6746,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2211,Z7736,Z2211,Z2211⟩,(R u121 Z2979 121)⟩,⟨⟨Z484,Z5028,Z484,Z484⟩,⟨Z1470,(R (R Z7046 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2418,(R (R Z7827 u44 44) u108 108),Z2418,Z2418⟩,Z3276⟩,⟨⟨Z724,Z5363,Z724,Z724⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z7178,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2592,Z3547⟩,⟨⟨(R u91 Z967 91),Z6204,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R Z7369 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2800 u102 102) u120 120),Z3823⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4516,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1344,Z6796,Z1344,Z1344⟩,⟨(R u101 Z2310 101),Z7756,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z548 91),Z5086,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,(R Z7067 u128 128),Z1513,Z1513⟩,⟨(R u16 Z2455 16),(R Z7851 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3339⟩,⟨⟨(R Z774 u80 80),Z5420,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1760 u102 102),Z7249,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u56 Z2652 56),Z3620⟩,⟨⟨Z1029,(R Z6398 u128 128),Z1029,Z1029⟩,⟨(R u101 Z1987 101),Z7389,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z2856 u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4168,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1104 21),(R Z6626 u128 128),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2106 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u72 Z334 72),Z4672,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1385 91),Z6852,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,(R (R Z7780 u44 44) u108 108),Z2356,Z2356⟩,Z3183⟩,⟨⟨(R Z643 u5 5),Z5196,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1545,Z7135,Z1545,Z1545⟩,Z2558,Z3420⟩,⟨⟨Z883,Z5736,Z883,Z883⟩,⟨Z1830,(R (R Z7276 u44 44) u108 108),Z1830,Z1830⟩,Z2687,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1164 21),(R Z6700 u128 128),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2163,(R (R Z7705 u44 44) u108 108),Z2163,Z2163⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z450 65),Z4912,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),(R Z6873 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z7808,Z2388,Z2388⟩,(R Z3259 u128 128)⟩,⟨⟨Z690,Z5315,Z690,Z690⟩,⟨(R u91 Z1596 91),(R (R (R Z7157 u44 44) u108 108) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2580,Z3489⟩,⟨⟨Z927,(R (R Z6002 u44 44) u108 108),Z927,Z927⟩,⟨(R Z1868 u108 108),(R (R Z7346 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u101 Z2729 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6757 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z506,Z5061,Z506,Z506⟩,⟨Z1496,Z7051,Z1496,Z1496⟩,⟨Z2430,(R (R (R Z7831 u44 44) u108 108) u128 128),Z2430,Z2430⟩,Z3280⟩,⟨⟨(R u16 Z728 16),Z5373,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7185,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2616,Z3568⟩,⟨⟨(R u91 Z979 91),(R Z6229 u128 128),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1958,Z7373,Z1958,Z1958⟩,(R (R Z2805 u102 102) u120 120),Z3837⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4532,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1351,Z6800,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z7760,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),Z5109,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1526,(R (R Z7088 u44 44) u108 108),Z1526,Z1526⟩,(R (R Z2485 u80 80) u128 128),Z3355⟩,⟨⟨(R u16 Z783 16),Z5432,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1773,Z7253,Z1773,Z1773⟩,Z2657,Z3637⟩,⟨⟨(R Z1037 u88 88),(R (R Z6507 u44 44) u108 108),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1997 101),Z7395,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 (R u24 Z2863 24) 56),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1138 70),(R (R Z6631 u44 44) u108 108),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2122,(R (R Z7550 u44 44) u108 108),Z2122,Z2122⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4700,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u91 Z1390 91),Z6858,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,(R Z7786 u128 128),Z2362,Z2362⟩,Z3201⟩,⟨⟨(R Z669 u69 69),Z5211,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1549,(R Z7144 u128 128),Z1549,Z1549⟩,Z2563,Z3441⟩,⟨⟨Z901,Z5759,Z901,Z901⟩,⟨Z1845,Z7285,Z1845,Z1845⟩,(R Z2694 u120 120),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4348,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1198 u85 85) u88 88),Z6734,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2167 u108 108),(R (R Z7715 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z469,Z4952,Z469,Z469⟩,⟨(R u91 Z1426 91),Z6879,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R Z7819 u44 44) u108 108),Z2404,Z2404⟩,(R u56 Z3266 56)⟩,⟨⟨(R u70 Z705 70),Z5325,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z7161,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2584,Z3512⟩,⟨⟨Z932,Z6106,Z932,Z932⟩,⟨(R u37 Z1880 37),(R (R Z7355 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u101 Z2740 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4444,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6763 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2281 37),(R Z7747 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z510,Z5072,Z510,Z510⟩,⟨Z1501,Z7058,Z1501,Z1501⟩,⟨Z2438,Z7838,Z2438,Z2438⟩,(R u56 Z3284 56)⟩,⟨⟨Z764,Z5380,Z764,Z764⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7207,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2639,Z3579⟩,⟨⟨(R u24 Z995 24),(R (R Z6265 u44 44) u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1969 37),(R (R Z7379 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2843,Z3858⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4552,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1357,Z6839,Z1357,Z1357⟩,⟨Z2329,(R Z7765 u128 128),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z589 u44 44),Z5139,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1533,Z7118,Z1533,Z1533⟩,(R u57 Z2493 57),Z3384⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5457,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1812,(R Z7264 u128 128),Z1812,Z1812⟩,Z2662,Z3644⟩,⟨⟨(R u21 Z1044 21),Z6554,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2011,Z7523,Z2011,Z2011⟩,(R u56 (R u24 Z2869 24) 56),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4132,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6576 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2058 u102 102) u120 120),Z7533,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R u56 (R u24 Z2877 24) 56)⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u91 Z1378 91),Z6845,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z7771,Z2348,Z2348⟩,Z3155⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5154,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1538,Z7126,Z1538,Z1538⟩,Z2537,Z3403⟩,⟨⟨Z830,Z5566,Z830,Z830⟩,⟨Z1818,Z7269,Z1818,Z1818⟩,Z2667,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R (R Z6644 u44 44) u108 108),Z1148,Z1148⟩,⟨(R Z2140 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z411 1),Z4732,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),(R (R Z6865 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,(R (R Z7799 u44 44) u108 108),Z2374,Z2374⟩,(R Z3206 u128 128)⟩,⟨⟨(R u16 Z675 16),Z5251,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1580 91),Z7150,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2570,Z3449⟩,⟨⟨Z913,Z5852,Z913,Z913⟩,⟨Z1856,(R Z7291 u128 128),Z1856,Z1856⟩,(R Z2699 u120 120),Z3743⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6742,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2193 u44 44),Z7733,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z480,Z4973,Z480,Z480⟩,⟨Z1446,Z7042,Z1446,Z1446⟩,⟨Z2415,(R (R Z7824 u44 44) u108 108),Z2415,Z2415⟩,(R u56 Z3272 56)⟩,⟨⟨Z716,Z5353,Z716,Z716⟩,⟨(R (R Z1654 u88 88) u128 128),Z7170,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2589,Z3524⟩,⟨⟨(R u27 Z951 27),Z6194,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1894 101),Z7360,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2784,Z3789⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4472,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1329,Z6777,Z1329,Z1329⟩,⟨(R u37 Z2291 37),(R (R Z7752 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u91 Z541 91),Z5081,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1507,Z7064,Z1507,Z1507⟩,⟨Z2449,Z7846,Z2449,Z2449⟩,Z3321⟩,⟨⟨(R Z771 u80 80),Z5415,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z7241 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 Z2648 56),Z3603⟩,⟨⟨Z1013,Z6370,Z1013,Z1013⟩,⟨(R u37 Z1974 37),Z7385,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2853 u120 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z6611,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u121 Z2096 121),Z7540,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4644,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),(R (R Z7777 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3174⟩,⟨⟨(R Z639 u5 5),Z5172,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1542,Z7132,Z1542,Z1542⟩,Z2553,Z3415⟩,⟨⟨(R u65 Z866 65),Z5656,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1824,(R (R Z7273 u44 44) u108 108),Z1824,Z1824⟩,Z2681,Z3691⟩⟩,⟨⟨⟨Z35,Z4304,Z35,Z35⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2160,(R Z7696 u128 128),Z2160,Z2160⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1403 27),Z6869,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),Z7803,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3211⟩,⟨⟨(R u16 Z683 16),Z5285,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1590 91),(R (R Z7154 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2577,Z3472⟩,⟨⟨Z920,Z5992,Z920,Z920⟩,⟨(R Z1865 u108 108),(R (R Z7313 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u37 (R u21 Z2716 21) 37),Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4404,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6747 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z7737,Z2214,Z2214⟩,(R u121 Z2980 121)⟩,⟨⟨Z485,Z5057,Z485,Z485⟩,⟨Z1483,Z7047,Z1483,Z1483⟩,⟨Z2420,(R (R Z7828 u44 44) u108 108),Z2420,Z2420⟩,Z3277⟩,⟨⟨(R u16 Z725 16),Z5366,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z7179,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2593,Z3550⟩,⟨⟨(R u91 Z971 91),(R (R Z6206 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R (R Z7370 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2802 u102 102) u120 120),Z3828⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4520,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1345,Z6797,Z1345,Z1345⟩,⟨(R u101 Z2311 101),Z7757,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u91 Z550 91),Z5102,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1519,Z7084,Z1519,Z1519⟩,⟨Z2463,(R Z7852 u128 128),Z2463,Z2463⟩,Z3351⟩,⟨⟨(R Z775 u80 80),Z5421,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1761 u102 102),(R (R Z7250 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u56 Z2654 56),Z3632⟩,⟨⟨Z1030,(R Z6400 u128 128),Z1030,Z1030⟩,⟨(R u101 Z1988 101),Z7392,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2857 u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4180,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1106 24),(R Z6628 u128 128),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2109 121),(R (R Z7547 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z335 72),Z4684,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1387 91),(R Z6855 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R (R (R Z7781 u44 44) u108 108) u128 128),Z2358,Z2358⟩,Z3192⟩,⟨⟨(R Z644 u5 5),Z5197,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1546,(R Z7136 u128 128),Z1546,Z1546⟩,Z2560,Z3432⟩,⟨⟨Z894,Z5737,Z894,Z894⟩,⟨Z1831,(R (R (R Z7277 u44 44) u108 108) u128 128),Z1831,Z1831⟩,Z2688,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z6704,Z1194,Z1194⟩,⟨(R Z2164 u108 108),(R (R Z7712 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z455,Z4926,Z455,Z455⟩,⟨(R u91 Z1423 91),Z6874,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z7812,Z2389,Z2389⟩,(R Z3260 u128 128)⟩,⟨⟨(R u70 Z702 70),Z5316,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1597 91),Z7158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2581,Z3491⟩,⟨⟨Z929,Z6014,Z929,Z929⟩,⟨(R Z1869 u108 108),Z7349,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u101 Z2732 101),Z3757⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4428,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6759,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),Z7742,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z507,Z5062,Z507,Z507⟩,⟨(R Z1498 u85 85),(R Z7052 u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R (R (R Z7832 u44 44) u108 108) u128 128),Z2432,Z2432⟩,(R u56 Z3281 56)⟩,⟨⟨(R u16 Z729 16),Z5375,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7187 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2621,Z3569⟩,⟨⟨(R u91 Z980 91),(R Z6231 u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R Z7376 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2806,Z3839⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4536,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1353,(R Z6805 u128 128),Z1353,Z1353⟩,⟨(R u101 Z2320 101),Z7761,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),Z5116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1528,Z7089,Z1528,Z1528⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3357⟩,⟨⟨(R u16 Z784 16),Z5441,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1787,Z7254,Z1787,Z1787⟩,(R u56 Z2658 56),Z3639⟩,⟨⟨(R Z1038 u88 88),Z6538,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1998 101),Z7512,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 (R u24 Z2866 24) 56),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4244,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z6632 u44 44) u108 108),Z1139,Z1139⟩,⟨Z2134,(R (R (R Z7551 u44 44) u108 108) u128 128),Z2134,Z2134⟩,(R u121 Z2936 121)⟩,⟨⟨(R u72 Z386 72),Z4704,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1391 91),Z6859,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z7791,Z2365,Z2365⟩,Z3202⟩,⟨⟨(R Z670 u69 69),Z5215,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1550,(R (R Z7145 u44 44) u108 108),Z1550,Z1550⟩,Z2564,Z3443⟩,⟨⟨Z904,Z5772,Z904,Z904⟩,⟨Z1847,Z7287,Z1847,Z1847⟩,(R Z2695 u120 120),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4360,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z6737,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2168,(R (R Z7716 u44 44) u108 108),Z2168,Z2168⟩,(R u57 Z2956 57)⟩,⟨⟨Z471,Z4957,Z471,Z471⟩,⟨(R u91 Z1427 91),(R Z6880 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R (R Z7820 u44 44) u108 108),Z2406,Z2406⟩,Z3268⟩,⟨⟨(R u70 Z706 70),Z5334,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u24 Z1621 24),(R Z7162 u128 128),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2585,Z3517⟩,⟨⟨Z933,Z6126,Z933,Z933⟩,⟨(R u37 Z1882 37),Z7356,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2753,Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6771,Z1307,Z1307⟩,⟨(R u37 Z2284 37),(R (R Z7748 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z511,Z5076,Z511,Z511⟩,⟨Z1502,Z7060,Z1502,Z1502⟩,⟨(R u16 Z2439 16),(R Z7839 u128 128),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3317⟩,⟨⟨Z765,Z5383,Z765,Z765⟩,⟨Z1712,(R (R Z7208 u44 44) u108 108),Z1712,Z1712⟩,Z2642,Z3589⟩,⟨⟨(R u24 Z1001 24),(R (R Z6266 u44 44) u108 108),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),(R (R Z7380 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2845,Z3859⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z4568,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1358,Z6840,Z1358,Z1358⟩,⟨Z2335,Z7766,Z2335,Z2335⟩,(R u121 Z3143 121)⟩,⟨⟨Z593,Z5141,Z593,Z593⟩,⟨Z1534,Z7119,Z1534,Z1534⟩,(R u121 Z2516 121),Z3385⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5462,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1813,(R (R Z7265 u44 44) u108 108),Z1813,Z1813⟩,Z2663,Z3645⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6556,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7524 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u56 (R u24 Z2872 24) 56),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4140,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z6588,Z1095,Z1095⟩,⟨(R u57 Z2067 57),Z7534,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 (R u24 Z2878 24) 56)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4612,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),Z6846,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),Z7772,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5155,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1539,Z7129,Z1539,Z1539⟩,Z2541,Z3408⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5599,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1819,Z7270,Z1819,Z1819⟩,Z2675,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R (R Z6646 u44 44) u108 108),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2148,Z7691,Z2148,Z2148⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z415 1),Z4904,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1396 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),(R (R Z7800 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3207 u128 128)⟩,⟨⟨Z677,Z5252,Z677,Z677⟩,⟨(R u91 Z1584 91),(R Z7151 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2571,Z3469⟩,⟨⟨Z914,Z5958,Z914,Z914⟩,⟨Z1857,(R Z7292 u128 128),Z1857,Z1857⟩,Z2700,Z3745⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6743,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2194 u44 44),(R (R Z7734 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z481,Z4980,Z481,Z481⟩,⟨Z1447,Z7044,Z1447,Z1447⟩,⟨Z2416,(R (R Z7825 u44 44) u108 108),Z2416,Z2416⟩,(R u56 Z3273 56)⟩,⟨⟨(R u70 Z717 70),Z5356,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7171 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2590,Z3525⟩,⟨⟨(R u27 Z954 27),Z6196,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2788,Z3791⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4504,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1330,(R Z6778 u128 128),Z1330,Z1330⟩,⟨(R u101 Z2304 101),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u91 Z544 91),Z5083,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,Z7065,Z1510,Z1510⟩,⟨(R u16 Z2450 16),(R Z7848 u128 128),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3326⟩,⟨⟨(R Z772 u80 80),Z5417,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u38 38),Z7244,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2649,Z3604⟩,⟨⟨Z1018,Z6372,Z1018,Z1018⟩,⟨(R u101 Z1985 101),(R Z7387 u128 128),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z2854 u120 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1100 21),Z6614,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2100 121),Z7541,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z326 u5 5),Z4664,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1383 91),Z6850,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),(R (R Z7778 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3177⟩,⟨⟨(R Z640 u5 5),Z5177,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1543,Z7133,Z1543,Z1543⟩,Z2554,Z3417⟩,⟨⟨(R u65 Z872 65),Z5710,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1825,(R (R Z7274 u44 44) u108 108),Z1825,Z1825⟩,Z2682,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1154 24),Z6680,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2161,(R (R Z7698 u44 44) u108 108),Z2161,Z2161⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z437 65),Z4909,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1404 27),Z6870,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u102 102),Z7804,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3257⟩,⟨⟨(R u16 Z684 16),Z5292,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1591 91),(R (R Z7155 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2578,Z3475⟩,⟨⟨Z922,Z5998,Z922,Z922⟩,⟨(R Z1866 u108 108),Z7317,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u37 (R u21 Z2719 21) 37),Z3750⟩⟩,⟨⟨⟨Z88,Z4412,Z88,Z88⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6755,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z7738,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z489,Z5059,Z489,Z489⟩,⟨(R Z1494 u85 85),Z7048,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2421,(R (R (R Z7829 u44 44) u108 108) u128 128),Z2421,Z2421⟩,(R u56 Z3278 56)⟩,⟨⟨(R u16 Z726 16),Z5370,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1659,Z7180,Z1659,Z1659⟩,Z2594,Z3563⟩,⟨⟨(R u91 Z973 91),Z6225,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z7371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2803 u102 102) u120 120),Z3830⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4524,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1349,Z6798,Z1349,Z1349⟩,⟨(R u101 Z2313 101),(R Z7758 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),Z5104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1521,Z7085,Z1521,Z1521⟩,(R (R Z2483 u80 80) u108 108),Z3352⟩,⟨⟨(R u16 Z778 16),Z5422,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1763 u102 102),Z7251,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2655,Z3633⟩,⟨⟨Z1031,(R (R Z6505 u44 44) u108 108),Z1031,Z1031⟩,⟨(R u101 Z1995 101),Z7393,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2858,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1108 24),(R (R Z6629 u44 44) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2112,(R (R Z7548 u44 44) u108 108),Z2112,Z2112⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z352 u69 69),Z4688,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1388 91),(R (R Z6856 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z7782,Z2359,Z2359⟩,Z3193⟩,⟨⟨(R Z665 u69 69),Z5208,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1547,(R (R Z7138 u44 44) u108 108),Z1547,Z1547⟩,Z2561,Z3433⟩,⟨⟨Z896,Z5751,Z896,Z896⟩,⟨Z1834,(R Z7282 u128 128),Z1834,Z1834⟩,Z2689,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z6712 u128 128),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2165 u108 108),(R (R Z7713 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨(R u91 Z1424 91),(R Z6877 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R Z7816 u128 128),Z2392,Z2392⟩,(R Z3262 u128 128)⟩,⟨⟨Z703,Z5317,Z703,Z703⟩,⟨(R u91 Z1598 91),Z7159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2582,Z3493⟩,⟨⟨Z930,Z6016,Z930,Z930⟩,⟨(R Z1870 u108 108),Z7351,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u101 Z2734 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6760,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z7743,Z2276,Z2276⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z508,Z5065,Z508,Z508⟩,⟨(R Z1499 u85 85),Z7054,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,Z7833,Z2435,Z2435⟩,(R u56 Z3282 56)⟩,⟨⟨(R u16 Z733 16),Z5376,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7205,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2626,Z3570⟩,⟨⟨(R u91 Z982 91),Z6262,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),(R (R Z7377 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2811 56),Z3840⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4544,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1355,(R (R Z6832 u44 44) u108 108),Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z7763,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨Z1529,Z7090,Z1529,Z1529⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3359⟩,⟨⟨(R u16 Z793 16),Z5443,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1788,(R (R Z7258 u44 44) u108 108),Z1788,Z1788⟩,(R u56 Z2659 56),Z3641⟩,⟨⟨(R Z1040 u88 88),(R (R Z6542 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1999 101),(R (R Z7515 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2867 56),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1140 70),(R (R Z6638 u44 44) u108 108),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2135,Z7558,Z2135,Z2135⟩,(R u121 Z2937 121)⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4708,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u91 Z1392 91),(R Z6862 u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R Z7795 u128 128),Z2367,Z2367⟩,Z3203⟩,⟨⟨Z671,Z5229,Z671,Z671⟩,⟨Z1551,Z7146,Z1551,Z1551⟩,Z2565,Z3445⟩,⟨⟨Z906,Z5776,Z906,Z906⟩,⟨Z1848,Z7288,Z1848,Z1848⟩,(R Z2696 u120 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1202 24),Z6738,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2169 u108 108),(R (R (R Z7717 u44 44) u108 108) u128 128),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z472,Z4968,Z472,Z472⟩,⟨(R u91 Z1428 91),(R Z6882 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,(R (R Z7821 u44 44) u108 108),Z2409,Z2409⟩,(R u56 Z3269 56)⟩,⟨⟨Z707,Z5339,Z707,Z707⟩,⟨(R u16 Z1622 16),Z7163,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2586,Z3519⟩,⟨⟨Z934,Z6130,Z934,Z934⟩,⟨(R u37 Z1883 37),Z7357,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2758,Z3783⟩⟩,⟨⟨⟨Z139,Z4460,Z139,Z139⟩,⟨Z1318,(R (R Z6772 u44 44) u108 108),Z1318,Z1318⟩,⟨(R u37 Z2285 37),(R (R Z7749 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z522 27),Z5077,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,(R (R Z7061 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2443,(R Z7841 u128 128),Z2443,Z2443⟩,Z3318⟩,⟨⟨Z766,Z5388,Z766,Z766⟩,⟨Z1726,Z7212,Z1726,Z1726⟩,Z2644,Z3598⟩,⟨⟨(R u24 Z1002 24),Z6284,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1971 37),(R (R Z7381 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2847,Z3861⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z4572,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u27 Z1364 27),(R (R Z6841 u44 44) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2341,(R Z7767 u128 128),Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨Z605,Z5148,Z605,Z605⟩,⟨Z1535,(R (R Z7121 u44 44) u108 108),Z1535,Z1535⟩,(R u121 Z2523 121),Z3386⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5533,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1814,Z7266,Z1814,Z1814⟩,(R u56 Z2664 56),Z3661⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6558,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u72 Z2044 72),Z7525,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u56 (R u24 Z2874 24) 56),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R Z6602 u44 44) u108 108),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u57 Z2080 57),(R Z7538 u128 128),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u56 (R u24 Z2879 24) 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4616,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R Z6847 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R Z7775 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3172⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5165,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1540,(R (R Z7130 u44 44) u108 108),Z1540,Z1540⟩,Z2547,Z3412⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5601,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1821,(R Z7271 u128 128),Z1821,Z1821⟩,Z2676,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R Z6648 u44 44) u108 108),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2150,Z7693,Z2150,Z2150⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z424 1),Z4905,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1397 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),(R (R Z7801 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3208 u128 128)⟩,⟨⟨Z678,Z5261,Z678,Z678⟩,⟨(R u91 Z1585 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2573,Z3470⟩,⟨⟨Z916,Z5974,Z916,Z916⟩,⟨Z1860,Z7310,Z1860,Z1860⟩,(R u37 Z2703 37),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6744,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2207,Z7735,Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨Z482,Z5003,Z482,Z482⟩,⟨(R u21 Z1455 21),Z7045,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2417,(R (R (R Z7826 u44 44) u108 108) u128 128),Z2417,Z2417⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z720 u80 80),Z5357,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z7174,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2591,Z3545⟩,⟨⟨(R u91 Z964 91),Z6202,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),Z7366,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2797,Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4512,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1331,Z6795,Z1331,Z1331⟩,⟨(R u101 Z2307 101),Z7755,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u91 Z546 91),Z5085,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1512,Z7066,Z1512,Z1512⟩,⟨(R u16 Z2451 16),Z7849,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3337⟩,⟨⟨(R Z773 u80 80),Z5419,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1752,Z7246,Z1752,Z1752⟩,Z2651,Z3613⟩,⟨⟨Z1019,(R (R Z6376 u44 44) u108 108),Z1019,Z1019⟩,⟨(R u101 Z1986 101),Z7388,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z2855 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4164,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1102 21),Z6618,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2102 121),(R Z7545 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u72 Z331 72),Z4668,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1384 91),Z6851,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),(R (R Z7779 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3178⟩,⟨⟨(R Z642 u5 5),Z5184,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1544,Z7134,Z1544,Z1544⟩,Z2557,Z3418⟩,⟨⟨(R Z878 u85 85),Z5735,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1828,(R (R Z7275 u44 44) u108 108),Z1828,Z1828⟩,Z2683,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4312,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),Z6692,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2162,Z7701,Z2162,Z2162⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z441 65),Z4910,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1421 91),Z6872,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R Z7807 u128 128),Z2382,Z2382⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z687 16),Z5313,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1592 91),(R (R Z7156 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2579,Z3488⟩,⟨⟨Z924,Z6000,Z924,Z924⟩,⟨Z1867,Z7343,Z1867,Z1867⟩,(R u37 (R u21 Z2720 21) 37),Z3754⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4416,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6756,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),(R Z7740 u128 128),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z500,Z5060,Z500,Z500⟩,⟨(R Z1495 u85 85),Z7049,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,(R (R Z7830 u44 44) u108 108),Z2429,Z2429⟩,(R u56 Z3279 56)⟩,⟨⟨(R u16 Z727 16),Z5372,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7181 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2600,Z3564⟩,⟨⟨(R u91 Z977 91),Z6227,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7372,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R Z2804 u102 102),Z3835⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4528,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1350,(R (R Z6799 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z7759,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z5106,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1524,Z7087,Z1524,Z1524⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3353⟩,⟨⟨(R u16 Z780 16),Z5431,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,Z7252,Z1765,Z1765⟩,Z2656,Z3635⟩,⟨⟨(R Z1036 u88 88),(R (R Z6506 u44 44) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1996 101),(R Z7394 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2860 56),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1110 24),(R (R Z6630 u44 44) u108 108),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2117,(R (R Z7549 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z4692,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u91 Z1389 91),Z6857,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z7783,Z2361,Z2361⟩,Z3194⟩,⟨⟨(R Z666 u69 69),Z5210,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1548,Z7140,Z1548,Z1548⟩,Z2562,Z3437⟩,⟨⟨Z898,Z5754,Z898,Z898⟩,⟨Z1837,Z7283,Z1837,Z1837⟩,Z2693,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6732,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2166 u108 108),(R (R Z7714 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z462,Z4945,Z462,Z462⟩,⟨(R u91 Z1425 91),Z6878,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R (R Z7818 u44 44) u108 108),Z2401,Z2401⟩,Z3265⟩,⟨⟨Z704,Z5320,Z704,Z704⟩,⟨Z1606,Z7160,Z1606,Z1606⟩,Z2583,Z3495⟩,⟨⟨Z931,Z6102,Z931,Z931⟩,⟨(R u37 Z1879 37),Z7354,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2738 101),Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6762,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),Z7744,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨Z1500,Z7057,Z1500,Z1500⟩,⟨Z2437,Z7837,Z2437,Z2437⟩,Z3283⟩,⟨⟨Z739,Z5379,Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7206,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2632,Z3574⟩,⟨⟨Z989,Z6264,Z989,Z989⟩,⟨(R u37 Z1962 37),(R (R Z7378 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2813 56),Z3854⟩⟩,⟨⟨⟨Z191,Z4548,Z191,Z191⟩,⟨Z1356,Z6835,Z1356,Z1356⟩,⟨Z2325,Z7764,Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z576 16),Z5128,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1531,Z7093,Z1531,Z1531⟩,(R u57 Z2490 57),Z3382⟩,⟨⟨(R u16 Z796 16),Z5452,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1811,Z7259,Z1811,Z1811⟩,(R u56 Z2660 56),Z3642⟩,⟨⟨(R Z1041 u88 88),(R (R Z6544 u44 44) u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z2000 101),Z7522,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 (R u24 Z2868 24) 56),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1141 70),(R (R Z6640 u44 44) u108 108),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2137,(R Z7566 u128 128),Z2137,Z2137⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4724,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1393 91),(R (R Z6863 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R (R Z7797 u44 44) u108 108),Z2368,Z2368⟩,Z3204⟩,⟨⟨(R u16 Z672 16),Z5240,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1552,Z7147,Z1552,Z1552⟩,Z2567,Z3446⟩,⟨⟨Z908,Z5850,Z908,Z908⟩,⟨Z1850,(R Z7289 u128 128),Z1850,Z1850⟩,Z2697,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4368,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6740,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2170,Z7719,Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨Z475,Z4970,Z475,Z475⟩,⟨(R u91 Z1429 91),Z7037,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,(R (R (R Z7822 u44 44) u108 108) u128 128),Z2411,Z2411⟩,Z3270⟩,⟨⟨(R u70 Z714 70),Z5341,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z7167,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,Z2587,Z3521⟩,⟨⟨Z935,(R (R Z6142 u44 44) u108 108),Z935,Z935⟩,⟨(R u37 Z1885 37),Z7358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2764 56),Z3784⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1319,Z6775,Z1319,Z1319⟩,⟨(R u37 Z2287 37),(R (R Z7750 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3052⟩,⟨⟨(R u27 Z528 27),Z5078,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1505,Z7062,Z1505,Z1505⟩,⟨(R u16 Z2444 16),(R Z7842 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3319⟩,⟨⟨Z768,Z5401,Z768,Z768⟩,⟨(R Z1733 u38 38),Z7238,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2646,Z3599⟩,⟨⟨Z1005,Z6362,Z1005,Z1005⟩,⟨(R u37 Z1972 37),(R (R (R Z7382 u44 44) u108 108) u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850,Z3862⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4580,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u27 Z1374 27),Z6842,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2342,(R Z7768 u128 128),Z2342,Z2342⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z612 u80 80),Z5150,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1536,Z7122,Z1536,Z1536⟩,(R u121 Z2529 121),Z3388⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5536,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1815,Z7267,Z1815,Z1815⟩,(R u56 Z2665 56),Z3663⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6562,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u72 Z2046 72),Z7528,(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u56 (R u24 Z2875 24) 56),Z4127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23568 ok23568)
