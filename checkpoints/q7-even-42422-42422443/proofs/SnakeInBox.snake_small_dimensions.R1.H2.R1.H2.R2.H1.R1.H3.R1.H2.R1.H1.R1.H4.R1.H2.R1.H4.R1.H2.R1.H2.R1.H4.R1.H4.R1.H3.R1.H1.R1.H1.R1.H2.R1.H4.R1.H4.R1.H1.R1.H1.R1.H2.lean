import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s17054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8781641085360360095824) (lf 57349) (lf 57349)) (lf 16711622825) (lf 17249018101) (lf 13154803780)) (node (lf 1155209) (lf 13490495625) (lf 3178761) (lf 7674512144379207122956)) (node (lf 51131384569877) (lf 16711868617) (lf 3244369) (lf 8781541969884674048014)) (node (lf 1342130966160048162) (lf 1621361844068057128) (lf 8412526037910170271784) (lf 936856480001851428))) (node (node (lf 872488965) (lf 9298023808194401697964) (lf 141304224768237) (lf 17181335680)) (node (lf 83418980732527781374738436) (lf 1810573) (lf 3391763) (lf 120955675049996)) (node (lf 52231030431759) (lf 12839492374438441861204) (lf 3539297) (lf 990873288056274964)) (node (lf 129754989961356) (lf 110620845065368920025317422) (lf 8855392013067104190508) (lf 130854501072956))) (node (node (lf 1006706695) (lf 9371810785588751483038) (lf 141304358985951) (lf 81372987424776)) (node (lf 13745439023113) (lf 184724396580942) (lf 3162411) (lf 7231790287708884205582)) (node (lf 8191210140077751713934) (lf 53332690051153) (lf 3416479) (lf 8191291198819703324692)) (node (lf 1532083) (lf 7584194641) (lf 131954818023520) (lf 122059750096976))) (node (node (lf 1188972293469052932) (lf 14295801989) (lf 70926889525345) (lf 7674728314962298044424)) (node (lf 10404368998033204142098) (lf 16443482325) (lf 3195205) (lf 114358739402766)) (node (lf 11745419427) (lf 134155788370116) (lf 9297915703657241051164) (lf 8117414153830718210074)) (node (lf 1515699) (lf 2056371) (lf 12013649934) (lf 8117459212916736180292)))) (node (node (node (node (lf 155655) (lf 8781713150650979549278) (lf 155655) (lf 155655)) (lf 94905178124558541550665754) (lf 8389615675) (lf 14764703795)) (node (lf 114358739894408) (lf 745551) (lf 3178765) (lf 6936669403027247153164)) (node (lf 14832345243) (lf 136353804779672) (lf 3424599) (lf 9445732842930482954254)) (node (lf 3020201997) (lf 1941613) (lf 954855486422417448) (lf 990906273405468708))) (node (node (lf 1409392645) (lf 1564735) (lf 141304224653533) (lf 1071965574978715718)) (node (lf 7822230220957885309074) (lf 6376005711) (lf 3424537) (lf 140746884644876)) (node (lf 10671579287) (lf 138553297895580) (lf 3244397) (lf 108861583835156)) (node (lf 131403384938639) (lf 132507192058031) (lf 8855301942174068244526) (lf 120959433146436))) (node (node (lf 10134560903) (lf 12953559225) (lf 140204578824415) (lf 882780298319003656)) (node (lf 84122774184073) (lf 16174948553) (lf 3391797) (lf 6936669404126758780942)) (node (lf 1581209) (lf 1585337444088922204) (lf 1080947480969371672) (lf 882790193923653658)) (node (lf 33538661720085) (lf 132507192107217) (lf 1117024657037197408) (lf 122060555403356))) (node (node (lf 147337511018500) (lf 12027736546106338197510) (lf 141304358969585) (lf 8781587002582412951560)) (node (lf 86871888846994) (lf 9003002017000365523092) (lf 3342661) (lf 130851414065166)) (node (lf 1384489) (lf 131407143526599) (lf 954873082634993692) (lf 8117504225823265783834)) (node (lf 1564851) (lf 7852433461) (lf 1112510063769780238) (lf 8707800059272789360708)))) (node (node (node (lf 548899) (lf 1126004372998078618) (lf 139654890217658) (lf 15838576691)) (node (lf 10134659219) (lf 1712325) (lf 3293453) (lf 9395535884)) (node (lf 12684861589) (lf 6376087579) (lf 3277149) (lf 6936669407425293664276)) (node (lf 7315234829) (lf 13429734148749317144620) (lf 8855464068462118993960) (lf 999920069864292388))) (node (node (lf 4630683653) (lf 8523341855) (lf 9445872513900345131228) (lf 1062963873282097232)) (node (lf 2080579607) (lf 7449731143) (lf 3277083) (lf 8781541968785162420236)) (node (lf 10671546511) (lf 105785658228184424664186958) (lf 3309935) (lf 129752305074196)) (node (lf 130853629116558) (lf 139654084812974) (lf 1080959575597514798) (lf 140750642741316))) (node (node (lf 11208351879) (lf 581699) (lf 9445881521099733975230) (lf 107761266884616)) (node (lf 12416393365) (lf 117661972979858) (lf 3506487) (lf 8117261024846317568014)) (node (lf 55528088969251) (lf 1876069) (lf 900805697581842456) (lf 103364428267546)) (node (lf 846777897163571348) (lf 140753663541456) (lf 806221308240166920) (lf 129757271130206))) (node (node (lf 1215997190170861574) (lf 126457260597382) (lf 1157564759124345024) (lf 7674485122781442850828)) (node (lf 15944730714125) (lf 14967038163) (lf 3293511) (lf 7305793436785970806798)) (node (lf 101166412513416) (lf 7584145509) (lf 9371702681051725103134) (lf 13288128548)) (node (lf 9076653869361316282518) (lf 16443547861) (lf 12013748250) (lf 8781650085962545086532)))) (node (node (node (lf 1204359) (lf 35738221912093) (lf 70926889492541) (lf 15972810803)) (node (lf 46730922074131) (lf 1810629) (lf 3244303) (lf 103363488743436)) (node (lf 121508719730837) (lf 68725987057749) (lf 3318163) (lf 9932406804)) (node (lf 59927477723149) (lf 132507057823917) (lf 900818893063749676) (lf 114361826410556))) (node (node (lf 13221568645) (lf 12819325087) (lf 2089087) (lf 7305541231908302716936)) (node (lf 14429642899) (lf 7449731087) (lf 3440927) (lf 8781650055176219508748)) (node (lf 14966841503) (lf 17047478486) (lf 3252619) (lf 7674728321559367811092)) (node (lf 483379) (lf 8657969263) (lf 1080969471202164800) (lf 129755660517446))) (node (node (lf 1122313) (lf 1459221260487139394) (lf 70927023808609) (lf 122054918258696)) (node (lf 1515673) (lf 14832804051) (lf 3440961) (lf 1152999578522648590)) (node (lf 88255274414894044026257412) (lf 59930162274341) (lf 1080947480969609240) (lf 120956614574106)) (node (lf 1098981675319574676) (lf 2007267) (lf 98415686221836) (lf 140753327095916))) (node (node (lf 95668115988614) (lf 14027399367) (lf 3195139) (lf 9445372553860781031436)) (node (lf 51129237069837) (lf 14430036119) (lf 3293515) (lf 8781532962685419290638)) (node (lf 12349415560) (lf 8121098341) (lf 774711501327269928) (lf 15838576676)) (node (lf 12416622761) (lf 2089207) (lf 114361222430756) (lf 8781587036667273412678))))) (node (node (node (node (node (lf 155653) (lf 8781650092559614853200) (lf 155653) (lf 155653)) (lf 9150449853405299277976) (lf 16712114361) (lf 13289021510)) (node (lf 14026907785) (lf 14027399305) (lf 3211529) (lf 8117234002149041668108)) (node (lf 51131384569869) (lf 16711852233) (lf 3293521) (lf 8117504219226196017166)) (node (lf 1342130966965370924) (lf 7449976939) (lf 109962437853224) (lf 999906875724562468))) (node (node (lf 1409359877) (lf 9298023808194401697948) (lf 141304224768189) (lf 17180917879)) (node (lf 99516339658901) (lf 1941645) (lf 3227925) (lf 122055186694156)) (node (lf 10551960965571011592206) (lf 12839366271999406669852) (lf 3309929) (lf 1153002877057531924)) (node (lf 129754989961356) (lf 110621361578709332567638062) (lf 1080958476085887020) (lf 140750105870396))) (node (node (lf 4764803079) (lf 11806492703664705601592) (lf 141304358887647) (lf 7674512142180183867400)) (node (lf 1261038683667218452) (lf 184725470322766) (lf 3195179) (lf 7305577264003856629774)) (node (lf 1302685) (lf 70925010329693) (lf 3359103) (lf 8781641052375011262484)) (node (lf 1466531) (lf 70926084186193) (lf 139651399532640) (lf 129756331606096))) (node (node (lf 7379454317793297612932) (lf 1026937276696404100) (lf 70926889525313) (lf 8781541966586139164680)) (node (lf 10404369013426366930962) (lf 14832803989) (lf 3227973) (lf 120955809267726)) (node (lf 11745419399) (lf 134156258156740) (lf 6420241642551826022428) (lf 7674728324857902694426)) (node (lf 1564857) (lf 1859795) (lf 16577052686) (lf 8781541999571487998020)))) (node (node (node (lf 286727) (lf 105016045559963) (lf 17114833147) (lf 14765416540)) (node (lf 1204243) (lf 876623) (lf 3195149) (lf 7674539165976971395084)) (node (lf 103914386186389) (lf 136353670561944) (lf 3490135) (lf 9445804900524521013262)) (node (lf 7315234853) (lf 68727060930667) (lf 9298113868637915480104) (lf 999913472794427428))) (node (node (lf 2483134469) (lf 4362592287) (lf 141304224653501) (lf 1071965570952183878)) (node (lf 7822230218758660702340) (lf 7449747535) (lf 3522841) (lf 8117414146134136815628)) (node (lf 10671579279) (lf 1826911) (lf 3309933) (lf 114359142055956)) (node (lf 131404458745999) (lf 140203773452463) (lf 1026930677881012270) (lf 122058944790596))) (node (node (lf 11208302727) (lf 17248559293) (lf 140203773386943) (lf 936823494652755976)) (node (lf 10268893333) (lf 5839151123) (lf 3359031) (lf 7231817309306648477710)) (node (lf 105563720745112) (lf 1585337444088922192) (lf 85768349966364) (lf 936833390257405978)) (node (lf 93091568007182266614972436) (lf 141303419363537) (lf 1135039055815114848) (lf 129757136912476))) (node (node (lf 147337511141389) (lf 127008023060679) (lf 141304358969537) (lf 78074720927756)) (node (lf 102265185861787) (lf 1761367) (lf 3162439) (lf 140747018862606)) (node (lf 22542605918217) (lf 131407143297191) (lf 1080973872201596956) (lf 8781587012478017601562)) (node (lf 1466535) (lf 16980582645) (lf 1071955127135223822) (lf 8191345268403510935620)))) (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 2072701) (lf 15839158380)) (node (lf 10403094675) (lf 1810641) (lf 3326221) (lf 882782497342259212)) (node (lf 14832345237) (lf 1810525) (lf 3342685) (lf 7674539170375017906196)) (node (lf 33538124849165) (lf 13429788193594314407980) (lf 9371972902526925963304) (lf 1153042459476590628))) (node (node (lf 4630814725) (lf 12953575611) (lf 9445872513899808129212) (lf 1071978769118249054)) (node (lf 5838675991) (lf 5302181903) (lf 3326235) (lf 8117504218126684389388)) (node (lf 14966579351) (lf 105784551419033653416149022) (lf 3342703) (lf 130851816718356)) (node (lf 130854635823246) (lf 1974385) (lf 963869282746941492) (lf 114362497499206))) (node (node (lf 13355835527) (lf 680003) (lf 9445881518900173848766) (lf 108860778528776)) (node (lf 1253525) (lf 1744981) (lf 3522875) (lf 9445426598155821203470)) (node (lf 55528357437477) (lf 7315693637) (lf 6346436649659320827928) (lf 107762474844186)) (node (lf 1098981675520925874) (lf 140753663525072) (lf 806225706286743560) (lf 130856782774366))) (node (node (lf 1216014782356905990) (lf 126458200121478) (lf 1157564758855909568) (lf 8117206980551277395980)) (node (lf 33537051025429) (lf 14430134471) (lf 3162443) (lf 8117450176030667472910)) (node (lf 12349415590) (lf 8121016421) (lf 1080950779504492574) (lf 13959299108)) (node (lf 3825639449) (lf 1040503) (lf 417828) (lf 9445732872617296904260)))) (node (node (node (lf 1335443) (lf 68723570745373) (lf 70926889361469) (lf 15973376110)) (node (lf 46731190542357) (lf 1941701) (lf 3260687) (lf 107761535320076)) (node (lf 1302559) (lf 53332555767837) (lf 3375457) (lf 846758097832935444)) (node (lf 130304812884109) (lf 1135039063399366828) (lf 900822191598682156) (lf 120958896275516))) (node (node (lf 10000375941) (lf 17114325179) (lf 70927023726687) (lf 7674476113383164837896)) (node (lf 14429642887) (lf 1712209) (lf 3227941) (lf 666610812592488462)) (node (lf 122606218076303) (lf 14967029918) (lf 3449251) (lf 7674737328758622568468)) (node (lf 417827) (lf 7584211025) (lf 1116998268757999680) (lf 130855172161606))) (node (node (lf 1188963496369373188) (lf 1459212463387459588) (lf 70927023743041) (lf 129751499767816)) (node (lf 1269787) (lf 14295916741) (lf 3522881) (lf 103363622961166)) (node (lf 88255274414894044227608580) (lf 1099008066820260036) (lf 7822176177757792567324) (lf 129752707727386)) (node (lf 466967) (lf 2007219) (lf 12013633548) (lf 8781541995173441486908))) (node (node (lf 1171597) (lf 114912455614601) (lf 3252619) (lf 5682263784414951669772)) (node (lf 51131384569883) (lf 9076798001593970114710) (lf 3342667) (lf 9445615749340171108366)) (node (lf 3959808035) (lf 7584129065) (lf 8412490009113151242280) (lf 15972810788)) (node (lf 12416622745) (lf 2023655) (lf 12616958003) (lf 8781641079862801956934))))) (node (node (node (node (node (lf 286725) (lf 8781713142954398154832) (lf 286725) (lf 286725)) (lf 1531963) (lf 17249018041) (lf 13960110160)) (node (lf 1712269) (lf 936859236700815496) (lf 3227913) (lf 8781316788803793485836)) (node (lf 10537361557) (lf 117661972889752) (lf 3342673) (lf 8781587005880947834894)) (node (lf 1342130966965354530) (lf 893035) (lf 1026930677478359080) (lf 1153029265336860708))) (node (node (lf 2483101701) (lf 9298023808194401632412) (lf 141304224719085) (lf 936857586157355078)) (node (lf 6641530511650192507012) (lf 1062970472298741900) (lf 3375385) (lf 129751768203276)) (node (lf 10551960982613777399830) (lf 12839492374438441861148) (lf 3178861) (lf 103364025614356)) (node (lf 1433647) (lf 110621361578709332299202606) (lf 8855464070661142249516) (lf 108864805060676))) (node (node (lf 4764852231) (lf 12953575613) (lf 141304358887615) (lf 84671522357256)) (node (lf 1261038683667218440) (lf 1513271053890756686) (lf 3309867) (lf 8117234003248553295886)) (node (lf 1581215) (lf 70925010329681) (lf 3383707) (lf 8781650059574266019860)) (node (lf 1466515) (lf 8657969233) (lf 1035953272043389028) (lf 130855843250256))) (node (node (lf 1155085) (lf 1630279) (lf 70926621089857) (lf 8117504215927661133832)) (node (lf 10404369013426501148690) (lf 16443416773) (lf 3260741) (lf 122055320911886)) (node (lf 15503581351) (lf 1892455) (lf 8855211860285916020764) (lf 8707745992987516633114)) (node (lf 1515687) (lf 1859763) (lf 882803942785318926) (lf 9445624786226239815748)))) (node (node (node (lf 548871) (lf 138001528627387) (lf 16980598971) (lf 14764925020)) (node (lf 1812111379) (lf 876635) (lf 3244301) (lf 8117261023746805940236)) (node (lf 121506572230805) (lf 6376104027) (lf 3539287) (lf 693635708891643924)) (node (lf 4094009357) (lf 62129722662957) (lf 1026913080728879144) (lf 1062963868517138468))) (node (node (lf 4630618117) (lf 4228341791) (lf 141304224522429) (lf 1112519963132674118)) (node (lf 7822230220957683957892) (lf 5436465167) (lf 3162395) (lf 8781532961585907662860)) (node (lf 12819095707) (lf 69825498701911) (lf 3342701) (lf 120956211920916)) (node (lf 104465350049934) (lf 139654084813030) (lf 1035937877135769646) (lf 129755526299716))) (node (node (lf 13355786375) (lf 17248559289) (lf 9445881521099734106334) (lf 1152996279987765256)) (node (lf 1253527) (lf 102157552558725185994768402) (lf 3408183) (lf 7305604285601620901902)) (node (lf 303139) (lf 1859683) (lf 1080969471201927232) (lf 990876586591158298)) (node (lf 103916265447573) (lf 141303419347153) (lf 1144046255204073568) (lf 130856648556636))) (node (node (lf 1206988891270258692) (lf 126458200129735) (lf 141304224751857) (lf 7231763265011608305676)) (node (lf 102265051635858) (lf 12618104422856248672278) (lf 3211591) (lf 7231970431693979353102)) (node (lf 31338833158153) (lf 1108016365720846502) (lf 1080949679992864796) (lf 12616957988)) (node (lf 1564839) (lf 16712114405) (lf 12013699092) (lf 8707854102468317904964)))) (node (node (node (lf 1106053) (lf 35738222026805) (lf 68727732019293) (lf 15838666860)) (node (lf 14161191059) (lf 1941713) (lf 3162383) (lf 1062926485121433612)) (node (lf 12684861581) (lf 53332555817045) (lf 3162463) (lf 8117261028144852451348)) (node (lf 59927477723173) (lf 13429788191944845590572) (lf 6641611587432091074604) (lf 107764756545596))) (node (node (lf 9463472261) (lf 17114341567) (lf 9335178535360133824700) (lf 1153043562411065438)) (node (lf 5838725143) (lf 7449862223) (lf 3359007) (lf 8781587004781436207116)) (node (lf 12819095695) (lf 105785658228184424664121374) (lf 3391859) (lf 140747421515796)) (node (lf 1071961176664227982) (lf 7584211053) (lf 1080962874132398132) (lf 120959567364166))) (node (node (lf 13355901063) (lf 811075) (lf 9408965512754617893054) (lf 114358336749576)) (node (lf 10268876937) (lf 51132995625029) (lf 3277117) (lf 9529753614)) (node (lf 88255274414894044227608610) (lf 7315693605) (lf 8855220865286147522584) (lf 108861986488346)) (node (lf 9002857885867424759956) (lf 111830139851395718072385586) (lf 12013600776) (lf 140752387571806))) (node (node (lf 1216014783430647814) (lf 13490512069) (lf 1157563659344281792) (lf 8190993956846249820172)) (node (lf 51129237069845) (lf 14967038151) (lf 3195211) (lf 8191237152325639897102)) (node (lf 11342758024) (lf 6913040425) (lf 6862963506918730334248) (lf 14764703780)) (node (lf 4362543129) (lf 974935) (lf 1466404) (lf 8117504250012521594950)))) (node (node (node (lf 89070240841860) (lf 95509714816837451367415836) (lf 68727329366109) (lf 15972884590)) (node (lf 46732801155093) (lf 1613965) (lf 3293455) (lf 108861046964236)) (node (lf 52228882915343) (lf 68725987057693) (lf 3440993) (lf 882786895388770324)) (node (lf 12617883788) (lf 1957999) (lf 900825490133614636) (lf 122058407919676))) (node (node (lf 13221601413) (lf 17114325167) (lf 115457138711701987074490430) (lf 78074452492296)) (node (lf 7895918115861830975622) (lf 62128917192783) (lf 3309861) (lf 81373390077966)) (node (lf 122606218043535) (lf 17047478430) (lf 3187075) (lf 8781541973183208931348)) (node (lf 417811) (lf 70926084202577) (lf 1135012667535917120) (lf 140750776959046))) (node (node (lf 1188972292462395396) (lf 1459221259480481796) (lf 70926889590897) (lf 130851011411976)) (node (lf 50031738724379) (lf 121510330785941) (lf 3547567) (lf 107761669537806)) (node (lf 3154452519) (lf 134156258156770) (lf 756690505747988508) (lf 130852219371546)) (node (lf 516119) (lf 2023603) (lf 16577036300) (lf 8781650081564498575420))) (node (node (lf 1171593) (lf 13490512009) (lf 3318163) (lf 81373255860236)) (node (lf 33537050976269) (lf 16711868629) (lf 3178833) (lf 8117459183229922230286)) (node (lf 7181131823) (lf 1621361844068073572) (lf 8855211866882985787432) (lf 17180917796)) (node (lf 16711622837) (lf 2023639) (lf 12617932860) (lf 8781713137456840015942))))) (node (node (node (node (node (lf 548869) (lf 8781650099156684619868) (lf 548869) (lf 548869)) (lf 4094124059) (lf 1153058410315284664) (lf 16577593424)) (node (lf 1712265) (lf 647235) (lf 3326217) (lf 84671790792716)) (node (lf 12684861595) (lf 136353804877976) (lf 3342675) (lf 8781641049076476379150)) (node (lf 1417261) (lf 909419) (lf 1035937876733116456) (lf 936857579513495588))) (node (node (lf 4630585349) (lf 9298010295745849426076) (lf 141304224719037) (lf 1071965570347876403)) (node (lf 7822122132367603810436) (lf 5436465223) (lf 3408153) (lf 130851279847436)) (node (lf 10551960982613777367054) (lf 12839492372788973043740) (lf 3195245) (lf 107762072190996)) (node (lf 7449468943) (lf 140203907735783) (lf 9150620983040286703660) (lf 114362363281476))) (node (node (lf 9597689991) (lf 17248559295) (lf 141304358756543) (lf 9127100424)) (node (lf 10268893333) (lf 184725470445649) (lf 3326251) (lf 84671925010446)) (node (lf 1286297) (lf 70925010313297) (lf 3309953) (lf 10335059994)) (node (lf 1482805) (lf 141303419363565) (lf 1080981565830070358) (lf 140751448047696))) (node (node (lf 147336437276676) (lf 12027664488512300269574) (lf 116061638510497148122693696) (lf 8707800026287440527368)) (node (lf 837756402579759250) (lf 14295802005) (lf 3293509) (lf 129751902421006)) (node (lf 15503515783) (lf 7449927751) (lf 900818891990007836) (lf 8781541976481743814682)) (node (lf 1515671) (lf 9224480056518695862450) (lf 990890333842407438) (lf 8117504248913009967172)))) (node (node (node (lf 286739) (lf 1126004373065261234) (lf 17114816699) (lf 14899634270)) (node (lf 82814444134824463330082835) (lf 1486246157188972610) (lf 3260685) (lf 8781343810401557757964)) (node (lf 10537312397) (lf 6241869851) (lf 3195229) (lf 84672327663636)) (node (lf 7315365933) (lf 13429788193594314408036) (lf 1134999473396383784) (lf 1153035862406725668))) (node (node (lf 2483200005) (lf 4228243487) (lf 139104127525053) (lf 990906279244038224)) (node (lf 7822230220957885309060) (lf 6375989319) (lf 3195163) (lf 7674737324360576057356)) (node (lf 14966579355) (lf 53332690001951) (lf 3285391) (lf 122055723565076)) (node (lf 130854635823270) (lf 131957436235950) (lf 1117002670428586030) (lf 130855037943876))) (node (node (lf 10134610055) (lf 565315) (lf 9445881521099734106302) (lf 103363220307976)) (node (lf 10268876937) (lf 14430134419) (lf 3424567) (lf 7674539167076483022862)) (node (lf 124256760676515) (lf 15504023779) (lf 131948912312387) (lf 1153006175592415258)) (node (lf 134702859460757) (lf 132507124990160) (lf 1135043453861691488) (lf 140752253354076))) (node (node (lf 1171471) (lf 117661167575174) (lf 1157564759124410560) (lf 7305550241306580729868)) (node (lf 1286173) (lf 12618104422856248573974) (lf 3227975) (lf 7305757407988951777294)) (node (lf 2751766537) (lf 1108012517094375590) (lf 6346436652957855711262) (lf 13153894436)) (node (lf 1368215) (lf 16712114357) (lf 936847138716516372) (lf 8707863109667572662340)))) (node (node (node (lf 1204357) (lf 68723570860085) (lf 70926889492573) (lf 16577822828)) (node (lf 1220629) (lf 1712269) (lf 3211535) (lf 1152998479011020812)) (node (lf 14832607389) (lf 68725718605909) (lf 3211615) (lf 8781343814799604269076)) (node (lf 59926403915789) (lf 13429788193594314358828) (lf 900815594528817196) (lf 108864268189756))) (node (node (lf 10000343173) (lf 12819325103) (lf 9445872510601273245884) (lf 76974940848136)) (node (lf 10671546515) (lf 6375989263) (lf 3408159) (lf 8781641047976964751372)) (node (lf 14966579343) (lf 105785658228184424395685918) (lf 3539315) (lf 8117414150532183326740)) (node (lf 434227) (lf 62129856946257) (lf 109964048465984) (lf 122059079008326))) (node (node (lf 13356032135) (lf 1613893) (lf 2105473) (lf 120955406614536)) (node (lf 1253513) (lf 51132995510293) (lf 3350935) (lf 882783596853886990)) (node (lf 88255274378863047984037892) (lf 6778560549) (lf 900818891721572376) (lf 114359544709146)) (node (lf 1098979476296319124) (lf 2056437) (lf 806222408020246540) (lf 130857722298476))) (node (node (lf 11745353871) (lf 110514274869385) (lf 3162371) (lf 8781289767206029213708)) (node (lf 33537051025421) (lf 14967038103) (lf 3260747) (lf 8707745986390446866446)) (node (lf 101166412513416) (lf 7584145449) (lf 7895981175048344272936) (lf 14898937892)) (node (lf 3825541145) (lf 2040055) (lf 974884) (lf 8707800060372300988486)))) (node (node (node (lf 1089541) (lf 139100906021045) (lf 68726792364093) (lf 17180917811)) (node (lf 46732801187861) (lf 1941725) (lf 3326223) (lf 114358605185036)) (node (lf 52228882882575) (lf 68725718556701) (lf 3514795) (lf 936830091722522644)) (node (lf 15839109260) (lf 110621361578709332567834702) (lf 1026930677746794540) (lf 129754989428796))) (node (node (lf 13221666949) (lf 17114325151) (lf 141304358985967) (lf 7231763262812585050120)) (node (lf 1253401) (lf 1513271053890756686) (lf 3326245) (lf 6936642382528994508814)) (node (lf 122608365592719) (lf 139652943757470) (lf 3219847) (lf 8117504222524730900500)) (node (lf 1482931) (lf 8657969261) (lf 1080980472224153684) (lf 120960238452816))) (node (node (lf 1188972293469052934) (lf 11953940565910645915652) (lf 70926889590849) (lf 140746616209416)) (node (lf 50031738740763) (lf 14832804037) (lf 3178821) (lf 108861181181966)) (node (lf 11342766243) (lf 129757741859012) (lf 8412471988117571960860) (lf 140747824168986)) (node (lf 93696104730989123072213014) (lf 2056419) (lf 936847138179645452) (lf 7674737355146901635140))) (node (node (lf 1712271) (lf 14027399365) (lf 3547567) (lf 6936642381429482881036)) (node (lf 51129237020685) (lf 14430150809) (lf 3211601) (lf 8707754993589701623822)) (node (lf 7181131811) (lf 1621361844068073512) (lf 9371720700947792756776) (lf 882808885621522468)) (node (lf 12416524441) (lf 2039929) (lf 12617441340) (lf 8707854109065387671632))))))
set_option maxRecDepth 524288 in
private def p17054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb433b86c105e303c442742d185ea0cec09b86f3054219b2143c065054a0bd419d833904e6046c0998137025e04e41fc84470dee1794365844906d20dac0f880d9050e0f9c16c82d1012a1b0436b80f1032e0d543a28390850f0b8420183068143059c05082a9055a1bec43787f2849b059c05082a9057a0aac1568313068e09343f28876849b0a1c12642cd84ea138a143c86f0fa9093614e86790e161c2417a827506760ce4136812f074e1b4c07c81430ad5059e05082a702ce0d1c3de4167854e1e9415382990f69051e010805c814301dc15382bd055a0a2c12681670de20a7414c80a1028e0a1c37f86fd04c219ba143c2990142051c14e82a705560a1c2f587fa850f0a9c15e82ab051604dc19e84430d6209843fe4147854e0aac15687db0bd61bba050c29d054e0aa415e82ab055a0a2c144828705761c1c050866f0bd61ac2050c0a1028e0b3407780ff01f204dc19e84430e7a03a43b342cd80d617ac0c887fc828f1bfc361819100d5028624885190a56028418e814708860cf409b86c2828f1ff40c883928143123429c84a3091214f4256849309ae141c24885190a561f8c31387fd0e0218b4314862b049604dc19e833b08820bac17881910726104c18c8415083a01f4331802108da051c17f82e705ca052c39e83e7020e0d343b3808d01c20b3407180a107aa08b40608535024e150425b446d860211b20a3c5bf0ad211a40a3830a8fc7110c19e87e3026e1bfa3f1c19108860ce419e84910a3214ac14e83930722104c1a88137049611bc17e886701111c1e14c82a705560ab43fd85eb0df91bc60b3824d054e0aac15686f10bd61f8a258c52f096119de17181190651059e0b386768da304dc09786d08cef093417a824d05560ab419d833908861c1c14e867704ea201e029826e8e0f0aac15688708bd704dc213c4430679059e126807705560ab40b385ea8847108c21383e68df3013413b82708bd70bd419d8339088604dc223c6f905321c1a0b3c06505560ab415d8313054a0bd413a833904da09bc1fc8443088e059c02980550bd607c406c87e1880a0c223a2c5250a5614f428c84ad0922212a35cc74500d1093603b82a705520af415582ad05160a2415d87e1049a1edc02986e4887f034c208c2e7014d093612687b684c3107c0cc81030726202c035424d85320a7413a826f04e20ff417982f908220b4c13082fd05ce0b9435c836906d620241f3843f048e11bc372807d100d091e123824d03e120260e281c30039201e20984230f921f4432c86a30e5e1e7401080ff03321f76033874590160e4a35cc6b9100e20243a2802901fe019c24984d70a260c9c209841f0fba092c236c3cf08e910463e9827504de0be417983fd04e20a741b4836b0c1e11b443a84110dc921d618580d901ae07c4123847307520224439c13100f111b621f844507ce07c420080d90615104620281f1088a06ac03c83b108da101420081f107ce08e420847e185521eaa03bc2a905361eac3f0829b054e0ab44398875078e110c19e83b100ee0bd437847e1853e0a6c15382a9055a21dc3f286f310de1f823f2c2a7055a0d1c37d886f0fc921de3f983470fd521d615382ab05ea1f8a439c29b05560ab419d8339088621c609b86f890df0bd4436c137067521160168844826304c409a81f090d700a4036880b072121a628c852a89b30fe411d84d888a30fe4228486780720a041314865840205da431c1cd01a2029224ac05b092a14f424041e783ce078c0a041ed83de07b40a0486186ae056242fc493070a135c27dc4fb051d217627084fe90b700b442cc06910af0b0442ac49309ae1412429c8350149149e02e84858a721212104c53f0a4d06e60dc82088a8715142a1485186220474070484f811a0382426c84300d1212e033800301c1138629f84e090930bbc12e484781c22044244484580ce096c421c49309ae13a2420c4ef0a72126241fc81500e520f602c883b8576022241cc2f5067520de06b814a87d70fdc10083ea880f0fdc203468d82021a3239bc3f908161132390c05901111c461fd872084230704207821083b306fc0ec443187be10c226dc71101f21cda23fc47f09b512a625480c4906b0fdc1f781fd080d132604e80c2894f13242534721869e0dba264c54109911366207845089971c841a3871e894b030c0ef84cb094912a6254853b09b10fae1f584069067035c031483183820fe420783e683a706fc0e941d7837e075a366c0d500c510de0c4818b0d4910ce3bc81910d2106ce0c88385072506c60d881ed036507460df81d086c710dc1eb843286bf0d7c1ec83628d8703bc07f80f90d861b34294c12f01d3024c074435b87e20d6a291c6f7032219b2271c2f504dd11f623e852285df14a40f2c53909c505e61fa82ee82eb05d40f28178905f093c1a9802704b911ee034848d08f6138c12e482d86a60e42415c3251053123c413c52f0a212096127835900660972411c02502de0172262c47d0989208606780a4903f00cc127825d02b2207627384bd8a3212f2261c53f0985206e03a880d901a130a25dc02b097601a240cc04300b913ae29e84ea8997151426544c1898214f42444817808a01d240ac489102714f424a48118a7a12b2407c4af101b14fc24b480b8a56146424844bb82ae077624685390975076e0ed81dd0485) (ReplayFast.packedGroup 6 0x2356000807291a70e140c248d1805203fc03348cf8086099a466c85d04b5232e07c88c9805a019a463c389033d23160b2836c818b03141a584ab0a4122ae00e880902c207c2121c02b06aa22aa115c22b048511061868440918700ac460c19700d114560698514917f0aac1dd82c2917b010c45dc4b1077622cc26e4453847e114a11cc23901d122e623c82c0819b036406681f081bb130c245838503221344035806901ba00140c24529820a14a240ac8150a6d1b1636284fc8a0b127c28248b7899a13f245ac18b07820e141aa8391113212fe25f852c91630f04012884709ba11e62438504811f004c0478478915f110c19f489f913e09a227cc2a7116213e2453c16f031212ea0abc491091212f4275826906ee0dc40ab47e5854e008445387e5115d22ce2778500915f010c24184ed115d22c60218067091212342758485115f09a4456c3770a5d22ae1c888a9901601a2453c021114b1374451c85500d122860148068913f0dd440c489d89be204c447489b8032018a44cc14d02ad15062a084ce912f20740ab476785621d9a44ac48700b9224e00c80aa912300cc1ac825e911f01141598072911b0be4137488b906a0c1a0c0c38503012226026827d09c5221e26f8813034e1152442c2f506da09ca441c2d304b508e611c80ec8e1300c4384488186ee09a243fc48110fb13ac258487b870a0e5243cc2b509991fee3fd806c90ef06a40d581f090eb043404980ec89a712340f2882e87ab134c1ea487182de017a435c38703010146027805103e121461c28191030a130403546cd806e1b32427c05703e1100e20180729097024c01b82e301aa029a424c073102a019a423c16f10312106020805a902f1fec03347fd908615123fdc84304b91f9624580688fc702340788850875f09a40d28365075d1f6e0c4863f870e053431f4767870e1342377c2b10ddd1c2e15b851e882300fc208462d856e1c2a057c26910821152054c0af002e02a20a3c02102de1bc431681468e8b04ac03c42f182360bc239ec0ff05ae21120a9c153054910fe01f843e8e1704740394425884a0f9a287c49109121314409850e8e130b5c12d4707891201b2380c47508e6102e2058452881f050c03c423b8476103c229453d80de022229bc2b90a6d12c6158853c851f12c414742db85b60b941f346ff861e038a37ec2ff00cd1bbe1ab86ee8def13ac26f46f186ae09720a9c02d0a5e054c12e46ef84ba0d9c26f84eb04d102b601d80ac8da713140c046d188860ce2365c08d01ea0382362c81300e5126e258849b00e51b0e26f830f09991ac6026801c8cf30bd41364677870a1342339c4eb04cd19be0c084c709f519b61bd805c8cc70414074463f834e06022f2c30d09f515a607f802900d9151e08285148a8b0b5c12f434f87da0d3c1ae45418a620e8229fc30f09a914f61b3826889e314c4278453b8042019a29cc3850999142e188850a81a3010403940c7818e03440f845378082069c03a451f808201d228cc05300f1145604980a680130474428800900e5037e06f84cc8a1f01d400581808a1700a431f44f9854e179226ec2a7058510f6127850e8097093c025425b849e096a12fc24f04bd0966127825884bb093c12e42ed87ea0bb21f9c3f3087909a61288268839706dc0e5426784a2099a26bc1050ad1083e0e0820e89a7137426944ab89ba12aa250c53b0941131e26b84c6897f135c25f44b389ae12ca24fc4d7093d134629f84d0802714fc00944f78a3e142a047c541011d12d62a284b489eb14642a344ef8a7213ba266c53d099911de29e847689e714f428a43d58a6e0f52147c4f7051d134627a828e899f13e414744cd89e60a3a0efc4d103bd128626781de88f313340ef408f8942023a009c479002511de23b80128bd3093c1a980270bd111561598816889b0fe4226445387f21152227c3f9089d0f761fc845283ab06fc0ea436f87f60dba1b6c3fb06d9053e0e1814e85f70ff417d40a187ba028231fc0f1011a211c036462d89c2120a23dc24f08f514c628c85308c570e140c8886a874710ec1d1447b8322143a025c02d032e0d6423d40498092012a314c19100d1012e02581f08c4f0d441cb45eb832201b22f4c25d0bcf0bbc1c845bf805a16fa2f2c0210b7d121e26b84868b7f0b0c27f848b00cd15ae20f83248a5f010c0a344af8a7e12ba288c483091714fc24544e58a2214bc2724569825603a21c9c41f072514d622281ab076114ae202846e8a47038c00781848a1f00b41a9847a8a130c8c030c2bd09fd017e030800100bd141e41683531091135604680e2895b12b429e84de896f14ec28444a388960cf2249c3cb08db110c1d8444783421592107c40d041d11061a1832488070a24427434d8a5e135217fc4d709250b4607b806a857b14fc2874183840e060a152c02100d1093614586b882cf0ff41fc8338814307ac1f2836c80ef028403b8299053a09340b382bd05560ab415284470bce19cc2f482f504ea0b3419d833904da015c02a81390da20e9c0f880d902860c142b582e701e21b12152c0a100ee059c143c0530599028603b8299049a0aa43e44077849a059c03b82a9057a0aac156828b05120aec05087ab05a2019414382a5009a014c31f86f700420bd419d811b025e1b2c29180690922122428c853d0a5612b41c984130832)) (q (ReplayFast.packedGroup 6 0x275409e49d793461ee44eb82a913b314343e849d7858613fc27089190ef1275621b877893a7045c19445078782141a4e8c02d12f9273e1dd87d6939b073405444ab80f612aa4e5c10f0149272609b8078895712ac34f49c58e1213944e249c785d6046c19949c5861e0b5c07a8322895701ec25549c380fa196a4e0c3fd07f20cfa2a0c3870a8112ae35284ab135a0aac15382a90d4e1a744dec6a30a1b014c4de44ab80fa18da061c50d0956030a4ddc137137526fe20f80fb0649227e021889e933326644b749bd85ea04dc19f8273075601e244fc027113d25ce154830d12e625ba4ddc44305ea0cfa4dcc24f0ced26de1fb8308936b05bc44c42ef84ba0bbc1ca49b388260ca211ac23507b926c60f28501058126be26f882e935b009c4be49ab86d609ca4d4c0ef0151269e24184e11231268e15389a2934b014c17a82728133026423b49a3808624ec26e49a1861e152a4cfc4e710d20e5a4cec4c303012176018897c81930d4c1cb4091806e032404880a6846f137442e891881db042c07641af846e06ba0d5c1ab0a3104fe0d5813f00f120a6414806c92eb0fec1fe805304e5228e09580ea909700b407b8207109601b2256c709095a1b2a17bc9750e1104f601680cb91460b0a05ec04f027a0bdc04880cb0179225e1ab814d112d266e1fd827290d705344354999854e265e021893a90f30c341c388788aaf1234242848909d60abc2ab852e932b07140e080ec93270d14160499184b6263e42e82c6931b13fc4a0498b91b2019a4c4c35713050e8e15a83a2930f00b446084dc930b09744a2c85d12dd225e0198896843b063410e43f383320fca112c737044913e601084f88487065c12146ef80661bba489c03112250b460cc82d08e7b093c39e454580621512472c037128917ce15988e4884f04bc213453f81ea14fa2f3c5e704b906de0db85f292930b0c460c85d04b9212e248838712910436086884a90c3131446941b7805a06ec0db818910c200b4460498384ba217445f4317862e0e3a199c30d066524861c38341049e23a4490466f809a09f43668037012600740af898084670624337412d820a04b407382330295260601b8093019e041403180a503f205ca46bc037019e151a063c0c711ad25fe13e86cc8ffb00b43fe88d092fb0f0447b4845849e21124bdc2a704d125e642e82be92ef0c344754975908615a24b9c67709fd25c633682c292df0aa41a082c092db0b4c47a48a7829a0d5c453496b804e064426980688aaf0dd4134409f813e155a45ac025116925a615583b7058522d60b788b492cf0c34193496582de00944a94897912e0972061c7090185258e17a830492c30adc0394895912a13a224dc49b0d95141e127850689b30e0c1da839089530f0426e40e78126039a112c3dd09b208d4112422b816207d4254822a918312f424880688e1f1c3c07c867c88131a640c8879e837310240dc4891847a0f7241fc83f0a75077601688c1108622420acc1dd02b10ebe211846e83ab07f40ea434d85660eba10ec0f7040e01b410e834d091d003600680748c5703fc315491585f20dac0f8439f856e24520fdc311068a0cca0e8c1fb03a10cd60298503066a14c4146839e92bf011425840e3861e038a030c061064925760c4806c916f22dc15f495b902a0a92423c025108d14ce1d084c70a65256613d8957809a09c24aac491098a1f6a260c1890fb613042b44953855a0104161847900b92546015894f831201a24a6c8130a6d21fe021887f1031252e24b848b11a12526262818481c7081c07d80e2928f07e40e84945812203240554943905201aa1d2c8d911a10cd628184fd0a6213cc19a833102360bac03c8273034a0d941d24439826e0bd403c8273067e06941b28439074925061a082a9058901de1618077058d1fc615582a90fe124fe01c826287e7107c1c187dc846308c41f9493d80a60da4138493b804e13fc27e850109c213ac242889f04b924e615583b70589238e15988e2926f0aac16148f791ee24021d7c045102613ac1d78074926b009c12d4933805a096a471c4eb10260114471807305d623b237ec041028d09a602182688a270c9437e85129263014c271484f88560e6a264c1f30991015602a884e925f02a40e9c3ef03fa074a496c02900ce215426e492b80121222494c0f70011249e02082ad117322e402d492581aa0c2a491c2b104cd215e1568856924313fc160491f90ae019a48ec3c5058d246e24681e5123300cc37849178566238a48ac11d01a1244e07e80669223064c036490f822e0892486c02d00d1242e1568074892b010424a8074815b06fc0e280ac9213045c483c42d0651241627e82c48013204440982b70011240e24584ff058524061a9825c903b20740ad46398082011431c4817805a205a05cc0b9003923fe1b4827291fb1e7c0c9877891f7010403848f9855a0b0a47bc85d058523d6016884d04b523ce15686de91e3010402e4195832a1a42477c24f01fa2112135c2fb04d60c2a2a5c383055613321c5c54b0716133241fc041107d0cde08d82eb066d23b608d833a91d703fc4688829064523a618682a909a1239e17e826e91cb011413448d58916204c46a806691c7011413348e1825e0cea46fc2b5070e0e8a46ec41f064d1b2e18786ca91b7139419348d990aa0b1246bc1cd0149) (ReplayFast.packedGroup 6 0xb446c46c58272128a17ec11305f918c600f8630866b0ad419a46ab890a0794336825c8ce719cc2444695810e1e62344c2b70f3919fe01f80d305ce151a31ac93b058118ce069803b0a8d188615680410d8a0b02057c04508860ec41d681a506ca02ba307c489091a13ac0f285f306e20972305c02d114917f60a684768bb30d5c4c74479858611e442045d7891613fc03b45d3854e22e22e8c1911061169e294879c8b2703fc415856889e3257c27883b506ce0e0c15883a08b231d4c3d5811d0db916060cb876e8a470d4c1ab8694898f0474365880f111d12ce2528840865b040419640998046026222cc05f01111146016824f061e133424481c287c3008424581c283e703e429d41cb83e602740e543818f2a064c3b743618d5619fc07a8688858f0c0c4734285933a125a110c19110c9070e07c8066838301044b0419b8966131c29140df870a001400380df11a503762458629000e03720bbc3c10056065c121828b019505c602982708293044c06980a481c312bc070403d806e06fc0e280cf1375007e01e801f0c0102b601b8820814b0b8c054403d8c26007c0e1803d0baa009c05680d3014a17d42ed8149123102b62ea802703c207ac0b883e507b607040df83c506c217b42fa862112320d5c16c84e90b020bfc0e480ad0bfa176c215824b03360882052c1bf038a00ec4e5403d8386184c00f80a50079052627482ff015b25dc03440a5837e07140bb8285058e043c05682d30baa00ec0528027126a05242d385e0858f17442ec89650bad0a16016897711fe17820bbc3e507b60d842fa81eb03c205dc15d83e103d200cc48c83571312139c0f2847d0a020b0c16382a905b216442c28381050a014c31983c70a1a114431a84590b250b660b785d4807b070c309803d0bea17544b2807b0bc100f601e85d30c3626242fa403d8ba6176c2f682d90e7a178430588ff030e063401e85fc85b307042f6873d0c160b642f880f100ce24b4245860309fe0b0c28682a90c1d174e01380310ba5070e04085db005a25dc034848d03ca09741ab85f482af055c452401f8386007c03788098576089e14e8088803f17d40e1801f044e02042ed4227855a25dc015806911fe038c30180451011070e2f0801f03860714023801d00a6089c2ea89771271089e03d85da803f007c01c85d4807b07040df842f022e089a00fc03d0bb6007c4bbc1890be9007e00f89398fca180a00fc01504ea138c00f8069091613fc307896f0532182a48fc34112ed23a61c2824291ab0a3419348a18322221601083c1019521f627f88d509f900d601a80e2909713f449c4809829a055a319c3e503d6221431946b18052247a071c1c3038a1ac2023c0471011003e016818d00da212c244800f1022038a383c18d0e0d179e1a882d304c515c64d084fc8a4b0bfc03545118bce15c4000887d0a490cee474898c80b7008402d8511114104ee09d833a93b7010c25840ed812603b2488c02502de21fa299c3670a65202601c880891fb03dc015891090d70eec0c488fc84670e1c0a682328a670e1c299886a91fb0aac065800109ba22cc25846938316064434948d9805600a438e415981fa07240ac806c9133062c44c481d806626223b0c91906ae207238ac0f10ec1136e26d80f702061c52421c8d900d117be0c888fc85bb210c2f7409585ba02540534971892e126440984e1090a13f44b8825c93b3044421782fc91570a9c16041639156058c0f845a78082137c2748813090e169a414c09b04b512960fb80410a3e01cc0ae84a4888300b40818829083611024ebc1d3061521961c38864894b02c411784a493ab024c4ddc1050149263e4c7825c8b4f21041568073017e169a49bc3bd126d25fe026897e90cb00b44324769820603dc3b445e787060d4c1da85e68e0f21e4081870685df0d6417748438ad2210c2a2499f825e20e24bdc417019122a620980c991520322497c2b7099924560d2850e8fc724bc1854311904e0c9a147c311051e1f8a361c6c30e11243e1868320920f0d644cf8824920303f403643f985a6151a1fbc3f707f211ca47fc2ad019523760c882a4915300b4454444588ea11c4202844500aa09bc48a8270919b015427148ad805a228e156897c90e70c0c23a4865857220c60d3850f8a1e01a2416c8cd05850fce08183f28b4f046c0a54577834a046c03844ab81e2019a08cc119120d017e255805f0f86064402f87c3087a12aa2b8c383076a20b21bcc02d12010cb616b830d11b90c06125810702950bf6171832885b30424451426b81fe068620b87dc8133026402d405f895601f423d805f05560a9c15487d713b21ee202fc65b115a1ee402989d5076600b41dd83c50fae1f644dd87d100be061c0d0825d03ca14044b787cb11fa092c484842d121e0b8416c847108ea20c417e88fe83430d5c3bc405f8cb622b43dc89d507761f5c1e287d913761f441d986130c2e00b4032806911ea216c24682d3068212140f287cb04ba24241bd837106f2017c05f832d0ae20be4179830104d606842d3430185f2014c180840504e20dac29a81f08ae3014c139830706d621940d08576865b014c175832f065a09cc183836b10ca10144398131075615c2456c9d5005a275c12e84df09d213ac24388ad12f5275e021866d06e21204275897a93ab01944eb87d70556))) (q (q (ReplayFast.packedGroup 6 0x12942948688844f0a4c3cd82f511c21d44444864f05220a5414b87950f3e1a6401684d30385054e40988ed00e5022e02284b10776089a009c64f0026022c048c2a10d31022e045879909ba004c01380910906122c270806904ba0e34061c29f0f3d0246021802700ba1e6415384dd0122097426f84eb06ee09a2048c043004e01741bd84dc811713fc280848b09c212140a9876c80271e643cd80130d32266439e8725054e1e74294875103e603e404840138f320a9c013879b008609444cc879d0186004c24184ed09fe0174134837709b9004e25784e104b61c24169831506361c94087852901a600ec053875101161bfc00984d081870a9c01380431156174c27f84fd0a021384275848504b6233c02e82d5016607dc06182ec865f0ab426f81e5102613ac280888f122e0cbc160435b899e22dc266886909be0e3c18c825886530b9c49242ef849e21e210ec2d711d5066e01681030ff505f614c87be82b710a4194415582b600140aa413b804a26d204ac03305dd01de0cd852c806301dc3d8829d006101de01880770102197a03bc03106b61df2018c6a900ee00c43e74091902e122424684eb090a227a03bc0910f8e01dc3d886a9053e017c37582ad02f9024626a86a9006300c403b87b1005a019c24681e507f100c604887d500621cd407c85290ebd01de14c87cf0d520a4412b87c705361f641e080910faa00c439a85290ebe025432f807d0dd60ab403b80dd09fd02562eb81f2812302543e7821d0f8e0d041f486eb01221d7c08e8437010204ea21bc6210cbd024601887350cc6046c1f486eb012a1f3c10e87c7068202443de86210cde197a09dc21d0f8e02543e786a902760fae24584ff12dd0fa625c83e900fa197a1f4c21d0f8e02543e78341055200c439a82c109fe122c0f984d70ebd025604a87c7043b021c32f82910f620fa4354877d0dfa087204ac0910f7a00c439a80950cbe033c171897f04fa0bf41f5830a82fb00b40be409585760fa435480310e6a008404a86eb09ae1d7c21b84ff0916019c07b87a300621cd414c89d9093510de15482c3078210da1f4c08500f602043e386eb0cbe02561548041012a01cc3b38498812b00c404a873482ff152c425412587d213fa048c0910d52049418684a0824b0244354808502fe13fc27684970f8e14fc32f8091024914fe04886a9055e233c160832f00f60704375417f80621cd404886a900760abc12884af09c214fc3d8810f00f61bac02284d10102197c013893501a60b4c2a380a70ebe022c08e80e5002705fc009453f812218fa24dc05f0f61102e37b8932827725443be409181221f1c14887b10276137c1fcc9190ef904ee04887c7102604ec10ec07f0dd504ee0188735111e025608d811d0cc61d7a048c265065600c439a80d3043a1ec409d865f006e0fe43e7814905c6044c048809505f6222a1fcc02d00621cd44b784ff09161384465825b07f21d7a09dc065027620f210ec0310e6a04ec37580d3007e0b9c2a3875f023a223c40984fd05320a6c3e787d9039f0f044a0413b80fa197c157821d0f62073c16182c1027615420e7c0310e6a034c01f82e70a8e1d7c27f84fd091613ac29d88cf01de03dc17580a90f460c1c0e781cd080d087603e865f00860aec157805f0c6a04ee03e865f004200c439a83410f9e052426b82fd13b2071c3af8413043a1e8a018c0310f6204ec30f4227916623e209dc13b044e1f5436186a900fa1bac468840b0911089e36186a9027600c43d880870f8e234424584ff0ace250209dc0310f62187c01887b10522188c01887b10f8e126c09d87d5068218fc07f86b08277197c29f87bd00861f1c311849b044e2084375807b02761aa417580ff0ce614ea410c65f0a7e1ef436186a901fe14ec47184888a7f188c3e3849b044e14fc4cf87d48a7f197c29f86eb00821f1c4b785010ecf1214411877c8a7f188c3e3893100f61f5435484c781fe1d9a24dc2a7055a0aa43de86eb12621f52113c75f0c46197c24d87d5044e24c429f87bc89371d7c3e388210dd6131c24d87bc90431f1c3af80f500f61aa43b3c34105521ac224dc65f00820ab424d811b023a20e43ea42278062089c3d8453f80860944046830f004601ec35481f30912204423b84cd02fe14fa311c6230cbd1b0e018829d0f61188e01887b10c4618fe14e86a88c4700c43d886230f8e09d43de84f901fe187a311c03104fe1ec230fc2990f9d159e14d855187821f62060c18b0c7d00c601886a90182128615087ce8063019401884a10112030426ac2930f9d128603f84a0897301ec35444a181821f3c04fc29f00bd027604e809b013d02762a8809d0acd00c6018807d0dd500c606087cf010e1f1c01888a3086f0a7c3ec417d92fa1f62060c43701821f5416b865f02fa1f1c1548341136224d20bec73d010a1aa2060c17d018202143e340c1865610dc060865e886f02040bec73d0d51049604086a881831c24274848709be20444098031049e188c30f807b0dd623c40208841055a242c03980c103ee08bc0ae84a10972049418780f509aa05f4361440b91c622243de43f1838603e4495435b804e05bc1ad891887c7269c478435b89d2121c478807b0dd50ba61f882e907c60d6a11ec23d081510ce21b8432895700a425543e984a21d9a11cc0930471072e1f481ca901f) (ReplayFast.packedGroup 6 0xca61408328896700b412e444587ee111221cc053087102be15980ae82b3064c0ac44af80661d82135c02904d5129e15385be801f03dc00744a18d261eb224ec7af034e1b7224ac07d0db90e061c0869a88bf008424a43e382de0f8a21ac1e50a0222aa214c8930d991036154899287f70f1401843ad87ca1c441d6438d91b615121bac375071a1a821fac40d08690fbe39581130f7d077e481806a82f30fd40ef84f702f10146028807887cb0eb40b283b087b700cc1c2818b0a0d0f36474876e87430ff44db439985a610a21c9c13702950e460c482df855a210a078c5c90b96117c2dc409d85be274a02dc05b01e202743ab437384fa0da44ab41d5874e11ba04ec1d506ea016c07880290eb60dcc36382ad12fa02721b9c05f0139075614f8374813b0a643a9409b812e0b4c04e81d50615016e078805b010e191202dc0f100b6026c03f86c681370dcc078875680b703c43a38375053203c402081890ea623d404d805a84db0ff41fd826c86e70dcc1bac0f101fe1d621b9c299053e03c415d805900ca022415d805f0ea507fe0ff8201061107461c2818b0721028e05181d086b70c344974181849e0d6a06fc383055a06440d3850f000a000406f818085930e0c16441c58a6e12742988499004201041c381a70572071435583a086df0d041d240e181c2125a1b5c05706d609c21aec41f120d063e1c2818f07250d661e0896485b3065c15242c9876a090a158c85f0c510a0e1a3891c84f70f044bc882e8397072c25384c883ab0fbc0ea40bb87de07f40eb40b9817602e210bc387056213ea0f5c383057213ea04ac18f029a0d641c28825012a207c273821710c107a60c48864839f062444b40358bbe00d431241bf861a0d0428940838bea06fc1b981cf0106231c00f41cf810206fe0df835706aa180414d8612837f06fc0f48612837f0b642ea802501060e240cf8899097a139c41781be81070f941ed81eb03c205cc164861306ba0d5404182d9031615ea041c2c90c260d541ed83e506ba07ac1418083039e176c1b7819704f6167a141c2c90c260d541ed83e506ba011c30283c1031616920e7c3db03c207ac0b983e505920d74023861306aa020c14185db039e065c2d24373810e1812164c38903d3007c14a8604808f011c4bb85f503d20e2400f8605010a176a0f4c6130316011a0e2c0270a6e125c24c84e1090a07a412e41b584ea05c2071c1a70a6502863ed880d0a6d011e071807f008e0ecc30d85e1036a184c1c180a10baa07144ad85da83d30dd447841c58baa184c2f481bf853a1802050c047038a011c0da85e101c6186c30980a112b213c430141b5808e07ac0f481b501c60f6c0f083cd0142101c0e282c9037d071630d81a70bc106fe2d685970b5e0e641b985aa815b06fc0e280ac81c7011c302801f07120f3a023c4a101c6011c1d985d50c0a01ec2f089650be91286042804681c7020402340df901a242a023c4af008e0ecc06f86050bc2176c2ea82ad0935037e25784a10c62011c1d986050bc2176c15689d10c02038c30184a9114a13fc27e80290986204c2f6888f007a037c2f840e38072038a258c417036512be1e483b3095d011e1d98047079212be30985db070a090c2fa40478942011c25086310c0a175445a85f489430e2400f8604808f017c0238600893700840654479892210a443482d313660e5a21bc6570c6e03fc3204429805a213412f44098d420fe60c4877487d31aa420b86a4871b03d4343437b855a11e218ec05f0f590c561bd8315063a0c642ad437b8b16163c18d8560862b0c542ae428f856e0a3a1bbc63706e305bc348436181fa1cb218fc013020603ec34343158b120c7c2c7429780ae26aa079c0f3052e136c07f8714852f03cc1b0422785720e0c2e840f3844e03cc33d80fb0d0503ce079868c844f03f426d41cf839e089c1bb85c4844f16140e7c37106f6161a0ccc38304c1037635181990fa1030e07f84f881230c341a0821c8027004c06180130d2a004c0e7879701221e6c11386db11121e741a0885701ba1e54048879b039e1e5c00988cb11a21d443378724839f004c18a80130d2a0acc06e8795005a073c244848d091613ac0f284ff0be609741b882c2839f03743ca80910f361cf4392802d0026232c3a885a711ae0cbc44140dd80261a5400980c3044e1b6c15680910f36004c0e784ff09162344392829b05ce1e7c46b80dd0ea1073e00980910f36021c3cc829b0f3e0a5c0e7879c852f0a6c3cf8013010e1e6444484a90f2d089e03e801381221e6c327838d0d32089c3cc8089052e14ec24584ff00261e541f4828712de1e721f4c38d0d32089c3cc864f052e13e43cb4013871a1a6411387990c9e0a5c29d848b09fe0224048879b00261e5c4b7879d0a1a22fc3d04297871a089c044869901221e6c07c80ff0ea2135c3924227844e0a443ca42278c9e0e3434c80910f3601fc1138751052e0a9414a8408871b193c14e8795010a1e64013807b0db60ab44be82a30f3d030e0408698812302441c6829901850e36149806505321e5414f84588187021c3ca879901860aec156809f0db5030e4e880c2862b01f436d422780421b6c2ff85fb038603e4244848d0012204c242879d044e1e5c159852f0e7a12ca14bc6db05261e6c24684850912204c01085ff0bf61cf442088f10e4a)) (q (ReplayFast.packedGroup 6 0xbcc1e3802d00da122c27f844905061b621c0c29b05c20afc25486dd03f30e2400f804d0702035c13e837304de0dac17c82f3078e1574265897f02e607e401682ad07f600c4416834705a626a44c543818712007c0268381111209f41b9826f05f20bcc1e387a907f61084015877f0e921e0c3c281030a1112a615f82e10a6615ec33786e3095216260c486d489530bdc35d84a90d7d15ee1c4801f009a09f41b9866f04de0be417983c7099615761fc853c89970ab401683fb0a7a1cf40c4803109961c6c081898a8a7b00b41fd88fe8a670afc1c4801f05c2013414d888904fa0dcc337826f05f20bcc1e385330de61b5c37686f50d821bec0c98341061a106c2c94533901e0e043d483fb084301a424584ff05be25041a387f2857f0e2400f82e1009a0a6c13e837304de0be417983c70d361a4415f866a878f09b41b583c7048e108422242bf855a24640f286a10062140415f414f829e00721bfc36506fd14760c487708a130ab41a2800912090b8616d829b0d3a1e94170877089f300b41ab86f1102e07943da80ff01f21404394875512de14a43db44b986820c342848940896f0b6c34e431781f20c5a259c4ff057a02d2217c42f013912a60818448894f040c07c86c888930d5c25c42bf868e0f1415f40fb81f61a2a21ac02912010f8e14c87a681cf04ac07343498a521d5a16dc29b0692022c3d382db0caa0f5601383e30ee50b6e04587a701020b6c04582e10ee50d2614d808b0f4e1b843b9891909d2121c423807d0ca90bb61768654865f0b5c46d870885db05bc3b942db81161a7a165c027112a0972133c07b0d3d096616782fa82c7058c02841b987aa06e211bc1030025035617380d50151082639e86bc83bf0b6c224833882af18b434340b58682243a057c30f137d022e057808b04b21a42057c0af00b20aec12c853d015e22c404582590d4a02d4045825901870a7c35040b5816a02bc1538847090213ac46782eb090a14040458259050625bc01886a30cd604dc45740b5811602bc48880b4815f022c12c8637015e0a6c0ab40b584b21a9a057c1df041202d40ab808b04b202bc1e282370d3502be0458259015d02d605a83410186022c12c869a8413011445d808b04b21ab40458259103a1a9a061c435123102d612c80b5011618da05ac209078a077c04582590186011415382510066246426f81e5065e204c2758501111e245c16080b50692147425b82ed059617f2104c259011608dc06141df8116096403e866a82b70eec35341578412022c12c86a481871a8414c869a814b03e438c867f0e8d022e052829b011615ec3f240a582ae022c05280c309f203e4153876f0e321d1c4cb852912de1dda052c15b02ae0a7c3ba408b8116029412c829b08650296052808b02ae191c14d8157054e1de41e080cb03be00a408180f90e32004c2ae8746814b022c0ab82990ee9022e052815701160f142c4408b8116056c05281570952061c13384cf094e0ecc323803109ba0d4425984df00fa0d3436a44a7805a0a9c2538987105a0d4416984dd0f261cf407c87230e9e235c32644dd878e213a254c15704ce00b4305890d0c8e183c03e86d484cf055c3b7415b82ae0a9c3b789d10ef1029614f80a482330b8c0ad40a582ae04643bc83c509ba13f4275845702ae0a9c4e885810c92032c0ef8001101e03bc13380d505c60294175888a8233055c3bc8157054e27441e084a90b0219243c284fd0196077c2758001101e03bc13380d505c6029417583070232074a045c15701161dea0abc53302ad163e0c4885882af055c2cf81770536163a2cfc157031200ac034848d03ca246424a8650821b1d4c3938651021a1ea2045c08b117a21ac2cf45898ede16243ba459f8daa165e03e86468b1f270c37340e181c2223a092c96f061a04922c5c34707860b7a2c4c73d0e3200b415384a7134620b407c864705a6161e46b87468af709642194571883e235413040af815e1a8a2b5c3450f550186186834100c225022b0c6d5103a1ba218ec31d0dcd08261e084a906aa13fc10481d08a7f0f044e743178a7e25ba057c0af00610966150808104b103a6074875a84b3096418b829d0edd0c5e1518259053a194445887ac84b3020415182590cae268c1e087ca84b30a8c15d805f04b20c5c4d183c10dcd0c5e15d82570ac1096615182591346009c1e083e30ef1096615382510cb60f04254835309fe08242708259070a0c5c33b4567804e0f8c3bd45618c7a017c328455d81aa024c08584108ab7005c44d42e180560d5c170825c82af011401582a7029a06240ab80688aa30f0c1a3898a8a9713f44a042e189d20bfc0c4890c82ab05a40aa41d98ae225a2051c1d903a6028c170830a86470b5c191453f801213f2057c3c7015d14ce0c487e48133009427f84fd0a021384242825d04b601740a880988a5f00941f143ad88860eb2296c1030ad510961dd896488431084212423d812600fc00e41bd875608f2073c10501cd06ee0dd81bd08ed143e08e82b701f2212212fc02704bd141e3d5805f0dc913ee45a877687db0fb4172893e83ab075423a44f782de1dda278c02706f5136e4b784d585de13f2269c01f0bf113461258474899f063400943678f660d9c3e244cd80be1ba2264c3b70d4d12e601687fa82b3069c370402f805e056210bc251042d) (ReplayFast.packedGroup 6 0x95c1e0835307d9110623d869e844308843e2443b88f2243217dc191061a0d0417d442d85522742210c08b00261ed411b841f00c110362a7817e85a324a424482d0871b009c4a942e385ba10b443982e3088a11c405d838c87db0d7c0d185a487cb250427f82a9061a26e2196c32d09ca1c2219bc04d04de0dcc179833687bb001c19d43d7800e19da15ac2e705690f1e40389c70a310cd61fb83348747107c0808060837b11d40de8472872309d417380d306d60c2c29a840506450e3611d8222866f108c2224335888a201c49e82f308450bee08189430a590b7621684d0856b0a04194801b8072098c1a786f8802f006c00b42738f8209cc3e884fb0cb109ce3e880810d4605dc3bb426785f2091a04ec42d013908d613b8444844b0a6c019421984ea1702034c43b08ae01a2104c209071a1a12104c05b0d6e03d434741f9919204d624584ff117d03c6029843b05520d1427e81f9066a13cc0d283650a320cdc13940b989162322034c5cd046a1cdc05c80f0806701a43e08069006604d403d86a2827b0a242894135826a0aac03483c50f561ddc0c4813c826b01a400f87d280d30a7c09a803304ce04d43df82090f4e0bbc244802d00d206243b941f980a60ef41a282b50876140c27e83350a6213cc1b283a304e60a3416e4135853e04d40fc8209006601f41de82fb0cad07e610c802503f204d622b8033041210ec1a283bd003e17341ee8891026a146410dc08b0f49086610c803300f61a4210cc033041210ec15a8345077a08942cb8021058a262c27f8503091613d403480130436086423342258ede08241de8345056a10ec22b802d003e216c0c3898b01de08942e642a3874a1c9a104c01f0f8a007c104801f0ef500ce15180330ee61a7c37083c7072108ce0ac8232878f07a43d343918066007c3e242fb89aa2502019c2a3053e00ca104c2090f5d00ce00f82fb078e1f4c3bb86e500660ef408e83910d450f1e1e3820905f50f1e17d83c7077a0d1404482a90eea1a44186802d1316087404580f90e321dc43378746878f007c104877a8773022c3e687bb0cde12a43ae42fb8f560bec00f87af077a1fc416285030a62007c24e88de83c70fec0f140eb820e03aa1d8c5c10b6e116c2e1438d8e8603e438b42fb868e0d143f541e387721f1205cc3dd089a078c1eb8406802f005c05c42cf85020fb212cc389086502ae18288e504b202aa11bc69d046e1ed205cc2cf01720bea1c0c04d04fa20ca1bdc04d05b609f4191433186d609b4191c055111a07c210ac59d0b3208542cd42e18f52040c34d40f181e20b842e784650b790b86231846108ba16ea08ec11d0f7e0d0c3e042db87fa266a16ac56b006106b61f281ad076103ee07d8798839f073c35981010d01073e08180fd0e7d03ee3b480fb0d650266259896e811f026404741b7806617620c9c13908960cfa08ec345068e1f2200fc2a3023a007c3b940c78222031a00fc29b003d05ae0298744803f04743d3811d0d3e047400f88a70ca9047e0138970823b0a7c00f811d0c8e04743ba811d0d22047416d811f0ee1054642a81f2823f047c08e829b0edd047e010811d036e1cf408f82a9068225bc42c84ff030e122c270853b04ba040c1a8816b002613741fd81510da905ae08f896f09fe122c0f9873d0e32135c3a3411f803e047c044415180420ab4020837b12a625c42fb84a4823f14343bb411d803e047432b816f02a204740e7829b0f51047600f8089023e0d04154811d02a1047e08f801f02d6143432c416b823e05440b7850d053605aa0b6c02b029a0624152885902da12420b5c1cf0f550546350816b023e007c0b7817502a20d0416a819285bb0bac19842d584ea160a0c9c16b02a200940c9869a82a305444de811e83f704444e6416d85161b4a0b5c01f0c6d054600f8088823f12dc16d84f905b60a6c3d2411d8056163a04cc11d06821882047c24f004a01041a0896f0c4213fc2808099023e04842708485126a097447882d502da05ac0a8808e803f01f400f41e181ee24ac4644193928a1bc201ac1890d39007e040829f05c2013413e826f05e60be41b583731112007c16d819303c200d41e381fb0d3e0b743c4878f0f161c7c186834304390b7601887bf0f821cac1a18357061a03fc2a284e50645078600f829b0f4d064e170804d04fa09bc17982f906d60dcc00f829b05b61e643d38035078e1a7c3b98889032600c43df84410f8100d61c481e10c5e00d4269897702e60d5c4bf82dc857f0b5c1c6401f853e007a104c03303f30d5c460840c803f0b8414d82bf03f2007c13e836b0dba07ec10486e283f72224210401f83f20afc1c4801f05c201341c0888901ae09f41b9826f06d60bac17c82f3078e1124253802d055a0fec4a488f906ae13f43a687910f2613cc08e81fa895303e449588ca894f00b415683fb0e7a20b44a488f905a60d5c27f848b1196232438680ef12fe02a40e6817288930e2400f827d06e6013413782f905e60f1c3378449081214f2224c02d055a0fec39e894906ae1c621c0c2bf03f20e2400f82e1009a0a6c444827d06e609bc1b582f905e60f1c1c0842192fe044433781730492079c41b43818f520fec15682830f060dbc38e428392a2122c4c687aa83f30afc170829b095207e41c086e30b120e2400f804d094e09f41b9826f05f2)))) (q (q (q (ReplayFast.packedGroup 6 0x26c00f80ad049610ac23a84710802101411d8093009203bc04887f10f561ebc3d4872707760dba048c1f9012102b604d801f002602b43f882e10f561ebc3d483bb068215b4151807d0cde050c2c88572815b004c04d801f015a024405b87c90e5e040c16b8844816f09f41dd88bf0b8213fc1a0848b12261cb2048c7330fa602443e640ad805a09f406b897f00fa05a405682ab077622fc416850305a611f4185895707fe0dfa056c6e907721f4a04dc01f0f8a1e9c34f87c1049e026c125842b08ea11c420084050476024c024872b00fa041c1c386e1051e1d5a04dc01f0f820a7c3cc869f005a093c3e287070f7d024e12580d712fe044403e866f02e607b40a5401d803a005c00f829f01261e943d587af024a1ea2049c017003a0a7c045869d00c713e43b8401d802e00c414f801d007a1e9a024c1d7044500f634f87bf0e7a1caa00ec6070f82007400f807d0092044401e4049803a035c056807d006e007c01e824b0856052c23881e708a608fc02483df028207bc05b814e807b1e9c07d8799007a19c438186cf001e1c1201ec69f119212240048756803b181c01e80d7025a235c049803713aa007c331814502521c040fe8303009207c4031815f0039005e139801700760a843e58081053a023e32d87c30c22185418e87ad011e1de201dc017006209cc01d82990f861a9418e87ad08b21eb404587b9009a0ac4009809b03c21d6a04dc27d01ae19bc08487310026026c47740958f86022c3dc403b84e600c400b803b0f861f2c1a086a50552020c04587b904ea025432d808900a604043a283c70eb60f8428b410184ea201c17c81710c2e059412381bd0a7e086204ac08b0f7200c430b8095056a1cc204ac0d704ea0d0418682a9005203fc48f83a50a260b4c29f8413060a0dac133823480771f0c18e87ad08b21f2c3d686a5061a0d0410e873101161ee433783170eb5005e00b829d03e609cc018801702fa00ec04a807b0ca202fe36e8099878225943b74095843605f41548083012a02644d686568133092c08a8194812b004c15489ad012a191a01dc2730062005c0f9817d00760264328830d055225bc27f84fd0a02204c242807b0dba070408d8591060202fc1eb8840813305f412789728077004c13d841f06820c344b7809909fe0b4c15e80af064a1d4c07781010e4e00ec28a427b80260cb420f8341055225bc04c84ff05a60af4057827b05a1086e0be82a90436022c4d6865285bb022c3b842d18c8218cc32241f38102005a0bec29d02f906fe3368394832b0b8c484417d810219543d3805f07aa1b82086c53909bd02761c283dd0c51005e0be801704e60274154810d006206fc0ca86a1068207cc34d8275037e1a841a0830d0496020c04483c1066a0b420f9c27b0c6d06fe48482dd058e014c044419582fa005c139809d021a065401f8275055206fc4508656837f00c4125808301120cd41e082f0807f09d4088803f01a60b9c21f8263061600641a78270832b00c400b810d049609cc04e81950112017c3d484c70e4d0656154811101a6052c22c8089025619443d4875300420c341a081f301f206fc4c5838b091105f604e80df002e09cc190809c802f09cc04e810d010600c400b817d032a0a6413b86a1061a0d041e085dd04960cdc168c54f02fe1a9a0cac017010601342ee824b04fa0cdc26486a707060654158c909058e0b720cac69b049e0cec350417d84e600c4086809d002e037e045869c802f005c14c82dd12120b440be4017832a020c03e8017056209dc12580d707420cdc1e082f10dc6037c3e642f185520c341a083a5081a1cca158c08b05521ed4394834107820e9200bc2b50222033c14082e70822005c1824195810605f412582a904fa0fdc19b83c113a21ebc3d4830d068210320bec08b055227443d2409d821a00c4139817d032a0ac404e87be85630c34044824b0d3e020c15887b304ea0cd417d42b18caa008412882af0561065622c87a682fb043401882730d3e06540be869f032a0bc413b824b0c0e020c19b82fb8f8a0b243b942f18d3e1ecc110c0d700fa1b843b98045118600ac244850f10261d5c447811b060106563d3805f0dc2065448482dd04420b4602682c684431ecc08b824b106e046c44e8378832b1e9c02f86e10f7e06543d987a700be1b841258607010609f419b8220832b00b4022850f0eae035c180811b111e125c24588c30ee504360188273032a043417882fb05320b42190c19101160aa4442865285a30aa434d88a10ca10436178829900fa1a6c17d82f100261b74168875302121a6c0c880590626004c08680fd0782111a17dc3e305e30bc4154801305f61a8434d830d083e0d041e082c500c213fc280831f02020af4242867d064200fc16988d70a8e18dc05f88710d210bee154801303220bec1e0849b0cae01f4371801305f60b443ac819101161ed41e082a90cde1cb401480ca85e31e9c34f819100261efc081806b09122044186841f0c0e020c1f6807d0caa008421687b304ea014c0b8880705f211043e2839106d61cac12381bd0e8a14641788756837b21dc20281bc88830ed41f9442d80421234242848909d6124443482af0086155c40c8881072d0fb634f80130f7e040c20f819100d6123c413896705a61244434808910ce0d4443d419584e611042168013032a) (ReplayFast.packedGroup 6 0x644007827706d601341d9898100921d5a033c06700d5025614d83ce80d7003c1e7829b005d019e0178299001e00d400f802f0766019c04a842700d6020400980f301161ee43da869d0eaa0644024c30f009101ae03380130f7e1f0c0358757061e0204009802f001e0ecc34f819100910256007803500ce0ecc0408095002600bc00783b30d3e1efc3e187c100d60644186804880cf00bc007832908d2074c033409581161ee421087b680d702040e7406785ce0a0406b803901aa02ac0a1833c809301ac2478827092221a42b880490a5900be03e802e80c70a9c479402f80c600bc040869a80c702040338063005e007c048c6a7103a1a42033c063001e00bc1d980810cd6026c3524063805e020434f402f801e0ecc01787a700c6019c3b7829f0f52022c3d288890505019e3d3800f006a0f3c045801b0f49018e01787a7001e004c031829f01161e9403283b30f520b8444486dd055a1eac1a0894109720e9443e82d30e4e235c2c84063801e1eb41d983cc806f0aac374402f801e00d41d9802f006e018c009890905a600b403288f5105a10cc156801f0ac1018e00783b3031a00b447f843d0ac2007c3734037801e0ecc0178037005a0194031856111fe23e4156840909fe20b44a4873d09160b4c1ab87191196161a01bc067003e00da031c02f00c6003c00d803480cf004c016856111fe23e41fc84ff020602e2031c08b00c500de009802d0bde23fc18e86d506ba1b8a017c00f006a1dcc1ab8189006e00bc1cc8908805f003c01a8037053e003c01a803706261dcc0a68357002600bc1f78189076610ec3e14037801e0ecc3708773031202443d98067006d02461ab82b31232038c27387c510d2007c0e887c280cf1dcc3df80670036003a033c357002606240cd401b808e09f44ab83a70752006a01ac3d3003e0f4200dc04d04fa09bc1fe82f906d6091c179827106e6108c0ea8401080a0f9c1bd8173041a25fc12080bb0286088a007c00f0536006a007c0350036003c4448032806b01f404080950532019c00d801f001e115c0f180910dbe1dc434e87b500560d1c01a82de8123022c033c77300fa1b84040809505321a7c015801b003e1f1400787bf044a02444aa8066812b006c00f809501161e94052c7bb103a1dc204ac7a701021a7c00d877300fa1b8400f803783d21f1200dc0370532006c01b8095001e1f0c3e5834708ae01f437382ad01021a9415a83fb074a1cc204ac01b012901861b185ca8037020401b8299006e02dc13b807d001e02b41e180d71112047403086a1014e1a8c20b82c509fe0af405a82d300360c2a030c3c301861dd436a8777082e0ab403083a50149030e0cb802b11860b7c24586e3131a1b9205bc0ad05ba02b406f807d001e02b40cb802b01161b7c2c587b4815b00dc14c800f077e1dcc34f88c3092221a400784b10f7d029e15682a90ce9012e14080d700720b9c08880d510ce029c0e3835102aa156a01bc081006e003c025808b0f72115c444827d0fa20d141fd85c081370ab4045897d10ba0b0c34e80010cfa13f4444866f1026055c351405986a6263a025c04b0d361dbc0158581006e003c1e18457092a0b7c04582d511121e92025c04b0d220f6c01b404b80be00dc456804b0da900de04087c3001e0efc3e1869f03221f0c3d3809b00b2003c34f872b015a1efc08b8036815b0efc16b819101fe105c2b4826b091e0a34188409b801e1e9c34f87c303220efc4bd87bf11520bf202cc00f0f860efc00787c30f32106434f819101921e9a01bc3530875003e0408031006e0a6c007401d91a21ea2007c00f011600dc00f801d00fa222436f869d0f761e9401683bb117e260c14f88ff09fe0d440c3848b073623242158236806f003c00e80b7006e003c00e808b00b2222434e4059811600c403e805901ae222439486df00520ab405682990f6a2344244881101861eec1db83f300260114125809b0ea9030e444802900fa1b7c0c88385122a11b2056c08b00fa222436f82ad0e5221743d2409b93421b2c2a4822b0a99012616983190c4e219a01bc00f003a026c14c8037011622243da4037801e007404d8037011602b41e08048806f007400780b7003a003c04d80130116222401b869d0f760f040cc409b801e007404d80b7811602b644487b881370074007808b00fa222434e86df115a1e92049c249048a07c2024c11105ce067c12c85a10aca0c6c2d1400f8102003a01ec353057d003e00e804900620a7c14d87a70d3e1efc048801f0f8a01f437088890f66003c12580030e56257c16b840a801f1e9c34f87bf0f3200f400f87c50a52003c3ab409181fe03e41a4872a808b04bc06b8300800701f437085290eae0c3c1598045019e04440a5811b01c2000c4244049803a222402480910f861a7c3e287bf0f660a643d381910a210246024801d01ae01f41958059036200c43e1869f0f8a0564048821304960ed404940918f32040c04840938b6216a42aa834b03ea1484062847f03b502463e287c30f3202443958029088102460c888890f66094403e86e10a521d5c187852503d5012600e807d0062110c36281ac806f00dc44480d705020b9c194826300920b3c1d68406809300dc0fe8201085100760408017053600c400e827d002e007c04d80490d46056c2e083410185012600b801d053e)) (q (ReplayFast.packedGroup 6 0x13c4252838c8013012c01880070576116415d801f0112001c39e808b004e01443948733133e0022028c007004e04dc02c80131382022c041852901a602f4088839301260914124805102ca00244d287ba80130d1c04582ab126e0ef4004850301f214c421c875480b30d1c045810300120162025c2bb0096007c0038091000e012c15d801f00c21f3440e877480c3001c025883b00c201ac01380670576007c3e9898506ae1dea033c0070e7a0aec00f806700ea248439740758856092c00380d30222052c0ba812b00ea03e440e874680eb232442283eb05a613dc18a406b800e012c03082bb003e01ac35086a709b61a8a035c013000e012c41d80610576007c03587cd03f203dc3ac84d706c101ae03381031192122c27f896f05860eec3e9406785560aa43e940619076022c15d804b003e001c09b88390149016641c87ba8097001c15d845880931af40178732808b046c08f80d0805f0ab4017403f804e0f0402c402f804e0edc47b401b8cb60f041c282430c8d001e00d8651000e0a6432b401b803600bc15d803f003e02fc3d6403f807e006e03d802f05761a6c00d801f0f5a0f0425085d70549006e01787af05561a6c00d876e807f00bc01f403b81421dba017c02f00f60a6400382bb0d4200ec00f87cb009201143e44049800e022c3da8287005d00ee00387cd05561a8401083bb07f2032a017c299000e0aec371802f003e1f2c1ac8774805f001c371800f0f990036142807480130aac1de898a800f00bc328829d005e001c32880490c6e003432280f90576007c31e803b0cb6196404a80090a95012631b82bb003e196c0458653078201ac025400d8576007c31b800d0cb60c4c2948427086e190401880290091003632d8659012a01aa003c02f0ca2001c03d800c8077020c04580390ca5003604586530cba00ec31e82ab0019001e017865d0ca218dc41d80610cb6019c322830f01f2022c00386530682012a033c83b0116194c025883b0116194c0b580530cba18dc1898341061a001c04d843680c300bc14d865080970a1c32c403b81021962017c02f0076012c03d808b0d3a0aec00f87b902ee1dc2025c02f007601ec04587bb0d3a0aac04583bb0a3a126a01dc02f00760aec00f808b0dbe1ee41ac8770807700bc04586df001e1eea017c04b00f600ec15d802f003e1eb434d81770edd00be025807b00761ebc155804b005e1eac45f83bb0a0614c421c402f8076012c1a0869b00421ebc1558061005e1d4a030c0530e8a06941a0869b02da1dba025c03b00961b7415d801f01321eb2025c03b007f1ebc36e84250edd00ee404803b007e09d41b5893d100e05c4143806100f60aec0418975026204ac08d82f305f20bac00f809d0096024c0a18067002e0d1c1e2856c80cf00d41d38405075d012e009806709fe145c02586a30fa203741e080210586107c1264061807609d440382f906d605c414382bb003e25d4041851907520eac00b8347078a018404983b080c3115c030403f85ce09d415d801f00a6034c053840f015200fc4eb40a781a60b9c13a880705f205c414382bb003e25d404188770752005c1c88347078a07ec030c0130836018204ec31306ea1c3a033c31f0026122c15e853b0d461a1c3528341015d00ee03d8067014e0a1c15d8389079e0f04189803b08ae0d1c20b8061007e0274029840f0ada0dd4104872f01e222fa030c31300c1029e033828700a61d1415d8389079e0f04189803b08ae0d1c20b809d8b9606d446283d90861019e04e829b0d4a1f5c033875a813b036c095829b0d4a1f5c45f84ff091614ec46880ef01d21cc204dc0e7047a05840d7409585760ecc1e18016805f03e40174081810600e201bc2ad006d00361dd800c80d7250427f848b013900e601c806a801b250427e8813034e003443c4007876e0aac0bf8007131501ae13a82cd05ea19e4136805706da0f7c41c83390272113c46680cd0fc1019e0a888be80970aa41a08332807300e413a826c80930d1c20b813d0aa1011615488a0807309d41b582f50cf2064c1b480cd03be258a015c02b12aa253a017c3bb1315006e0c483bb0935003e29b8505117d000e001802f0536003c01a803900360f3a001c0450102037c0014047853600fa022c02f001e0254022802f0072003c01a801f0532006c1d980490f721ed43b880470e5101260458002808b00bc01c800f006a007c00d800301161ee43b881971186124425e804a8007003c017809500061ecc0078035003600e2001c0810d3e01f41288265001e00d401783b30092011437087c10eae0acc14c87bf061e000c3e2836702b21502001c02f00720a643df824b003e1f0c1598251007203e418780030e5600a4026c539091217aa022c049001e00d401c80450f810126017800f006a0a6415782510f7e1dcc18680490f86007c11987c48093088401c404786aa18aa01cc02f053200bc0078095001e00d40178067003e012415a808100260ecc44480390d421a9433e83a30d4500e6023827706d6013416d826f05f2091c01c838101ae1be41d380810026068c0b989470bde1014185846f05ca0fd410a4049803e00bc03382770102004c01c800f07661efc3e1869f083e064408180490e5600a421a87dd0922123c1468869104e0e5c2f383268093004c017806701021a7c081801f0f86) (ReplayFast.packedGroup 6 0xc43d48021025d02d6067809d8166041c04e40b381e2027407b87ad0f4a1944046834d0912237204ec08d01ee11ec32d86fd0ef1026613c84e3002a006406982f5061220e4368814310a502360468295011a0214352808d010a1a6c1c4808d010e02141af81750a46026413c83770b0902661c485230c7218dc1b882ca811b00dc0678003003e026404680dc813300f4150810f0006007c003835f02ea0d4c2c6855f01920c6c02c804104be13a424388230095023629780d680e7093c2f2403d81e200f202dc73d0cad00f601e87ad007a1c9c099808d00e600f402d8293003a12244098041070a064408f87a9024a00c202dc041013a122440888130166267c41c809900b6046c20140b391c602ea04ec0230c5101ce01e8727007a1eac099803d00e6023415b829300ca010434982a50922122424687a910d2204c242830d01fe070408d809d00ca1a4c1c28539025200440098851040a03aa04ec06f0b210236039803d010a1a6a039c03d019d01560df81b2807b00f43988055007a0214352873d00cf0a4c3e5405581a200f602a803d026625ac042867c80ab02b401ec13312d600f4059813300ce0c4c039827905ea19e4271836b04da02140c98365105e0d4c04184e700aa033423e81ff060a0c2417483ff080a16141be816f077e1a5a039c085105e137c275869d122e0bac4708687013a0c3c256832f023622bc1f44067810a0a4c350403d816604cc033807305ea267c047830f01ea12b401e811b082e22bc0184073826602cc03380b500c5019e03380c9133e009c12780411072046c41784df0542204c40880e1011a11dc020807311f60a240bd80e480cf0434033806a821b238c4d740b58e12137c275891705d60acc020815280cf0a8403340b3826625ac05a8139016502d6099896b01660214099813b0d420c3415b824f021902ce09d824f026604d405a80b3056e0c34086c10d105d04d609d8135019104ee09d896b026504ee14982a1006d04e604286a2826703dc32880f70cb604c409c80f7052619040998656827304c404380850c6d04d61c2824f06a6151426f835b013504ce1a987fc818f005400c80c700a904c60018058825f0e140c88417077e1ae2094c021083e06fc1304125877e09aa08fc443092615dc19e411d86aa062c09d411780020342028c0a101ad00360508050800b202c26c40018572069c1138191000a0004006404981ba0b2402440bf800602fa08ac2ef09bd042e2288644820f0f2400f4101902a070a060c2b9018103ee4a5853681ef021c00140f3831a069c1c3818281e30a5400f40c1834e206c0604007800e0bb2077c00706cd03b6003880481d3001c3cc40e7800e1ad2071c0070c750386003868a81bf001c1a540dd800e199a06bc0070f19035600387f681a3001c3e140cf800e1e9a065c0070f89032600387be818b001c30340c3800e1ffa05fc0070cc102f600387e88177001c3ef40b9800e1f9a05bc0070e7102d600387408167001c39f40af800e190a056c0070e5502ae0038802814f001c33440a5800e200204dc0070f8102660038762812b001c3894093800e1daa048c0070e95023e00387568117001c3fc4081800e1cea03ac0070f0d01ae00386ae80cf001c3fa4063800e1eca030c0070cc90166003865480af001c3c04051800e1e2a025c0070ee50126003864a808b001c3c4403f800e1c7a01bc0070d3d00be00386e0803712fc0e84007800e0aec001400f879e005a004c4e300ae005400c826d01da042c10588630645001e00782a10012195c00382bb0036017c32d802f0cb202541f28006805f002431e808b0ca600bc4cf8644805f0ab4003830f06a60f041c281808037002415d801f0cba001c40e8646801f002431b800f0012006a007c29f00120aec00f865d001e1964004865709b6001a007c009000e0aec00f865d0cae18dc016808b0ca6267c32281350385002600482a10576001c22c829f001300bc0048007004e01ec37182ad001e25f43e5402f805e001c0138257001e01644be800704ae0aec04787d0805f002400382bb0116003c02f802f006e1ee403189ac806f022c1958027049e020c17a8297032600dc1568041007e00c41a381670582249c31084ff09fa140405884e1102606ec242825b04ba242c47882d306ae057411781f7039605e40668307106a16ca01fc041055a0114457403785ea064c14b82bb00be009c12b8083063a178c01f897d105e0d4c1e083470516139c0188869088622bc1c78133082607c4123852a805f0aec02f808b006e1ee436f802f0f7500de15d805f006e009c4cf804b00a214fc41682d700921cc2028c2f50576017c01b8027021e034c29f82c3105a13f4169881301520c1c068883502360cfc235814a80970aec02f8257049e0c7426681d90d8d003e004807b001e0aec00f86e90ace001a007c00900f6003c15d801f0ac2001a004c0070576012c00484590062001c12b82bb00a1016615d82ad0552141a028c01f07a200ca004c04b000e009c00486a100620d1c15d808b0d3a0bd44cf8687138a19f4069803507f606dc2ac85c7132202cc16981cb060e20d42da4009809600c400382bb011600243da80510f9a007c28687cb115a1b8a028c08b0f6a267c3ac860d0c120aac49b83bd09fe140c27e848b0a62204c25584390dc6))) (q (q (ReplayFast.packedGroup 6 0xac00c873d0075006600080050056016c01680150a5200e407c805b005a014401740058522001200ac001007e000400a802d0002016a00ac29300020222002c029000301fc03d80370002032c03e801500b20084002886f00c6033c00c82f7015a14a404780f900a900660c4804a802b01cc064809f019d001603e886d05ea000414d800705d601ec00a800500da012407140058086012c012800500ba120c240848b09d6230c49180ec802b022c035807505920352000c07b000100360688037006200840068044800300641ce8137065601fc00f8015000101161c281a08023004401b4019865604dc1ce807b00fe007c4e08083027e27240d480cd0003067c2198000802b013c00a8019026e270406c84a30106058a000c003000e05d42b785790aa602c403380df0a36150c25a8231008a00042bf822d01b615d4114821080cf115c00680350af900f603f803c80cb0214016404d855e0132023c207008d018603d805b810a00a202bc2910055014648d88c8808f0e140c7830f00ed00060008122808b0004093404180021b9a01fc0010dc500f6000863c8077000435e403980021b1a017c0010da900b6000866a8057000436e4029800200ba006c1e3003e00261df80d0800b21fc07340018002021400440018012021c002800100521a92002c005000218dc000800d0d2100a614a80088027011c07440098002002401b400d80820302004c04b02620a7429780ce800b00f4353800180020a5400080f7000a002414f80608013001400080290055001607b800d000a00240098095015e00ac016849909de267c4ed8080805b03dc00280af0a6e00aa009c0f7000a002400980ae801303dc0048058802700840e18489129a00aa004c02100560024080808e801303dc294800c8003000406882930056045c1488009005600040e287ac801303dc002864102620a4407b800d00560ae432880830cb6195c016838300ce1104329801304f200240854001800200ae01e802b01ee1972015c03900ca0a443d7401d81961bbc025401183220342006c00d0522007401581c500210076015803b00210036006802b003a0e7c24b84c3008a004402b803f01e603a201fc005007e0e7c24b848b13b2014202bc00d005600741cf84970916011400888fd01d2015c217805080af01040028051028e276405b401d803a00ac02b8010808b00740158011008a015e0508090808b00ac0068021073e0fc424b804509160b64061829b001a00ac01083f1008a01040a380b8801b0044006802a803b00ac008800d00ae0072028c8dd00a1015e02d810910ea052417e8239043e083a00ec02b00220074008802b00ae016e00280ac80af19fc050805b00ad00ae008802b0c8d019e046865a80b70ae41c380670a6d004604c8011007a1ebc01cc6fd0ef5004604c803d0042010400880390a1e0a440554039807a0a4414c80a48023004414880928023001433f8732800b0014008803d034e032a002c06f000201c403782b900720044002805b017901c6002806f0572147c24b848b11a200e400880010532030a037c01100cb00f4065403980220014020801f00720194244881300e21154385811b011620e405540658022007c468829f014900e600880050572147c24b848b11a200a614f801d81420112008c03d0072001400e87d305261f344688489091a121424884c510d2187430c802900220a543eb401180820e140c880108073025c149800501421dd200ec2910072019401e806f093a007201cc293007a1f34032803d000a2344246848500721eec423877a8073020c01c87ae80cb01940e28004812f03ec0024065852600f4032401d8526001415c851f092e122c00e40658e7a1f3202dc0290a3e117c24b848b09c220a446440058262021c04c805b000a04c413f864700ca0674267806f073a06c404b801301fa07240d384c10ac61654051865680b7016c328400580b61944002803d085e195c32e84c10c8d0016098803d000a021c32e4005800a021c32d4005810e02740028656813b016c14c8650800b03fc01480050c8d026601e865c80b703dc02d829302610236443837880db000c0534005832e0d54002806c80ab0c3c03682ff042d002e0058526802301540948415083a204c010804106b6143c0e0801104aa094c09081b9030900f601e829100de0234044c0650006022202ac38500a9023601e829d006d01ce14c80c880cf127c039403d807a027403380990165019e033809d011a00f405980f1052602d40208021017e1fbc3f682b70a1e1d9433180bb02361e7c081883e817f019c3d580bf011a02d4010804101660a4c03387a90a1e1d4a05fc0b5007a023403388dd0912204c3d581c10236198a05ac0b3010e019c32840b380ce0234032806f0e4202fa033c03d013a019c04c80b280cf023404e803d016603c405a80c701ae019c020802d0eb6143c3e8406781e2019a06bc08d12d602d2063c27901e2034c08280bb0bde25b43f140b5807a023404e80b3016a0a4c04386590c8a12a432b40b581e2021c05a865a8177034c0968279020a2654136833106d6021c0638249039a02a40ba82c7040502d6069812d020a09e404380830662191c0ee82d301520c2c0e681d28167007c04680650006116204ec08d016602d404e808705260f2c08387ad0ca2) (ReplayFast.packedGroup 4 0xc3400f80d1000602b4098802300c200dc07f8007002a018a003c029000602b4030803701fe00b400f80d1000204c4062808300760064004802f00220e140068261019a0c0407440058052033a001c0070016000400180050012004c06a801b00e9004e030801d000e0084013867f00220324068808f01f2011c0094027807a033a004c3b30012005a003c29b00c200dc003811101d2000c00280cf004e093c000801d003e032406587070135001e0018033019e034c05481c7000e012c0c484ae8067007c1698001003a018401b80c90196026c06781151265007614c80cf007a00040898119019e007401e4031803e004200ec035006600c2005c00b003a033c020c29f0079007614c800b80060014021800b019e00f400f801c8017002c010c061006d002e00180050002099401080c90096026c157800b01a2007c077867f04d2023c27680f909162572005c003000a012c003800a803306ac00c403f82e2006201ec05f003100ee28c8018807301e400c402f83520062016c12b003100ae029801880170d54005402980fe006600c802900ca00a40438029000a0644152848d03ca20bc02b400b832e008446184bb0016123200dc35500360472012c19100890066020829500510056128804c800b00f402c40018002016c0168005002a)) (q (ReplayFast.packedGroup 2 0xf3c004800f068601a2002c29b0009002e14c8004800f00140148073000a00a400f80d1000602b409880230002026c003808f01ea018401b800b00c600ac13a8009007e00c4285811b004a00e41d48016801700a40308037000602b4003808f01ea007c068800101360c3409880230029001e01480010136) (ReplayFast.packedGroup 1 0xa400280c90002018401b80030e7a02b2002c041000300a400380cb0002026c00580c9000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17054 : (runProg 6 (evenMask 217) (s17054,get4 s17054 0) p17054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h102 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7806,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1429 91),(R u108 Z3090 108),(R (R Z6454 u24 24) u88 88)⟩,⟨(R u80 (R u72 Z390 72) 80),(R u108 Z1859 108),Z3351,Z6909⟩,⟨Z690,(R u108 Z2257 108),Z3691,Z7143⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u52 (R Z2673 u36 36) 52),Z5346,(R Z7523 u82 82)⟩⟩,⟨⟨(R u1 Z36 1),Z1548,Z3186,(R (R Z6490 u24 24) u88 88)⟩,⟨Z481,(R u102 (R u101 Z1940 101) 102),Z3403,(R (R Z6976 u24 24) u88 88)⟩,⟨Z744,(R Z2350 u38 38),Z3764,(R Z7209 u82 82)⟩,⟨(R (R Z1145 u85 85) u88 88),Z2829,Z5477,(R (R Z7641 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z89 1),Z1603,Z3240,(R (R Z6752 u24 24) u88 88)⟩,⟨Z567,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3517,Z7043⟩,⟨Z776,Z2437,Z3875,Z7267⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u52 Z2871 52),(R (R Z5770 u36 36) u112 112),(R (R Z7662 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u102 Z1756 102),Z3278,Z6840⟩,⟨(R Z640 u5 5),(R u108 Z2155 108),Z3633,(R (R Z7110 u24 24) u88 88)⟩,⟨(R u91 Z973 91),(R (R Z2591 u82 82) u116 116),Z5086,Z7347⟩,⟨(R u91 Z1378 91),(R u121 Z2941 121),(R (R Z6122 u24 24) u88 88),Z7735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7846,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1470,(R u57 Z3112 57),(R (R Z6469 u24 24) u88 88)⟩,⟨(R (R u72 Z402 72) u88 88),(R u37 Z1879 37),Z3372,Z6921⟩,⟨(R u80 Z701 80),(R (R u108 Z2274 108) u112 112),Z3719,Z7166⟩,⟨(R u21 Z1101 21),Z2753,(R Z5383 u112 112),(R Z7540 u82 82)⟩⟩,⟨⟨(R u1 Z40 1),Z1553,Z3198,Z6594⟩,⟨Z508,(R u37 Z1960 37),Z3434,(R (R Z6981 u24 24) u88 88)⟩,⟨(R u80 Z751 80),(R (R Z2378 u109 109) u112 112),Z3813,(R (R Z7229 u24 24) u88 88)⟩,⟨Z1193,Z2839,Z5538,(R (R Z7646 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z116 65),(R u80 Z1644 80),Z3251,(R Z6796 u82 82)⟩,⟨Z593,(R u72 Z2056 72),Z3564,Z7057⟩,⟨(R u80 (R u72 Z820 72) 80),(R (R Z2458 u16 16) u44 44),Z4107,(R Z7310 u82 82)⟩,⟨Z1324,Z2888,(R Z5847 u112 112),(R (R Z7673 u24 24) u88 88)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z1788 u36 36),Z3295,Z6861⟩,⟨(R (R Z666 u69 69) u109 109),Z2168,Z3641,(R (R Z7116 u24 24) u88 88)⟩,⟨Z989,Z2632,(R Z5148 u36 36),Z7371⟩,⟨(R u91 Z1383 91),(R u57 Z2956 57),Z6148,Z7745⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z1499 u85 85),(R (R Z3155 u109 109) u117 117),(R (R Z6481 u24 24) u88 88)⟩,⟨(R u65 Z434 65),(R u102 (R u101 Z1932 101) 102),Z3378,(R (R (R Z6947 u24 24) u82 82) u88 88)⟩,⟨(R u80 Z709 80),(R u37 Z2291 37),Z3746,Z7177⟩,⟨(R u21 Z1105 21),(R Z2776 u38 38),Z5404,(R Z7552 u82 82)⟩⟩,⟨⟨(R u1 Z44 1),(R u27 Z1572 27),Z3205,Z6618⟩,⟨(R u27 Z518 27),(R u37 Z1970 37),Z3446,Z7007⟩,⟨(R u80 Z755 80),Z2403,Z3824,(R (R Z7235 u24 24) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z2856 u103 103) u117 117),(R Z5568 u112 112),(R (R Z7651 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1672 1) 37),Z3260,(R (R Z6819 u24 24) u88 88)⟩,⟨(R u80 Z603 80),(R (R Z2112 u97 97) u109 109),Z3578,Z7062⟩,⟨Z887,Z2541,(R Z4911 u36 36),(R (R Z7332 u24 24) u88 88)⟩,⟨(R Z1354 u82 82),(R (R Z2910 u88 88) u116 116),Z5954,(R (R Z7679 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z1814 u97 97) u103 103),(R Z3314 u112 112),Z6893⟩,⟨Z676,(R u108 Z2197 108),Z3649,Z7128⟩,⟨(R (R Z1036 u82 82) u88 88),(R u52 Z2648 52),Z5207,(R (R (R Z7503 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1393 91),(R u121 Z2980 121),(R (R Z6246 u24 24) u88 88),Z7761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1514,Z3173,(R (R Z6485 u24 24) u88 88)⟩,⟨Z463,(R u102 (R u101 Z1936 101) 102),Z3385,(R (R Z6971 u24 24) u88 88)⟩,⟨Z716,Z2341,Z3756,(R (R (R Z7203 u24 24) u82 82) u88 88)⟩,⟨Z1115,Z2792,(R Z5433 u36 36),(R (R Z7635 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1591 91),Z3211,Z6722⟩,⟨(R u91 Z554 91),(R u37 Z1974 37),Z3463,Z7029⟩,⟨(R u80 Z760 80),(R (R (R Z2429 u103 103) u109 109) u112 112),Z3854,Z7249⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u52 Z2864 52),(R Z5734 u112 112),(R (R Z7657 u24 24) u88 88)⟩⟩,⟨⟨Z141,(R (R Z1733 u36 36) u38 38),Z3270,(R (R Z6824 u24 24) u88 88)⟩,⟨(R u108 (R u80 Z610 80) 108),(R u108 Z2144 108),Z3616,(R Z7094 u82 82)⟩,⟨Z908,Z2560,(R Z5038 u112 112),(R (R Z7337 u24 24) u88 88)⟩,⟨(R Z1358 u82 82),(R u121 Z2932 121),(R Z6046 u82 82),(R (R Z7686 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u108 Z1849 108),Z3319,Z6900⟩,⟨Z680,(R u108 Z2205 108),Z3668,Z7135⟩,⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R u52 Z2658 52),(R Z5320 u112 112),(R (R (R Z7509 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1422 91),(R u121 (R u91 Z3038 91) 121),(R Z6370 u82 82),Z7774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7810,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1446,(R u108 Z3094 108),(R (R Z6458 u24 24) u88 88)⟩,⟨(R u72 Z392 72),(R u108 Z1862 108),Z3352,Z6911⟩,⟨Z691,(R u108 Z2263 108),Z3694,Z7146⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u37 Z2703 37),(R (R Z5375 u36 36) u112 112),(R Z7526 u82 82)⟩⟩,⟨⟨(R u1 Z37 1),Z1549,Z3188,(R (R Z6491 u24 24) u88 88)⟩,⟨Z497,(R u102 (R u101 Z1941 101) 102),Z3415,(R (R Z6977 u24 24) u88 88)⟩,⟨(R Z746 u16 16),(R Z2351 u38 38),Z3799,(R Z7214 u82 82)⟩,⟨(R (R Z1147 u82 82) u88 88),Z2830,(R Z5490 u112 112),(R (R Z7642 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1629 u16 16),Z3245,Z6756⟩,⟨(R (R Z588 u16 16) u44 44),(R (R (R Z2034 u8 8) u36 36) u38 38),Z3519,Z7044⟩,⟨(R u80 (R u72 Z805 72) 80),Z2438,Z3880,Z7281⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2873,(R (R Z5773 u36 36) u112 112),(R (R Z7664 u24 24) u88 88)⟩⟩,⟨⟨Z191,(R Z1762 u97 97),Z3279,Z6854⟩,⟨(R Z643 u5 5),(R u108 Z2156 108),Z3635,(R (R Z7112 u24 24) u88 88)⟩,⟨(R u91 Z979 91),(R (R Z2593 u82 82) u116 116),Z5088,Z7354⟩,⟨(R u91 Z1379 91),(R u121 Z2942 121),(R (R Z6124 u24 24) u88 88),Z7739⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1476,(R u121 Z3132 121),(R (R Z6470 u24 24) u88 88)⟩,⟨Z406,(R u37 Z1880 37),Z3373,Z6924⟩,⟨Z703,(R (R u108 Z2275 108) u112 112),Z3722,Z7172⟩,⟨(R u21 Z1102 21),Z2755,Z5388,(R Z7541 u82 82)⟩⟩,⟨⟨(R u1 Z41 1),(R u27 Z1559 27),Z3199,Z6595⟩,⟨Z509,(R u37 Z1961 37),Z3439,Z6986⟩,⟨(R u80 Z752 80),Z2382,Z3816,(R (R Z7230 u24 24) u88 88)⟩,⟨Z1194,Z2850,(R Z5545 u36 36),(R (R Z7647 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z117 65),(R u80 Z1648 80),Z3257,(R Z6798 u82 82)⟩,⟨(R u108 Z595 108),(R u57 Z2080 57),Z3572,Z7058⟩,⟨(R (R u80 Z826 80) u112 112),(R (R Z2460 u16 16) u44 44),(R Z4163 u112 112),(R Z7312 u82 82)⟩,⟨Z1331,Z2893,(R Z5848 u112 112),(R (R Z7675 u24 24) u88 88)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z1799,Z3297,(R (R Z6889 u24 24) u88 88)⟩,⟨(R (R Z668 u69 69) u109 109),Z2170,Z3642,(R (R Z7117 u24 24) u88 88)⟩,⟨Z992,Z2639,(R Z5153 u36 36),Z7375⟩,⟨(R u91 Z1384 91),(R u121 Z2973 121),Z6162,Z7754⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,Z3158,(R (R Z6482 u24 24) u88 88)⟩,⟨(R u65 Z437 65),(R u102 (R u101 Z1933 101) 102),Z3380,(R Z6949 u82 82)⟩,⟨(R u80 Z710 80),Z2329,Z3749,Z7180⟩,⟨Z1112,(R Z2777 u38 38),Z5407,(R Z7556 u82 82)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1580 91),Z3208,Z6682⟩,⟨(R u27 Z522 27),(R u37 Z1971 37),Z3449,Z7010⟩,⟨(R u80 Z757 80),Z2404,Z3825,(R (R Z7236 u24 24) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2859,(R Z5625 u112 112),(R (R Z7652 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1677 1) 37),Z3262,(R (R Z6820 u24 24) u88 88)⟩,⟨(R u108 (R u80 Z604 80) 108),Z2117,Z3596,Z7067⟩,⟨Z896,(R u52 Z2553 52),Z4937,(R (R Z7333 u24 24) u88 88)⟩,⟨(R Z1355 u82 82),(R (R Z2911 u88 88) u116 116),Z5962,(R (R Z7680 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z1817 u97 97) u103 103),(R Z3315 u112 112),Z6895⟩,⟨Z677,(R u108 Z2198 108),Z3661,Z7131⟩,⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R u52 Z2649 52),(R Z5294 u112 112),(R (R (R Z7504 u24 24) u82 82) u88 88)⟩,⟨(R u27 Z1397 27),(R u57 (R u27 Z3012 27) 57),(R (R (R Z6353 u24 24) u82 82) u88 88),Z7762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1520,Z3174,(R (R Z6486 u24 24) u88 88)⟩,⟨Z472,(R u102 (R u101 Z1937 101) 102),Z3386,(R (R Z6972 u24 24) u88 88)⟩,⟨Z724,Z2342,Z3758,(R Z7204 u82 82)⟩,⟨Z1141,(R Z2801 u117 117),(R Z5444 u36 36),(R (R Z7637 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u91 Z1592 91),Z3219,Z6723⟩,⟨(R u91 Z558 91),Z2011,Z3491,(R Z7039 u82 82)⟩,⟨Z765,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3861,Z7257⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u52 Z2865 52),(R Z5735 u112 112),(R (R Z7658 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z1734 u36 36) u38 38),Z3273,(R (R Z6826 u24 24) u88 88)⟩,⟨Z618,(R u108 Z2145 108),Z3619,(R (R Z7107 u24 24) u88 88)⟩,⟨Z909,(R Z2588 u116 116),Z5079,(R (R Z7340 u24 24) u88 88)⟩,⟨(R u27 Z1365 27),(R u121 Z2934 121),(R (R Z6054 u24 24) u88 88),Z7703⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z1851,Z3322,Z6901⟩,⟨Z681,Z2222,Z3670,Z7136⟩,⟨(R u21 Z1053 21),(R u52 Z2660 52),Z5321,(R (R (R Z7510 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1423 91),(R u121 (R u91 Z3040 91) 121),(R (R Z6449 u24 24) u88 88),Z7785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7815,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1447,(R u108 Z3097 108),(R (R Z6462 u24 24) u88 88)⟩,⟨(R u80 (R u72 Z394 72) 80),(R Z1867 u116 116),Z3353,Z6915⟩,⟨(R u80 Z698 80),(R (R u108 Z2271 108) u112 112),Z3696,Z7150⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u37 (R u21 Z2710 21) 37),(R Z5376 u36 36),(R Z7530 u82 82)⟩⟩,⟨⟨(R u1 Z38 1),Z1550,Z3195,Z6570⟩,⟨Z506,(R u102 Z1957 102),Z3432,(R (R Z6979 u24 24) u88 88)⟩,⟨(R Z747 u16 16),(R Z2353 u38 38),Z3810,(R (R Z7227 u24 24) u88 88)⟩,⟨Z1148,Z2831,Z5495,(R (R Z7643 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z101 1),(R u80 Z1635 80),Z3246,(R (R Z6767 u24 24) u88 88)⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z2035 u8 8) u38 38),Z3524,Z7047⟩,⟨(R u80 (R u72 Z811 72) 80),Z2443,Z3881,Z7285⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u52 Z2876 52),(R Z5774 u36 36),(R (R Z7665 u24 24) u88 88)⟩⟩,⟨⟨Z247,Z1765,Z3282,Z6857⟩,⟨(R Z644 u5 5),(R u108 Z2157 108),Z3637,(R (R Z7113 u24 24) u88 88)⟩,⟨(R u91 Z980 91),Z2594,Z5098,Z7359⟩,⟨(R u91 Z1380 91),(R u121 Z2943 121),Z6130,Z7740⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1477,(R u121 Z3138 121),(R (R Z6471 u24 24) u88 88)⟩,⟨(R u1 Z411 1),(R u37 Z1885 37),Z3375,Z6926⟩,⟨Z704,(R u37 Z2278 37),Z3724,(R Z7174 u82 82)⟩,⟨(R u21 Z1103 21),Z2766,(R Z5397 u112 112),(R Z7543 u82 82)⟩⟩,⟨⟨(R u1 Z42 1),(R u27 Z1565 27),Z3200,Z6596⟩,⟨Z510,(R u37 Z1962 37),Z3441,Z6999⟩,⟨(R u80 Z753 80),Z2388,Z3817,(R (R Z7232 u24 24) u88 88)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z2853 u103 103) u117 117),(R Z5546 u36 36),(R (R Z7649 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u80 Z1651 80),Z3258,(R Z6805 u82 82)⟩,⟨(R u108 (R u80 Z598 80) 108),Z2086,Z3574,Z7059⟩,⟨(R u21 (R u1 Z836 1) 21),Z2488,Z4539,(R Z7314 u82 82)⟩,⟨Z1345,Z2899,(R Z5849 u112 112),(R (R Z7676 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z1812 u97 97) u103 103),Z3301,Z6891⟩,⟨(R (R Z669 u69 69) u109 109),(R Z2193 u44 44),Z3644,Z7118⟩,⟨Z1003,(R Z2642 u116 116),(R Z5174 u112 112),(R (R (R Z7501 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1387 91),(R u121 Z2974 121),(R (R Z6186 u24 24) u88 88),Z7756⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1501,Z3166,(R (R Z6483 u24 24) u88 88)⟩,⟨(R u65 Z441 65),(R u102 (R u101 Z1934 101) 102),Z3382,(R Z6956 u82 82)⟩,⟨(R u80 Z711 80),Z2330,Z3750,Z7182⟩,⟨Z1113,(R Z2778 u38 38),Z5418,(R (R Z7633 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1586 91),Z3209,Z6686⟩,⟨(R u27 Z531 27),(R u37 Z1972 37),Z3460,Z7014⟩,⟨(R u80 Z758 80),Z2406,Z3835,(R (R Z7237 u24 24) u88 88)⟩,⟨(R Z1199 u88 88),(R u52 Z2860 52),(R Z5634 u112 112),(R (R Z7654 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1678 1) 37),Z3263,(R (R Z6821 u24 24) u88 88)⟩,⟨(R u108 Z606 108),Z2122,Z3602,(R (R (R Z7083 u24 24) u82 82) u88 88)⟩,⟨Z905,(R u52 Z2554 52),Z4975,(R (R Z7334 u24 24) u88 88)⟩,⟨Z1356,(R u57 Z2929 57),(R (R Z5982 u24 24) u88 88),(R (R Z7681 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u108 Z1846 108),(R Z3316 u112 112),Z6896⟩,⟨Z678,(R u108 Z2201 108),Z3663,Z7132⟩,⟨(R (R (R Z1038 u82 82) u88 88) u116 116),(R u52 Z2651 52),Z5315,(R (R (R Z7506 u24 24) u82 82) u88 88)⟩,⟨(R u27 Z1400 27),(R u57 (R u27 Z3015 27) 57),(R (R (R Z6354 u24 24) u82 82) u88 88),Z7770⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1525,Z3175,(R (R Z6487 u24 24) u88 88)⟩,⟨Z475,(R u102 (R u101 Z1938 101) 102),Z3388,(R (R Z6973 u24 24) u88 88)⟩,⟨Z739,Z2345,Z3760,(R Z7205 u82 82)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z2806,(R Z5454 u36 36),(R (R Z7638 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1597 91),Z3236,(R (R Z6736 u24 24) u88 88)⟩,⟨Z560,Z2019,Z3495,(R (R Z7041 u24 24) u88 88)⟩,⟨Z768,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3866,Z7263⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2867,(R Z5736 u112 112),(R (R Z7659 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z1735 u36 36) u38 38),Z3275,(R (R Z6827 u24 24) u88 88)⟩,⟨Z628,Z2150,Z3620,(R (R Z7108 u24 24) u88 88)⟩,⟨(R u27 Z941 27),(R (R Z2589 u82 82) u116 116),(R Z5081 u112 112),(R (R Z7341 u24 24) u88 88)⟩,⟨(R u27 Z1372 27),(R u121 Z2938 121),(R (R Z6056 u24 24) u88 88),Z7725⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R u108 Z1853 108),Z3326,(R (R Z6905 u24 24) u88 88)⟩,⟨Z688,(R u108 Z2252 108),Z3689,Z7139⟩,⟨(R u21 Z1057 21),(R u52 (R Z2668 u36 36) 52),Z5323,(R (R (R Z7511 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1424 91),(R u121 (R u91 Z3041 91) 121),(R (R Z6450 u24 24) u88 88),Z7794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7835,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1455 21),(R Z3100 u116 116),(R (R Z6464 u24 24) u88 88)⟩,⟨(R u80 (R u72 Z397 72) 80),(R u37 Z1878 37),Z3359,(R (R Z6920 u24 24) u88 88)⟩,⟨(R u80 Z700 80),(R (R u108 Z2272 108) u112 112),Z3706,Z7161⟩,⟨Z1095,(R u37 (R u21 Z2716 21) 37),(R Z5377 u36 36),(R Z7531 u82 82)⟩⟩,⟨⟨(R u1 Z39 1),Z1551,Z3197,Z6593⟩,⟨Z507,(R u37 Z1959 37),Z3433,(R (R Z6980 u24 24) u88 88)⟩,⟨(R Z749 u16 16),(R Z2354 u38 38),Z3811,(R (R Z7228 u24 24) u88 88)⟩,⟨(R u21 Z1164 21),Z2837,Z5500,(R (R Z7644 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z115 65),(R u80 Z1642 80),Z3247,(R (R (R Z6794 u24 24) u82 82) u88 88)⟩,⟨(R u80 Z592 80),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3525,(R (R Z7056 u24 24) u88 88)⟩,⟨(R u80 (R u72 Z814 72) 80),Z2449,Z3891,(R (R (R Z7308 u24 24) u82 82) u88 88)⟩,⟨Z1307,Z2887,(R Z5819 u112 112),(R (R Z7666 u24 24) u88 88)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z1787 u36 36),Z3288,Z6860⟩,⟨(R Z665 u69 69),(R u108 Z2158 108),Z3639,(R (R Z7115 u24 24) u88 88)⟩,⟨(R u91 Z982 91),(R u52 Z2600 52),(R Z5117 u36 36),Z7368⟩,⟨(R u91 Z1381 91),(R u121 Z2945 121),Z6146,Z7742⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z1495 u85 85),(R u121 Z3144 121),(R (R Z6474 u24 24) u88 88)⟩,⟨Z429,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3376,Z6930⟩,⟨(R u80 Z708 80),(R u37 Z2285 37),Z3743,(R (R Z7176 u24 24) u88 88)⟩,⟨(R u21 Z1104 21),(R Z2774 u38 38),(R Z5401 u112 112),(R Z7545 u82 82)⟩⟩,⟨⟨(R u1 Z43 1),(R u27 Z1570 27),Z3204,Z6606⟩,⟨Z511,(R u37 Z1969 37),Z3443,Z7001⟩,⟨(R u80 Z754 80),Z2389,Z3823,(R (R Z7233 u24 24) u88 88)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z2855 u103 103) u117 117),(R Z5548 u36 36),(R (R Z7650 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 (R u1 Z1666 1) 37),Z3259,(R (R Z6818 u24 24) u88 88)⟩,⟨(R u80 Z602 80),(R u121 Z2106 121),Z3575,Z7060⟩,⟨(R (R Z878 u82 82) u85 85),(R u121 Z2516 121),(R Z4659 u112 112),(R Z7319 u82 82)⟩,⟨Z1352,(R (R Z2908 u88 88) u116 116),(R Z5850 u112 112),(R (R Z7677 u24 24) u88 88)⟩⟩,⟨⟨Z300,(R (R Z1813 u97 97) u103 103),(R Z3313 u112 112),Z6892⟩,⟨Z671,(R Z2195 u44 44),Z3645,Z7119⟩,⟨(R u52 Z1005 52),(R Z2644 u116 116),Z5193,(R (R (R Z7502 u24 24) u82 82) u88 88)⟩,⟨(R u91 Z1390 91),(R u121 Z2976 121),Z6202,Z7760⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1507,Z3172,(R (R Z6484 u24 24) u88 88)⟩,⟨Z459,(R u102 (R u101 Z1935 101) 102),Z3384,(R Z6958 u82 82)⟩,⟨(R u80 Z713 80),Z2335,Z3752,Z7186⟩,⟨Z1114,(R Z2779 u38 38),(R Z5421 u36 36),(R (R Z7634 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1590 91),Z3210,(R (R Z6719 u24 24) u88 88)⟩,⟨(R u91 Z550 91),(R u37 Z1973 37),Z3462,Z7025⟩,⟨(R u80 Z759 80),Z2407,Z3841,Z7242⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2862,(R (R Z5710 u36 36) u112 112),(R (R Z7655 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z3264,(R (R Z6823 u24 24) u88 88)⟩,⟨(R u108 (R u80 Z609 80) 108),Z2135,Z3613,(R Z7085 u82 82)⟩,⟨Z906,(R u52 Z2557 52),(R Z4981 u36 36),(R (R Z7335 u24 24) u88 88)⟩,⟨(R Z1357 u82 82),(R u121 Z2931 121),Z6030,(R (R Z7685 u24 24) u88 88)⟩⟩,⟨⟨(R u72 Z334 72),Z1848,Z3317,Z6899⟩,⟨Z679,(R u108 Z2203 108),Z3666,Z7134⟩,⟨(R (R Z1040 u88 88) u116 116),(R u52 Z2654 52),Z5319,(R (R (R Z7507 u24 24) u82 82) u88 88)⟩,⟨(R u27 Z1402 27),(R u121 (R u91 Z3029 91) 121),(R (R (R Z6355 u24 24) u82 82) u88 88),Z7773⟩⟩⟩,⟨⟨⟨Z35,Z1533,Z3178,(R (R Z6489 u24 24) u88 88)⟩,⟨Z478,(R u102 (R u101 Z1939 101) 102),Z3390,(R (R Z6974 u24 24) u88 88)⟩,⟨Z742,Z2348,Z3763,(R Z7207 u82 82)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z2827,(R Z5467 u36 36),(R (R Z7640 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1598 91),Z3239,Z6738⟩,⟨Z565,(R (R Z2032 u36 36) u38 38),Z3496,Z7042⟩,⟨Z770,(R (R Z2433 u103 103) u112 112),Z3868,Z7266⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u52 Z2870 52),(R Z5757 u36 36),(R (R Z7661 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z1737 u38 38),Z3277,(R (R Z6828 u24 24) u88 88)⟩,⟨Z634,(R u108 Z2154 108),Z3632,(R (R Z7109 u24 24) u88 88)⟩,⟨(R u91 Z964 91),(R (R Z2590 u82 82) u116 116),Z5082,(R (R Z7342 u24 24) u88 88)⟩,⟨(R u27 Z1377 27),(R u121 Z2939 121),Z6070,Z7733⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R u108 Z1855 108),Z3339,Z6906⟩,⟨Z689,(R u108 Z2253 108),Z3690,Z7142⟩,⟨(R u21 Z1060 21),(R u52 (R Z2672 u36 36) 52),Z5326,(R Z7512 u82 82)⟩,⟨(R u91 Z1428 91),Z3052,(R (R Z6451 u24 24) u88 88),Z7805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17054 ok17054)
