import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1071964470836330564) (lf 57349)) (node (lf 106113677910161) (lf 963877534721294388) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 9371846811632964010042) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024071) (lf 140746616209416) (lf 6913024071) (lf 6913024071))) (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 1417357) (lf 131956831969382) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 1112473779482869768) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 76971183226892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 3178861) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827363070096) (lf 1026937272937513044) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430052505) (lf 1071955127940530202) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 129752707727386) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805813389) (lf 1008913529116033048) (lf 10805813389) (lf 10805813389)) (node (lf 12953542829) (lf 9371954881531346681884) (lf 12953542829) (lf 12953542829)) (node (lf 105785658228184424664186958) (lf 1071964475467087940) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 69827243663455) (lf 8707863089876363362336) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1071978764487606342) (lf 1335443)) (node (lf 8265006124671624741008) (lf 900827140743299136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377215173) (lf 9371909869724328706120) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120999977) (lf 990866690986868744) (lf 8120999977) (lf 8120999977))) (node (node (lf 9961593105863866925062) (lf 3293509) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 900805697045331996) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 806222408020246540) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762097385646) (lf 9445795892225754628108) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1261038684137005064) (lf 3408249) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516119) (lf 136355549151352) (lf 516119) (lf 516119)) (node (lf 1117015867253129368) (lf 1153057305031344160) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018041) (lf 1153006175592693786) (lf 17249018041) (lf 17249018041))) (node (node (lf 52229017165839) (lf 1026927927893983260) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980025501) (lf 1080989265498505246) (lf 16980025501) (lf 16980025501)) (node (lf 1843297) (lf 120958292295760) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 122058944790596) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 8781650099156684619868) (lf 4764803079)) (node (lf 15503515811) (lf 1117002671837872200) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1144046260170244168) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 8781289767206029213708) (lf 1941739) (lf 1941739))) (node (node (lf 88520417992841) (lf 3260753) (lf 88520417992841) (lf 88520417992841)) (node (lf 8781505959783715618958) (lf 837761899331797032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 1071955127001006092) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 9530032142) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 3506559) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 8264852999531353325596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 2023504) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 120957017227296) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 1116999920575774750) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 8486511172588747358248) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 1071977669606621276) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238152835136) (lf 129757136912476) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9740205152083657170950) (lf 3457327) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 131955758227542) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794253) (lf 1144046261780856928) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 9395814412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3293533) (lf 1269907) (lf 1269907)) (node (lf 132504104607919) (lf 1135001673762045996) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 1062947927880466446) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 1071934784022298638) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952621714) (lf 123158389719136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526441) (lf 1080959578549895196) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 98418102419504) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599021) (lf 9445615759235775758368) (lf 16980599021) (lf 16980599021))) (node (node (lf 35736342749209) (lf 1026927928967725100) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 8265096202707324796972) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 8117261021547782684680) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686273) (lf 990888681219424304) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 8781641078763290329156) (lf 90119)) (node (lf 123705863938201) (lf 1116999922052169780) (lf 123705863938201) (lf 123705863938201)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 135255904018658) (lf 8707655911099364409352) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1206988891270258698) (lf 3522875) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906250925) (lf 136355549569144) (lf 15906250925) (lf 15906250925)) (node (lf 5436465167) (lf 12013600776) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 1071933684510670860) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 3342701) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 131955757809750) (lf 417811) (lf 417811)) (node (lf 15101239449) (lf 10738393120) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 792718202181648410) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 1116999920173121560) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550840477) (lf 1080990364875931676) (lf 12550840477) (lf 12550840477)) (node (lf 123710025162911) (lf 12013142086) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 9445795903220870905888) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1153052355081388102) (lf 1089541)) (node (lf 1368227) (lf 1026927930309902400) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 9298167929425630068808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843396739112) (lf 1152996279988125704) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 96217938927759) (lf 3227975) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 131951865495580) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 9395658764) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 693632413309550606) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 3539321) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 7084252369413516525592) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 16577331248) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 1071941381092147226) (lf 8389615723) (lf 8389615723))) (node (node (lf 52231030431759) (lf 1116999920441557020) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671697354908) (lf 1080969474959999016) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010329681) (lf 122057803939920) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 655430) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764917767) (lf 3178785) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 1144024269602144328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 9150593983432754987092) (lf 5436416069) (lf 5436416069)) (node (lf 1925347) (lf 693631313797922828) (lf 1925347) (lf 1925347))) (node (node (lf 97316510998665) (lf 3391829) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622121) (lf 131952670801960) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 806232303759261710) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 129751902421006) (lf 2056439) (lf 2056439))) (node (node (lf 85232590831888008332066826) (lf 107212585435160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639449) (lf 9371657643955939688476) (lf 3825639449) (lf 3825639449)) (node (lf 51133398294557) (lf 14898937907) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558109) (lf 140748226822176) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 122606218043535) (lf 878307491728326696) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1080989266169593896) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 1153057309192093790) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 130856782774366) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266259734690) (lf 1026943873429831776) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925327) (lf 1117024664285020260) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147990681) (lf 3277151) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766673) (lf 1026922979286351930) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248573974) (lf 10335739930) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 1062927584633421838) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 16107307075) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622825) (lf 8265042150715703230492) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 999895880608145456) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249050869) (lf 1062937480237989920) (lf 17249050869) (lf 17249050869))) (node (node (lf 53328528777241) (lf 878307492130979886) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705503264) (lf 9298167914032467279916) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315693637) (lf 7231844327605877866504) (lf 7315693637) (lf 7315693637)) (node (lf 141303419248833) (lf 8191345257408394657840) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 122052099571782) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 900827140340645946) (lf 106113677861009) (lf 106113677861009)) (node (lf 1728707) (lf 1117024661869101120) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 8191237149027105013768) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907479523460) (lf 3440961) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189316623) (lf 1144050657881211000) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 98415418146824) (lf 7449862223) (lf 7449862223)) (node (lf 132507191861423) (lf 1062926485121794060) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429642887) (lf 3359091) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 131956428898400) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 98417028677664) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 8117450182627737239578) (lf 2023655) (lf 2023655))) (node (node (lf 1810589) (lf 878294296783290396) (lf 1810589) (lf 1810589)) (node (lf 12953493677) (lf 7379454321087469649950) (lf 12953493677) (lf 12953493677)) (node (lf 140202699579551) (lf 135804450734150) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 120958090969136) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 1153042459476590672) (lf 9463472261)) (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 56629748359175) (lf 9150611991234194735176) (lf 56629748359175) (lf 56629748359175)) (node (lf 7315742819) (lf 9445732839631948070920) (lf 7315742819) (lf 7315742819))) (node (node (lf 783713206245908614) (lf 3162443) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 963857191340261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 882803942651101196) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 720654011073822734) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416458905) (lf 3391869) (lf 12416458905) (lf 12416458905)) (node (lf 1466535) (lf 1080956279746527256) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 16577495108) (lf 14967087323) (lf 14967087323)) (node (lf 8255266875) (lf 9445723842328297963546) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357615247) (lf 878307491057238046) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 8486403086197690269736) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 130853897093200) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808577) (lf 15972810822) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3359011) (lf 11208302727) (lf 11208302727)) (node (lf 3288670217) (lf 1035944475614822484) (lf 3288670217) (lf 3288670217)) (node (lf 13490495625) (lf 1144046260975550548) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 87970325725196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 792713258540826760) (lf 3408215) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430824) (lf 837764098355052588) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443416773) (lf 806241099852414990) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 792711604440793102) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 94567664214060) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 8412471988117571960860) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 15838666860) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 8191147090228696973344) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8191210140627843104918) (lf 1008913530189774888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1117024660258488360) (lf 12819325087) (lf 12819325087)) (node (lf 17248821409) (lf 8190984947447971807240) (lf 17248821409) (lf 17248821409)) (node (lf 141304358969537) (lf 882802288686039088) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128655344124066) (lf 1135030264486920288) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053962173398220994) (lf 1135039062928752742) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368015970476) (lf 792710504929165324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733705035399300) (lf 3440993) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132504104607913) (lf 131954281414720) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255893) (lf 135800021368858) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 9445795893325266255886) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813403) (lf 139651064135806) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957909018) (lf 9298059818845317169180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976408625308) (lf 107764152664132) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527069) (lf 999887084515360800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625756967207516225564) (lf 1026927929101942830) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17248559295) (lf 9372062976718496792620) (lf 17248559295) (lf 17248559295)) (node (lf 1099008066820260036) (lf 96766150443016) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506746634698944) (lf 990899676335620164) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 999920069864292422) (lf 1597573)) (node (lf 7084274890716363292816) (lf 1026927929907249210) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11953940565910847266882) (lf 8412670170690432434248) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016393) (lf 990866690986786824) (lf 8121016393) (lf 8121016393))) (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61027123585039) (lf 711654512695427100) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972559) (lf 1062947927477813256) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 9445723834631716569100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261025489527685128) (lf 3506547) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 2007221) (lf 1117018061578109028) (lf 2007221) (lf 2007221)) (node (lf 1117015867253227720) (lf 999887084515123232) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8658034745) (lf 990876586591436826) (lf 8658034745) (lf 8658034745))) (node (node (lf 18144022454287) (lf 900827138327379996) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123821) (lf 9371846796239801221150) (lf 16980123821) (lf 16980123821)) (node (lf 9371954918371161194654) (lf 130849870561350) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 140749300564016) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 1071986461069115472) (lf 13221601413)) (node (lf 11745435815) (lf 1008916280780783688) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 9150620998433449492552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000642732130) (lf 78074720927756) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 927837191354310790) (lf 3342667) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040583343) (lf 131951999713310) (lf 16040583343) (lf 16040583343)) (node (lf 1531287651155091538) (lf 990890333708189708) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958547) (lf 8781370833098833657870) (lf 958547) (lf 958547))) (node (node (lf 1515673) (lf 3359103) (lf 1515673) (lf 1515673)) (node (lf 2023615) (lf 8412724187497681911832) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 2023494) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 96767761055776) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 1008913529518686238) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 8265096200508301541416) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695200) (lf 999920075568562268) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889394241) (lf 15838576720) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 1144030866671910996) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876635) (lf 1080989269927690336) (lf 876635) (lf 876635)) (node (lf 1639378441399517228) (lf 8191075021639542636556) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 1008900884195442732) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 98415820800014) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 8191237152325639897102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402579759250) (lf 109964250185800) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 7822194192156302082076) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 15972884590) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025498824900700) (lf 8117450185926272122912) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 8486340038001930223660) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751857) (lf 990888681219342384) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 164933992292364) (lf 1117018065000661092) (lf 164933992292364) (lf 164933992292364)) (node (lf 15906611405) (lf 2023475) (lf 15906611405) (lf 15906611405)) (node (lf 61030076833839) (lf 882782498147827724) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087519223940) (lf 3228009) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8855301943827497320616) (lf 131954818285640) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255881) (lf 990890334647713818) (lf 15101255881) (lf 15101255881)) (node (lf 16980549861) (lf 10335338522) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345243) (lf 878307490654584856) (lf 14832345243) (lf 14832345243)) (node (lf 2056379) (lf 8265105201110486532124) (lf 2056379) (lf 2056379)) (node (lf 69825498701855) (lf 999906881429028932) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131228) (lf 8191345248612301635616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 106113677910173) (lf 1135014320159031342) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953526433) (lf 1080980470479093806) (lf 12953526433) (lf 12953526433)) (node (lf 1099008066820260036) (lf 120955406614536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195139) (lf 1153029265336877124) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1153029265336959044) (lf 90117)) (node (lf 123705863954577) (lf 1008913530995081268) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 1080980471284400186) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927751) (lf 7231916385199915925512) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 1941677) (lf 1117019164512288870) (lf 1941677) (lf 1941677)) (node (lf 5436465223) (lf 720650710592782344) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 990868890010042380) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838725143) (lf 3195245) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 131955623592020) (lf 434227) (lf 434227)) (node (lf 16711868569) (lf 1112519960179884058) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 130852219371546) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319069) (lf 1026927927625547800) (lf 1319069) (lf 1319069)) (node (lf 12953542813) (lf 9150611967044938924060) (lf 12953542813) (lf 12953542813)) (node (lf 105784551419033653416149022) (lf 1112519962998456388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 69826438225983) (lf 8781650066171335786528) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3211535) (lf 1153043558988234822) (lf 1597587)) (node (lf 8265006124671490523280) (lf 954870336271843392) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377247941) (lf 8412724213885960978504) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778593321) (lf 999873890375827464) (lf 6778593321) (lf 6778593321))) (node (node (lf 9961593105864873598986) (lf 3342661) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 954848892573876252) (lf 12819243183) (lf 12819243183)) (node (lf 184723389923400) (lf 806229005090111500) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372022478413690945710) (lf 9445804899425009385484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 974871) (lf 138554572406908) (lf 974871) (lf 974871)) (node (lf 1117015867118911640) (lf 11811577904) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1153058410315284664) (lf 990876586591518746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 1035935127148740636) (lf 52228882915343) (lf 52228882915343)) (node (lf 16979959965) (lf 1135039058096914462) (lf 16979959965) (lf 16979959965)) (node (lf 53332690051153) (lf 120954265763920) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881518900173848766) (lf 129755526299716) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 9445732885811436437596) (lf 1543626759)) (node (lf 11745419399) (lf 1135017070347386952) (lf 11745419399) (lf 11745419399)) (node (lf 5436416071) (lf 9372081006510169096264) (lf 5436416071) (lf 5436416071)) (node (lf 16040943843) (lf 84671790792716) (lf 16040943843) (lf 16040943843))) (node (node (lf 97316511015049) (lf 3293521) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 900812294115098664) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1153019920293822476) (lf 1745107) (lf 1745107)) (node (lf 2007267) (lf 9530114062) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8412426952121298173980) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 14764703795) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 122056528871456) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076311) (lf 1144021518340046878) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 1080987067146305576) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 1112519964609069148) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680481138641207360) (lf 130856648556636) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 9740205152083657170948) (lf 3506479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101166882300040) (lf 1117010368419266646) (lf 101166882300040) (lf 101166882300040)) (node (lf 1925325) (lf 9298276029010826690656) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 9395896332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1728659) (lf 3342685) (lf 1728659) (lf 1728659)) (node (lf 132503030849681) (lf 1144008873016803372) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641372183) (lf 720660606197432346) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 1152999578522927118) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 125357412974692) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1080966175619760156) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 98418102501424) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599005) (lf 87966299504672) (lf 16980599005) (lf 16980599005))) (node (node (lf 53328528793625) (lf 1035935128222482476) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238511067168) (lf 1080980470344876076) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1876069) (lf 8707556831907562078216) (lf 1876069) (lf 1876069)) (node (lf 141303956250849) (lf 999895880608383024) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 9445723865418042146884) (lf 155655)) (node (lf 106113677893777) (lf 1135014320561684532) (lf 106113677893777) (lf 106113677893777)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 882780298453483528) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304007577741) (lf 138554572824700) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 16577003528) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 1152998479011299340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 1144031962760986710) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 16577200160) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 8707655920994969059354) (lf 974935) (lf 974935))) (node (node (lf 14832378013) (lf 1135014318682636312) (lf 14832378013) (lf 14832378013)) (node (lf 16980074677) (lf 1117024659453181980) (lf 16980074677) (lf 16980074677)) (node (lf 140202833862815) (lf 7986610246) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 107763951239216) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3326223) (lf 999920069864292432) (lf 872488965)) (node (lf 15235080355) (lf 1035935129564659776) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843262521384) (lf 8707854069482969071624) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 113810124972175) (lf 3260743) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221927) (lf 1116978479159509020) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 12013633548) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 87970459942926) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 1515687) (lf 8264843990133075312664) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 13153894451) (lf 6376087635) (lf 6376087635)) (node (lf 8389615707) (lf 1153006175592775706) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614550798358) (lf 1135014318951071772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671697289372) (lf 7822320299542938452008) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 53332689952801) (lf 135804584968272) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841377) (lf 14764703814) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4765048839) (lf 3211553) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9298185950421209350228) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056427) (lf 8191048000041778364428) (lf 2056427) (lf 2056427))) (node (node (lf 97317584773261) (lf 3424597) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416605737) (lf 1116985076229275688) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 9529876494) (lf 14832804037) (lf 14832804037)) (node (lf 2023651) (lf 130851414065166) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 107212853870620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 7379454319987958022172) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 16577708126) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 7231916398394055458848) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 900827139132686376) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 9150611973642008690728) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 76974940848136) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 130857722298476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110511187435657) (lf 3375413) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654538801314) (lf 1035951072684589152) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794243) (lf 1135039062794535012) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 130851279847436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295474329) (lf 3318163) (lf 14295474329) (lf 14295474329)) (node (lf 132504104607917) (lf 131953878761530) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038163) (lf 882803943590625306) (lf 14967038163) (lf 14967038163)) (node (lf 7852564565) (lf 1071934784022380558) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521677) (lf 16107724944) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 8412616103305648078876) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 107756837699635) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 1071944679626948640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53330676293661) (lf 900827139535339566) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 1080989266438029356) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 720650712538939400) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506747171700960) (lf 8707854091473201627184) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 129749620490310) (lf 1106053)) (node (lf 123705863905425) (lf 954870335869190202) (lf 123705863905425) (lf 123705863905425)) (node (lf 1859779) (lf 1135039060378615872) (lf 1859779) (lf 1859779)) (node (lf 8121016421) (lf 8707745983091911983112) (lf 8121016421) (lf 8121016421))) (node (node (lf 918820095555379332) (lf 3473729) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 61027123601455) (lf 1144052856904466556) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989263) (lf 135798813491208) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 1071933684510752780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7895918115861830975622) (lf 3391859) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1135030261064368224) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 87966299349024) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 8191237158922709663770) (lf 2023639) (lf 2023639))) (node (node (lf 14832345229) (lf 878296495806578716) (lf 14832345229) (lf 14832345229)) (node (lf 12953493661) (lf 1080956280149180446) (lf 12953493661) (lf 12953493661)) (node (lf 140202699514015) (lf 122057803939910) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358887647) (lf 122057602613296) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122437) (lf 3424537) (lf 1062971565098647632) (lf 1122437)) (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768226848834) (lf 9298185943824139583560) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 9445795890026731372552) (lf 8255283307) (lf 8255283307))) (node (node (lf 927828394321764486) (lf 3195211) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745419407) (lf 1008893187614048286) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 98415686500364) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541424) (lf 8117288046444081840142) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1319065) (lf 3416479) (lf 1319065) (lf 1319065)) (node (lf 1466519) (lf 1080958478769815576) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 573491) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 8781650062872800903194) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 900827138461597726) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 1080973873006575656) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 135805658841168) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 17180917830) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 3825541129) (lf 131955624009812) (lf 3825541129) (lf 3825541129)) (node (lf 13490487432) (lf 9298276022413756923988) (lf 13490487432) (lf 13490487432)) (node (lf 68726792429613) (lf 6493974566855176880140) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 792721505079378060) (lf 3424599) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1369129474381414440) (lf 900814493138354220) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745093) (lf 882803942785318926) (lf 1745093) (lf 1745093)) (node (lf 2056371) (lf 792711605111881742) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 107214061830190) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 1080956280014962716) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 16577822828) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 8707655924293503942688) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627843104910) (lf 1026927928699289640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 1135039058768003112) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 9445363544462503018504) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358904033) (lf 882802289357127728) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1135043461646352504) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 792710505600253964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848893111255172) (lf 3490145) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132503030800529) (lf 1008916277358231624) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150857) (lf 84667764465690) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 87971265249306) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682651) (lf 878287699444989976) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564859) (lf 9371846795140289593372) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 135802840023108) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 1062937480238071840) (lf 16980549869) (lf 16980549869))) (node (node (lf 10625756967207516209176) (lf 1035935128356700206) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 9150422825756193669166) (lf 106115691323553) (lf 106115691323553)) (node (lf 134156258156770) (lf 107761266884616) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770504547611443392) (lf 999906875724578884) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1062970465587003462) (lf 1204359)) (node (lf 8264866511433774596240) (lf 131954483085370) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953868501719538221060) (lf 1080980472223924296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 999873890375745544) (lf 8121016361) (lf 8121016361))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 11142112670088899641358) (lf 756690508969213980) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040714383) (lf 1071955126732570632) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 8707863078881247084556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261038684137005078) (lf 3539315) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516153) (lf 1135032460087623780) (lf 516153) (lf 516153)) (node (lf 1008923978503880856) (lf 1112511164489383968) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 999883785980395546) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52229017165851) (lf 954870333855924252) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123805) (lf 1080980469405351966) (lf 16980123805) (lf 16980123805)) (node (lf 9371954918371161129118) (lf 140749501890630) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 13153910852) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1613957) (lf 3195163) (lf 1153051255569743952) (lf 1613957)) (node (lf 11342766215) (lf 1026930679290298440) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 639588117598289932) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3178833) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040452239) (lf 1116979578671136798) (lf 16040452239) (lf 16040452239)) (node (lf 1531287650685304900) (lf 1112510063635562508) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007699) (lf 9445453619753585475598) (lf 1007699) (lf 1007699))) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 1080987066072563736) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 655411) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 107762877497376) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 1026927928028200990) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 1080980470076440616) (lf 4228341807) (lf 4228341807)) (node (lf 12987084341976450596896) (lf 1112511168515915868) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926620958785) (lf 15972810832) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166882300070) (lf 1008923977362178134) (lf 101166882300070) (lf 101166882300070)) (node (lf 12175328519692063621130) (lf 9298185957018279116896) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399468076) (lf 9445453618654073847820) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5570256915) (lf 3178845) (lf 5570256915) (lf 5570256915)) (node (lf 97318524493969) (lf 1026915282704957484) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 135799216144398) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 78070694854670) (lf 2007157) (lf 2007157))) (node (node (lf 981871590655615122) (lf 116561319952468) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 8264916049926136627228) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 16577839214) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768237) (lf 8191237162221244547104) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022470681) (lf 1135014319756378152) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 8486367059599694495788) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 84671522357256) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751841) (lf 1062946276331012144) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7379454317793767399556) (lf 3506487) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450157) (lf 1135032463510175844) (lf 1450157) (lf 1450157)) (node (lf 14832738445) (lf 806221308240166920) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 8191237151226128269324) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519273092) (lf 3309929) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8855234388183685070992) (lf 1135017066924834888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950551) (lf 1112510064575086618) (lf 16711950551) (lf 16711950551)) (node (lf 16980549845) (lf 10335420442) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361549) (lf 900827138058944536) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 9371909845535072895004) (lf 16845856923) (lf 16845856923)) (node (lf 69825364451415) (lf 1112511166905303108) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 8707854082677108604960) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954589) (lf 1144021519413788718) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953460897) (lf 1135039059170656302) (lf 12953460897) (lf 12953460897)) (node (lf 134156258156740) (lf 122054918258696) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227907) (lf 990899676335702084) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8191345268403510935620) (lf 155653)) (node (lf 123708011454623) (lf 1026927929504596020) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1080987068354265146) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 792708306576998408) (lf 7449927719) (lf 7449927719))) (node (node (lf 1206980094170578948) (lf 3473723) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906218125) (lf 1135033563021803622) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 806232303356608520) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 999876089399001100) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671562903) (lf 3244397) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1135023663994601556) (lf 483379) (lf 483379)) (node (lf 15101239497) (lf 10737836064) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 140747824168986) (lf 991351) (lf 991351))) (node (node (lf 14832378013) (lf 1035935126880305176) (lf 14832378013) (lf 14832378013)) (node (lf 16980123835) (lf 9298185919634883772444) (lf 16980123835) (lf 16980123835)) (node (lf 105785658228184424664121374) (lf 1153029268759904324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747998) (lf 9445732852826087604256) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597603) (lf 3244303) (lf 1071986461069115462) (lf 1597603)) (node (lf 1335331) (lf 963877535526600768) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8486511190180933402696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8120770601) (lf 1062924286098538504) (lf 8120770601) (lf 8120770601))) (node (node (lf 81605370723245044522893318) (lf 3162439) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702671) (lf 1008892088102420508) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580942) (lf 806232303625043980) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 84671925010446) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 3449251) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 139654084034686) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 12013928496) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 999883785980477466) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 131951864864796) (lf 52231030431771) (lf 52231030431771)) (node (lf 864793395117523100) (lf 7379472340983537303592) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 70925010329693) (lf 135804450734160) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 130855037943876) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 1144024264971190283) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 8412724220483030745172) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846282987) (lf 7231817308207136849932) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773263) (lf 3342673) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189365801) (lf 954855489643642920) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 1153057303689166860) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 120955809267726) (lf 2007251) (lf 2007251))) (node (node (lf 17044376608787) (lf 3309953) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543157) (lf 1080950782456741916) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 14765416540) (lf 1810525) (lf 1810525)) (node (lf 70926889607277) (lf 129753110380576) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 105014032031887) (lf 878296496611885096) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9298167911833444024360) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 1153042462899437660) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002361) (lf 140752253354076) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 84122371432583) (lf 3178801) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550791341) (lf 1135024766928781398) (lf 12550791341) (lf 12550791341)) (node (lf 1695939) (lf 1080990369707769956) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 120955675049996) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 97318390276241) (lf 131953073455150) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 10335182874) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 990869989521752078) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 126456924602470) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 8265006121918684200988) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 135801497845808) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719085) (lf 990879885126320160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293663) (lf 1116999921515298860) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664705568816) (lf 9298113870836938735660) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778806341) (lf 87970057289736) (lf 6778806341) (lf 6778806341)) (node (lf 141303956250817) (lf 1062946276331094064) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 8781650085962545086532) (lf 548871)) (node (lf 123705863938193) (lf 1144021519816441908) (lf 123705863938193) (lf 123705863938193)) (node (lf 581699) (lf 8412724209487914467392) (lf 581699) (lf 581699)) (node (lf 135255434215590) (lf 882780299124572168) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 95118293082253) (lf 3375425) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 139654084452478) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 882803942382665736) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 990868890010124300) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 3309935) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 1026943870007279712) (lf 1532083) (lf 1532083)) (node (lf 14295834777) (lf 882803943993278496) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 882790194058133530) (lf 2040055) (lf 2040055))) (node (node (lf 1286285) (lf 1144021517937393688) (lf 1286285) (lf 1286285)) (node (lf 12550774941) (lf 1135039057962696732) (lf 12550774941) (lf 12550774941)) (node (lf 140202699612375) (lf 16576544838) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985967) (lf 11811733552) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630585349) (lf 3391763) (lf 1062970465587003472) (lf 4630585349)) (node (lf 1859747) (lf 131954483134528) (lf 1859747) (lf 1859747)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 9445723832432693313544) (lf 1925227) (lf 1925227))) (node (node (lf 113811198713999) (lf 3293511) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155279) (lf 1134992877669023772) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 9396215820) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541484) (lf 7231844330904412749838) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893321) (lf 3219847) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 1080949682676662296) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 13154803780) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 8191345245313766752282) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550765582) (lf 1144021518205829148) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135009372759752860) (lf 8265042157312772997160) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 70925010329633) (lf 129754385449040) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 14898937926) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 1008922877850550356) (lf 2751782921) (lf 2751782921)) (node (lf 4899512329) (lf 1080990368634028116) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 8707556834106585333772) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773257) (lf 3490133) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369121227842879528) (lf 1134999474738790440) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443482325) (lf 12013649934) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 140747018862606) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957988797898440714) (lf 107212988088350) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 7822176177757792567324) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 15838576691) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 792721500716531744) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 954870334661230632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 1080990365681238056) (lf 17114341567) (lf 17114341567)) (node (lf 15101304993) (lf 630578719320277000) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969585) (lf 140753327095916) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 128655344124076) (lf 131956429316192) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925315) (lf 1144046262049292388) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 140746884644876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147957893) (lf 3342687) (lf 12147957893) (lf 12147957893)) (node (lf 132503030833297) (lf 1116994971833925690) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 84667093377050) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 1152999578523009038) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279072873855819802) (lf 136352529252472) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1531963) (lf 1080973872201269276) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 107764152582212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050861) (lf 1153009474127577120) (lf 17249050861) (lf 17249050861))) (node (node (lf 53330676293657) (lf 954870335063883822) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575601) (lf 9150620983040286703660) (lf 12953575601) (lf 12953575601)) (node (lf 130307497681093) (lf 8117288043145546956808) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506747171700928) (lf 9445795912016963928112) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 130849266335814) (lf 1204357)) (node (lf 123708011454617) (lf 963877535123947578) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1144046259633373248) (lf 1613893) (lf 1613893)) (node (lf 6913040457) (lf 9445615746041636225032) (lf 6913040457) (lf 6913040457))) (node (node (lf 918828891648401540) (lf 3522881) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060943) (lf 1008889889079164952) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 990890333439754248) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 1152998479011381260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (node (lf 1387172460663054386) (lf 1144037460319125600) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711950489) (lf 98417028759584) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 9445615755937240875034) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1302559) (lf 1302559)) (node (lf 16980123829) (lf 1080958479172468766) (lf 16980123829) (lf 16980123829)) (node (lf 9371954918371161194702) (lf 129754385449030) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 129754184122416) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 1071978764487606352) (lf 13221568645)) (node (lf 6912598055) (lf 954873085252239432) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 9371972920119112007752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 9445804897225986129928) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837190414786694) (lf 3244363) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040452263) (lf 1026907586123563038) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 98415686582284) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525040) (lf 8191075022739054264334) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12416393353) (lf 3441021) (lf 12416393353) (lf 12416393353)) (node (lf 1564839) (lf 8265006119719660945432) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 1466438) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 8781713113267584204826) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 954870333990141982) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 9150485872852442087464) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 140749501890640) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590881) (lf 14764703824) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 1117009268907638868) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 1080987070233313366) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 7231844329804901122060) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 792721505079378056) (lf 3473751) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318524526761) (lf 954857688666898476) (lf 97318524526761) (lf 97318524526761)) (node (lf 2007253) (lf 98415820718094) (lf 2007253) (lf 2007253)) (node (lf 1859795) (lf 882783596988366862) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 107214867136570) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 9150341751067296202780) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 15972810803) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025499227553884) (lf 882793492593016864) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8191210140627843072142) (lf 1035935127954047016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 1144046258022760488) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 78074452492296) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904001) (lf 8781532981377116962864) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 1035953271707844708) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 1144050660901109880) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 8191147079233580695564) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273106) (lf 3514795) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607889) (lf 1026930675867746376) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711868629) (lf 98416626106394) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 878288798956634136) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 8412670146501176623132) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 990899676335603763) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549853) (lf 1071944679627030560) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521357631641) (lf 131954482987054) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 8412616113201252728878) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757741859012) (lf 9127378952) (lf 129757741859012) (lf 129757741859012)) (node (lf 9482761497348356702400) (lf 1062957271447289924) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1071977664975962182) (lf 1335431)) (node (lf 8265006124671624773784) (lf 1116999922454822970) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940559313576148996) (lf 9298113886230101524552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 1062924286098456584) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961448981879698046982) (lf 3227973) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567662002214) (lf 774704907478728732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130856783569038) (lf 1153019920025387016) (lf 130856783569038) (lf 130856783569038)) (node (lf 8855513644349823500462) (lf 8781650055176219508748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261038683667218440) (lf 3252619) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 466967) (lf 131956831551590) (lf 466967) (lf 466967)) (node (lf 1117015867253227672) (lf 1062947929088426016) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018101) (lf 1062934181703106586) (lf 17249018101) (lf 17249018101))) (node (node (lf 18144022421519) (lf 963877533110681628) (lf 18144022421519) (lf 18144022421519)) (node (lf 12148121757) (lf 8412724190796216795166) (lf 12148121757) (lf 12148121757)) (node (lf 9371954918370892693662) (lf 140754065293382) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 13153992772) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3244315) (lf 1153052355081388112) (lf 1105927)) (node (lf 15503532199) (lf 1035937878545055816) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 1117024662405972040) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 639588118269378572) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520417992845) (lf 3211601) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384938639) (lf 1134993977180651550) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287651155091524) (lf 999897532962947084) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 111830139851395718072385586) (lf 96766553096206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780617) (lf 3408255) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 1144046256949018648) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 1466448) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 10737991712) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326799) (lf 1035935127282958366) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 9298113868637915480104) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976316379168) (lf 1062970470351863900) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 14167680482238421467232) (lf 17180917840) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9740205143286557491204) (lf 3408175) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768366002312) (lf 1026938375871692886) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695949) (lf 1117024664016584800) (lf 1695949) (lf 1695949)) (node (lf 139104396091627) (lf 96766418878476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10109185075051814371347) (lf 3195229) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132503030849705) (lf 1035922481959714860) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 990890333842407438) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 990869989521670158) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952629915) (lf 117660831580246) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 1080958479038251036) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 17181892736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050875) (lf 8707745996286051516448) (lf 17249050875) (lf 17249050875))) (node (node (lf 35736342749213) (lf 1144021519011135528) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 8412616112101741101100) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 693629114103578632) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 1071953475719970864) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 1144039662764933220) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 693629112828510216) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8707745985290935238668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 1144024266179592264) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255833) (lf 1112511164086730778) (lf 15101255833) (lf 15101255833)) (node (lf 16980549813) (lf 120956614574106) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230797) (lf 954870333587488792) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 8412724189696705167388) (lf 16845856923) (lf 16845856923)) (node (lf 52232909938719) (lf 1062957276212330564) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023726687) (lf 8781641058972081029152) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357598865) (lf 878307492533633076) (lf 88521357598865) (lf 88521357598865)) (node (lf 17248559281) (lf 8412616116499787612212) (lf 17248559281) (lf 17248559281)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 999906875724660804) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8707854102468317904964) (lf 548869)) (node (lf 106113677893785) (lf 131954483036212) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933327044768) (lf 1135039059975962682) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6912794663) (lf 8117360100739585015816) (lf 6912794663) (lf 6912794663))) (node (node (lf 1206988890263601156) (lf 3506491) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879686285) (lf 1144040762276560998) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 9127223304) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 1062926485121712140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 417827) (lf 1008923973939626070) (lf 417827) (lf 417827)) (node (lf 16711950549) (lf 12013797408) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 792718201510559770) (lf 1040503) (lf 1040503))) (node (node (lf 10805813389) (lf 131954482806808) (lf 10805813389) (lf 10805813389)) (node (lf 12550840493) (lf 9371972895929856196636) (lf 12550840493) (lf 12550840493)) (node (lf 140202833862871) (lf 1153057307447263300) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 8781713116566119088160) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 1153051255569743942) (lf 873787397950718084)) (node (lf 1306097771362959395) (lf 1008913531800387648) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 7822338331541218279556) (lf 1080987069293789256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621351947657871400) (lf 1071931485487497224) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 96216999387271) (lf 3211591) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040468655) (lf 1026906486611935260) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580936) (lf 1112477078286237708) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192107185) (lf 693632412638461966) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253527) (lf 3506553) (lf 1253527) (lf 1253527)) (node (lf 1515699) (lf 1135043455203901560) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 11812134960) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 1062934181703188506) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882882575) (lf 131954482839580) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671697354924) (lf 1080966176425066536) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 53332690051105) (lf 122052099571763) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 140750642741316) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 1144024264971190339) (lf 15503515783) (lf 15503515783)) (node (lf 4899528713) (lf 1080987070099095636) (lf 4899528713) (lf 4899528713)) (node (lf 1958123) (lf 693631313126834188) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 3375445) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416622125) (lf 1008898685172187176) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 806229005224329230) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 122055320911886) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 109964249595915) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 16577691740) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607261) (lf 130852622024736) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 122606218076303) (lf 878300894658461736) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 15101321377) (lf 1153057309057876060) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002353) (lf 129757271130206) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 110512261111941) (lf 3211569) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550774947) (lf 1144031966183538774) (lf 12550774947) (lf 12550774947)) (node (lf 1794255) (lf 9150621013826612281444) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 122055186694156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957907) (lf 3211615) (lf 12147957907) (lf 12147957907)) (node (lf 132503030833321) (lf 1008908580776837178) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 12013748250) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 999877188910710798) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521691) (lf 16107307019) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 7822320292945868685340) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 990888681219186736) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 999887084515278880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342732825) (lf 1144021519279570988) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705568800) (lf 1080987067414741036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 6493974564656153624584) (lf 7852630117) (lf 7852630117)) (node (lf 141303956119745) (lf 1071953475720052784) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 120952453726278) (lf 548883)) (node (lf 123708011454621) (lf 878307492936286266) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 1080987068756918336) (lf 1614019) (lf 1614019)) (node (lf 135255904018598) (lf 8117450172732132589576) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 112711552966797) (lf 3408193) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 98415418064904) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 999876089399083020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429708439) (lf 3482023) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1035951069262037088) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 87965628260384) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 882790194729222170) (lf 2089207) (lf 2089207))) (node (node (lf 14832345229) (lf 878288799225069596) (lf 14832345229) (lf 14832345229)) (node (lf 16980074653) (lf 1144046257217454108) (lf 16980074653) (lf 16980074653)) (node (lf 140202699612319) (lf 120958292295750) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985951) (lf 11811815472) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 1071977664975962192) (lf 4630618117)) (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1080989268317077576) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 8707863076682223829000) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198828687) (lf 3342663) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 756691608480841758) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 16577036300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 720654010402734094) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805780617) (lf 3375485) (lf 10805780617) (lf 10805780617)) (node (lf 1564851) (lf 8412426949922274918424) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 13154312260) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 8707854079378573721626) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 878294296917508126) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671294636188) (lf 8412616109902717845544) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010313297) (lf 135805524607056) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 15838576710) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 3825606697) (lf 1026937276360065108) (lf 3825606697) (lf 3825606697)) (node (lf 5436416009) (lf 1117024663211278420) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478821) (lf 9445426597056309575692) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 720655664502898824) (lf 3359063) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369129474381430828) (lf 1144006673993547816) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1810645) (lf 16577052686) (lf 1810645) (lf 1810645)) (node (lf 2056419) (lf 7231916388498450808846) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897410068490) (lf 107213659177000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543129) (lf 8264898035527627112476) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 15839158380) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8117360113933724549152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191075032088930599054) (lf 963877533915988008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474209) (lf 630578719991365640) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358969569) (lf 140753461313646) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 1117015865977405536) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 1117024664419237990) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 7231916387398939181068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670937) (lf 3375457) (lf 14295670937) (lf 14295670937)) (node (lf 106114751733905) (lf 1135009370343440442) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108007568553951382) (lf 98416626024474) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 8781650056275731136526) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805813403) (lf 138551552508028) (lf 10805813403) (lf 10805813403)) (node (lf 1414197357364863026) (lf 9150485866255372320796) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9298154428528259072156) (lf 135802839941188) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17249050845) (lf 990879885126402080) (lf 17249050845) (lf 17249050845))) (node (node (lf 10625756950164884652056) (lf 1008913530592428078) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575585) (lf 1144046258291195948) (lf 12953575585) (lf 12953575585)) (node (lf 134706081079493) (lf 8707583853505326350344) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171569856) (lf 107757508804676) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 140746078945350) (lf 1335429)) (node (lf 123708011454609) (lf 1008913531397734458) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040425) (lf 74772159971336) (lf 6913040425) (lf 6913040425))) (node (node (lf 918828892453732493) (lf 3547567) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049777679) (lf 131951597060120) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 999897532694511624) (lf 16040845519) (lf 16040845519)) (node (lf 140203773255855) (lf 8191345237617185357836) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18143619768329) (lf 3473779) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515701) (lf 131956697333860) (lf 1515701) (lf 1515701)) (node (lf 16711753881) (lf 1112510064977739808) (lf 16711753881) (lf 16711753881)) (node (lf 8658034805) (lf 84667764621338) (lf 8658034805) (lf 8658034805))) (node (node (lf 18144022454295) (lf 878307490923020316) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953428125) (lf 8412580075608140677150) (lf 12953428125) (lf 12953428125)) (node (lf 8265145767599913156766) (lf 130853897093190) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 130853695766576) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1155205) (lf 3522841) (lf 1153043558988234832) (lf 1155205)) (node (lf 11342766243) (lf 963880284506996808) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 1080990367828721736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 5682236762817187397644) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837191354318991) (lf 3293515) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226767) (lf 1035914785378320414) (lf 12819226767) (lf 12819226767)) (node (lf 12544308438262509879364) (lf 135799081926668) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 8707583856803861233678) (lf 1007733) (lf 1007733))) (node (node (lf 1253513) (lf 3539325) (lf 1253513) (lf 1253513)) (node (lf 1564823) (lf 9371846792941266337816) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 974918) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 9445795899922336022554) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357582479) (lf 963877533244899358) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 140754065293392) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70926889590849) (lf 14898937936) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 747680011046158471) (lf 3457325) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101716705222793) (lf 1135023667417153620) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 9150621006130030886998) (lf 876623) (lf 876623)) (node (lf 1639370194860933164) (lf 720652911562194956) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 792721505079361672) (lf 3490135) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849709) (lf 963864887921655852) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 78073312100366) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 882783597659455502) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 107215269789760) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 9297915703657241051164) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 15973376110) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14020088513050675347548) (lf 882793493264105504) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 131954482937896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 8486313016404165951532) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 8707502788712033533960) (lf 7181475939) (lf 7181475939)) (node (lf 141304358772929) (lf 96762392526896) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 164933992316973) (lf 131956697751652) (lf 164933992316973) (lf 164933992316973)) (node (lf 13758931085) (lf 1144052859924365436) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 882782497476739084) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250788484) (lf 3539297) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 7084346957107568115856) (lf 1035937875122503752) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150809) (lf 135800021450778) (lf 14430150809) (lf 14430150809)) (node (lf 16712114357) (lf 107762474844186) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286299) (lf 878294296514854936) (lf 1286299) (lf 1286299)) (node (lf 1532059) (lf 1080980469271134236) (lf 1532059) (lf 1532059)) (node (lf 53332690001951) (lf 990899682174271556) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980484317) (lf 1153009474127659040) (lf 16980484317) (lf 16980484317))) (node (node (lf 88521357631633) (lf 1116999921649516590) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953526449) (lf 9371846805035894243374) (lf 12953526449) (lf 12953526449)) (node (lf 134155788370116) (lf 9127460872) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162371) (lf 1071964470836248644) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1153042459476590662) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1144021520219095098) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940565910645915652) (lf 9371900862525073948744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121000009) (lf 1152996279988043784) (lf 8121000009) (lf 8121000009))) (node (node (lf 9961593097067773902854) (lf 3260741) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 837755302262030364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513262256791076936) (lf 1153057303420731400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 9445732841830971326476) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598984) (lf 3375481) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 974905) (lf 1135033559599251558) (lf 974905) (lf 974905)) (node (lf 1117010369560772760) (lf 1112518861070893088) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114361) (lf 1071941381092065306) (lf 16712114361) (lf 16712114361))) (node (node (lf 34636831121423) (lf 1008913529384468508) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980025517) (lf 1080987066475216926) (lf 16980025517) (lf 16980025517)) (node (lf 9371950412022486253726) (lf 120952453726259) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 120959433146436) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3277083) (lf 8707863122861712195676) (lf 1006706695)) (node (lf 11745419427) (lf 131954818703432) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 1135039060915486792) (lf 4899528773) (lf 4899528773)) (node (lf 16846266603) (lf 8190993956846249820172) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 3244369) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 1144001176435408926) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 1062947927746248716) (lf 14832804051) (lf 14832804051)) (node (lf 2023669) (lf 107761669537806) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 3441023) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 7895918118056491204636) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 974928) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 10738073632) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 131954482855966) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 1080981569588084776) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 1112518865097424988) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421270592) (lf 122060555403356) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9740205152082650513412) (lf 3440943) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101166412513416) (lf 1035945575126450262) (lf 101166412513416) (lf 101166412513416)) (node (lf 1679555) (lf 1135039062526099552) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 107761535320076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 3277149) (lf 1237139) (lf 1237139)) (node (lf 106114751783057) (lf 1116987275252531244) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 1112510063769780238) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 1062927584633339918) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983818403986) (lf 123154966773827) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 882803945067020336) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8781532972581023940640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53328528793629) (lf 900827139401121836) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862583841) (lf 8486403088396713525292) (lf 70922862583841) (lf 70922862583841)) (node (lf 15504007331) (lf 693629114774667272) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686305) (lf 1153018270220599344) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 15906250925) (lf 131956831207435) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097415308) (lf 806229004821676040) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182222) (lf 9445615748240659480588) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 3539307) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497287824) (lf 1008922874427998292) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868617) (lf 1062947928685772826) (lf 16711868617) (lf 16711868617)) (node (lf 16443547861) (lf 122056126218266) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345243) (lf 963877532842246168) (lf 14832345243) (lf 14832345243)) (node (lf 12953542837) (lf 1080987066340999196) (lf 12953542837) (lf 12953542837)) (node (lf 69825364418591) (lf 1071964470836232243) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023595583) (lf 9445723845626832846880) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 106113677910169) (lf 900827139937992756) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559265) (lf 9371846808334429126708) (lf 17248559265) (lf 17248559265)) (node (lf 7449927779) (lf 130851011411976) (lf 7449927779) (lf 7449927779)) (node (lf 3318163) (lf 1062957271447371844) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p36216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435480a84912021435624384852041232686a88c8a34706142b451a1804611c28cfc11501e5467611682708f371e6c2cd519b8e7209c28ccc7930d3d429e23990a6a32f104c36c51958b4a15628c9c01502bd156e258855aa32314f40b0481f9116207a8c7c01d01692136485884ca31b24b446e518b8c8e1a7a8c4c4cf0ad1461e3238271004a11c28c2c64708e1460e2e2859aa30302e48bfc04d01ad45f629887930b82166a8bdc04d017602ca8bcc44f094d42be07090aea2ef013406080b2a2b300ac8ac517586da45ce3238270a2e3038429e815aa2df00ac043515988ae45628b6c7130e1e167a8b5c7130e1e16528b4c463056608a413551658bd23f2a8b0c3310dae182a47dc8fb0839457e0629147856202d28a1c1bd228544ee128825d17653f7e8af913b0906121424385a108c211748b291610b5e16c47fc9027205236748118d9b1eda06f42cd85970f3613b47ef8055068204fc1fc818304393f7e23b8e8b08ba02cc05c80c501820a3c7ef91471c3d458624191611f35459e015805ea2cb457c24184891daa3b8c23985af1db9457e8ab915f0906121c24491610b623ec422e84610b421e4c2cd8ec1037a3cf28b1c0f3072603da8b0c47309063eaa8afd1570906121c24485a108c2117476a8ff70f26166c0de8f550b623fc43b7915e907f242c41f515f899e06442b5515d8d521a7a8adc03500ed1d763ae87690db145668a48086a2af120c2428faca2ab04cc8a9c4d301e54546099914f89a6038401d80f2a29b0fd42018340a2970c441878026a293417c32c514784ea42428a2c311061e00ec0135091805609448485143857602e28a0c7f50d1e1fba89fc2bb016944ee89d847908ea120c7f884830b5e3fe289dc4750906121489d8ff2a27b1c8428e486991d621a289dc47908ea120c24485a108c2117489d87930b363b547f881bd0b623d5289dc483090e3fda89cc1bd0b2d44460179110a26f11f404c5115807611cc88a508588f2421289ac1b703760d02899c5b1094d241e47589068b3b11dc04c45998b3a119c2cc513188d211bc2cb46878d1a1a1c23850cb8e1e0f4c86547a18e1e1e827a7c03508a210aa130c36904c12086410892b1015394e72981691e9d44be196832903ad44b62e1856c917322e422d512b913622f2894c02f224f021c2509125903e222c462480f923a203a891c92d1205433e8678314a243148428d87cd0dea1c8a88fc3cd0faa101a1b8c305028e0dc288ec30506e124e649d89388e471c341b48722a23714bc0d18148866f0cdc2035119a21e021a44dc92d1135445e482841ca22b132c213511390722052888c0850836443e40f888b11454436454891d1049442e472892b1175442609b807290df2494437487f927621fa883c2f301a537660b48dd8a20b08f4306486d8b3e174a401c80310da0c52881c1030952139a880c70f0b0e1e8419b84eea1af435c18a50ff8e1a1c8a87ec13d00e5431638690c4a1f704f410e50f9897e1b6287bc6f90cc21de287ac13301e143ae38683692189233e1eb869c90e743ac4674807900e21ca879c70f0e661e72878c92121df24cc46450eda1ca0472868c71121a143ae49d891ea1d32244491c9251245439e08f90e5900a249a871d0cd124116de41b85b7100e23da0e9c4cf01f1073e0e7833703a5438617686b4a1bf07bc40b90dd925a212a44ac8071129431e863811e9067249441950db8e1a1bcc868832b0e45436638686f706be1c8a86bd0d3023543564998830922320bc08d48099012244435e50d3a19a20c2868c5d90c19433e44790cd926621b2865c73f0f4121d640488750649432608d906b864a41ac41750c79066249444850c58de21c8a861c88d07c5430621e8c8e906b044c1a04805900a20d285fc30d0e1e1cfc36c50bd826e01da85dc3bb21731cb41b750b79276233a85ac7330f3d42ce2e681332163061411150af8a6e056a856c3b507d642ae192906b111917ee38882410bbe182a2fac5f50d8617ea854cc1118e61eb463a50a7830a429626c8568836b06d4851c0e102b5428601c8092a13f1bfc2f8509d8302426e01b809291f7228431387ff8ffe23ea482c905113b247444e44e98e1613a284cc47b006e063c049504f8072413a84bc29f064a217c4928878a12b00e423b809490c3243c4304263847a183a12ec25d0656098a849c2450bb2182a848c08710cf0b3440b892d10cd41e62239078a11f0a9c34e508d881617a4016841c8ffb021c40c87fd113a1072845c5e90cad422640d90879216237a842c64108e1420e31d8470a10304bc078507f8a721b621bac3750366056283ec295014141ee29e8470810f01f404350798082017a050c07f014141de15280b4a0eb0d9c12d507386c6101a838c4e50d7a2344837c9331225229649588a4a0db0c94435906b927621d2834c04701412f7e3018bdea0af0f643999056a0cf2054832c92b1041418e0948340907324ac41c5061907624b4411505f920e23ac40e505d8a9a1b9c3a948f391ea23ca82dc3b306df0c141b750598952139282bc70f0b161f243d05055892e1a82829c711047a0d02828c49b0171413e23b84288d2b1c3c34a8611848a1842826cc6f0c2e2f42825c6151879412611e860aa08f13bc0838522a08b0d1418ac3030629315e384870b18ad2fce1d983b517e5) (ReplayFast.packedGroup 6 0x49d6294814ca4e7149c2ab50638276418a938c8a324df207c042526d902a0212935c8a5113149a623a85ef0ce61bec216526788ea499601a84d32489498e453881701094986452880aa4bf1e4c2ca525d82120434013525b832a226492cd065013d20fe41f8827013d495e2e6856ca4ab0cd412d52539046494644d91e2a49f032c13e9249002e0242926c01b00e5492e063909ca49309f48f3507b892e41ea923c4d3084d49162288426a4871d2c32c52418876445291fc45d012548f6220841aa47704f403c5239819648d291bc27d0121428623b90a0a46b09f484a5233807e41f2918c0cd080a0862917c16f214548b62e38596a4571a8c2cc92298bfa137c21c522788ce0a9405b52258a4e22e2911c5290295488628282228bcf179c459521f880a1aa417f48899112250a90ec03b0859486e25880f2a43305bc82c5217802e09aa90ac6f30bb217ca909c7930fe104a60948932a42320e42948149001e21428ffc603086d47be48688aca3d322241b751c187e647fa8dfc02b010946d6239803b238146be15282fea35b0a841a051a5807e027a8bec27522dd04c615880b68247048c0988340a2370314158849b016d444601f80a0a20711a413550d588e646ba82cc0e101e5412e04380010141411e14a9068928b068c489893b8016027a499c25504ae0d02498c03f102a4194050492d88e6483a495c49b235923ee20588fa8c8b1b24322492580fa44423fec02f0ff9247638990469237120c8f74919890647a203dc48300f5245e20591be8f2b126c3ca479b892e1e6a48ac70b2205244e040911a8837102c20d441f8816107a20cc40b08311076205841c89cb1c2c272490f8e16416238dc7050e35139e38584e68f131c1c3c447858e0e1e123c5c7070f151e1e38387868873103421c414f8102053a0a6c0810299052e040814a886710342194437881a10da47fc613209505260408148814701fc051409d80fe0272052c07f0149027e03f809e886b103421a408580fa0212044c07d0111022e03e808a9197232c8d248f5893646d2465c48321a9225e24b917c9113225c4444859912e216241bc897106d22ce49288b2905b2494416488b924a232a400c88b1001210644588409057222c4154879925a21e2008c92d0021235e47a88d6919b23d4466484391ea210a42bc90f10ad23f6499891281bb24cc06e48f9926624c2440c9331101089e49d822690b724ec42d484592762112475c8eb12891fee48e87fa91cb247447c48a9923a22a2428c92b10a11fde49587f6916f24ac47246bd92361af245ac9190d7922ce48a86bc9163245c35e463991fe18e243dc8fd0c71116e45a845a90f322cc22d4877916e116a428c8b108b50c9643d8324905b21e419247f990ee0c92113c851044d037641680dc80231fe40084801900200423fdc7fb00211fde3fb8010a3e7102c22685e9005a47ca834c48f00fe41a2907c03508513d3e2078f4ea20b1c4488250b58e1e42d2849c7112125098e3888262a3c71134846479d8e1e1e723d2c70f0f491e7e387879e895f10442574427881e109a3d1c70f0f451836388860c8c231c4430846098e221822822c6ed2089412638890488c171c44305460f8e22183a2f0c4130bc110962078424885b103c216442b881e10aa214c40f085113be38984eea2c3126c8f146cd8d9a4582906c7d921d5315e3828c56a09f103c827490b896215a2474c90b11d1099e010826702bd482e44d880ca413173485251dd8a6a4772852c4732149481e062812f239e095c12a9135240e0862154c2a906812436475890ca383103c8e05139893214c42e19138a28f126c8a35207a26a03141f982d90682014c058520582c6480e09e8222a40300d4239840f0996114421351ff880206228fec07f101a208c02e809f022a065410d4189809e47f204bc0cb08f6062413e8096a3df01f48f751f1818e47c28fec051068147ee3178682a3f30c9443c892523ef217c14e51f5892e14c42e18596a3e71074482c9050cad47c623d81890062024a8f5c43d005e47ac25151ef805647ba409c88b102547be8f5807aa22b103c88a51ed8d5a2be28f5c8bd102e02128f4c443094501ee22284a280f301e4009807aa3cf191c153826aa3cb01048b3506f864a1af48378876a3c7015415e80b4a3c30d8c07851df83820d028eec5330db146968d2848b091a40d243ec325112e21f241dc92d10754676324919ca1bb0d0402a82b30171237686e88dca3b7203440bc92d102d476640b892d101a475e01591c2a3ab289c51987af145d237e46f890b113d474e39e87a0a3a30adc1a051cf809a00cc03847958f2a0afc34f51cd85764142322c6cf0c8a183435151cb8b6615628e4c2bb0c8e09aa8e3c64b0db14716323826ca31316fc8c451c384a241e2489c9130d7946b615d86472359211e47a8846a37746ec36c51c189b210b28dfc02f0bd21ff28b8c557222f463445e4903838e45c2031c903125a22f2030c0630002018226bd08b0bd2445a262c4d7098a46c28dec81b109a07ca469c92511a546ee209864908e146e632586490db146de02680bb016946d615d918aa3071e4c8c1512d8a6244b28d9c04d006202ec03a484f9116213a8d8c6450c861b628d7c4d90ae146b6138801d017146ae1b68270a353094470b51a7881e00d42288428a34b)) (q (ReplayFast.packedGroup 6 0x1cde07f81e3023d1cd639a873708e150561e18786a8270afc0dd80b6a82310f4250540f881e11cc238540d8816112c3fe540b8e661f243bc54098e5e4472a03c6e70aa61d4aa02c7270f0d500e373834f062942d63e383d70d1e42d2872c6e10236439438d54018f5a0ee41f353ff8d121e8a9fec3b707cd30e607f811a976330e45da8bb10c262eba61ccc390c42186c6164c399872185c6184581890a127c8858580a7f70edc9fcc7b706a21c6c874d0e907cd4fde8f191f3113a115c45f84a2a7eb122425193ab01414fce31d8670a7e31ccc3d051958a4e46529b9c07f034614bc9b9809ea7df14c424b8470a7db47fc0008084a7d71a9c24d869ca7d3121c25153e78042005c0795359881a4d629f2d3ab20d14f8e13e8039031e16729f0c5a3093d4f7630193dca0ab1e4c82a515581c245529efc04127b647fa9eec6270ffe22b29edd39900f54f660b5939727454e762e5939ca7af151c32a53d5895e18fa9e9c80f233d4d269a490a2a7a30104016840b101a229c45e805d086a128408b85ab03d20214492881926122274375841ca79f03140de8220a79b11bc33753cb82e64f2629b8568a78f11bc2b453c5806e4f0e0c78098a78312fc266863ea77f14f40ba90a2a77b4eec89293a2a77700ac9dcc16b01094ede9d084a0a4bf125c92f53b5a4b2202a9d9c5290aad06d60b781b4a76303140d8821a8c7b19d433787350c794ebe3fd8818a75b12640de80b2a75720ac46253a990a222ea84ec0cb21394e9e45d906523494e960cc809ea74716c42505359a3fe18bc9ac53a19026231206ec0dd0ff14e7e3c98598a7134e2421b539d8ed6159a9cdc49f273322a445f5397a24a02129cac4990b2d4e4e82f8086a72300ac48c938fa24a021a9c6c52910f14e2e0de911aa713185c83c53878e061b625cbc1e7172d21968328864a70b124c0d080a2a70722649c0d06526b54dfe00d8076a6fb14f40ea537b88ee49929bcc4c30db14dde44d841aa6eb18ec34f5373905622e2055c4670156428a9b8c64725794dbe09c80f2a6db1d0c339536b822a03da94cc47d25314d8e05f9362a12f0eec84b536384fa4d8a9b4c81300bd0aa61549367839202ca9b2c01b01ed4d8e1528095016a118c00e826aa67314ec99c53618a7614e49a0535f920e21da9aec87d12514d6e023848f013d4d66454845aa33f00b420d805d0962467a9abc4db21f14d5686c851ca31314c40c79188a2f745ec1ea91b6a6a70a5405148df91be106a997c031265d41f624a907c91bf237c9395351852a41a49a7c825115247fa9a6c4b108354d2e39f83d30f3d4d261e8815ea68f03249a2c28b01294d0e2a0853f268317b42f786d8826302fc098533f90164cf645291fea67749cc97c882b11c54ce63258470a66f06648d25335807211dc999c27d01314cc601c8477265f032413e8094907b22a441e521ba436249298fc5bf0acd07160ca90a2838307040e28933068204d48e7531d8c5e195a97dc04d26394b0601a840f08ea483c21385ed25824c7c93b414182824bea996c6f90be542162989084a657124442842a981660aa405a5329939618845205327857a0afc1a053258a624c8e2df8568a3a30acc8e853218392072c1a042a987aa0aa2939c5a724e54c7e2a08470a63b030c83b531b82f203840af5319901a4c5e40b91bea62b22748f1531381b20522988c19b261f14bc0a4530d80a601541a051df838a477a45ac8cd11694c2e31f8470a61312a427284b921de2342923c03b08ea491a983c529033220fc0a45305826a0622981c22906814c0609c92ff824e0d0282cc13720b142f601990bca5fb05e482c52fb824a0d0297cc4930342027a97bc0e125eb00cc978c4cf25e14bce01992f1826e03ca977c4eb095d4bb6023848f03320594975c09f20ce02123b8c4790ee2136c2b752e98c7641ea957d2af0db14b9e01f805ca5cb00bc2f492e3a5920212970c64720f54b7e2d28554a5b711f496d52dd817a427296dc28501314b6611685e0a58f4b1c83452d7854209aa96ac4930346028a381c0f10e0603ca969c1bd093245da968c0c10936458489a9176a59f0304026913f893644fa966c4cf01e9457e24d915ea59712343018432a593443c20e52c79046205c043463f8c7e18f631e86d8a56f11e495b52c5845a17da961c437051e17f434e52c18c7e18f493b52bfa3ba1b6431f847096ab187c5aa52bd857609c295dc87911cd4ae6207847508e14ade33786730ed61aca95ac54106fa057a959c4932221454e01d9152a56309fc337529d89264a72957c0e3095d4436068825d158503ee21b910d20d103d607d801501e94ab68b791db22cd4aae320827f04d54aa609f82228cbf11d42f685ef084247742b7865f08e14a9e29f86d8a54b06c491752a3a546475a94fd29f01094a8e8ed916ea54300ec8aa529f9032203c02e529d8346027a94dc47d0062031c94cc28501294a5e1b4825aa52b00cc87e529389be146a43dc8b310f54a46060804d03ea06ec0db928f926601c2946c4790ed619aa945c823102e0222944c0cb05164252943c81501151e961e9873f0f4947fe24691fea50b1174234866ea50702cc0298340a503134c216527f8c761a9c3375233892a48ca93ec251089a017c905841aa4f704f4038527981b205328ecd1d9010949de26084d10db1) (q (ReplayFast.packedGroup 6 0x1b749fc55338a5254cc8898088ab1715bc2f184b1083d56263978788a63300ac01f931900bd561ea409125011156162f192e2a587123c96155838eee19c2ac0c961004d51261ea9448a21300cc884534f808e4d3aabfc6f30e4523b64768582aafb08f412d52f180664dfc978557b9232510c45d557982d60222a0ec2bb28394f969f28918a7870a049e155779116220aaa0c489007e0944aa055758eea1b62ab9c34123a20dcc134557186ee0562a0fc177283d55be0ba909aa9634194a5854d989265362432c865059955b60c9847b006e55ae1408098aad3419445d9567889e128aab2c5b10949558e23686a2aac3172c35a527986da49e2aa1c041088a550c03d518988f64622aafc1952a3d557632386a28d071a0c050523b819a48eaaadc04723fd5566231826ea22f445c2ac555788da009aaaac137239d554e9d4849ea42f09f490b40438086067404f53b5a76a0172aa8c1150439553e1e684990f4515862b080f88d0720a44868682aa9b176430448ed91da20ac04f554b84d200840af5549aa420ddc070846f02bd551e2279545891200fc2519543a742017aaa0c44f22cf128c9d09166aa7f111403d93a123c954f6294819902954cfe0208447267e41e2a9dc04d04ae0954a9cd135016142c61fd90b0836706cc10c55378502061c0485183892e460aa9ac177120554ce0b48148aa6302e410180b4aa5f168ca96c485094954ae2518fdf094d54a61ff83fb0d65549e243848520194f4624193d0a79b11849e65525806a10aa43ec305077a21f29c4c02d117a22ec45f889b114a203c9c4841caa47121c252552186ee09b28d0c54106f64682a21c48f288552ae31d847927de474c2385363889251bca5552c3808e419445292c30141485e05f82a5242e02540098017220602d290bc2a508ba118c90b9362aa3f14a40b38148a48b00c423b9244aa3b00b4225841aa36f46dc8bdd17b2891517e017841aa887229483280472886027c26f945e8cbb11e4237865d0add546e0208436aa331d0c32a551784ea021a485c1631215545601591d982d647628a6c0b30442014c02a914caa2741b4a01551182d649be2ac926f11c5543e8898084aa1b1db43365455a8aa0222a85c531273b11e49ce55098692046a25ec103121d04862a686e709790466090831d0231541e3938784aa0b0d2c38d5503805653e29e4c477084d05f60be93c8aa03251440a54ff838e0582a7ec44b007e122440a881920ca203c050809f00be52fc07f83c104620d4c86454fb807210b2a7cc03f09124ede9db805ca9ef04dc291491d923a1462a7ac04108820172a79c021002e03daa78c4a90971230646084a0a9df00fc24491a5104252faa76c2f528d553ae2ea906ea9d30594a1051a1a342057aa73c44b09415396239842ca9c7065482854e1806a10b2a6fc48f2885537622484a2a9b7122425054d983464692a6bc47308492a865508aa3082e2a9aa6acaf315fe105c58654d3832203d2a68c6e10e35533e2b086fb0ef153362c583d90f45532e75f85e91d914f0e23d93c2a9931c141ab80ff1059531e01f93b500bd074e185831103a553162bb9308a98704f4068489390c2224aa60c18509b200ec07c54bf889600b402e54bd805e021aa5dc489014152e6224844f191952de666803f191152d615a82b9068152ce0c5949ea96322ec2514945907241942498944a95f205ca56c8bd094552ae2f494a988921072a53c6a527e552860c294a0a94b1c4c386851ca417482c83c52e3805e4b8a085c10b004d528e28587f48ecf47743b384cd0ad5027601f809ca943133ca4fc76f0ad5527640386bca93715d44875499927223baa4bc2c9046242b2a4ac4890145524e019803701a15246023848f01495236a46948f1c1a10fc70b548f889a111c7f7548d8892110c2278e0aa9171224251546fa256128aa35d46f28d552261288dfca90f186c5c4548590fe24baa41c02f2232106aa40c483094551fe237846728fb1c443878698a8f700fc02f547988de118404c9477802e09baa3ac44f28e700fc9fa527d805a49f23fec40b0ff94fde22593f6a8e317a46965061899e15aa489d061122551bea378bd10c4631a2a37c6250c3e2f22a36c18900ed51ae5d98c2f0c4230f2a34c0150026044aa33c62f090e214292cc03f24b22052a32c4a70cae10ec2f1842aa2bb1e4c8ae546382e250aaa30c2750cb1517e0ca8596a8bb24ec0a4545b82d214a40a45459902e508aa2bc031018e01caa2ad0890aad514e293848510f1514640c8817113a22f420d84a1096216842b54571808e10da2b5c56b08c215c2a27c16504ea0222a16c81720ca50b4042544d805e4ee2a25c07300ea08e483a544980e601d411c8140a68f00c49a354478efa16128a4d149011551161fd82fca887011c21a5441850a50fe320826ea87b17441ff8222a87706bca198189251d50e623e909aa86f44942525435887a4e8aa19c13528630c5c078528f819a4a3aa17c81d1052021ca16c001013d50ae231846106ee50a60af9427804209baa12c0410869508e0b49421805e021291fc031247e46daa0fc0e106ee057a9a3c47d268d507624d91b68ceb0c54869811c8cdb19b423186748c231a2c308541b8472096a47bc83711ed50660808349023620bc41890b7219a139435c8314a82f009c8a5823f0681) (ReplayFast.packedGroup 6 0x1234a12562d890658ae0209388ac531aac24c82b10c764662afcd5f92b65589e24296258a5e2142b11c5290a4e3c92154c499009a030c154414b8a5e066c0a555ff8c820a94136455d8ab2157422a8417094157c632082a52a41578e185830d075952a6188830d02bd4a9e7a092a582d23bca821c5ab0b6a410a896c43d0945352621e94809a77174410e4ccb836245dc23392a48ff706543bd858483670a0c3fd81b31995346629b941e838b05dc0e241b3836634ea481c541254d06ce68c89030bc600bc0d984790eee062c8968d492bfd369e02680c1252935262428d48836734646d381b29a33578c4818d3b0bc600bcaf894a9089200bc04281630bc61ddc23c841d113a22fc25385a10ada14c467281650946121468c55f18bc61ddc23c802f02fe14dcaeb856d0962168420f889d117e129c21e8d32abc7240c69d85e3005e578ca54c819113a52a2af1cd43289a3412a96c1c7215d50c62d5952c92072a7c481512b883633ce89584a6920733cc4814da782e206c4689c641286133ce67981b39a8606cc6724cf3830606c4af1490392062a7e23c95f092072a7c6cf8d13036651340b58cf3103605dc84389031b4e169c29385590e86507c676c46119c711bc3394a9f9a8606cc54f8ce3289a205c45e943519d92a7e18281770c820ddca9095a701522a7c0b58d04ac4322f4a97561fa86e0212b0ec499037a02dab0dc499017158660708160a7d711742348672a5071b0436785f685f744d4941410d8562126c31d93eb228e1a7c17d82fd016e04341ec836120a512fe25f856eac2f1c4c0878340ac2b1904962826eac2711e43bb818b2259584637c85f6ac1f00bc48c843d2bf1583620e912b27c1582e3a1866cac13030c05a4129819a04a2a9dc0c12a75525e1a694968ceb0d2433a537389264dca983c167260d484604092108d2f43cc34b55a18dde5682acfc6e52b3d412e244904aa18f0784863553382d254caa1ac483286943961ab90e498730d2461c53fb8dba4fea9efc44f27bd54f60b3953ca91f113ca475433806650caa50c5cf2941581e1b4941aa7d70ac49f54227860e089aae9c2832ba556461dc95908ae3123c2b85589877e5622a59c5cf296548fe05d923ea8130efca0454138936504a977c53925dd04c624d8130920b241420e53c588f64f129e4c039279153ee23b94faa5b3192496c560588d219c2b01c5a10ad91fee01787fb050619043bb84790ce6178c69d84892bfd580621f841cabff1124afed5f90945560e23c9582abf710fc8ff55f9a25610723fdc7fb1a8557de0b181c4abeb05e497b55f387920b02af8c6410eee19caaf7c48926c557b6224841d22564fa2ab8c6410ce151be22493e88cf719ec2c2543186ee509c0ac510ba21616129d7c817117a55920d7c0e106ea0fec0b7941f06ee09ec23795a704de0e9413681af003a005c18b9416a2271694a234d0f82d2579a643c1392861320e38085f08ff706cc6728d3b19061fec2248c872842205c45e95af1a1d321e0b58d0e99071224017840b00fe0c241838047087a1fdc9d788991176106c2a784a08ff71fec69d8489005e57a4258844918fb51bc20d47fb9a76321c0d98c830ff631f2643c489005e102c03f8309060e00fc3fb93af113222ec8894c839a761224017840b00fe0c241838c870fee4ebc44c88bb02d6320c889d51d0a9e539a3fdcd3b005e321c0b780e10912102c03f8309060e1fec412809f032a55c20d9c1692846444caf3412980664a54097816f025247040d9505980664162af5c2a72a41321e01f8c86abd300cc0979218abcf0c241829274a75f0c24183802f275e5082467c8cf0d3157960919430abc70384ab855e18b8615a2aefc5af094957760c183ae9217517c4859420abb7102c49248018912102c03f8309060e00fc225802d09462004462459d80721672857c179215d52fe02094beabb3120c222951aa63f14c498f55d78a6e05fc2b7437582e20dd2094d5d700e604a403a55d780a2013c831893300f1575613d8373054609a2ae9c64106e609b29a8c04726a14bc609b92f0aba309d4ae7d565224a55e287ec04d018243f2ae6c60311f5572e3018b1ca2f7180c6324093809a00c4049923f08ba45eaae4c6a10b0947f601f91fcab8f039c013455f8abe11c29f0c48527c156ce24295b2ab8b00fc97c55c38a4e1562ae0c809125e1d4a8cbc411232d56fe13a8916a6d31134128936923c5467e0ba80e1233d4db62ac862d26d956f60ba8902a3b700ac8eb91db2a2d56ee206852709162142adcc58b0f414a062239358a41300ec94041b58a7a06d20b9c53702e64822460c557090a421c46055b78c8209aa9d3c489274e4e8a0bec47b02f956d6139826aab6716ac25055b18072132c9e448ed8342124c2d3852711d956be24493a2ab5b124c04f5369a6d2228a995c5272655135e20584d6ab57110c8ff55a9888e47fa444c04d0186451a350c3bf0e5e0dbc44487868d371a84234869aab4f03840ac46978f46432c1e683aa8d271a4c34b8470ab4b1cb43a955a38aee12f2ad0c54f29e1567e3298750ab3b0d5ca6850c781fe0d3c86393fcab37040408d55998dd20c52a82c6e32a09565e49c9404ab2b1cb488e559387ae1e8aac8c7ad2b1f1c9c3c4528f837206fc9475259a4b246fa341c4950d0556369d592d4a7f3)))) (q (q (ReplayFast.packedGroup 6 0x45a477d56bf82ae09c2a87c1652a1e5abab5ec2752d1b17a421f87fc83e70f840f94093ad1a024c01795171032227470485e9083a5aee21f8fa8a73f17149cf56b3887e4052296c6370a5a2142b58c2450c1d5abe0b29310a8d313b4a34568d9f7238262248e08acf71be42fc538f8f1252642dc486790ce545a785d38f29013826785967b1c11538e0b292e49c133824a718df09c133824b468fdaacf7024cadf967aad2b062c2b5567b9e1637f4b468faeaceb0d641a04f0bacea3c2c06096af259e3c2ab3ac0931e164b3cb3d802f094622f444d841d1f5e03043579675163a098c8e74f0b81265ac47858feb1f194bde01793629fd700bcb4a4f0b80fa3d4c7ed848323d6058c0b2816b1e164bdc7f556b1812656fc7d780932d6659ecb58807d23d63c047a2816b06ee4c6c7e056b3ad663ebab5bc5b5094d5aceb59809309060aec32396b6ad730c341879172ad6f00bc78096b72d6b5ad404356b784e65482b5ad12529b95ace0498faf2d63120c03e91eb02ca3d12b53c31701e945a63178491236d024e8b4803701265a9c8b456ab893206f405c5169a2d2398a905c02d23c60944905551d896254728b4c0932d5645a2b57c4150d5e5ab62f485f5162d5aae01b96a6ad531c4c3878598aa6f00c4a9b56a7817a54dab40c5af094d59f646c8837023559c60c280f2a2d345a47349693090639828a1c499228545a68b48dcaab7b226c20c43af875e09941d4557383060fe418b822324a3141407a51699cd217a420a85f50126030496796809847018c32d48118e1a1482049c09318464944ab98f8f10223cfa46fc0df004d20466fb95bd1f6e350469e802d2ada3ed42d388df101a204444d884d083612c40bd91691df604540cd967c91bf169c6a08d3d005a05ec77d819b02ce59c446f8115096245a2b38c16700ba07bc0059671109556f679f96a72b7a3beab53cdf71f7246247da8167082a063412e85f50bd209445a856a58c5e123442856a38c5e123443c5071896a12cc838530386e64c0aab9d2511cc54e261e687a28987130cab952519846024c9289388ad4322f4899569f851e1a6aa71d69309063e32928d4e324a25a3479e562d81c20742ab9c0e325dd4946a71956d24a201ec8998faaa4a3538cab692512c5a44cc7e05169806e0a040c6809901ea03cc8b483170042037cab948f589360aec47a87fb01715a768e8826aac5b58b47d7569b89d6497aa71d4e31bc959de0409676a9c7102c6fe969b117a55b46fc94e31bfe121cb2a817b1bb5538e41d82bb0c8e0a040bd826b04da538c6ed569b8946120c6fa54e382ce0db400e94e3244522d625488b529e119663178658ad3311ec0c7856ead2f00b4b4ac48326c54e267348c231b964e24b488e6aa713308c0498dcb01ae126c15d80b51cc200f49c45693805a4d8ab48c02d090e4d8ab47c4a920dd494692888bcad1b120c020968aac4f0204b13538980f6120c9c4568ba71201ea9b5c1ef01b24daab42c2812ce559e6237941eaabb126c387871105765572611d6792d0a308ab44c77b0d45053e01080d9029d308e6118e62acf3308c74890130176507481c86af0c0659e4aaa56778a52519a611cc232d0a59dab43c9070cb55a1620a85f50bd202ec58b941d0d5d5a0e188830b01ed5a063578b16acff0014a8f5677acee308ab3ec16703dd59ee2438483204959de7d7941d2ced59e61318b1cacef1abc05d84152aaa098c58e85f5162e59d63019164ace7063404856719076547a611cc231cd10496019812501be03cab37c04d239959b609a831729a559ae0008434acd305dc0af5667820a0d02611c09318463984241891905764d8c45d8e6b00024cf2611c0931ca217a420a85f5009a3984241891926c622f445d80011136229421a8437083257ec26f85fd096239ac24d8647016a1a7435186b50f9a1f4c3c98e670b56308c035851caccb049406f8112acc702d423284690932009c13880b102af04240ab50e3a1c65412b26c5910fdd024e0498d8d889210fc6c65175889259320a7d175029d596e294965a8127024cb30c4492cbf10fc6c4565d8b3e13f42cd565b82ce155ab2cc3e10b5a07c2b2bc033026e03840bb80f2acab0204294956528f3519c45d5211aaca484445d40e581ca05828c9c19b0a5e160a0bdc28106ee05eca15947923260262b12c8810ff15866070817501e546de0409624a36714f4b0c415186ee0eaa049c43b236e119424c84492c9a593c05d80312366024c026807306ce512c12d80b106760cd411481d102a2009a8dbc4492c9e11248db565386ee0742b28d4f304d546de21d91b71cc5055e1e8815703a1593e21f844d1c2d593621f8e80a36f013405d8031236d4c6e29b931aac130134b045089805e05a4b25908901154d9e0299366ac9714a40b48558ac931c3c38981bd0b3d591e2298958ac8b0fec1d7564388c211bc338465d88f219b432e8672a21f022c887841aac83031415681bb0161473e09791cea8270b74a9d4e1b8906121470d410d818a0ac4b0e94130c76126c353869f021a0bf436984050f4158fe017963da71e128a958c641256158ee24384831ed558e62c585910a39072602981c909da037c09381129f0b168c2d78f84ac6f0a24ac152bf88f24afab1ac16b24e558ce23c866b08de159ab02c45d2c0958c6243849eac5f) (ReplayFast.packedGroup 6 0xa7c0268c6d016206dcb0484692c8222243fe83e9018a473a1f4c24b1266356c7048d3885ff06c40b0429f81162fac14f96dd018a0ac420a845322c219dc04d81d9058619342fa85e917ba2fd41f483fb05fe302412f835b06d20ed41a18bfd18620fac37190ce87d30b0c17382eb175e224c604429f882a022c63684530a562fac04d81d9058619342fa85e91f9e2fd42028c09076a224c5d78263185a08d414f885b111a0fa2449c3b504620d3414f889307d514ae295802f09ad1ff6186830f04e1135e31784d68a5714ac636808b018a58740178fb11f92122c9b18fba8a57022c0628c6d2c3a232c5f58273082a114c317864d005e01f420585f50bd21074b5d8c2f114222643568907121a1ffc995852d10a210143fe96d30a560bdc12588fb1c1218ac2ff8d330dba5702636c2a501152fae3d3808b018a193420a8e1b281a336c21d96c1009a4b4c44496410d5a17d42f487a317d631b4b59965f24761df412a825705aa36aca9c4cdba81a386c04596c11112336ab60ce1b281a5b1266dc02f19b5503604582732d820fec13987a70116031432686ad054a0bf270dc449011600bcb738e1b25a62224465963c9c375b9c04580c5005e5bac158961d1c3617a4a0656eb8c9a10542fa87a70d5a17a4b74c453185d5b9e3d3808b0c9a09ccb7388890d5a511606282a528895b9e13987a701160314326841508a65b9c57c4e1b9c3658f2b73d6c10d594f3e062961d055a171c0de96a9275a015424c812305f610049e756bb9f5a3edc6fd96bb049654fa8cac8db23295b9606296e3854a5872b70c5a9093d5b7613996c1a2be00748f356bb818a0fec15282f6a7274e4c32d4d039a02340c1a0564589262142045d6452d76022ab43c27b23cd5916224808aa8f35a1c40e543b803a005c03953d7871609ba858c5cd027a033485853b5830a41823fec62f0ca906be01f93b48117022c0d787fca35b1c3c34d41af835e245a87cc5270aa906be87c94a30bd2193420a85f512c60fec017841d1146207c6a081af1df6508c8598fb4a1f300bca5185e9083a228c409881f03060fec139864d019a350469e8df725664b9c77d811528463ed48d682e30d5a191c8f3826d0042005c11683790e0643e407951ad8b9a46b2959d41f08d606ba3fec7fd1d85333e18b83408ffb00bc32684152996107444e88bf0ffa09cc9f48ecb23ce333c01080172ce23b1292dd47927d148162d094daa4071224a4593ab014547ee13d82f699bf507c6ed4cdd827a24160c182228117022c2a5c4492d7504ee386870f0fe5022e2a580cd005e01f4205813b0d52022c66e8273294617a47dd841d0c5e1254450889910a2241c32a8743120a3ed499585291f6e06d477d49058b9e42c40c589052965337601794a319b717a4b60408b82761aa42a580cd0c9a00bc03e84150816532c20e88a11132227448388bf011609cc7658ec30c5e4f5cb1886551d8a16843a190b1031615ac482c0ef2c89022e017864d082a532c20e889d117e228c40f813b0d52152c0668405120a022c22b862f02c63bac24f85a12405087e244963c8277152c0668405005e04ec48b827306020bf4125828f294617a420e82a711423eec483890d0ffe18bc24a91fb0caa18ac3bd87430e2a1fb209dc54b019a1014326802f082a532c20e88a1113a241c3ff88bf027609cc18082fd1d86092c1538ecb2c621684b70413b805e193420a94cb083a228c40f854b019a101404581630276336466d92050b9e3b940b48ea9025e00cc0708375287648c209dc02f0c9a1054a65841d1146207c0458163113a22fc45089070bea152c066840509ae196c61784570e86127c2d085510446087cb7187f100de04ecb6e83d919ba0bfa2a5ccdf2dca593c2f492b30d5237dc017841d1146207c4508907113201f4205803f22de4b8c1398fbb24b618bc24a8fb510a2152c32a52b39bee00bc2f4841d1146204c40f889920ca101401f916f00be09cc12591ad05f2172414792b31f6d4e4e0179392adc75b8c11151ad8bd200bc20e88a310262264832803f00ba4b9402f811502c6092c10e91ad05f15b76b6e856aadcb337c76156e3820a087ab70c62f0c56195438a87430fe95b7e31791f2adbb143c3fa4cdf805e57bc66f54a3805e57ba66fc64d005e105422494cb083a227445f8cdf0c9a1054a6585f50892101435496dd0b9e30bca59876f29455b763268415299611243fe8ec504e6333a9ebc62f2c624f5ca3356db92060582b6ccefb243705a498c4ccf8306333c666840b23ce0a9c3238021002e08a413695eb06e63a9409181692435496e2e784051f76062c3b794b32c8a125425880ef0836496c10e537789624dda8d6c195051e027266fd3e91d95242e40b889b1215337666e8cdf23595b5e0b591caadab05940cd9658a3971d2c8e5536bad5e066c9b5510f805e159c2b684b102c6443ab69c7070e1219fab68c53702fe15b28e3c271233a471ab67d125237d5b36243963cab87169cae1426184720982b65c1910ad55b2668c8f00ac030644a4f4e098bd23822ae6c02f0bd25802704c02f087e5732049ce0901263e3a837c3b320dd422e317908aac5b037cb1650618b9a4182b63c1330b9a06142b5821d072a03d2b38c133099e59c2b62d64f122d46de24591b6ad87094499f56c1920a18bc7dd51699f76)) (q (ReplayFast.packedGroup 6 0x599427c82208383013406181c12bff114488441c1809a030c15280b10066598c11481c125f612640339109087659ccaff8fa1081a3e8c3178f3b2dee3bdaaffc1372bfd59ce0338f9c8383030c0e05413a4023eaa472c5b509490ab601a84510559237e9008e64911b110c243963d0002189ea40939923fd0ab60a0807280cf485c03342a9850e59ca033c88900ce39ac15480c3239e105415685f51112098c0338e69195e32ac73094130c0617a463242a980ce398c44682570496237c0339707195e32ac7308e510552180c2f48e670c4e56cc47288beae0f0ab40338e68adf3112421f9012a6cf12649b355ff80664bec13f95ff2df25842b82c6cb0bed584615292aa85ab104c22f846d0ce2584433742ada5f61054026888d04aa5c1415682d4ae0b105409b803304fe4aacaff96f9804208b4b7d96f927d55bde8db88bb2b65237e033917485ab00cc232914b04ae0b5416e88deaaeb071c7215103a73a39b26a9c16b254d019e033804d0186473c01991032dee0fdc97d82a508ca452c6a9953aa3f70a948fd5103aaea030c033812f00660a240c196c50a0a03cc0109102ae07064497a4d1f9a3a347c1a056d18eee11e4b68465d805e205c44d8085083a106c0b1865cae0305940b58f22a64b11e499256d1abae1414b6848df88ca4a14b0286f90bee1b2c2ee88df068102be23380af02c1386e70d9434adff243433f56fd820a0742033d5752dee0fdc20a804d01864bec152848108ba11a424c80b100ce09cc881826d0042005c11696ff00de5becb8095212dfa01f47dc8faf18da3c02b80c2a504e609b41fb96fd1e895bfe139826d07a201c4082952103a1019e97d8469054a0134061845d090255d4b7b83f7082a2234033806f2cc6008411696fb2c7e3ee413f95ff2dfb5be433956fb8bee1c0437f94f2adf30e2c1c780f0a2074bec1529102ada31ddcb6856f7887655d602680c322111d8e3b19574a08716c482156f58b6640aab79c27b04d53786a1b8086898f131c07180f29bb337640b581651bc130f661e8c370c362eca8d1c47923455bc60c1877720c15b269be815ea88f0e7407b485387ee214c7648fb9005e087a989c5fd17d524ee0cc893b2a3d35466f7816b1c5505160a280109a9b133cb00485387ee5bc4429802f08163d146a68085124a205c25888bd1f72433ca6d8fc10b4216d4b008fcc9a9b0fdc4298f4502d60594b648fc090a75bc41fb840b03060fec4298033019a04bc10c81951a9a35449898925255f12c4af48f009aa300bc1fb8d4d07f603340c1812f043206540b48d511b5e4acc7934d51a88e4d6c7d74d4d819a0fec8598fc090a75bc41fb8dfd07ee0b0c7dc8d4d10a609da6a6cd511a9a00fc01784890946551445d88bf04a64194407809f255e03fc97356f187ee3b22b05d4632c1619bab77c2250fed5bb620e841b0cbb178c258865cadd7120ca0856e7a82e090c1a0558588f219b4b2195850ad9552e1bb954aac171904b0556dd82d22512b69c28922d1597e1a9803f2222027c118965ea55f00fc888809f04620f0443a477188f21dc42b7875f255d578629881852bc15b160c183fb04455b060cd8ea8ad7711bc2b7569f890e3bbab3ac2e705ba09aab2fc0ff07824322b0ac22904e156160b19584ac170ddc33887732c295826070960382de03c29c3c22d020a4e1aa9cc1992a3d538e1c580f8a62714a40b4840b2846249440a84b110724c4c07954738a7a507aa23c82320ca226c45d841b0a9e536a679ccf308391576b05855ca81b05940b58de31a3238aa895c77708f24c148b4846f0962580c89553058eee11e43394ded82d23c9a6eccdd91bd94b968329110a4db190407a838b27ce09ba8c5c4950a5e068ca2351698eee19728b0c1a126b5423e0198075260a01e2704c5fd2d3d0aae1559160922f05dc85143f787ee245a446c0c32aa914ae24c81c701650fde1fb852b009a030c444827301164bec152848108d21264058952104d609b400b837303a20414038824b1c1200bc9b1888c9c133cf47048f4698db05948f54beb8c8e423a295cbeb25ca059401785e9083a228c40f944d113a22fc295948b18d92fae0458beb1e7d45861578340a19f56bc70dd1252899337e13d889299b70c2cb3a48fb854e45ca295c16502d63a9468c8ec487ef022c1fb852b1bd600bc2f4841d1146207c972944d02ca23ea295d1e31146207c1fb92e50a564eec0b28c6d9f6a346477d452b81163cfa1fbc3f7122e09cc045802f0816379429592e50c8e0594af58dda985b171492f43f787ee245a5fec79317eb0a9c8c543f797ea2ff45f5827311260fdc6168c31a3ce007482843f797fa2fac139802f185a191c8f3955d0ffa08a42f4841d25c657e444e816502d622fc77f8efd2d6e4c8478283f70d521dbc2e09212985b00bc2f4841d25c622740b288bf27d23c0a5fecbeb04e600bc44995ef29c63a925fac28f28e60a94326802f082a532c15395ed1d952fae04585e917bb583c79e48fb9bbe346471048a182ca3bea446c273005e102c7db888d1127507c2379520911b3bec8b4816524d9216e49c87888a5701f46ff862f090e128c45e881710f20214292816519bd06de24488bd117622fc40b9065101e46fc8d281db25cd022e04581b70876369c0db83e98892593a14fc44d087e387a0dbc08b018a) (q (ReplayFast.packedGroup 6 0x448c2da85ab198632f444b8cc1196618bc9f4843d0876503465851b399fe34928c8d065107224ea860c195061a0c446508ca30342058429e8cbc9b7b0cbc199830d062205649be94a89b7310ec9234d81a7022052686d2f9032a3432663c5b1005a331cad794f9006e22f408a889b2a3a5a0a686c30d062233e48c88db899ff0c3c186827f287d3216147917283a734940e98c85242e3292642c067190a3604686844b061e0fdc67f4d81a42e019c642830b062232940158d81002600f4688844509a636f4b414d81881e451267fd6111a39074e69281d326d633fc6c0844f2a953606aa58d81081e00ec8a5803d1b8a0c3c44692911981371601d830b062200ac26980f71b7b03e408a8163253d3606207803b229600f41868cb31b2600ac8d98cef02ca46fc40c880f00ba04546bcc4d32d05340e33687430ab133fe9b581d31a4a019c1868d03263633fc6468d79196233ac2988165237e205440b88a5117a35b40338c8d111a120c0208445086a360425084df0b4216d492f8d8499ff0c34681931b00ce33fc65e8c7b196622342418cc12d2e32fcb8596291152330c45f85b5282133fe03385451b8a36f467f4dc5acd243041fb4cff9b2a326467f843d02ca4c5c9e84dbd861e5842681ccab00ce340c6468d772776205c45e8067297244ca681d48f00ce3224187830d0896340c70d93bd090e535c6cb4d0388960c346dc8dbd236633e40b291bf102e22f468196292d6e3712a47c06700c6523c6bb8c952cd232e2a47c067061a16c4a478c8d1af232c46c093bb236605ac40d8ceb210e14a4b2591cb0e863614a96c6a907fa1e4c2e287f0a91f0c3c18696ff00ce52e41fb536ba42e34920e9cd25065e0ccc2b9948f03a24dac0e980bf02624264681cdc1111a363a0e9d36b065e0ccc2b981d10b5612140e98d032a954a4618694d69a070c3c186970102ca4a448df41d399f2019c63f8ca306620cbc19383332a5a340c158849b017233bc00984450942074c45e8163262d54b618780632c2233fa9b5c067242e4dac90b8067061e0c34446952d111a1214187830d088a4ef4b7f536b8b5612141858c8f196633bc9de816b237e112c40a881b1ada20e4426803b09a64daab85ccb3197e2234aec8cc10bfa5c26158849b0c761a9c34e570199662234b7fd4d71981593e0bb80f8aa97019c187830d191e2234a96cc9b29af0ac48b9548f9a4a0c3caa5533d89a63c6294ac04d2211417e01b818f03a522260bf88889e3300cc09b96829bbb1ba4ad24dd986360dba437c86f0629222629b94a880c73544b2788891cc2121c0338dd91e32018c70c816b2aca22f445d9535102e3774a6b808480c7121c88a85310876128c031933c9e33376424393af252a113c25188bd102e46fca9a81651e31382e82f931c9bb3019c6ec8487275e59a47f8952d1e1a05948df8817117a523c2514889ac9e35447308067111237d26eccdd91c15222624393af11123eac94ac4870c5e445426c91b508e610ec2f184a3117a205c89191bf0caa05943a195d71df12226b34802b090e4ebc7f98ff128624a5445e8f0d102e021c1398888a423059c90856f780120034a33566988960fdab27cd511f5157c642481eeaa3303841bd9668a75f4ebc9dd540d88e6132ca06931ea9af001cb3b540daa32535a9f6c7630acd47fe40488c7097544ae38086d89c1f40c42d390369bb311241fb444d889a0fda0e0c2a504f607026a8c88d00ce37949ef888d1e7d228601596cc911b485c450888d08865bda640c81f0111223670788a100ce5bfc89593ed1902223413993e9117a22ec40b88a523fe00040428d512be23762640d3ed0076103c9f488bd1176205c45291ff007a00048a5808502ca503468c8c810cbd4fb603e840d27d222f445d881722465a8c4528525267a37e40b593eca67b18bc26c91b508e6178c32a8743211706442b74e0f80ce383c221964e9c1f422c45080672dfe44ac99e8e0f27d205ac45e88bb102e22949f6533d9c3637e2895c0671b95422e45080672dfe37cc221848d1b9601f444683f7005e09cc6fe960f23d6178c0b1912a89af135c8458001267a2402b7fd6f71143485c4505673854a337a450d3df114159060b28f10915b5bfc45648a19cc62284152827b11265c04b3948a19a325904015881511420212b39c02b2ce60212af1c1910eee578c32fc475081e06443bb911509b246d432f970788ce15ba97fc27b2de609b4010801704520dcc07c80f3062e4bfab7dc22d2df55bde0338df6ac9f593c2238e0cac67071c05c53958a7a071c9ca53c18b961dac23c9633278219aaa8cc5e32a3159ce40a9641914a56a602095a8aa970a9413d837704d14d1632092b8a10b1264842518f86ee54841348469231d4bee23e9344a367071c8d9528181c259a2935c52902ce472a87ec041091a4a0257bc0412bf649ac8f14889854a070629b817f2a95019e0e080671112356a061c03508a243f2033c1c11a724bec03380c30382110c301871108a22bda97dcd410381019e0e080671a610706061804d2bfe0702903d2011f8507060e0806711123e920e0c1c1009a00cc8a5846525f544262078035229507069038067009a030c0e0910908a23e6aa9dc37926814a560b280852523205c45e9430a40f00cc02680c32c8204bc94a91cf240e24cca9d929105b2) (ReplayFast.packedGroup 6 0x4862b94c02f25d95c9e07081750a7a06540ad52378196060401b9236ae4b011c3c9849701f71a7c34c828f0bfa03ea954c49300fe4194428800d25f1100e20192a8ad4b1034b52515d892e4572a32d455103a205c2588907117a5192b91c02f087a3c2ab90c1750121538e45e94e311755c7e0cc8b40ae3b02fc04953a189464e84973571b902e22f4b8cc44f29155c5e2449692ae2b205c45e946ea76f120c22293b6a6bf18bc9af931cae271a6446791d2a8c318bca305711ae2222629a9c49526a55c4645295faac571104b1555eb84f657aab87c03508a201cab86c48926c600049fa570b84ea3eba926c01524995c060978183043147beaad91ef2dff180c317848d0d015ae61cb838304dd5a5e34783d70f3d5a5613a8fc0982742a4b258c12ad170f54160564b8f62592a609c7a91825592e3db8c76ac370f54b0b560384ea3e2a938c02f24e2107aad6c5e91cd1219643280a0aacb0b74a0d533b80be597c97345698a6e05e42b448e3ac6a05ac99d88e30002207c9dc5519850216722a0c5412a311dc68ee8770a87300d426c94392bad552e05f90a0a0c342cc0c28d93072a41829e0c13324314c8e26593c10bde17b48ee939ca43f0314158921ea41f14c426593228c9300d490784270dfe1922aa1c4970d461a743c986b4aa57024c068551d806e4b6aa7cc03703024b6aa71c83b20ca24ea295c04d0a55523e017840b00fa14a4a4754d789b25782a47c851102a44caa40c6410c9319242f9509b831a426a5fec49717f9484e2e49212898b13149c0524384ea55e440e881b120e421c92184592dad51460b491bea8830134b0d45df8482177c306543f83324d6aa1cc19101c2538c98d542d8302031c85054118fca43faa06c34906294f6e5c78b8b0f5e2dfa9e8c04109064f26225968aa703103c23993eea5bb1cbc1b7515988f21daca53514583020352899c169010944262228483277907ce2d981f2a18300fcad6508180ae35c2825d3db2bb137162218d349b2b333402b81d301160c3c1868d2d1b2a4fd4147827b04d1365601e9109296d364e0c281332599052641d8148993300cc64c4d7d806e06046bc4c9986160c44097960283a732640e98d2c9af30c2c18890f49a9f12248884d1d8066420265cc497233124963bb969483a724946a78c89089600b40e98cab1a1a58f410f848719723332688c47d25b933862438d969993061ca1c49258066249265fc63b08f24fba65ec12f2d0524966a781d300ae04bcb4184b106220c2c0788163081659844928caa994b019c0494c998076015c0998d7896cb02240b1908090530a3cb5c40a78c46087a02bc0570586341c414809316ca35f420791451a0e2d9441480570586024c6be92951932029c01e8d95088a37125b2c0570586341c414809316ca4a546964b6580ae029c13a82c31a0e20a4049830b06222d9445e8817011245bc0438163191a00a426980f896cb015c16180a704ea341c4148093194a129ca4084a32a5616842428b651a22323c6c9913322b2363c3a185310996159a65cc8891aad329648c844f191d2d9602b82c31a0e20a404994b9290235b2053c0a719552226187830d26e120a66668829051e015c187830d16c920a668380a700ae0b0c59a8273111232fc68e882919c122264448cc927ca3442650c8bd1176205c832904a9113015c1618b3504e622246668829891220a482580a3103a205c43488bd059e07942524829904620a4832881710d222ec04482cf03d61292444c0a7065e0ccc6528ca1091243040519065117655942528cb9111232f2860cca103324302444c889039945fe24d917f20a146ce30686a2a2ff45fc05b505f805e4b8c043816328a134361398cc69a0f0a0c663c30f061a50fa5b2c29522e6355a053c28100ae0b0c59a81d300ae0b0c05380931a59029e02b82c3198e0a04053804d166b0cc4197830f061a09a4137864705812ca6128954283bf077c0f181db16c9077e59a81df1651029e663830f061a425413480a701a9074e187830d2881015e69281d31a0e46cc02b4cc7881e00e48a5405780ae3332651c02b089e58f202bc0571a69155e833942080af12242ab8ca303320cbc1998143039a020c02392ed19820014014930700ae34b49008d4480af0cc419980cf00ae331a673c8bd285a22ea663c94d2295330621e88529947339c0bb8dbc8aaf155c651905f1982331c67cc0471a69331e2449065013e0654673830d06220584230932e9983417c8328cc10aae12246638c95007e34348d24cc78aae328c6608cf902ea155c6518331066631fc6638ceb26fb103c01c80572295464626993c899f336f467c8c7f266a33ac663c44b198d417e6608ca30aae22ec82f91911b7a33e463f844f2b5d46469be817519f1417e45d8cc11946155c82f81751b79417e67c8cef286a4dec6754cc1a0be328a659c47b265d328e2ab830d1946430498d848919724dac6594557891233042ab8cb923224c5e24493168aaf155c154c0c900620aa29bec4892ac9155e0cc8489006e4df464a85b102ce14a48c8884911b607bc2ab811509625a0a9bec199091255a48d2536ba0ca4c5e45d95649983417c660529f84fa4f12660c32f0666050c0e68cbf033223ec660929f19674d6c659529fa0ca32f4948c8bb2a4523ee187830d11f532f683288bb1046))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec4a358b5f27fe117c2358c6e957b336c3888bb095772a941f682f120a623fa552d75d080d1d461c9839501de15aa2cdc0d300ca02e211bc137046e2f3c1ca839119da0e4c1bf8751042a08440ff83ef07fe05742cd8cdb0e1a1c4c5588cfd1b922a945554751872a0e44336839301de53dc55e8abb15460bd43a84abb846e2f3c1ca83910cda0dfc1ae8ae715762e12573c66d0fd233b49f58aec957b2af4077839129ee08dc5e7839519da4fac33687e915ce2bb61e58ac095cf0e541c885130a2a08dc3368cdb16fa1b2c6224abd86fe0e541c88ced250203bca7b975f046e2f3c9f58393157a336c3898d1719f632ec8b581652ec62cfc6dd4ac5957a101a560d72d0ba52af61e495d2846f0e541c882370cda0dfc55dc2e12ecd2aceb208f58846f08dc10881370ea35d7c06b4237846e0e541c8977927d619b41c9837f06ba46f409b80ef22d203b407387512d762a6e02a8ce28ea319b419a8b850c9a2a8cbb28a9b159a2b145658ac715822abc37087b5077a051c3a84aa395fe2a8a552cab31576051c55287b515592aee57787b515cd2ace55987b515792aae5558aed028e2aea671c335067a338a796cf791d2e0594796577988be11b43394ce3a82e02d255fc4750859166e9f58abf19c6166a11bc391047208dc1bf8268ac7f112cb1f4b85842a1fa42034b7d85e209725bacb8516ea15345be570788be585a9c7c7270af20f149c74371877a0dc2ab1c579078a563a90ec35d04b526864d0802698d326640134b8380d62e0a62dc4652ac52e0e10880d696ab11d490e4b51927256225a5cb4b16a2188c5aa4b51970618945a84c4b95a62b7c30f8ada964f2c6c593861f15f531163068bb096972d2c5b548ff91fe31a25dcc45d2e0d2c4e589854f0aa2312a589cc450aa6316a585d66301312bfe0b18aff16252c1e5dc855317892afe22e84610b352ac65838b0b157e15d45584b0b8aee15e4585576383fe0f2c0e856c98792090c66d56bb83fe2deab31c46304d946f63f290d896e3194c5564b6988c65aea25ec57f09792c1e58a8b070afe2aca5b3cb6716e215345b44c6f88e2104c6374c3d8b6646f25e6c40f0be12f1e5e38c3d0c3218945e653d58ce2590c9ea4b7b87962dea436c427222a1174230886c98df12bc3a086d898cf103c61bc6610be12f3e38783cd19b52f2e1e48711048a336a5e3cc3d18de18745e84b7ba09a073247fc8ff2b8e30da5b7cb7b15112d2e5a5862116dd2ec65d88bc70c2a188c30f8bce978f2f1c30c861d17952f1e5e3862518cd31a66178c650c3231a2ae3c61f18dd4136b64815896bf09045af4b8188da00941384b7b8c42275a5bcd763209a31a25afc2472b8d2d6e11480552cc52bfe2a9855115fd2d065a08bcd0c2a2eca5a0c6170c4630da59fcb3f16822de42bf8b80968315e42bb8b7a967f2d0459f857516912a8e5898aa50a9a2a8a589caad160a153c5894b5996b62d7c2a68b58ab8f03b4ae356178476585ab45c23901525a2a42ec88110b95dde22189192732537abbac1692ea55dce09e845100f157c60cc89452be106de01581b6ab57011cad55747ae8e5cd2b9fc76b276959f602384432e7e56aa92fc48f29be5c9426f846f24bd4ede241802d08820104b7593b7117a22ec45f889b114a203c20d942500be12cc08083532cfa1392964c02d259245ba07dc047091e03ea8ded3bb02d646f2bb8c01724914c5e2448199013e419498b576f806202ec04a576d83424d4abb5d0cb0d3521de43b955310a2241c44c86550a9a1062bb4c2a72389585e11b8026aa171cec3ce54f7832245a2a34c4790a621daca85856d0962058caed51c189a653da841c2390581382e21e83f69267126c84142578ed615aa12ace0b0111088609e923b04ae095411081bf0372585c4088932844348ec09e80cd2d5208848e083f300e651a449953c788c64f1a084d0cb07b2073c0ea91d30212057abb3c64104d95d967c882511bf15d8ebb18bc90c262f32bb1c6210c363192bb0cf450bd23ceabafc18d2a395d7619a832904b15d6e14293c4a6d300fc0169368a617103c9b0930aaeb34d849e657578912538cad75755831a5462ba9c4832ea301f48f5574fa6b64eacb7555e1899e5782931c02b24c615c2ba6c63b092e4ae2ba5c5b122f15d263239380a7a7226c9e9574582ca5d12ba3c00126c54a46a339290ae8b251440a94e8a1bf066c0b290df29d15d0e43f92dc898f364c26781850b9a049426384ef26a95d060609060ae7f4e64a45534fa69e50fab9ed1b127015cee02e890b10195ce60108160ac3744cc0b495008ea31cb43a8948522391d6611c961a8eab1d5435b8758ac970c2c1ad8340a38f1f34b4b50a986fa471a234c46708d21d02609cc132152592c60a5737ab664eac97c52bf881e17b495f5735a5f24eaca1856c7ad56035aa6bc47329ad100e2e8840298271dec609543988e650e226bc43f09ad22360ec888c85ab103c16a4c31857630c28dbc40d236d504626796c69a270a0c6894f858b623e12a06c36528214d2607093488ddf1bbca0652dd877e4b7265ec033197959960279664a39f03048e755eb8c8e57aab24c4992c91345602b8d149b5b074c6d6522b892e48aa9acc48d26b15cce39d8470ae6310fc429536b89064dac823572fa0ca50fab96c4fd0b3d5cae01d813309a6) (ReplayFast.packedGroup 6 0x2b641f8891f10fe24e4397855318ee2b54603472f98a2300c39794092b120dc40a185732ec62e6a56ccc730aa6313a1f8cac1157a1f5c3f483f10f4e14241bf839506ba0c2c56c8adb17962b7c2a98c4d0a26186460d4adf8fd231c42898619187d2b6e56f855317a62fec63b8c0720a62b6c6384adf97762fe46288c0320a6313456dc67d0d412b661ca85090f4e0d54289871b0dc21b743128c1c95831f5c3f483f10f4e2a741c9837f072a0d741858b6317162e345c786dd2e86247c56c8b610d4219f45c4905315822d4a56cc39307fa1fa454e8b8b1796521c5a9823924390eee1dd836e95ab0e543978371281256240a185732ec62e8a560c3550e352af61f8839106fe03b407385cb15c52aeebaf859d0be92ad6baf859d0bf12a7654e839100ca03bc073850301da145c1bf9663072a1c04a06870d07220dfc18593d5084e46742fc4aa1879a1e8254ec30b072a0e4403287010e1a503407780e70a062a6c076835d07925b24a0b4a9b881e104c22f93d50bf1222e1e687d1080d08de5bb8b7f0a9a2e320d7c0472bf50196077806482bb059cb8f4065835e222c03283fd05de0bd486c946a80cb2a6c1c8839301da057404c81af00ca039c445839506ba08dc3f38a9d0c462bea54ec0692e0e09623f3cabd16cd08de1c8839301da057404c846108ba06bc108888b157608dc1ae823b1562101c3f3813704ba51aa54dc39301da0194445842b072a2b5409b948c84770f2c1e683f1158105760d7821100ca222c11b8393072a0d7411d815d15fe1454a768ab482bb03b4445842b02ba397c11b815d2b5906be032888b01da10ac073815d046e0e441c9837f072a0d74185809115362b6465781af15b62a745768aa10ca6059c7264adb9c8a39f40b38b7115392b661c98065072a2a9c580855316352a6e54d80ed07220e4c048815d1ca12b565b58c190aa630ca54dc39300ca0e5410a8aa2835f569c94096bb23be119c2358a9a80cb222c076842b01ce057455d823707220e4c1bf835d1cca026423092811f3e0264231845f01225c7410881151e823ed477e8ec5091206640328df9005a112c0d740659a8e01945734abd957a154c2a78c28957b30742a88c16956700c40484ab18fd21ad2115cc630a9e314a0aec15d045608ee03482ef04b908ae445815d156253b41ae839507260e4411b888b1562057411d80ed085608445a58abd01ce2aeca358d470632020c1bf830b01ae1ad455683f1156608ac5824abd84222bbc55ad46b0fd22af2556c0d7194a034a11dc15d1562222c1c8839306fe0d7455680ed01ce2d2c03482ef04752ab60418abb046e0e441bf8aad01da039c49a8d4715b12ab61088abb07220e4c1bf80e71aa6569c94096bb08de02a4136415d91162aec11b839107260dfc1ca835d02ba085455a8a9d026e03b4073842b155a05ac6a995a707962b5413a8f391e763794568cad11e792b561218d1e955b2ab45538aa10ca63e8a54ecae1153a154c56a4ad188820fda55acab10106222c1c88c4b157608dc0768b0b12690576558888b0722312c1c9839515460572555d6031f4524d65838f9082bb0574558888b157608dc1bf8395126a401c076842a926b24d43298b26926b2c3458c8b0115d224d458d415d9562222c55d823707260dfc1ca94d515422bb40ae83cb1556194c58c8b0115d224d63da86dd0e5a569449a892f124621fc6ec94d095572aec11b839106fe36fc66d80ed15a105761c8839306fe2ad43298aab02ba056423794269557020c1c9837f1e5e05945558f7b0f6a2c1c1fd83ff1fd92ad658c8ae9156a1ed436e872d06e25214ad24ab1872a0e4c445851515be2a8c281870d15760e44076842b15622b4c56d8ad5082e3e7a558c0e701da020c55d823707220dfc5838243179e336c1e583ed0b322ac47f44adf8e1a0e441bf80ed01ce2b7c56cc3ed15b12b7e09b82110106035a445c51707260e542898adf1546222c0768b0b81ce0e441f68abb06fe2b8e6a38ad895bf222c076839101ce0dfc1f682ef05ea2b643888b7895b3090c66d4ad79a1635746458c3d195d222e11b839107260dfc1ae888b042203b45688ad7080e0f245858b8295af0844035839107260fc466d8b830b3a0354b8e8d3095a3039c121488b872a0dfc1c885130a020e4c551888b179e2b445a68abb046e03b40488b0695a32b5c5708ad115b22cfc56f8ae3125e15d45a8488b872a0e4c2898aa3169a140455d823707220dfc1ae8335026603b420380910f4e2c1c56d8ad715c22b4456a8adf0e1612a437283050e5a24d4ae0888b0bca12da5a6c133072a2aec11b83910726144c7c88b4d1f2237c40358aa2969b016455180d701aa5c742ce8f8a962712249d04aff96262dd2121caff0452090c134423b84b208ec57f4aef96b22d345778be8969b154c2a88be095f72d3c57d85510a9a2d325a7cbbd178a153c5ab4b3f8f6a1eac5f84b07ad2a3992582c90325012bfe114955704dd2bee5838b4e95df153c5f24adf95c22b4456f86dd2b492bb65828b1b082e2bea573c26d0792505a55dc13715752af620386b5066a096ca35422b88260c2c66d81890456009a55dc751042a08dc1ae830b0a2614542e58abb157a1ad4a354abd872a0e4c3a882150a122ee41ae851306fe14542df830b01ce13f42e58abb07da0c645b48abd067a)) (q (ReplayFast.packedGroup 6 0x4ff225ec6e1097a21cc38d4adb86a21b840f08c3921a60c524a0c7bb12812b5e1b290fe95470f348e9459b8b36035a4a0c35103d643a4a68492d87aa599a47dc4a9097522e637790d32a111aee01a961722b51ade35b86bb09712286080811e822315fc1e284bd2b1e235c4a0410b8222042a414c0ff03c6542208ec10102391d46373831510e2201c466893709721aec3a9472f889e4fa2369c4872bbd1b3613482ff1a5917e62fb866a84d309a43668d248b231104a8d430f8c5e125445c42699a7a3494134921716023492134cd2500ae022c65583eb1a4a0c3c186827d04d20a3c644844b0b210fae692830f061a17e413e83ea8bf3349467f85f900ce1b4c5838cb48da7598442945f985fe35c40e9864d1a4a420406682430dae1b1c2fc9471162d0bfe99e82fe8d9b33fc6d643ed861a0c4429e94fe85ff349417f872f0ea234f217fcd2504861b5c3698331065e0c9c17f82b111424e2c306869b0f42097c90f42ff9a4a0bfc02b8db11aa2362217fcd2519fe349436688290e5e10ec69280c500fa36b41f6892d15460bfc47d816915ae2b6c5718c8f2d9e559a571c62f00fa103448d93592aa600f42d193ad192d2b6e6cb891b19352b5e2418ce085ff349406281b1244e0bfa551c5250a520bfc47d492d9b1e32549ef8dc091f731fc67793df1a010bfe186831105fd0fb66d088fb07da149c6d448fb9922362487e8db08d9b0cc4193825f0486031419386c70d9a2f1c87f8405235d20a669288291143015c6c48d5111f636c2397c72f1a7920a6185831129811cbe655923900ad090e1218273198e1cbc121827315461aba397c2431a7a015c186827306160fec0c183a487d75564997424390520fac121830f2c2236b21f5cd3d048620a41f5806715d20a1c56b8c89114232aa1f5c64d1052090c0338ae90e5e1ab41f5892d242e52e43178adb07ee47cc63d4adb99622284646492d9052090c033892d1ae10fae1218d3d10522b6c655872f0d9a20a4121806715d20fac5718c8f089e2282571c44317bd0fae326872f0d5a20a402b840503b21e9c366824300ce2ba4161830d061610ec4508c8f0c062f645eb8bdb07660d141f58891074e248c3ec950517d92b6e05f9094926324c48b74243848634f2496cae910521aac64896df1b59090e02b8d7d125a090c41481d315b632c49fb8c7a925b090c414875119560cc4199937c8ea32b5c6ca424395d220a43a88ae3006a074c655807d1b2a10ec121881d102a205c48388bd263a1964a9185e3125a35142a396a51a692b8e3a881d300ae20a45718d2c960f074c580c05715c7022c655475195d2074c32686d70d8e17cc3a881d328e24c7448088a515c656ac69a4ae98e5e355a573c02b2d852b8e66984d719a92b1614a849510c92ad62259544911b0c2c1888d1c90531cbc69e81d30c9a1aba397c72f191234f44148889199920a6187830d15c51cbe4148ab50e5e2b12414cae7111a20a406380571a7920a6574843b105233e49fa8d3c95d30b0c198832704b601e469e813d00ad22365738ae911192bbe4b88aed8f6225b2446ccd91a0e2232574cd7d00ad2b9e4448ccd1a7a32ac5738dc529152b9e187830d190a3282571cc8528e92b862448ca295b752e46ca4ad7889e3222562c8fb061e0c346b18cd11ac232149f24ab58c9a1a9c0e98d629547222459a472f80ce1cba54ec61914f1223665292951ae11d46228904e8e5f329494a8d5e8b2352dc9fa8ccc87db0c3418885250a5253fc67a424380ae0c2c1888b64847716441ec810f0f421b442774237878203fc43a422b8bde4c2a076c44b1625039e2d785b31ead01961c9839100ca1c0454e823b154603b407780e70456090c38986cb0a322ad45c1422b95460844077875104760e4c1ca83fd05ea08ac1f68ac51a42371c0b5823687db08ac55182df05ea0fb41fe81370422039c076875104762a74032839306fe0f6c08a82430e221c3c34d93db0e5e345c0b28cfb111a4132397c08315ad08ae55182f507fa0844077875104762a74032870107220e4c1ca8ac50d961c3c3978ab5197633142d9823715aa08ac2a98c4895b31a743cf4ad598be1ea46304ac581da039c121806495470e4c07680e701de1d4411d8065072a2a8c6a382438e020e441bf824319b60f241f8475184761d42552c05100e921b620784130bed107e0179119083d0fc6a40826c86bb1d048cb423b826e08ec032886d01ce03b4289850906ba5c1c21385f486bb0d744368065042a0fc455283ed05b203b41c8837f0a2608ec284870119b61b2c56d423b872a0e4c1c882150a120d741f8886d158a2b54b21960506fe08ec20382d92ecd223668b8dc3111a3642562c2f124aa101a436c35d072208541f8886d157a2b141bf9766958b03b41c8835d042a14241f8886d157a0194380837f0a26467456d4a9b8a7a4a02436c51301da0fc410a8509153a0194380835d15c22a6c20383cb079a2b642ec8ac50bf213f44364ac586ba0fc410a8a9d15c22a6c5624ae18e222f1a54dc0e706160e541c880650e0214241f684fd19b62a6c5af8ad8959f1ea45674adf881e117c33885f895b709b42fc8463084d2b6654e8bc695ab2da4ac14ac187920b7c2034abd87920b8420347d7ab2e247a397c7010d962ad465343f195822af43eb87e90f4e142454e837f072a) (q (ReplayFast.packedGroup 6 0x1d5607f83b710e91d46254811d119212ea361c6dd0f6a1c6a35bc2450d6e2b5a16cc3c905b2101a35bc7e518810d261a486e921ad139e3ee8ad6848b1bd460f86f10e3a091427386b71815139e37b8bff048a2cdc1a486f5183e1c7418186f3186a1bc46218ca1280621ac4388807216e233427384fb185615343dc8750848b1bd460f824517321bc46218515185615342818c210db6326ca6242458e3a1c7c37b8bff0dea307c36d82450d86302c1e581ff080e0c541a38afc8d871bd460f82450dee2ffc3799045186909160828503184212a43788c430a2a30ac2a6871f0de630d437b8bff0db61b1c386886b10e2201c43f88cd126e568425b8b730eaa1b0c5fb8245125a30ec30b8bb68eab1c7437b8bff0de2310c1e583d11816300464a8ddc8d871c743798c350de2310c3618c0b192a17a43aa46c3870621ca35bcc9717ee1bdc5ff83030de630d462186e7166e0d2418a886b10e2201c85b8805119a24dc36184e709f630ac2a681210d6e17a43ab44e7966e1b9c2588a45148e308428d870b0952040448784e729e216842eb848b0a4e4aec2c246c38dee2ffc1a483030d86318c4148c3b185613ec610870b046e08bc3064ca1a1b22ffc64d81e11942307c28384f5185630842bb94189943436445c8bfe993703fc0818b370a06308264bc36515ae1b0c3798c97176e0b64a0d4c97986a185c6208611187532561b58515218a30ac3dc8c42991f07ec05480d2991b02340694c85820222e263fc5d121b131ee3f190d890e742ec60044e5820615dc3dd887306a2224449188d309c92bf65db82ef15f9312eabf866c95471bcca0646e388a2456a35cd4af0111139627286b90e351a3637187af21c60c522c9d59502da210c443458d85020bd41e687d518be164c6258aa30b1a1cf43cf868904861c3c34383f92d2e1a341cb82170722524c06880f10312599401083410492314c8904c778dea2b5a639c70b064a235c274468d8faa0f343878243189e1a34aa74b75828e2dd2627d30d0171312e17a87d507220e5c6278c4b05ea1f543594c7186925662627c2f5079a1f5462f8c729893051c627468785020bd43ea859301a631bc347917e8b27164c10083cd05ea1f54203832d18be0e5c1c0839118e21e842c78c4918e61a1a638c68f0e7a1e646384593879a0bd43ea8c5f072e0e443cf859318e7008c00c80f098e307440af8c4d804245ca2c9c73b0e7a0bd43ea93890b263132637c2830d61318e3848235046d317e108907298a701b412e4c5192465412627c0ff16e9313623886670d61312e3438c498cce1ad2122c711048a0d02622c699048a1a7a61ed339237530e623a84269867177c3068413004d30a624494e3094930760829762983311dc05d909a96a32d4447748118e26204260bd58d2a5d301e15396f29807191cb79492d847224b25fdc2830ce12fe60de821c97e312246f04bed98ba317c3db8c0e97d350dca8b48ad8c0622b4ad44be58c820a0cac14be18882214a5efc74328c12f76a8b906720f92f6e35393f297b31ed42a68ddc97af511c0794bcf8eda0a0ca534bcba6c25d325e2c40f0be92ef65c5867097730e241374ba38eb61d948cb4b9b899e15ba5c5c7610ee6465a5c4c5270e964b7a5c2c229056656da5bec47d006e05d4ab78b6101a92de62d6918a96ef041c2774b75877a44740d58b71908e221a5b5c3cb03a92da61da93f896cf05c468945d78dca1ca42eb86bc96cb122404f93ab2b5d2d86145913690ef102c43b422188a2171c11048c18b46149c460481f84ea4c74480890920ca207c83e80012a2d2d7e40b96a096b305e429b90af26920752313c4430c4d2a7e0708175006e4f4a36ac1752a391a469ad93ab1231156e320847d08e113263968370897f0944aa341498292208a257c26b04da08b41bc9276885b024c06a43f184ea3d141618273085a156c6858f3f07e212bcaf18f40895f17bc6638641097e4ae42408f3d1a16110c48c88bd1176205c45284c916ae038c2578ef309be59ac89944bf9a1611d49b0853f1e8612fc5ac43f19e7e342c2f785ed08ea331c320934106f21d841f8826f0ce208a430886d5153e3d04348822b1e862d66a9788bd102e46fc9328de48d233cfc234869107ae3d1c16086b3093202b43e98f431e7a168c3018b0e953f342caf146d58c82342c663934106f209bc01084750ec219c42f78163075a0eac95a8359223e4a9c23492be8ab7178c79d8bdd1e7d12fe36a86c51a16058c95384790eee477425f442d84e62a7c3208f41085a19cc33684751e7e3cec017855b117a205c04281632856354a2adc55b1e9216bcb758f3c8ab71a94a378f46885b09cc54f876d1e921dcc3b087431e82342c663864116ae3bcc953852916b209bc1b6842d24de16bc79f442d8a520014014802f24ea3cec41c8475085a236c2ad4b599a16005c11686d916b249bc0178f3b08ea13242164b598b4a130c7a14b5786ee09bc1168b048b831704a34423f847e0b025a7c5a317852d3624982950efa1a1224fd171093d2d2e14295b6967f1124adf45478a8e518259ac5e325192c9e23e82852edd208601f947b104241f258dc44b29612c6627681cc961751240594b07892e1a948cc4b0180fe5912574c303076e41b4acc4ae38a9a078c3d5938e8ac715443a8455f8ac6157a439c35103ba) (ReplayFast.packedGroup 6 0x28b2337c66f14d9204e4b7820d14e119be54587b51511136e54687ad1515016e02d898a853f103c14f8c651936136c59b9002853f319464d829f1ba63ecc9e88e94853f319414f8af71f3219bc35a8c65048600bc7d98ac510265de47008b8b165236da409c02f0bc61074451881323863802337cc6515ee3e64017829f1f662b14236845f18da19bc33885e3083a228c40991c3193e32745c54c6d98ca334c57bcaf71f9a31b456282d498db3314632829f15ee3ecc2098c6d0d4e182451e8603207a4f4471a4c6da0764f447194af798ca31b457b8ca7053e0fda662c40f18ca114a661c1a125d52bde6368ac5004a479c2078c9b1cfe31943268af698db3ecc6328c9b081e3e646368e7f2416374a636cf9918ca103c6368e1519de45f2636cc65053e56fc7cc4c659f6631940118c6d19865c0c7bf4cc39f7a326c6328c6d1cb601f42078f611a42120c02b8cc31de605a48f54c6d993639b401197031f7a329c70d807d0906319402b8dc7198631b47984cc38032008c09b81770a821c0c8cb4b9b804a006400f80232b012b1667d8c9b17363a647458c651cb633e400c8023158a3a54a1a8bd7117e045409b880f297e374a562c4b119f233ec64d8b9b1d323a2c6628cc318ca396c74a85b1286a135445e9197231a15047278ac527652e6e0c884130822326c67d8cc519861d8c235845f173533ee67d8cfd096211ac00c8023250205dc1c380f899f733ec67f827319f252f440b88bd1a923caa67eccf904e652f440c889d28be33f4685829e99f733ec67c8cfd1a1633e413994bd10322274258829f28bd33ee67c802f04e652f440c880f19fe00640118bd7022a53d4235845f0826104467d8d17193e38b464e8d009a2f0064011813717ad34063b1908a99f704dc67c8273297a206c4268cfb19fa33fc0178819101e0454a7a8d170b42119423581650b4e34048b58815107211b4012801f024e04e468e80b9032a46ac9114d1d993a474268bc165022a11ac00f846503de437c0ca80b91a0245b409b8c9d024e04e48e84d01826e38c267fccf90032008c67f8d0109622f5c09b829e9a0333ec680901f02d633e467e8273297a206c84396352046345c790852928aa16c480b4d17838e302a680c4cf1a01342e03382830125340620984111b3636743b1846b08be422a67fd01719f209cca5e9483096233ec40b88bd094e36746cd846b08be104c20885a10b624fb480f4cfd99f209cc235845f0826104467e8d9b1b3a3b8c80b848919fe407c3b18d01225216848874d0199fa405c2248cf899ff33f4771901719f609cc67c94bd102e22f422495ae99fb33f41398cf9297a206444e82832b9a3bc267eccfb04e633e4a5e8819113a2054832802f25da4d6c0ca8c0b0506573479b4c0b88d6302a67dcc651eda09cc67c94bd1032227414195cd1f1133e626d840f193639fc139808919df103c7fc8817117a24648014ce38c3625b265dc46b08ca5972631ccbb137207b44d844db881e326c73f8d8718ca3d846c2845f02d60594671900b1e2a465c63184db2bad338e2078c9b1cfe31947b0846d08be11940b1816523423c52670d1051391336e2248ff899b30e3c1374cd590464f4c4124cd3881e17d47cc825d19aa334c4e94cd584a23802669c5e91f99331e30b8a3c9977078c0f08a26983f11b460f4c9b831a326a658c5b11851326e22f80192ad531966538c9b18ca031c7de8cb11f6531967368fb31f7a103c64d8c65019a32ec04d8ca7053e114c42980470c4e331c71a86a7147d331e02384892791325e98c92630c2e4b8a632ccbb194e11b4235845f004a11947cc8c65192e331c0b19421102a41948349047051e40f48c3838d04d5331e64b8cc719763194023848f1f32329c017846d08d6117c01284650046334ca1092eb102a0654832815b20d2411c795828f207a068c8c3826b206e171c1c0821c99a7325c6da8db7198e006401196710e0640c48cb81690a823caa64bccc718ca32ec65380190046333464b8cd1887a123c0178c7c999b123cba84cc7810632ec04d94c31935319665d9017091236746cd8f99194e00bc224963d2bfa319413985e317165de265dcfb3194e326c76680c11f7a32c69e88e00994f103c7d34bbd88da117c1448bbc9943103c6534c9b881e326c6508ca7a91a591a650c45f249639b264dc40f1f4e326c207829f2c8d326e00c801f24f63ef4224895900de3ecc017807d0032008c2418c7d23d6325e2588c9582c603ca632d5bf204d2086128882095ef3a2c6e98ea315ee3a82631c413081e10446c28d870ec508ae23a822a988700cc0649720987704041ab90ed0e350cde19683368c93118c3244c358b7223de47b8118984319041bb82832e7209ba60fc02504dd30060b88c009817008c0ad838d02c130060d88d1297ff0ddc141942897ef00b4225960c976f411c9d593e897334d9485e4b73890a5b825a0cc4521a21a6259bce7f1c2a246c7fc4afd8e1a1462562ce991c9e059c72d4a47968230bc5e4861d18c92916123860c855f0abc8ae486784ea2b1414a800110cd24de15c864706e609c2496cdcb07ee37f21b3c36712590c862ba8939216e563c190949a91930d84178911e90e71ea4393940690531bcc2f8480793f21edc4fb47578dba4fe438d832121cd041608283d90b160744865931b0ba5)))) (q (q (ReplayFast.packedGroup 6 0x5ae41d64d9b93b6290c3118a7a875b091400c8023075a0bd41778bc516de436456b86f501f12dbe5b78a76875b36746cd846d004a0eb46d08da9158209aa6d4c41306560d843068cc49b43091435a43ada1b20d9486283ad078e101a1c2c29f08da0094135826f15821a3c1c283651b2d367612282e900460e641c880191b3a438454580f1053e145462f8a89079a1ea45464d9d80460e641748391053e006407880f90a1e317c1e68d969b370064011820b0422366c1c880f09b3700642368025004636540784d979b2e366c53987a914e1366e3d787b51525365e5478a910f5629ba6cac37f04dd31264dc899f142e31244c04d8f858209aa6c4c099041602526c3c019004603da6c1c4130c21016e02d8a429afb35f454987b314e135f63dc87ad14e535ee3dc87bb151d16362c68a8f0f7629c26b1c39f27ad358654887ad151d338614f858d0f6e1eb4a668a9099a70a7c5188a2f0f521ed451994cd144d327e1c2839904dd19a64eb836114591986106896c8c7b1ed4513458d8f6e1ee453742a193121edc4bc4245854218f433482450b1a1994330868a8e2f28f488289ca8d17104c2078a8313ca1824882868b13b227dc1628f8a8cc319a42c682430c7a0a8433086210e2e1c3c5c54c5b8d12182238bc243053e327c3d88ac50e2e27546698c5b0d65334e1b09564993f104c543910513b92b162098ce114551986330824314ea1c5e3888b8a8b1b0914334863d05420a7c209840f0b1a092c38b86090c1a1a245628ad91a16114c64f862114f61ea453e4c9f866a0cac14f8019003e2a3c54887ad0f5628bc5378407042e49ea56cc6230c4a29e2562c46d004a104c31e8669048a163438b86090d16198c1354717853e103c5418a850e321c5c31287b5147a29ac28984530a0a13e44c2805914a21d4452f458d848a19a431e82a1053e16345418c65150a27543d487b506c22a1c535911f042e25922c6c4130b1a1822551c41314ea44144e9458d8826441434489d913b61ea44ee42458cd20a8414f846d08be104c00c802321b2163430491050c1a184434490db0656431487f86730dea0914551839701f12a8e51889c9145228cc31187ab144214445134245853e103c551824513f20b247c54245853e1ee43d68a7314fa144431182449547276c3d689dc8b1b1c3433482431716436431e829f0032008c542858d150e1eac562458d8c7a2a14334846d08be2b645158aa30ce616344b24ad9a1b20a7c00c80230f722b1653585150a0e03da334c29f19a618f4150841315024414306833106560cd45628b6f1ac628b42038b8b0cde085c4b5463d993e18f43348d7b193e18f43348b7b0bfa0a8453b8a89145a0d846b0829f08da103c2328a8b0f524a0c12d8a8d066a08e456c4cd388da1194a3e8cd296f72dec5444669958a0d94516463d993e0a7c6c1870d0d8e2b146be871f0c7a361453b89d70cd218745458a3f0f7214445364d858c2e275a6c1cc9f1ac635ee3098a889ac70f6c14f8d631af535f61b48ac49af7228c6b08a789ac70f6c14f8715114629dc6b0c66905a9357e0e98d709abb1c3c39991969aaf28bc6a2c6131451348653d861514853406236845f17160a0c3394c9f8542340412e8c9f1a422a74036896319df184c4b64a9d99de2a7451d4cef8c2a33ba690c2a11a02327c236845f241a19cc1b4825b066a559439186f50d82483412e85fd053e117c00c80230d66316c3d0931f1a4235145eb840f027a14540738a689a8b103c30a8d4512f604f428a80e71471351600c8023022a2f5a69aca350c2a293a690c7230dea097400c802300de2f5a680cc9f081e34043328d210c2e186c30e8a7b14f228ec86c850b140a293c1a386e908a613fc28b805914ba1d444c14d2193a6185430989cb13b2142c00c80230a2e2f5a680cc9f04860a84bbc8d011a42274c30989d91a4b1c345c54d21881e185c30d8a79218a0d9451482cb1f1534064f086171389327e6808cfd19c6340467e86610826103c00c80230bee4a0c36d87010dfe327c68e8d1f88a601ac07b4c9f8bfa0a7c20789db13b231b44e687a90f6a186438c89dd13a2327c1e687a10b0e114c03589cf00b21d444bb4d1d8c3618745204d17881e01b42294d018542340420784130bee1bfc380866308da009400c802304d60ad483a80f69a17290452187a91491340615086b2900f201c4f44cff881e3f543018fd098db31b44ed4ce399c6253a67ec413081e1bcc2fb4cfb88a633e628b807099df184c5204cd3882618242078d6f1b06180c5404cc595122a045bdc61b13ad18f622f8413081e10442fb863c958b11b422f90c521fe1bcc33546c7864e1b1c87f42a1853e11b4207846505422b146c186a728f92b162078d6f0e1e1c3419f871108d61194011860315062a1c3d487b10efa2a145158d7b07f60e141cd916d1aa22dea150c46d004a2b14b3a82a098cb319454242a188da2b1420780250032007c150843b291a01d417196f285430a24236845f158a090c5c58673081e104c2fb86f30d4e182464f82a108a5329e4f289e30c362712150c24308da009400c801f04d6575415082e3028201c264fc9cb193b290464dc61b147931b64e487b713b1319654187b714552cdea468af7944229043db8a42958b0b0c3668bbc81cf039c7fd85b51eb1228e5458a890f6e) (q (ReplayFast.packedGroup 6 0x141c14d82dd2afe0eec4ad841712c50eee88382f3011a5de435a429b93be0a6c4ac436f8cc620a216ec5110032007c363840f29190b5e4dd8417136908261d680e90a22006400f8209041a01cc02d83e912b10a862098716820b211c43140e9853e1edc1ed801f08ca26a4451858d19b204140748a1d0e7e5a5c05c819d13ca19844b6829b85da32320cec46d004a56d2074c105053e0f6c3db872d05ba0a840ce834501d228220cec29f0a1216341b683db19b21bb4451819d0536279416b8c6e853711b4012827304dd0676284858d04120c144e083b707b6228c2098465100e25b41b789e5058e0eec44188851102218444783e3033a08bc11a860b18c90676416819d053514262c6820913820edc66c83db1146119433b86890d1e3194403823512da0dbc4f282c70776217414e436f85da02342cd42dd8e5a0c141ed829f0f6e163466c86ed020a27041db88a3069e078407f8509105a0b0616086890d1e319411a8806858308bc14f88a30826182c63282350466201c63683d72b260b742b982c1013606b45b8836e8ddb0a7c45184130e121c2c6328a630d12182c2c383350f45142614f87b7020a27041db88832171041614f8cd90b1a0f6c45183d919c2162c9ff868f18ca201c1ec858b053e1edc6d08a1d19c21a3c5f9823b27fe315c53181fb020a0a7c3db8235060a26241a781010ec50eb60b1801900461bb428490d907591426376829f0f6e0f6c20984111146163466c8c5b18ca1c2426a850909e242fc4c48a63143a0d3c0f38101060a0ecc08d882f10fe21d426482351382201c3478ce08ec720b444190ba8e8b0f64adc46ed82c60a7c1ed8019004603e407990d90b1a103c09b8513166d1b1e28a80768ac329dc20b8a5287a735f45198a310f56289a122c6ed1459016e12290d9048a016c0b18019004603e41d6c50f01e10e763638d5c85c32a2c3dc8a6c848b016c1708245053e103c3a283ad073a228c5478fa307a626ac53c865313ca43844b643d38ec616321cec74500b60f4c1d68a1d073a008c0b1846b02be0a7c207898f20ae27040a38ceb1aba1bf43b143ad8ac21d1414f87b7073a016c0b182e1048a228c2c68c5b18ca184c53d89ab07591d161ce802300b6058c23583d302be0b84122829f0826103c5178adb114628c47d18c5b0e8a1d2c3da8c65144e35ec4d883d90b161e8436085f11aad2b6e1708a2f0ac3016c0b180190046320c5e6439d85c20a7c56d8a2f14661ea45188c07073a0b8456d8c07145e0a7c51987a9146218f402d81630032008c2b04c07853e0b8456d8a2f14661ea46418a3095b70a7c66c82e10c7a016c1e98adb0ec7058c1d643d380b6058c1708245053e006401183d30c7a301c3b18cd8980f0a7c17083d30c7a016c0b182450032008c5178a330f5228c43b1c739180d18f63b191d487a70b8414f8413082242fc1e98dbf0b1a28bc31e8a309b7f016c0b1801900460e2c37d80f887a71cfc02d8163048a006401183d3180f0e2ca6780f887a711b4012873f07a61e7c60382e1048a0a7c35a88a29af7283c0b1846b08be103c0a383711e22221c2b7884302da076c6b0c50912f13486235802302be36840ad4cd99ac21edc3d88a9299070e2c56d4bcd81f2133c1ce4bb98e1e1ccc1219196873b016c0b18019004603e437d82e1048a0a7c3bc83ad0e661d8c1ce8a2695b711b4012839f04dd263e0b1801900461d8c537870f0e66263c12191970df61bf407c49ab8826103c641499594da263e3dd8a88902718844e847638ec629cc3d88a6e8ec71eec3d98a908ddb2a343d98a6c873b1ebc519405b80b606443b1405b8ec6016c23682e1073a07d4518405b873a016a33ac42f15010e76122829f081e3e8c3a58f9e80b711b402d876303eb0e8c0128cd880b7016c3b1829f151e1ec454982e1114611b401281f504d611b401296970e7e09ba059c01f08ca02cc05a868f299907d614f82e111460914236802503ea25bc04682ed01a61ac41c692bc83eb35ec409405b8ec6263c4ca839d00b61c8c122882914f61bd44d584130a2e441452186151509016e5058245105229ec376840f13b63e7c02d829f08d6103c232851514e2140c2d285b31f423cec0fa859680b7262c4d584f514ca0404285805b0ce926ae00c802317ad20a6209840f105126563b182450826103c4d58829132926ae2368025177126564c782e1053e11b401283a7151609ac1bc8d83238e2a1454987b314e21444690498f8ec6091423680250de21de439c83a304dd25ce2098bcc8ec70b84122829f132e1d8c4b989a9131e1ee43d989ab135a1bc43998778931f25cc4d4899f0a2a008c00c850701e525ce3b182e1132e091414f80250032007c01187b70f761ec44d5899f135a269ca0590570e6643dc37d86fd131e26844cd899515b625cc289861f13311d8e1708997053e104c2088dbf1b8226a43d889ad134e1c3c3b14dc185c2265c6df841308221c344d3876384861d8a6dfc29f08d6117c2b689ab0ade1edc28389a89b772a2454687a9151536d63d78a889b630a7c00c802301e203e410a850f0cdd327e2368025193d362622f80191b1136862c590ca875b006401180f10a1203e2170c3ad1b420bac236802505c209aa62dc41318b5368612286b50759338e6718964875b0eb44b54d9d8de62b5a1d6c46d004a) (ReplayFast.packedGroup 6 0x19ba0b6c203053e07fc3da820901d2104c20788a31466289c0b68cd30e8a1a2435386c118ca17c46a2416d81d207fc14f87b5144e05b410480e9058228ca101c29f03fe1ed410480e9046628cc51382030583171c8654203853e07fc3da80e90466289c160820312ad0b060748233053e07fc3da8a2702db07640b6820d12ad05b607489b1141e1cb414f87b5144e265c1b881471106221c421816d0aa6288c6b083bd060a08240748a33053e228c07f82c1299108ce14f81ff0f6a076410480250032007c011823302c60a6c6cb866f2b020f341008c5f1372260411d8a17060a1cb41de84c91892220c2b994c927124ffc3478a6b046a27ba14dc29f0f6a08cc0ec8205042e08544b5894d12e2252414d823b12a90a6e07f83cd12d60c1439683bd06e22dd4441857329924e249ff868f12ca08d44a942338466083c10b894a8467009400c801f0046267c1059580840f198c2fa41ff81d211b40128a2f03fe0e446ca41ff81d228bc5048347046607fc638898883ff0a7c3378a6f01d228bc1048a9103b207fc10389c11352154411d8a1d077a051c2c9423b88da009411d4233853e03a4517820915220d1c337846d004a21ac43f8233131207fc10389c11352132450e823b8e7e0e04b4b826a84670824548823301fe04044e0823b14c508ce50481d906910826074829f0ef608246cb8dbb05361ea4517835d04660d1e10b896c84670a7c3d4836f04660f1c00c8023080e0e0c8f04233853e1ea450487270e0e11b42358025004628741df836f183e0e5c4d4815f046627641b08abd04e108ce19b86e9068e08cc4fb823106c6101c1e589c106e221bc441436386060ca41b189892b3221ac11b83ad10e908ce1a383030792360c55e8a8306c608cc4c4959910d621fc43a8371075b04044e08a630b1207421aec20901d20a7c14d87a9145e1dec6dd8d9708da00941ac835d157a0dfc138436f85ea25b21aec29f0f5207641028215041e27044c489a901fe0d741bf8a1c86bb1c9c1b8814716ea221c2bf884314c605b42a984f114a90bc600c802301e50b86236846b06720f1c1ae429b81d228c414f82090ef636ec6cb82e105360bc2170c2e1150a0824547861b13b50bc60748a31053e08243bd8dbb06c20bc412d42e1841203a4518829f0ef636ec6cb84130c1a0a6e4b7833506560bd410b84068413006401182090a2e142c86c80f6841333f414d820914850a6e67e829b053e1eac1708a690a0e0eb428a85071b0d0b86393829f0f561c1c02d86e506de145c288850b130213fc86c8a4d14b60b84501436f853e1eac14d836f076a0edc63b8a4c876f141c2098623139a441430a8a50876b28e42838a3486df1c9c14f87ab0e0e016c20b836f14710eb600c80230a2a0e4c079436f80b6105c372851521b213ec4bd89ff146e0b8625482d786061794a4e86ee85371dec074805b053e0f4c2838a2319fa14445148417144103a602d829f07b603a43bd87ad07a63364288850719fa290c52b841714f503a6074829b151e0a7c1ed82d715ee0b843128c6c868b228c119823118ca360c40342e1951e0a7c57b8413220a0b7630c8c6485af03a414d8a8f053e0f6c4518a9318b6319430d8c6d1a2e25ba14dccfd01d2016c14f8a7b05360b5c170429b81d229ec02d829b14e20b5e2888a43082e141c52b429b81d22a4c62d8a850e1243645058303068a0824521829b0e4613fc28b86c114ca262c8e3810103da27e4a8483b5046a41aa14dca7b0c2e276a104ca7b00b610ec20b8a570dea1c8c6cd40e9853e1ee41d680e904120a6c6be82e12d2e1b04391836e853708241d680e900b6141c67e829b0a22360c1dd84fb07ae1a3cb4b94cd0f461b04392873f0ae6145439182dd05ae0edc28489cd14a225f452584db1425142620b89d314ea260c52e8a1909b70d341198101085e0c1463942dd939628d451d897b146e284451e834d04661b9c080870b09520c141d994ea853733f402d8561053508261d680e900b6082416e850709b614242888cfd0775142602d94cd0a2233f42848a3f139628ec3448cc68a1315843448509082e274c30e8a748a1334d452844db80b655fc28883bb0e8a1b0439143bb949229f420b8a5885bb0a7c3dc805b082635f44f7823b076a296c38582dd2afe4364391910514d2280c37a8a6b06060d145268235082e28e428b89810202544a16ec29f05c20dbc6be4209875a03a414f87b9041235f417089ef13720b741b7c36f19fa29a21b7c9d118b6185c53542dd876a0a7c3dc805b082655fc86c8723220a29a450186f514d60c0c1a28a4d0e1208d420b8a390a2e0eec4c04209875a03a402d841305ba1444104827319fa5de4283836f21b2441428a84db0ca65be44f589b3147a27fc4bd8709046a0d1407f8ae889b7293c4f889bb14ea28144c183b50e1208d418183450777500c07f906c86df0eb416e80e919fa144402d8019003e145486c850700ee0dbc1f48a491396316c663436f949e26ec4c18a0503c203fc45c42dd81d20a7c209841109b627d44df850709f60ed45298a610e160b7453b957f0de6275c28a90bf069a08c4164898714360784182875521850b7602d84170537144451f4209875a03a402d80250032007c01185110412264c4cc836f1342105c283899a84130eb40748511003e119405c805b0412))) (q (ReplayFast.packedGroup 6 0x1f8c27c896d12ba0f2636e8c3a80e70edc2099105048601ca1b3cb0b016901ce3bd846d081e006400f846512ca25646508073079212e41b386a312a619f40ff84db9fee110c80044b992ca1dec2078411129a32ec5bb895d085e15fc7f9844920210f2638683c887a702cc20991050fca12e41e944c9953a2a8c51e861f150512e605987e90fca0d841db87270f4e104c8828243081e009400c801f0046114c037805912ca25b4ac0894906ae1b0c48f89271272201419b8491129a254c3ac895d0aea2284ac481e912aa0e0c4a544918cfa50521dbc0b3076e02cc2099105092225c43e687d3078e0f4c037c40f00dd0f1e0128019003e008c1e3406f80de114a248c9710166103c3e687d30922114c0378059004a006400f802312da255cac0894906a21b0c49388050231124605987cd082644141e9c96512b20f2630c896c878f255cac081ed12910ede3ea8970876b1cb482d43ad81d2104408784ef0b8a5932074c0e9016628c21c9cca10032007c67c8074870b15dc53342e1879a0b821b8c64117fd0dbe01694f486431eac19043659a0e34021b1c2f517050d761598b5a86b311448e043498c2a571a1a3c3572b350d16017841c866f1eacab14325806e586218ac2db2d150c0e37884e681671d0c05942ef802e4a62175c7fd25fd0b6601694fc85af123cb9242c188a24b0211dc48711c9018e0ec8062841315146a94203892214b20ffc4492d65076e20696a282db04ccab94129993204a20a3c413220904264b780b382120a7c10180b30cde365c0ff816d08da00940a38385269609ba0a3c29f040602cc0128019003e008c4b687b52b0104260ff829f040602cc6cb866f02da006401182eb072e0e448f0911e81670b6428981ff0032008c059837f070603c2059c20902da07fc059823b131a307c0ca83970702302c4d68147143d02ce16c810903fe05b42078019003e0bbc16088c903b63484059838317010b0617782d9021207fc0b6820900b6270c16083cb06062ac4104816d00320b5c96d80d312e10c0e04981c72da2174a177c10903fe05b4104805b0032008c11d89c307960b0419b8407039a024c16b835901e10b5e10481ff02da101c1b089dd0656080c548846d08be0e5c33990d10c362a1a160c2f512e108ee16c810903fe05b42078019003e23240ed823b01662e020edc2f50581042616c81ff02da082400f8a8d09f20c0c3828a61062a0b0c16b8a0706fe0e4c50d89a71a420c14289898706ae04040a389bf299a162c33b81090136451c15882ef13ea275c1189096828f076c0a38ef285af0b6416b8513130d0b5e18182d9053e082454684f914c20c54387805b058609a40ff8bbd0dba1c14209840f020231c44358871216e23342828a530952243c25c85730e8e2a8416b86c10be229da18ac1ff0412080c54683cd02da36a4203430383fe08241018a8d079a05b4181840706560d842098b7b0c1a2a0a181c20312da0c0c0ff831388da00941744303840607fc18182df12d90c0e10181ff04122a341e6816d080e104c34a8a8306c22dea16cc20306060b6454442e985d209aa16cc303147e0b6431289d685b307fc0b680e9147e0c54189846d004a0b64b79431583fe082454683cd02da03a420383138c4a19a2181c20303fe05b4104829f08260c0c46491051522342c30c8a868607080c1818c5b062627644e5861913a90c4e62d8c9d18b6189430e8a828167447c195846d004a5a5c347873f2be609bc34380b28607080c104829f1522342c31289dc8467258c4ac841712b5080e0ff8c77040608cc51f816d03fe0d941048a8d11161c3402d82c304d22ef4414856100b508ce28b850b040608cc86c8a0684670c4c6c3420383fe05b410480190046080c119831306061adc14dc51705350c0e1b2911f11920bd44ac82f5081e006400f8cfa858301c4229423383fe0d94119820921b22832119c1ff02da2af423680252de6447a101c54b00b507fe10480e9146607fc5168cfd18b628a4515861501d207fc11982030032008c510829b8a1603da0ffc0e9145e0a7c0b682091466080c4fe86e911460d2c3da8a2705360b040ff8af685bb068c77942c189f2174c51285450a0a288c18a94f1119a21c214dc0e9053e28bc3da8a27040627f43748209146615cc2c3858b144a26c4081829b15ee0b7448782c085bb03a4517834b10062342160c50514450a6e0748a2f06060d2c14d8a0f02061c1414f82c111b221f41a2861915890b06081805b087e13a214dc10301d228bc382829f11460824519841308221cfc85f934b2d2e1a244038c65078208d419288d70c26243c51486ff1445080e86c80e9053e228c1048a3304061c0462d8d5718c9080e387830b232e228c62d8c651aae103c94141ff98b60b720b6c16d21b203a40b681ff04660764101423399fa28a402d850f1446105c28b8a20840727f467e8a2900b625e41018a23082e288427f8c851449080e67e8a290dea142c3918a210c4627220ffc16d03fe083c2838202842b006407942038046006410a80f283ff07fc10183fb05061ad2101c16d07f6362467e9779041211b4235845f004a09bc1c1823b0ada26b453989e70aa224d20ffc46d004a07fc137838308da00946ca8db083ff0e5c1c88db082db0a7c101816d046607fc3da820905362e6a119c2f5042e) (q (ReplayFast.packedGroup 6 0x43e2918a39148228843dd829f0f8e290c36e897b07a624a444a81ed06a201bc209841127f62da41f389b313d60ecc8a08a11062a42fc37f8392820f090c5108a390826103c52487b307720a7c0838a410fde0d44087897b0a4607b437d83e7112220444918ba307a61b7c2f88a3a821f28e452487b3053e01bc2358413004a0064208801f08ca008c0878a3501d613dc6348595146e07ac2ba84e513661d740fe8d1a821f0d441dc87b3004a006400f802329a2250448f8c69071e5d0c50841078f660a7c3ec8a43020e250c44a893d11f21c9c82e8a3505d250040f6810e85d30d3c087c50f12f5041eac883370ae615d44d9810f146d0196111806f00ca041c17483cd0f96317c51f82431aba1bec378852285d301941118a39149228fc3f0829f0f5e0c0c52042df80de117c00c839b07321db41ff82a181322ab2083c10700dd08ce16f82e8820f0b7c0834065948602cc03287d5147d041e189806e80cb290c059822300ca272c1198107147908ce1198a4301660a845248a39146e15d4521872701661e9c52087eb06aa360c36189eb123e0f0c42d42339486292439380b30f4e28e41198a3d054229043f583551b061b0c4f5891f078624e43c483370ae6043c4d942a18fca158a119ca430166041e68e87e5147d01965218a490e4e02cc3d382231472092c1b08a3f04861f941508a410dba08cc032891f1272124419b89eb0eb226ca032d50507a627fc4bd810700c908ce52086dd01661e9c51b8575046624fc49188d30d8654141e9831d13fe25eca4d80ef146908ce39380b30f4e01bc24882332a0e27ac4d986770629088e1118a3e870709a4161840684670f142bf958e844708cc4e5838314820d541dd87a70fd21f7c3e98a21148629241dc86dd0e3624a444a93291476088c1f243bb84660e0c0598a4300e20e4e52089cb0c4228ea1c1c9cb00de090c20980190822007c38687e30a2a13ec059897b00ee28dc521835302021c2c3788d5d0db22924392873914220c141df838314420e4c17189eb0462589482d43938166290c386824317161ad21c1c06f08be006417a821701ae0e6c1cc8098846708cc52087e3241a02cc521423384960a8438a80fd0166290c0388a9c81fb092c150806f08221e9c3f487df0fa617145108a4314920d4436e872707721c6c48f89392b221e1c248867713d60c544d9857f146e13f427884ef12f628d407e81e121c9088e0388a4301661fa451082c913d6360c64d40718df20e0a037c689044608cc038895b12d6090c03786fb1aba1b1c3448aef053d08ce283839280e312c4344805b00e2088c1dd85150d2a08ca1ddc07104461adc27d86ed0d2a12c4363868900b60a7c4b183bb082e1ec452046ed8d12088c03784110e66440234ac6c70d120a7c576896b00de1be434a46b780e212c434482230726147a038c2230a22144c03780710d6e1be44b146b78d8e25ac344829f00de104c20786b70f6230dc53c46b792d6090c0378d5d0d6e29f2038c413081e006400f845300e2441467789648dd328bc6ab8a290c422b1235bc96b070601ba344c22300de1f7c4b544bd86161bf436c43c786a212f21c1c41318cd0cf64ca8a2c8447088c03781f588da07d2111c01900461a2438186b7067a1a241e382231a2a01bc23584651aba25844b886e9070645ac68d46e9882610443ae46b792c21a2400c802301e60a7c03786fb0d6d1b1e19e89568d130cf40128019003e008c4ab894b2b0207ac3448d791a291a2601280230032007cac086890d6e0a7c19e8957129607ac037846b08261044232875d1aba45ac4b883830266346a35bc33d12ae01bc3d9896b0d2b2ee44b84689867a255c03787690de20a7c3dd896c8d0f024c73c467d944a15d4519407580ea2772337c019004643d2311c39501e1166e6da8a6c8b1b1bc46ae45638826162c304439380b633f428882328707166c2c6433d993e01ba084ca8d0cfa2a0203ac6230af226ba039c33d06622e8a037c06f129e25ac0378ca10032007c03880750a26145c08480730fde316c671407380de006400f8ca100e201d4280812d0a2e144c4b781090f4e25ac3ea806500e619bc1c9846b08ca16541aa871b123e248443f88f90ac60e0c50083211419158e23584650b2a296c5398111137230740a1940910e6285c0a9899e8707158c5ec8687142a0e0c4ce4687a16e568c19089c3143e26b40a98c1c8cdf01bc00c801f194201c403a850d12b519a653c861b14e919864e8861714d1188e2b98575021e273a30ec9f91b062a12305c9d90c26274a2cdc5730aea043c4ae4593872e164a1c9c39312d9164e236845f0ce22f122c6c5791299162e2368019003e11940118c4518661a621c9c06f072516262098411061644aa2c3c70d0e1e1fb22b0ca8914c230ec4c3452d95122a043098a768a13024c7ff44e98e0221b2273c413209101be4b5806f12dd043e208810f09dd12e6209840f0db61b7437285f114f10f4e1ab871a876f0d5c1a78a2e80e71ba436e8a0880df02cc3d380250032007c01183b70ef60f4c039806f03b217443f7850b09fe56044ad895d0aea153419088ef0b7101be039806f07a60edc3bd80b308d6117c0128019003e119401184b90fde56041e3850b09fe159c4ad895d0b2a15342ba8f78897301cc0378949081e114c02c80b30f4e) (ReplayFast.packedGroup 6 0x114c02c811f06c60a8419e436383ae01d407487a70ead047e15081d7023d0cf614f89d8816707f4037840f08a601ac27282a101660bc64c489830c4225da059c1fd03ae139415080b3023f276c1d08a8e816707f428284e5054202cc5278a550c422732059c075076e01bc0fe84e5081e114c02c806b03ae03a43e9850509f202cc15087a7023e28bc53c8a9114c60bc408e8727077201bc209882f106224e447c94052b3e19dc4f2860905da02345418c8f092227da08fc1fd09ca13e4150811f139e188452e411f83fa103c22986e703ae01d407480590f4e30ea059c2a1067a0d8c03a83b703ae03a43d380ff0706078408f8837125202cc52a8a8f1522044453140b383ae01d407487a72b3a02cc52b438383ae01d407487a714462894518811114650d8e4dd89c10c4226ba19ec1d700ea03a43d3897d131225e44c6897f078e25d2076c02d01d90bd6b9a82dfa74a3bfa150ccfd03fa104c20785f70e021bfc03780190046347a119ca550a9a2a3a059c1d700ea03a43d386dd07a61c6c1a8897880eb104c20782df06c60a841c180b30fca07f43ea833d05be11ac23284f30b2a01d47db8075054201bc1c180b30fca07f416f823304160cf423587d508ca13cc2ca8f43097a133c28c4075854201bc1c180b30fca07f427282df0466082c27987d5067a01d2119c38301660a843f281fd05be13cc19e84e50faa0ffc1198075862601d419e846b070602cc15087d508ca1f940fe82df00de13cc2ca82f508261834304833b0d4a024c5b54233867a11ac0eb845f0ada08cc28cc38301660a843f281fd067a11ac3ea846505be13cc2ca8fbe84670cf41c180b305421f940fe84e5004a006400f8023046615444d489a10c42264225ec40f070602cc15087e503fa114c02c82df09e614343d3833d0b6229bc52d83c913010a861f384bd05420b7c28c81d7072e11b422f8413081e19c484f451985be0f9c28681d70032008c28c86ff01e211b4209839115bd14661f382a1097b142c16f438385be075c1c18a8f0777142c1f3438383ae0b7c38a81fd09ca276c1c183a18c4229ea1b1c6ff0bed0cf616f85070a0a07f2197d0bf04e10b7e1f3806f081e0b7c193c06b08a50c3607b870d08da11ac18586f7232e0dfc3a042df8032008c8b142a1882614b48828b6e83eb0c3439c841683af07d40eb4075846601d414fc6690c42185c541423394d2204c53741eb9bc638ac6f797571bad075e1d081eb00de11b401281d7065e0cf411983a103d6075c197833d05be075c1d081eb07ce0064011829f0776142c28b80f283af0c9c0f5806f08ca090c0eb86f10fb2105c87f86ad0d6a0cac171864483af0c9c0eb83a103d601bc22f801906c60a7c31e839905ea0a821b1c243082610443ae832703ae0e840f583e708d611948b58339067e1c4c03783632e3a07541898d4a86c710ec0378aad097a019c4298cae864f1db419783e7064e199400c845f01320e840f5806f00460a7c31e83630c450cbe1f3801900de103c01184530a1601ac079432783ae0cbc3b683271a490cbe1d081eb07761db414f41d7881e0f9c03781d7018e114a122c4bd07cd075e1d081eb07ce01bc197829f03ae084428b863c83af0e841f381eb065e14640eb821d0046006431141d7853e01bc235840f08ca008c10082450c7a090c87f841709fe114c19683290e721654060815f03ad1466197806f074207ac14f86f1077618f417a87730d690cbe28c87e107420f9c037876d097a01ac10e8ca5048611ac209841108ca008c197875d067245ac0eb815f071619ba28cc3e70af21db428c457980de103c06684528a330f9c037952b00da01ac0f5856307ce00640118cc50a1603ca272cd1700dd0e8601183a107ce144c00c850501e50e861d084e489fb28bc16589d889cb0f9c28980190046141407b44bd881e114a20bc70d0de2465a1cec413081e59ea0f5c06f08da00940f587c7216a09ac33290e083d70f9c0378d17073a105c0f58b6e882f006400f80230662090c6198cc4873b1bc43e2839c881311ac232878f0b290fa6ab286a2864f193414f846b003209a419381d31a2a52a467a83e1132e059496d8cb487cf152c0324393881e1aac2fa41fd83fa019400f90bd07d107f61c98065081e36340fe8065072601bc1f480690032008c1f2c0f707071bfc4364333939a288c16489ec865f104c2088333067e1d72193c327065e0e0a1e6c295078b00bc96343bb8b362a3219ec33d0fe60a7a1c9c065070b104c56c8a9d09922a8c882861f13b10c4e1898a73070a270a189c313137215d44db43138af215fc52d43038606110421e8e2486073874225901285d3104c20884bc8447104c312861913ae441454041fda50616220f5c6f91ab903ae12181ea80cb28fc12180650446041c07581eb8f9a163407440eb8446019451f8107144228e452087bb06a20a7c3e38a43021e0ba43618929112a07ac07593fd136503ae1118a3900ca288451f810714821eec14f87c71486043c17483510d8607ac49388f3124223e436e894700de11ac22f8409004a006400f802303fa03ac2b68c690aa21d4c2de85b91eca1ca43958485275235220f5c0250032007c01181eb01d631a2174ca41148628841a88a390f7628d42a694d1124e23cc17481e513660eb428c42e9947210442dc85731239)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c4c2806f13c60bb421d8065081e268c046820d191e26f40f08f571eaa561c72a407181d601a400f84e513aa01c414f420780ca103c7d1824300b6104c2088bc514ea194c698875d150903ae207801f08a6007c037806d081e17d45b7406980d2103c2fa80ea80d303ac03485fd003e081c2728663194d081e00f806f05aa2dec1728c52821f007c00c802301f21434078410793b60b2451840fd93ba0b24519406980d203ae2fe801f053e1394305406984e6019402d846d08d6117c209840f00d2092c5e280eb01fa19c4a53839319fe13f43f48a6f0bee1bfc9ce82331f3d03f6034824b00e22dea075c61b00d101de032876d00b501a6139801f00ca016c3d3806f0826103c5e282d509ca01c422989db13b201ac36e897707a60d5c49090cd0bee1c04acc89c6803f01dc032805b01d601a400f87e50fc6041a00fc01f00ee03ac520806500b603f40758a41003e092c2099105099213a44ff834b00d229243468a3880d303ac03b801f00de0bcc032805b0faa1f343e9810f00d20972075c0770826007c882824b00ca016c037840f0822523403480eb0faa1f343e987c70992148c10386ff09d242fc1d340eb80ee01bc00f82f308264414236846501d60da411183e90d5d088e1228223088601942078d6f06c9091667e80eb881e007c1258413220a1324037948d00d2006401184e907c9007e207801f01d6091403b806500b61e9c4e58a411a3a188451e8a3b1b06316caa689eb149219dc35283c3073a26ac52189ff280a314449f40eb80ee019402d87e501d61f8c083840f003e091685e948c844701942078f9c82a727644fb82c9145d04260bd8ef280ef28fc111826102a628fc032805b00de11b4235840f0032007c011870d0e3a1c8428a84fb0f9e1f6c8cb948d0ac6162c3a08077048a042411c8315079e20d210ac02b03af05ac661415382a6019402d821504c2075c150871d232e09243c882e10fe109262098153042a0984032805b05421c748cb81fd0c1228fc122846d004a1044124832f021109260a9821504c2019402d82a10e42103c51f948d00de006400f82f10282092403b42f1881e28fca46801f047242f2150ca3f0447088c5444261947e01942078d6d088635c210ac71315f9075e51f81d7232e105c37c838483af019402d8413174628fc037840f0032007c360873303ae2a24390948d0be2162c2b1821500ee0914084823904930b6c12d4109821227d2122c065081e136a10ac40f291a01bc034811083af088c51f4153947e019420781531ada075c2098019003e088c1248215291a3d54544813d0dea01dc8cb9105048a2a0484f861514ed0926032840f02a635b40eb84130a0e0e1437f909f048a465a10ac065081e054c1118d6d03ae016c7f78a890dea13d48cb84091fe616ac536415380de104c20781530a1e5234034821503fa18245e3421583ae01942078153291a04f4840850f042a465a0a9c40f291a110c0a9424580ca016c236845f0826103c3ad85f882a7104c20784d50bee054a117c01900460e441cb80f082a7103c0328d7103ae13548cb8019003e01dc0fe84e702a629dc27a834883fb01940fe805a842b1bfc1c241fd8f1a162a0ebc065081e35bc51f84431ae5054e33a8a6080cb01bc032824500da0f9a08fc42f086223b2074c2db04c102ce24196eb00eb4e6421b4065854202cc2a5806500ea14445b7407583ae01d407480b30b0e0a8420987f50fe21c74088860d0c120cc43c69196822329dc6c28a80816702cc1dd811f0222008c08a82148223075c236846b00ea02cc07582430e1a03a41f3840f0e3a465c3a087e308ca13fc2ca84530f4e054c0fe833d14e629c452d8111137107f60eb807501d2104c05980eb0fc6047c235840f07ce114c23284ff0b2a11b4121870d0e3a465c3a0815304920c8430486a90c1a08bc308831305e207f43d38a59139a288c525833313da1c1c1a681011ad242b219ec1d700ea03a420980b301d61f8c08f846b08be159c20783e708a6119427f859508da090c386871d232e1d040a982490642182435486770c220c4c178872500b207f43d3833d0f0a28cc54989dd13f615341648fe8867b24fc4198118864326f45428a8714a22b8c535424983ae0f9c20780b309fe01d407487e301d611ac22f845308ca165423682430e1a1c748cb874102a60c4c011801f023e045408982f10e4a016439081fd05421e9c01285fd064219cc132824906820ec408c882f127242dc3c48a5914ce29ccad189c2864301bc20781d707ce114c1788023003e02cc27f811f022a01d407487e308d603ac232859508da090c386871d232e1d040a9811306260cf406685fd0e420c84357433d8bfa075c03a80e901661f8c23580eb08ca0f9c27f85950e421c34121846d1ece180c7c18321a96a1a8a0a9c2a103ae01bc236845f03ee054a178c1d708da11ac03a80b301d6090c38680e907ce103c38e91970e821f8c23284ff0b2a114c22f811f05420764631815382a6073c0338093071a19ca0fec4e507cd047e0eb807501d202cc3f180eb05421e9c1f3851709fe142c4c58981131a260c4bf897d0dce15341908727125e17a43a740b3854201bc20781fd09ca114c03582f100ea0a8437481fd09ca02cc03a81d701d21fbc62d82a1023e07b43308a6a823f01d41db81fd081e) (ReplayFast.packedGroup 6 0xac424d97690c8e479c16a85df0d5257ac35190cb27024a9a124cd091a0a0a7c13082c31e7a111423b82490cee0b84755891928ea1a4482588c3117e08d41e087ff101e009414e825310be0184a6482470c550b8690b826085ab4c4c82542cf8082419445294bb1c125762150c79316810a7e79e93d11e750a6e352932284e3080c45a42619e7a09c41308f391e8a01ec45e881722fa3942130cf3d04e25d5424182611e965a4c7a9426184c22ca2138cf392ebe09c40158e5084e32ca479e426787e23c2a130c02d1e75092602086271e8d01c600c847524fe2f6c158849b2e1224cc5e5873521a24d0419d832b066a14fc03842478bc64822122d54504834194b2f4233902e22f4397423186ee24aa117c16f2b4d088e18383090fed081e11e90d083fb1dac23c958504e6443c82f846f166907960d1849302d24baa0efc1df03ca07840ee8b2a83eb063c9e2853702b507b645e974a83cf0a0484a419d88925a020adc01901c200dc0ad934903aa099c92e4153873e534a0a3c047091e4c1c00292ec82434e5c11d4111a302034a087c0190482091c013410780320f5cb7340fd978e424ca3540eb8032474cb9987a081d30d3c3aa891080eb120c03a8918811b1bcc268952480ef51ac8688bc680e701f42a3946680e30744627406fa91217a46f9406b82ca01a6945943e80cb394c779405ba8660622012c6912eee4f9408183c123f1008e138838704d5007e962826a8033019402d801f00d200643ec850b19fa01aa00cc0190db600943268973004629da035c01900d629ec3758a5680d7006437386e5149d009600c86db00d21c3400f806500b6103c6af9197004629dc4b9875b0a162a2c3738a5280470064034801f0dd6142c529401980d2019402d802500321f743ec8a2c803301a400f806500b60064011806b00de1f44285830c80df0094518806f00d21c3400f806500b611ac22f8413081e104428585110e3a13fc2b38a23144e1fc451284a90a9a42fc38584b71fe235dc6ba8a0f118e465c396880903fa18043048a2a80df01a400f806500b611ac22f840f08ca14443f287cd144e28c428584ff0ace288c33e85950a9a4012035c0690a2e007a012c01f004a0d341a784e500d2007c28b8976804b01ac03481f5003e01bc236802500e601b4038407380d2019402d87c50fb2158c08880690de201dc4b9406b80d21c34032805b08da11ac035830b0dee465c03987cd0e8201a400f85170a160064011838901e501ce035830b00d21c3437b91970e4a0f6c00f806500b6104c208851109fe1fc420481fd217e007c034850b0a2213fc039870b08261824235845f0ace0194207808d20123fdc6bf900d09c2138c07485a3200103a65358a170c0e1804837408d803e01a4285851109fe01cc38584130c1211ac22f85670a2e01942078a810c0617fc3028d6b1fe63fc40468a17130229341d981012d1d0236032840f0b463fba039c4130c1211ac22f856700ca103c5328a4b14b6297c2a68ff10c064022038c0e904e101ae00f80690032008c14d4069803e01ac046807300ca016c07e87ed09f2103c034845f08da01c433580eb0e2255343c691970db6144c22980590f4e158207ec06900e2019402d84130d4a1822035c069011a01cc032805b0fea316c3f74069811a01cc034801f00ca016c3d3806f081e2a0c5428a2b0dba0d4407e8a6b08a61c6c02c806b124e261440281ed0e6e22844de83ad14bd03f60348a8300e628ac1a8806500b61e9c0468a850dba007c27c8a5f0e36248487788fb0a0a2942075c0710c9a01942078d5e811b01dc038407380e2019402d808d0fc201cc075814721a22dba075c06500b602343f0806915010236046845f08da01c4032805b0faa19ac07e8593021d023600f806f081e0c9c038806900ca016c3d3841301d603f435287e90c1202345418a85130a294453586dd07a643c409040fd88da117c1c8867081d7361c046c07100d2007c032805b0f4e104c207845300b2141427987eb0d4a18245418a85130a0f2452f4071803e01bc209840f0032008c229806b00e226ac84f80f680e3067400f806f081e114c03580190046023403883a301e101c607580710e2202346c1846d004a466c174408d80d203ac00f84e500ca01c402d84130c121aa404681e701fa041c30e40fd82a603ac00f84e500ca01c402d84130c121aa4046867718b6360c3d384b901fa24fc491871b06a21ba207ec06500b61e9c07e89fb13d20ee4a0240fd80ca016c3d380fd0e4e50520a9c0eb003e1394032807100b6104c30486a9011a360c0a941e7833a007c037840f08a601ac117419d81d601c46c1801f00d21394032805b08261824354819d178a1a2c4e2862113c10236032840f1f1501c6032840f01d6007c03780690876081c4f182ed00e23f447e984832096128c70188bb114a15c421b8ecf000202ec7858e6e80e301a45418071150a1b740758207003e13944ea83550e0a0194207843b00b61e9c235845f011a0f6c3f487d514d62a1c0f389a30ada15447f88ffb1aea120c25188c3117621a445282cf086e1c6c11883c300924d720f3c207072e278a046c06900e201bc075820713c60bb400f84e513aa28ac16489f3011a1a3c357408d80d228ac5428a83003e019402d8a870fde0ee42898985011a079c9fc408d803e)) (q (ReplayFast.packedGroup 6 0x58ac44d88a503d617a49b184190002189c05984350c0e010c05f849080874e8c45d906516ca4fd4b9b8043033e243c14e886111a907ae0328483274658ac234848300ca4e8cb158415013607ac02397371c5d162691b8579aebe15e49e880931ba915e6baf93d10af1161e07a851b18fe147a2bcc047082a114c2fa825d1bfa37c42f493f500ea30bc5d782c90bfa1ad460487e517610a8624b82a0817f02fc6ea456d8302493a2b1c4992c6513263549054832f120c9d188bb114a22f444d883b231a16c420681672bce14a41a5965b0992156431886330c9e10740008005086e10d4a8f8709032e41c20f5c5b11bae384cba7843d032a4efc0f545618dc2248487784ba8abf12a42ac86e723fd02a60548b108ab7126c1dc45518b0a18b4b4445478936145623985148a5b0d946524523832a14668578e4282ff14dc0bf43718c820a0c982417f82fe0dc228bc4d11be5145629883b88a1b063c978450b8f5a2c920e6c33f06720734b5444ff9e06354475244fd88b2472a272c13701c205dc8a942b9989a058215ad1c504de0ae415a84e489f7390c2648e6689e7120c2068e6b2caa390a274c3772a4209bc054973889cf4efc7c944e5828250ea26dc4ed2cc90bd62d88483094a22ec832804726d64c5c21e82d582f6011c24182f51e060634140849705a9134675f80671f15132620684830b62129445e8527118a213c45d88b71076059cb3b819b02965964ae444bd994a3b1a25ccea5194a3bda236c19508d90d9e0268366896f3b246528fa2892310542f485f508a62bd2238cef7277e3e82236cf01277e3f1a235c49728fe45aa234d2171bad119600a937e88bf125c1d6840888630654b37442f8c820a0c1bb9269160904d6019804d01c2009c114864105060e4c0bb8125068204d4b5342e59f863e441728ec4882f2c9c7624413857609aa204c49728fa41fc1cb43a39c72011cb9b92c3092e399a1bdc0d525310d2e040938c85df125c1d142e9805e5ad2032c0651e7908d629388f481cf0dec234406585de019411a82e91ca20d2c073844300ce3aac02384510c9248049f2977700ea49942698137051e137c2fe845d0812147c19e827321b25942208c45124ca134c22e8f4f17d6176452282072179039e07382e8881f114409b924d22a50e460ca828f24550d5e9348390846b3ce411a8de506ae019490083f1026e102624184430d72058c8a792a68033006461e43e78032157a1f2c0190d75042e00c810a87a700642ad43cf8032585a1e4c01912650f1e00c92e88787006484243bb803252aa1dcc01923090ede00c92e0876700648a543ad80321cd21d3c01927dd0e8e00c9338873b006483d4397803211c2013c019004d0e4e1b982b704d90e4600c8283179e18ec24d89330576574c8e295b706f208b42ef86d90d4614e407543638b1e03aa073d26700cb01941ab8feb1e75019611a835700ca039c1c88f5c81cf08d41cb8de900ca019c75683931ebe1a9c31d9637088618ec023848301ce128445d906525864d6c2338497032a245c7ad929d1de5039e7ac80e70b460d8a133c77704cd0e5e1ab806505d2019c14483970d4e0e721d0cf851efd0e7601783551d550e5e03282e90697019c1a541c58a7a07121a5cf472cfa3aaa032cf45046a0bbc1ab834b088601943bb8f3b04cf099c139972284cf197445e8d4880cb3cec017848304ce31f4ba984b102c64164032434b9bce0d2c6f4439380ce59f475643919bde0e160338cc087070a9c00f4365803232fa1b1cf5b05ae3d821abc2ef1ca10d5631d843d09063524afe88bb0bc64a14961434b87e25c8a1a4c02101be5a7219ec6a917d50cce489929c865f177c35143138d522ff2183c27d18850bbe1748099060d0b9624482ee8133026406482e88133026417280d5061b00c49e14109852a4fd204ccf3905ca03540848f3d065e0a0401880570886063404c845d05ab191c023848909464fd445d828f20ca22948e2826b26b615c4a6f8373004208a40ca85fd09be50ccb3286a30e1e0d02084d7552ebe0c4c16a81091ed205ec7b58f5508163bccb3b88bb28dd0426186852902110c3603f830d1046419445d8d491eba076c7af430d85ca411c18642d5ac760b947578eb91d5a3adc206912d05aa22ea189c2e506250cc68f4863886270c4c7b2432f85ca3aaa193d3ab27c10c8609b832485af18ec16b43158bd2308ca6e42d78d4a0b5a186ceb91ebe10f418643139d663df42219350861b2edc7a3430b907e488a11fc26f07aa08fa177d047275644b2172d21705ca0bbc0f342f1a6824822172c2f1283a0c2c17882351bd20b94049430b846a02ec6f4975f01250bc6178937b05d10bc6178864d01260bbc11a8de9060f00c4b4242f185de0bc401c929906ba3da47c386af0c1e572a178c2e9164e32947ae42ef81760ba611a8de485cb0aec1778b4a85c31c448d642d59d6659dc08442cfae12177cb08429f8aee5092130c4c32681017e00c8041088a22ec45f92c3059e203c23384970d261ccc02f824b05f21f2c55042498bc601eea3a86910782412c30380410c4e01ec45f880f11861ffc3848445004a0a74129885f00c25324315423584c20b0c79e80411a0a34241248e510c4e0a7c75594752a7e412c11a825300490a7e79e8041049239443138f47272209cc48d829f04c2) (q (ReplayFast.packedGroup 6 0x110c9f488bd102e189c000808504e201940b293b9090658f49ef967d00ae04d46fc84e51df904d613992010c72322caf18dfc80af110c9f488bd102e189c000808504e201940b293b900ae120cb1e889b27be59f402184b71bf23b146a389351dfa3e7c9a68134896f110c9f488bd102e189c000808504e201940b284832c7a4f7cb3e8639087a099c2fc443d9dee57d46f9427188864fa445e88170c4e000404281631176229496584832c7a00f49ef967d008610342ec82710c0a44cc21e863122a2376a21ec2c30e16226cb3e807d0886120c20685171c16106c20e84b7095212d42a785490bca06ccaa9863704ee215c4584271881a120c02184432cfa4f7c313800127d222ec45292cb0bb258f445e88170c1209c421e84750c7a030c6fc91330ca518f69328dd4887b37f40618ec885cb10f47c84271890659f49ef84430c4e0004b1e860900864fa445e8817081a22ec45292cb0bb218f42fc82e504e237e4a1186539802376a138c4832cfa4f7c2218627000258f430485f903664fa445e889b083a17942f588bb114a4b2c20d84a9081a010c2ec81d90e16205c042867700fa4b4c060813d04e2153c2a495530c6e1af441b8119152a2a5c2e886b284e31c2c20682711f7d0b9622193e9117a226c3138001083612c440b967d0cee0dec17294230c9f57a4752463d9f3e3afc7d1913318023bda304d2f704ea580c75e80c31be117669f488bd102e02140b1963d113622ec33b85cd0c7a0b0c32786090c2a1762304c2c30a8a1c2c0b1807d0a2e106c20e84b10bd6179425b81b3264a09c430444b78586145c25b892c8c9f01f497b925b0a2e1494852463d8b9a02140b182730c72193c31e9201099624946fe464f883610742fc84b10bc64f1c95b463dade23e8a31cd2f704ea145c9008df08c63033409e970e829305249ad4625a2be188e00e9686853f4194452829f26b5187e13f94448c3b418c41a4619a3ce0b9c2084269858609a403293cf276e3bfc2d081332761185606290608c23178c7a7460bab762054abc46099d8e019c6fd46059d8a019c6fc45ff83220baa21ec43d1c36019401784832ea64f4463e81691be212c4af48ef484cf10f413345f981263b222f8c1351df9089ea299620825704fc09590dc820316c40b5961e8023040408a816300fa046c4178227002203648a945d9a40237522ded2612c5d16e696780648b37580cae74235809a08d22cac04d11e9164e32391cd1256007402a8413126e0e04091838d043916360c191528b1720542c4c497008e419445280a126b60a3c0ca869d245247d22bcc195245d139e31d8b068723011c83288a501420e449ad44b98e96137c5c4857f09621ef438a851e892309d4b1e447188f611a6bb89332882f149c2d191172a5d0dee75f93d11ba90b961728f9e86673e8c9e88dfc862b19cc3b686b285eb0db4bb4424986da5d9a10cc5b100c9065e0c395188133011c199406f8cb61d0c9da4043aada110c037804301320a1c90b8ebe80df5d540218f9f00860264baf975500de3e2c48c88c310d23afc0c680bb006e48fc048828f04e60b34125955480df3afc7c5845304ba17d403780bd00ca16c46f9825120962ecc5d685fd0d6a1f8c5d8406f95ea2b0c128806e8133026410c80430d223e7c23b909d00ca066499a81751df9026610c80431f3e11dc9328043043202647cf8477013648242f18197030205d406a909504923bf20cbc04304323e7c23b92090bc65d94023809b090642842ce80d504e607640cb8865052224643489777118622fc0818869101e1c2c1698df91a860b5607480608493120cbb28273008e065c432828f26a23f0c348864700ea068c2fe95431f7d065e6b3807b1c0d026610c803708fa065c5b092fb213a05d404c84831dfa52c4a1f4197849211f49328196849308640218f9e84330924baf80430432032491a8691032a0864023923705e9086610c942d00ca015c24193a31176419402397570c4e0b5210cc0470c4e1a449f28075032a0a3c2fe821905eb0194b9b975708e108660c0924b025e031c22e846304360864558869d1f4909260238043049248dc032973716ca5d5c0ca8471050f11dc9048287031a2aea124d75f00860bd46f88f8b1a4611dc124920885eb011c04d891900ea22ec45f85fd20ca203c9ad819505ea019406a97372eae079c23842f5832a0604baa825d08a637cc2fa8a4704a22ec435a80610fc61f94aa841eb979648220cbc09b017f00dc96d818106f5010e02180bf032e329476280430552065c05f8043008e32947e082e5123217a4348970d00ea22f414785fd1136191c20c954309623efc0d081a300ca57a477e4197817e010c20b804308fa492c0329347017e011cb9b809b09060b947df94dd078e22ecb978efc817f010c15480bf00865d7c0f58065194a105425b8ebd032e05ec25c41eb8302031c55982730906329420a85f5096e532c48c8315154e22f42a995bc817f010c15480472ebe010c0f5806500ae2d94bab9737032a0bd405f41eb8302492c09780c708ba118c24181eb0b42086c0ca935b20ca22eca6e41eb882a17d4023862709061284ba788bb032a086c10c8ab12586459458b40bf89ce3bd2021c483008602fc0cfd6931bf102fe021975f27a238aa021c57905861624032975f090616c49d188bd1176) (ReplayFast.packedGroup 6 0x4f448258fa51f3e17f431d86a708f25c24338805f1d7d099e03a802b16524f447c54225828a17d403a802b1652246c3668163272209cc02b93d1209634c47d28f9f0bfa191c153976925b20de49ab82ea828b01d40158b2900b2120c7c592f7066501d602b82671bfe322c1128075028a110c2418919117a205c41d84d3007609b41398647054e5da4175889306da058c1728dda84db1ae4ae7816900ca4f046ed4267828a1144923826d028a01d41338273026e11448f38411003a50ec179915a84db015c0a28075123222ec45284510c92099c139806705860bfc2218d551ab2356c76593e52eee1a442b8828f09be0654303802504d609b4b3283432605099e03a814508a2089422184832b9e0194066923b15a60b9c57c4225828a01d402b822504ce37e42658c8b0c8e0a9c2ff4267923222ec8328075028a48043028057044a0fccaf58065287e3bf203ac14500ae099c1aa837b04e60cc46448df1191609d46fe80750c76376c1bb826f007608b4217433188a2110c241840d123222f445d8817231a2294198813709a6499492384611f2a507c77a81690a520d2c89986510002156421a85a125250cc6228805704ea01d492384e51e0101d648c88bd1076205c2218483081a05a4294834b22660004002807528b605343008731077a0cc21bdc267028a110c241837b2c7a1ae4ae7802902c605a403291551bb50dee228844309062464b1e86b92b9e22ec000816300ca229421a813d09be134c2c3435584ce051402b8443090637fc7cb8451123222f489184d3248e54943578fcb0bc6306c13a865b0aa61ae2133c14504ce0d546448df1191637e413a865f1bf90d56021920108a2491c49a426780ae051411284430906099c6448df1191637e448c8473099658f435c88bd117600040148163102e448c45294e5086a178c26f83551bfa17bc2f6877086ab196c3a193b52bae0194a278dda84cf110c2418451123258f435c88bb0002058c4528075086a17f409b84d322a6491c93284df0a3e03d4232864908ba146cb038c7b0d3908969038dfe828b120c27f8145044a09cc1bd802f25ee0e1435382671c3601941aa8273021a3754138c0cd04e1099e0a284ff09060dec97b83850d4e00bc112827304ce0d54302437b844a051413384ff06f63e7a248c63b04e6110c48c93e511760a3c96192852c0a1be400f437b84e62464bb495eb117a0db477b8817107605a4172c529029a00148994225ae46051416182670a2e3e7c6f984830d22573c0ca806507f60334b80414584ce13fc248859b0aaa17e41728483088600bc63e84b12c1e5d4c1398919117a205c31d8145044a0dec6fc82bb284654846ed4225805e19340e984430906186403293d902ca351c2f88ec4828b246445d88a520ca230c47588bd00fa110c206804727ca4d6c2b8828f058e184c0a285af0aa61f0a0a2c2732b6e548411281451df9186630c9423259e193a30cd2cf1d8917e62aa82730b362464462884f1176419445e883b0922099c27f84831f163e7c6f985af0bf201940b583e103e20654b378ebf27ca24ec14788931ded17e601981371a6219340e98183259e3afc9f2828f2b6e4714010822d06f21c0c9bc80f28aab166c48c88bb114a22f48c684910c9a099c02b807d0886120cb91963d0d723e7c6958df31a5e000401481692b9e16bc03a8435026e3bdc0328601036a48647d084b10a4e56ec27085550e8e1d2443d459b89fe1244133859b04e617e4017844309065d4cb078c7d0bc612c43048fc51c3605a40328f052bd23802304c6a52a1917e62cd827309fe124431d84431be63e9c48c86a50eda22ec336960525863afc20981372df5166eb9182670886120c7cf8df31f4e2464ae786b9117601940b1816920ca0ffc2e88ef721f606540d8935b1d7d124613380430906124449a8aab25ee17e470d8dfd2eea33449578064892317d4133844309060ba47c58f9f1a6237cc7d18d2d0922166c35c800100ca05a403a8ef70bfa4b641bb95e909aa2c12133c2670c120e1427f86a70c7658da304c267058613fc24192f71232145c6f988bb008e4194af590b11dee4e9403243859f460e146fe443d8b965802133c6190c12099c3bb93b500ca059421e461989fe182431c861904e619340e9863b2ea634c46f99305026e133c0c892cd024a5becb36863da96a008a30cc919117622943d38443090658f435c97230002058c6f9843d086a04dc26792cd02ca186231cc63904e645641338fa68c73110c24186b92e46058c7d384cf04af172c12b460989fe110c30487a70d6a246445d88a50c723e8c2fc972327ca15c4139828f0c8e17f413695432ed518e648c88bb114a22f440b87a70886120c97b96031f1637ccb1e86b90002058c21e8435026e133c966944f0c33137c86c80650b9a1472304c6091f463f342fc85cb199a33440b184b1293d182624192f71f4e17662e58d4c89ff015c7d28dff00ae110c2ec8fc3090600bc9ec80652ea631f40b484b109fd176602b848325ee099c7e544ffabd23c0a22fc2a72ed2117cbb544b78ede43521f9c4512476033409e943b0c3109c635382a704fe479cbb482fd0bbe0fcc2028beb0d36125c39f87a0826b43443514057888619dcb3e93e927be189c45e8001102e021413880652772059402b86051aa213fcafa8dd480af)))) (q (q (ReplayFast.packedGroup 6 0x19c72e814d015239b408e8e5f08ea0b941e38e42823b0f84127844309064e8c462884f1176229446188eb117a226c2d88043002232a465681a50c02186c30b87c10f86107420c87270e92154c00084b311fa07cc21a8831023906962218483274622ec45288c311d622f444d85b1008600446548cad086e10cc000804919e6106c31085e520e21f0439387c2815300440218443090601b403293a3117622942d880090096399c24b863b0d4a139c3c986990bfa10cc26f85c501524e7a0a6c0671cba125c31d814d07c239b435284e70f260a3c5a082cd04e618220a6c0671cba0b441479441032a071c0f881671c8501b600480430022012c7338caf1956110c9698e3905ae39b4b40977727ca22ec26f828f20ca4d6c0ca82688097002431d8043002232a4656844309064f842d188c3117623ac83288a5009639b40a6806d1b96546ca12824d04a609442fe861b09c63974b8486a71c720e8c9ad81a90afe20b43e0889107c501b603680650022010c0258e6d08864f8445d906522c238e40338e5d07c2002424d804d029a092c462884f114a230c47588bd1136168c31d8caf1956120c0d285fd0c36185c3e087c30ef61a8c15f82bd02821b8c72f841d083200042a984350afe59620d2c06d00ca0044021804b1cda110c9f088bb20ca458471c80671cba0f840a688c5109e229446188eb117a226c2d18483086e10cc00092671cbe107420d86210f821f0c2bf85532cb105360088043009639b422193e1117e203c45d88b7114a230c3ff85270b4615cc2a28ca9195a120c0a68dcb2c56546ca12907900c2397c30384df09c600a408a847509a648242f1862b0e2a1c6428e85d303b248641a38e43105e21d40d2877f0b0905360088043009639b422193e1118a213c45d88b720ca230c43485270b46002431d848300da01948b08e3900ce013424d8e5d07c20b441479051032a59642c281670ef6390c351803301c2043e0878c3280db00440218009259e38e40218011008e110c9f088bb20ca4a74721935b032a2d9a025c44327c222ec45290650b46002431d8043002232a465684830f4e1a94025951b284a17f430384e300da094c1288e5d2e1238e41d1906900ca42b42e88405181d01b602180110906110c9f0804b2c56397c23a88bb114a509426f951b0bfa016400486a5117e203c46187ff0c76018408a84d32412178c036806507465c2412e80d7159101b62e8851d0e2a18aa025c0090d4a18ec00880431b9601b400880430b46110c9f088bb116e372c02580650746120c11a404b8f4e110c9f088bb114a41942d18043002232a465681d9009638e49ad906929be15c4081828f292e17f430d85d1181e1a6c3e88c5c80db0024352844327c222ec2d1863b0022010c0a683a300ca17441368b1100da309a0a6c0090d4a110c9f088bb116e149c2d184830b29012e00880430936168c6578cab25a203048bb840303f62c42004c0110886010c241840d1cd6180c9ef862727d2372c000800b0096012402388bd1c72019c72e80091cce4b4c24c8065044a39b413c824f029a390c29e81c7184109e60338e5d07c212649f488c30ffe21a445e862905a21c64147814d2aea5102112c043002239ac31380471c724f7c6e580091cce4b4c03284990906110c9f4860300ce397445d88a52596137c45e80490096002c000840d044a093c0a68e430b8a4e520a6c5b1107646346548cad195e32ac17281672cb614a41a5951f1cbe05342ac84b32bda21f42eb4225a5a601942d88e6b27d2137c45e883b0b8a08949ca96b11c86557ca20400980860044735848308864fa4461890d0c064f7c6e58627008e38e40338e5d1176229496587ff10d201240258009000219346548cad081a080c270822724ce18d472f95ed0bd623f435e892110b20a4c3fc824f0c521c6413c429385261e0c34242798c521c6c1a8827905a50b9eaae814484d3190414195d304d10b9623a918d0696596c31684b125724d84a7042678c82099a136c6a50ba22f0a134c26b00420074114861d030650ca133c2832a4108966128b0f00da2f020e0c5350a660bc20d5c531092e170cabd414588ea18ec1418356820b11d48d340eb892e167c23786a280eb4b6493b405f923222ec45288c3121a110c24186030c5e189c965867f0af65bda02ec4790c761a9c153827f256256dc5ed91590df2177c116845e80af0aecaa14025853a04140d5401180ea0094884891b00be00ac020844309061034ab3953f209622f445d88bf049a094c30088a5101e5094008805c804b00940a2805f00ea246c0b1939104e600ac02084430906559c45f880f00ba04548a9802123cd00960a2805f00ea00ac594891b0d9a058c9c8827300ae34a46918d271f2211cc32393812a7e412c12682530bfa009475e849b0576104c1c986a3281e08b407585cb0ecd051603a802b1652246c02b8d551ab23e5c7e1953f049a094c0128ecb03823c0c0b2861500c9017e03a802b1652017c48d8169221201941128145272209cc02b8267021a1a9c9e884911d7d099e22184831f4a3c0cb1581b527c23f22112c44309063e2c77a962b036a4f847c9414580ea246c02f81692212058c02b84430906051411282672c5633049f0826884cf57ac77b42259f4a59a47e5405f84ce089403a939104e600ac02b84832ace) (q (ReplayFast.packedGroup 6 0x9740d58ac2844b002411292cf1d850896352864d038200247618fbd1f6a3e7479f944d02d616cc1f0881b109a10c40f841a98352372a0fdc6c50632150c070964e83d7038401341dd8f924fc20e0c1bb00123ee20ddd75f021906ae6fb82511f1d06a61288e5c821b00247314071ae1204343888070834b0024761414d8826005c0a24103866a434446740eb8b9612da059c473076d02a613a86b880f7134c09b80f480db4194961935b08ce15e202fc7990c89015e0b3965b0a52579c2af404b8e0e1c2c2c040438b4643e2008c7210fe500260218483088600440048e69123222f446188bb231a448c4759065114a012c02b8dcb00824f7c82594251cd617f426f805f1c721a449fa9161266e06541478e670a3203ac732877b0f2616c40548e6c80bf010c00880571b96002448c804b27a2397c82585fd27be39ac45e918d195e32ac02f8e6700da39942399381098a46d4321932d263d01b673485b100da0ac42648e6d24d654d4721406d9b96076472e825d01ae09445638ac90b8a1ad202fc0430022002473480571b964f7c735849b1232012c9e88e5f209617f40ec88bb116e230c47588bd090610342d5805f1cca11cc03d82b100da16ac45b852f03361544b13407b9b96397412e80d704a22b1cab08ac880bf126c2fe81d922464634293864705761a8c3bd858501520654736833d22fd015e02580430022002473489191176229483288c311d622f4891918d0886015c02f8e67092e01ec71c80470d224fd4a1f97770ae206541478e4309be17f4075853d0b2e1dec3c985a11cda02a42df8e6481531d2c3de87bf0c26077427e865480f7015c021801100be399c24b8009194a397c03d85151cc901ee008804300be399c02b8009123222f4241807b1c86071c118407b994a397c01a804d00ce20ec2068529069618b4b3782bb032a550c0a7810e80bf012c02180110012246445d906522c238e46528e5f00be237a036c3b90a6e390a02fc0110086002473489191176419402591611c72019c72e8057093616ac2b988b70906149c27d86472cde0aec0ca83770b0a4674b0a877b2365015e025804300220024734891911762294461890d0886120c735805f2dfe189caad8e67051e000471c944126c6071c72f84f311bd012e0218011001239a448c88bf101e22ec45288c311d622f46548cad0886120c032804b1b9601049ef904b284a39ac2fe860709be01b473380571c721a449fa819502060a3c8fa80eb1cca1dec3c98e6d0b5e1d2c3de87bf0c360b5202bc483081a44e49c58e65036a390c1a5862d00ad01b60218011001239a40258dcb27a2397c82585fd27be39ac48c88bb114a110c24194250082419420684e100da38e4348929d053e06a42be8e43160218cc03d82c304a22ca412e80d1015200a456185130a0a486203dc04300220024734804108864fd482586070c024f7c6548cad053a01ec2f3885e8153372c72e825d01a20944563406d8ae622dc6578cab081a126c0368e6502e6173472196270c5a503c15d85930a6a528435181bb0f4101b624d8caf1956120c2d185270c8e189415d86a30d3a1dec35a85850ba206542c9404b808600440048e69123222ec45288c311d622f48918ca9195a110c0258e6b00da399c9698e39008e1a449fa97770ae206541e08103051e137c2fe860701d647d43bd87931cca39b42d7874b0f7a1efc30987190cb620b416391f680db010c00880091cd2246445d9065117a226c221848300da397c9b18ca52b5a000471c8419253a12c4af48e4280db010c008804b1cd600247348919118623ac45e918d08864b3c71c86912eee15fc2bb84df027a48042288e65097239b42e88c270a421f34615404b808600440048e69123222ec452844300be556c73392d31c7100260258065008600440548e6b0166399c03680410012399423c8caf1956110c9e897371cbe38e408ec1c1079102a6036804b00ca004402180091cca11e46578cab088656a49e888a91cbe22fc90484d90bde17b4b5b91dd220501b6008804300da02cc0548e6681670044021800906ca3992054c06d0c7600440218dcb009601940048e65195e32ac22185ab094e22ec83291611c72133cb818191026e59b401080df01ea4c9c011406d8022010c6e580091cca39ac0368e670c4e011c1e18e3880db010c0088e6b0c06012c03280091cca110c2d592011cbe02cc00095f90bc60dc2025c0110086012c73580091cca01b41b28e6680db010c00880a91b964f4472f806d1c72012c73580091cca32bc6558443053605cc7368e4316e64eaca6c40a9808600440368e39009639ac0048e65088602a40d58e668153010c008806d1c72011c0048e652402397c6a488bb20ca4d6c94e852280db0044021806d1b96012c73580091cca0d947338479079214cc29a8caf1956110c9e88e5f09960a6c9a08e6d157e2dcc0098029117e457c40791c31cb901b6021801100125d04732404b8022010c025967d1c71012e008804300123994ba093df1b95002602180110012012c733806d195e32ac9e88e5f08ea07aa036c009008600440258e670c76110c2418dcb00da01949d188bb20ca02a471c83a329c641a4721828f078e199ca9040a98886120c00880431b9601b403293a3118a213c4618869117a16c4004804b1cce125c6578cab081a) (ReplayFast.packedGroup 6 0x55045d98ec10d4a0d9424d8fb31f5a16a45b984852c3e2eb445e82e902c60f9c44d82732dd9017632681d300b9010e09a80411bea010c0208faa80870104730804100863e3405395411d810516a8182451175029e0218041014e3e6c69c864d03a60512053c0410056112c0538fad090a168c9f09127117a09cc40b94510576090e4498ef8814f112c20a80411f1a04d40538fb30d4a114c89d40a788960b9403281b51df216bc2538071a24a5142021c04100e23b040538f9b089e122401f802b04863eb40eb806503ca3be42d18475224e536ca818273117a045401d8bdb231a010c90c424388ea18ec1ce8ef928a2205440b9065117a353c14784e71f66113cb4040a79d8200fc24486a71a6634dc31d84150896029c867956905b209cc032809f026646fca28819502c63be491783310a7a119c12193cc80e3010416880411f3619340e9807085a3126c35382b126ea1dec015844b05a23eb424285a30a4e0ccc9de819522360192168c6a72c524e2c7d980650b5e4ee40b5881b102e4b8c84388bd05120b42053c03f089600ac96480a725590cce242910b0941010e25880428663101469d430b802e109a179d34116a90bc6892917885cf0aec24d869f0ff645fa15ad6c70169053601f81d6826b04d40208fa8826b0ad45938041056a39840a68f9b08920b9c09a8faa85cf16e4172cb5f2899053632681d302990b86425884910764194a2e42dd8332068477f42d780164baa0f5c03303d50af62da85ab20450ad60208fa900823b0415a82bd00ca010414282d5278a3eaa16ac5b118521b5477c42b585aa0af402080d31d82019432681d30c7612241418d391cc20ad47cd802f089257f49ec85e3260a3eaa15ac29308a20414141863b2a760ad216ac64d03a61a9c153827f2ed20b8495585df045a2fac34d84972c0a4a1439f90cb0eca17dc149934085a3178c2ae42bda5360af2167c20d01e90b1e0b4950128450afe18b825a84930a3c12442bd80823ea415e804124ce39847cd802f0b9a3b042a5848918fa12c449242bd80823ea402092671cc23e6c0178ec1053f3eac2a5848918fa522c25888bd027a00cc90c881728463be214dc5a30a4e45c4a974293806a11442608c3884f304f4a1e40438e86010a138d1cf1b4e05b412d4269a2ea39e2130c1b909b5093e35f970484874a0c08187a1168104361e7825a8083043416186cd00ba0102118d35b0382002413c8f7082bf123c023824e813302644a28005250d0436020815f2eb6043209ac49b08f218ec15d8283179e0dc4ae98b85077604d20e0c1a105b9057e0af81c1008208c400492011f3908c60e08041005e002479f854b04623b0c97695f51df508c60048d3f036600bc23c8545079214b429b8fb71df6122ca7481652a1e2054aed92e3001620e445291b70bd6179421a814b0e6222d20e0c1c1001237dc02082310082002469e8d410cbe3e72118c44123ae4a8c406821584e61ddc32e415fade2010207dc1bf0f3503c61f085b303e101b62d28e94808301040048fb4808301040048231008e03ec17f824304d201b407886a704c237dc77d8fb700560792078ce0503563c246dc921a80db11d490482ff04e208540b786a70c7600246dc806d102a202c070803b08ea37dc6a0802b22de4b9c9a18273022a057c5ed838b01e1085623a83c7008e123c0048df71e7e08547db427188ea482417f848f0012359470281ab268636e401593192bee531a136d13327723bca121c0fb046209a4121826d001209c4023848f0012398c79f8efb051606640b3829284c311d4904863b092e51f45a0879904c109b6004826d04e34a24731426d81362df47314269a4ce03ee118824304d209c4229948d001209b47ce86a70012060c5b680fb03bb05a477d40fb8d4e060c5b682890c7603840da837500da2264a2f83450a9e154c2f18c27187e4a140ee80fa84db020c353826c84e309a4121823104e200247ce843f0d4e18ec144829b20ca4b0c9ad8467092e4a140ca85e3122e4b8c13c92a48537002440a944d1e7d09a61218269021a11f484e429385ea0c2a134c269291a114c12186a7046218ec136847d051649fc5ed86f9070509e6023800925f250fc792426d8136033c57c4269848600249a38e62849f0664185407184fe01c2121c00900823e3a0a2c03b028908d686c851e8463010400481c1059e3b0a0e0c0091f1d01060048fb5038208c401c84750082026c16192db253249948a24231808204340e0863b0506341c23a82c30012350401d9265248e07ec0d58df708765b620e0c0091f6a00240e0804105865d7c086809b0462002411a8f9c8463002422980d1046108d60048d41005e341c14180470c7604dc01981fb1df6508c0b4814703ca2054aed92e31e7e3edc25885e30306125c2e3944324da33b20fdd41f16ae150429e84d503f508961f085b3181d070621f8f9c80830024761849b008218ec15d869d0bbe0a0c209414d806a0b9a020c0410876491c21f80091f39010632681c1001201041128ec305060024121824f046a18ec0a6424f8c7609cc6a0814c846b4a8c6494225a4ce01061618009044a114c11a825d03563b0c02082831749010624d863b001209cc6fb8fb51f3a010420982bb24fa04cc0c1801d2a6212c493687e6846b114c32681c101060b0c00480d70463))) (q (ReplayFast.packedGroup 6 0x3b6401580671c21044e8068e9d208200bc9dc8817117a0672036c7a7012a39647c18f711ef23d6c779802f090e01b2022cbe50226083400f87a70ba60964020820b02b21df42d6804518c105662d68041205e3f9c293975f1d2605ac10b944d0e86206c42696d501e207cc7948195022a05dc070891703be05641c09642841716b43d38fd320020f843be820a84b3007c3d385d3041a16b40898041051209143be902f20020964baf8e9284b3149c3be85ad005e05ac5bf82591dd6019c71393bb24de206c3d6884d02ee07c40cd8f2884b35d140bb8f28848b1e9c1058c6107b643ccac98bed18960be210bc02f2a21083600f8f3f02275d7c5f28112840b11e401794bd284209cc0b1866d2c86562a0f0c77d052a2c94ac98ae48227007c3d380410ba60194a188113117a1df440b8fa51cd651347e141138b521e9c630820b0f461e949c4879d21e60f7c1ec8c050e4a2fb45cf819b03c244740048b3b1106140c28788d318aa245462340fdadb600841d1404381a62c4200fcbe5003e30040218fb70086007c6888e67003e3444021804101fa00bc089848705b6587c77f81691f7d044e0048041204103f680690051e261b4c0b488bd102e060c1c180c1155101b60b4961e80872f941638043048a03f400f8d111cf2344465b87a700da32d4161877d008219041418393170a1e8c5f78c61041a048c7408113182a0b2c5928bd50182373c12c8441062e4944620411385062e14320839302460fe410b820506820d2417d805302265814278926c858f03f4122801f18023ed43be87a700821694320828307261e8c630820d03ba2e3a106c20d1649010e12280431f1d09163d38041008a0a3407e877d003e0b1c12282c9801237d2163c0590896114c620428d80123e6a122c0c1164903f610980fc8087187c00fc01f1f6e53e45f28042808b1e8cac995d28087010c00f8ec31cc63ed410782c71df5010e7ce801f803e01141428cc9018e010a022cbe50089082e6309389181d03a60048e60808b010410580451f92121c7338fbf005e16bcb0f8169041e3bfa022c20b090a16a40228e391d8a00bcb0f8169041e3a92022c01f0f4e082c109877d090a16a40ec8041048a093c14a84a5118622ec486906526a641f496a8001008a03a41078e4281d3069c2d4824f169a1c243be84850f4e06ccb0f8bf102c609cc097869703b231845928b3d042e03a460a424f80123e32122c0d116222c943d187a52712564ca6683b12eba2bac5788ae515722b241648305069a0f8c14b81a71a4e42aa109c041014d082e7d080412a4e007c1a88fa5094a22ec45b90650415083e14186412c15082e7c58ebf26a6462c0ca8b671ded007e00f84790eee062c144964324ad03f60208fba814f00247d8401f8f4e0b0c3668041041643cc1fd820f014e0d0c106821305121dcc020864124da141407e96f3003e17ec47f420f87f60a2410590d9218a43ac1b58301041e082c14483fb218a0dac86c8183074a08741bb912e841f141c167420b84160a34b02964307a5082e020820f2712082c122824f06560cf41aa821706b10cf60468ad68657034412e81ab1591093e02093890012093c1aa8217070a16a416dc5af1f7d093e23a8ad718ee17bc046842501a214441dd8b10841f01041058245049e083c1a380d10e1a11d4149808d0c7e2fea127c0411826542c3ce873d093a4ae2122c47504230a24ab8420b8082082c122833d27120d52105c20b086a010412282830cda093c941879d1826085c10883f907de0e141ab80332df656dc841946d08760eec004843326a20692122c4350655082e21a804101a20974195833d2712082c1228aa92eca2c8c16d855316050cae14180410cda1bcc2fb90ff0bba176c19583291b1d10d6020828907f619b4941879d18264364aee40a7814e10d43dd87b318e910d60538c150f5e3042219d02f0b4a40d21a8c5af0b52401216dcb23164a1ea43d58b210a0e2c42164cac915e20b2457240fd85b603f2107c7a30f3a0ca436090fe8417082c107835088631714b4d439d89d60e721ddc3bb201e1694808436388ce0d8a217c4672e25057e0b3815e80bf125c02f43e5891a22b21d1c6d107c90e7624c83a2802b00541ce408d88a20232209c4cf2d951046015973a880b1c2c45a43098ffa12ba06ec30901b9100e385907087e7111c64b43e788925c321f2c6c921510f2e02095428793121cb2a43c7869e1d521dec05107c90c3e03f830e877716bc2d49018874706f491643a180ca3d8a1cec4ad02150dee66d90168217042c27743798796044204ac09506f20decb7a8f7087170704b608eb0870b2b5462e43839c2246fc73d4095812a383c7bb437b8b5a16947b743798b6a3e142d48f7886cb168c74f435786ae16942d78fe286af3fa42d48fe086a30d44588435596422c943d48b2286a32c943d58b22868f2bc42858b2286872bc459087b116490cf65918b210f6e2bc2168d003297a3a52122cacd159e2b2a09ac4d501e901b6746806d1d1d04763c985c90fe5029e6308c5d0f62303a04ad04307410106baf8040808700dc23e9137228a0252020c04100863ea202ec1832bc9010e0208e61026a37d469c804308f219340e980a71f3601747c69541023a3b02053c041026a37d42278e610056010c31d841508a601747c6825d04a2) (q (ReplayFast.packedGroup 6 0x174422884d322a6005428d42db82662412165c04f1f1d0a4e0c585cf07fe43ec0ca93832b9907a6242974680df112c8fe404f83d2013c037828c833b24340ce41e980de07a20bec02d156901be0378193009e05f4165419f852a0f9a0bec09302fa3b340be806f0526067c1128093009e0b6c2d585f50bd2172c62c42dba3e23aaa0bec17d00de0a4c0cf91f1044a1214ba38f4882fb08940cf806f052647c42e584850bd21124a6e9363117a22ec000889b20ca106404f84b102fa07020a6d3b5099e054a037cfb9044a013c0cf806f029908c62fa8b4283ab428c9a4812503a9053604985f50bd205340fa81cf07162e82037c2db033e47c41188e95005e545c40e890704ea17a403742318462067a0d2c1a51db508c62f491f1047652cc258841f1cc5089e2279736833f067c0c98fb9033f08c40cf804f0519067e1188225090a0bc4113819e85e3013c11382f1085a5ab2178c2270462089402785a30bea17a462c8bf70ba23802165c5f50bd25234b74422784620894049804f044e0b2c03280090bea17a40bd81cf174206847604231809e08c47ce42e7881605b4919423184620b6e02781ab04ba17d42f48bc88463013c1188f9c859f102c0b6976c84633ed41188fa88503208c0514231844a024c11382cb1d86102c03f848b0a4e0a040bd81cf071608c45ca8823231a21e479f8efb0ca2059cae142cb844e013c06396ac844f089c027828d0527089c59f80e8844f089c731425f82da411a12cd5cd201d089e0f496bd1f5107a60278f9c8353149cb5292cf2001053655696ac80a3124c0a6404f80a2013c0c9c0091f5d0536015814c80a35d54028411f80123eaa001c003000e089a061d04f29f612c421d849e80a3013c07480c300a2013c112848504ea002403285ab2862573c5f488bd1f56001441d96af28723be2085c00924023a0a061c225009e01440748009090a030c08584a517d222ec00090651d824a7426995e91df1042e90080090b463eaa028c04f044a014408580091d16002406b896700ca37342d59431162222ec2e590651d0657141498e3b04b23a22085c04f00a2002406b8225090a042c0328e1f057a00ac5f4410b84ea002424280650b56573c5f48b110056172c70c4051821639b4085804f044a380424280508217013c11285d10216132ca59410b80121214085843b094622f440b811f04ea45bc6fa411f84ba3a0c0d48b4e821704cc269851b002a040e0c192a080a309d4651404f9f72013c0cb8e6300a237dc8ed8fa881332f5c0c1802101ea0d6c12d82390045014601a804f08a204f404c80c7248a515cbb9943b0982014408592970a4217447de409989a6013c11295e908a200d409e80c3240208ec04c85d10a3600540c180f281333a5480b90311dda0264795404f9e7e040c0278415044a097cad884cb04ba06ac08f82cb02fa0b3c59881e903262d4a167c501177e15d42bb8bd517260f64b7e425f82061054112825f09a63ed42d382cb84ba06ac5e1811f977613e42898511177e2cc408f8bd084bf46440274103a6f6013e02780d7020604446e74103844a013c08184cb009e035c12e8ac92352013c13a822502064a8c21e8e288207134c06b84150206373c72b8e811d1a111c2d38b0315f22c4427c85130a222c2454b8b21023f12a42b0959c8207035c08f81030655047e70b811184a20974564410384ea01f424592a31bd6388412f85a72af2149c316862f102a389c45b82e6809f134c2288035044a3d3c213845d08c60444069811f020651f4163869d2896034c00d8051009e3c6409b908f2c9603da163d0d1040e2a9208fc5e324021144aa688cb15f225a44b38b1d04763ed4293935f1eea405408f8eea822308940268451006a109c231845d02220aec8bf869d0bbe5afc0874111809a114401a842708ba0b1caff90bd026e01ec079835b04b60cd411c962d02210b1e7a7954d0476178c90081631f6a3eec317931d120224246408e810c0629fcadd42938c5e25a4995425f9b9e182c70b42598c8e44fc15d8795003a014c8bf965322e502660b48098802b008400a423b84ea398a112cfb7041700247d641f385e245f20cec62f052a125440f88670c2e1a020b6c82b061d044e017827528f2545a082c54d083d02ae1499341020901b60048e88808b11d4932924702da097a021d75f008a3edc5f2801f00da1e9c2e982590b6a01040228113033a010c105823b162222f406b881702ee0384055943303e639d474b8225080e2b041bc41f3a89a3efa0cec5b51d3a07cc8204113803e09640208045058e3e840ce8112858f403474e904108920b9212cc01f00da01140208e591f063d447ad83f1090e0ba2122c495266d0836016820c824300bc090406d97ca01b2106c44b2bf9077eb8a942080db5d7c0228fb7008a01b4089c0091d0901b6022801f0f4e02542e9806d03be0104089820b005e0484004816b2031082e73d900503e705ac0bb8b7e83bf007c022815980ca3dc2036c041003e011403687a70ba6025414481591ffa40ac747962302d600bc0ef87a700824e241448b7f073619b46ce838483bf0104144824502d6303c3d6926e82b3044c2438159033a3a5c72581670a5232c471f80671ba200b422594e72bfa22f42f1918d1a050676017812102d63cb20acce7b200a3c4c0b58cb10242) (ReplayFast.packedGroup 6 0x61c7488fff2066404c01785a5008e2c440f28f27030604d4af480e1283e0424283837523a60d520c3c0fb0a8a04f403987a703b201643a5818702c604d454b8b2302321de441787330e7221fc59292dd15d5061e0c18aa8821315043bc40fb8a8a01cc063813d030604d42a2847f01361e9c0ec805901f61d0c3bc8725075a1ccc39c849d0cee042477d81691cc504265968b8f16c604641df882f10fe24e488e878b128a465207dc1830bea03ec0c3874b021231aa0c3cded1d2104262f48efb02d239e207dcb8d0e963ee2063c183027a04d401987a70a820384b04877906ea321c3d080c721fe304a063c20106fe08ba039c1dd00e502a62f4862f10ed0206063818680e703ec03980091f6501ce07d80730c9a074c10780a901f6002404080730082083c9698ed11ce23f747e8802f059657b410f85e304e65432040c20f01f601cc32681d3010202a62288475006a10a42f68c390b9204f440892770f1e1d6c3f587f10e4213d41fa81890b320804b87408181f603a410781b501f61724039804125a6020405480091daa3b8475385c127d23b74a2c88bc81531224a4588bd1176205c83280a902124d4c0008195010a058c1ff90fa815300247fb8f1f03fa508c80e408181f600242248f9a80e703ec10780730152535c04080091fb1020610780a900e602047cc40a980e603ec05480091fb502a6039820f01f600249698e711da2528c7e8407381f6083c03980a9030604720ffc3f907de0d0208ec5c706b2436403d40a98012020408e800904c202a2040c5c9010102660b49533000a0b5a040c12f03060ffc10e888d00661144269835922a6146c3248721004211943ac80992b6a2f8c5ae854f17cd01ce07d820f001201cc0409027001204bc2b981d900b2171c745901f04ea053411e408180e603ec00490270a8a11fc07d8073041e151400481b525a63a2c7908ee31ff21224a47862f002240a2039c0fb001201cc040811d8bb2406a040c009010202a62ec8e82810300242ec8b3f1fe101ce10780fb001201cc743812f0b92060c1ff821d032a00240da92d31fea3c7476f844902d2122467384a280e701cc107818301f600240da8e471cee04740408529081645d492d8e8880e7083c09785c903060ffc10e819501f600240da92d3023a01cc59f8ed480e709d4244942f120e00240398169167e3c32039c275001226945bf80890152205403981ff1fed0986a6b92d304c2134c76e832b203908f65f38c35166503ee07d81dd818e54da07dcf8f041e077407d926725a638f474080411d2609a49a841dd81f6083cb09823d041e06d40ee8fb4847b3ef40c1812f041e17242b981d900b208f212fd00f079a3b920a4c48f008e04bc0c1821d032a052400292ea83f310349698e3d036a0cf472441138bd2044a07dc20f25a607e407d8f991fca39cc7f08fd71da648041498fd281f707e407d820f25a6097c7488e3d1d023a347498295240209a48f7425f83f203ec10785c725a6097c81d903d2062405c776827524020f34801425f84be0d0c7749013205a48047ff96f926a10d0e1ff827506863ea414a862f008e411c34188230ef6448c5ef87f084bf40e413a825e86873b9476d920109ae3b5a0cec19d1039097e81c9015205e4804b46900083f303ec10792d303f23e6481d903d202e3bb4206825f0a5206d479541f9830607e219ec52904bd0a86206825e83f303ec10785c725a606d41ff90fb032a07e47f28fe71fae3b4c784862f081a1234150935a83f3083c2e383ff21f606540da80fb25a607e47488e3d1d023a4c724848f26a6103431782a18696208a0fcc20f0b8e0ffc87d8195036a04f4969857303b20b4415081f9067a3ba48098f2702d2075219ec059047a05a475484d30657184440f423d96fe08f459641f99e5205a40fc42d184ea3ee2150c2d102d207e41508fff1dd20f3480942d19e523c5c75483cd1e1d0a86044881d102a241c83281f9263a4d4ca6541f9a02a075477540fb841e191c150811d01f6225c1d381f90aca484a150c2a1041e4b4c7cc903b2062405c74a8eed04ea4804247858b05a10c662478390837311bc21891b0823b191c2e3846b092e1e4c65c83ff0d32311487d811d0c1a06e439086d729690a862a280fa84c300cc2e3813d08a2499426983590856118c195808d054243fa11ec8f70b7503ee10782610066171c2358497027a191c18c845124ca134c1ac8461197a03ec1958341296a51b411e869c865700cc1af836917310c66107826588fe004624b83b905de191c13085c708d604f40c1888d026a1024132822d04d652d41fc831721f600441d74135863204d2132c183111a125c1dc82ef0c8e09842e3846b081208b449b832b04ca52d41fc831721f60ea4008c58f00221de2195c4970772191c2e3919d19721a7c1c0836321f5083e027929b041d0c1629485271e350c06244969e841f013c933820e85f70a54901420f85f60c0410780091d15083e027804100123fe41bd902927d2083c5f288bd1e42516480f42fb85f6013a0fec5d103f90c0602782fb1f7909e60c1827885f7060c2e8804107fe1db43f887a505060eaa0eacd81011105e60bc81d480af015c8c942f9849e3e3a165c44308923f420c3c18704f1000e0b585ab090a573cb0f84170ca2000a027c2cb009e093a178c183025e))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa108c4730a6e156a0a6c14d051905ce3b586ab04210536012814d023e03a4004861502e63ec403280090d9a445439788bd102e46fc0b2865f2da233c20b9c06500123ec400480631f5d05360128173023e00240748fb10a6216fc85281630299087e29885bf214a058cb8d91be84173d040dbc44f036e522a0b9c025023e0024760820b007e05cc03292412e6d05ce0b980091df2536483288bb2e3108760e090c0841f11cc26c8568804b009412742018b8a1aca02bc19b0a4e168c243844f0e5e0ccc45e88bb24221e048c6883b116e18d402b41f988ea190414193452eb24d8418a41ed864e5362012c025059106a60d880b0834f56ac221939a834b205c41d967f277103060b883fb04f60ddc08983a50dfa1de432580c0808b01f42439291000e587a012c28d008a00920c3d7571dfd05467a297571e0104c6116826a822705c40a840458262485c3668131022601140318065018a061cb7181a51ccd061e031818700c9069622285a30351044e90b81a5008a069c2228d51279e187c35581130351069e2228d510352168c9e78e9a834b485c730804581060114031806507f603143268677054a09ec17e86ad0ba20b6a022c487008a4ebc032404587f603140d3807105122e1402291fa826304c40fb4187a4723982098c487005604040048ec1001234cc69b818680e3002478e80710e5d0096012813103da07e40d28f4682630a34012820103f2012c107806500120864098821d242e00247238e850a525d2c45e918d24d6156474587432a5904c690b80091d0a071c098420f8a4e01940048219093657ac0988195043a083c90b80091d16113c35483330ef62fd210ec16302ce552c7234131801204c4730420f8e96105a100c02503f2069403241fd89360ac431180b883f3189405341eda42e39aa0f2c0210205069e06282a504f6463a058c2a52c2200740584025851a0094082404b8082064a012c1f703da00ac01f848903b2113cb8c9475004a22ecaa285a30a4e0794832824d04a6012c04f81a707820a7442f882d19ca31e49594145889e00ac24485af028a5a02012c02b007e1224227971928ea22f445d8b132a8a205c832824d28a2027c1e080ff004907de14380e8830f00ac01f8489089e5c648b38187162507b60f68489050e01949d780e883db0a1c0fb8e3903da51420fbc1f71c82069475c41f7abd638dc0d28ef283db205c45e974b1d55055613e976908d205541dc41dd8a4e4aa20d4d5a9273258c20d2d3bb102e07b20c5d06511761cba0c3c2411175053611991be82930ddc07081772b4e50cc8ef411d8a5614f427440118292007c933801f002203ec2e486af0f26125c08e4149802203ec178801e823b04bc22884d306b2163432484651e9e1c8490a83e8803f007c127801f1f1d046624283008183509c95a401f803e004406086af2e7e03ea060c01f0c8e173420997031b2600846b1408180123fc200fc081003d01ce0048e82803f007c00880fb018209e200fc073003e0a32089c5af06c9021e13a819d010d04268339352803f01cc08f801f01d201ca00fc01f00e601040048183002203eca9485d121f60654760804100123ec42a582fa803f007c039410580123b0200fc12f0022016407d85f50f4e0ffc2e8800903265c2c00f40818022020407d407383ba004403987a701f71ad402086b280e73e7473180730082004435985d101f60304008810504e62e14138410580823eec7da94bd103a21a440a92d30082232c03e80c10816369c8e78ccb0876092c1319483059a588c4288679161e2b742a68665163d03ee03980411d8603ec7dd40739f7a398c2fa85d1027a01641ff8f9d005e3ee411d95171032227412c801f8bd2107c25893930e86007c59c8c0d161a431c57f81f71739007e2f4810527250046008824f1f1e00460089267002201cc00f961300224a6c084800900e6004400f92d31d8204240398011003e06d407480091f563e6c0178489001216bcb0f81691df104260088073003e4b4c02081a51f763e7407dcfa90a964d42063c489090a38fa008c07300221e9c228813d006a134c0c180f301ea047400a8234802307740638f95018e3e2c0638e5d194a004406394a31d79031e0088193018e0a3400840c7818e03a400840c7967e00467c781dd0022031c2848ee8818f004403987a7018e062c2e6813d276a364c1ca810917f23b0a063c011018e11fc13a807300fa04f40c1813501f6044c04992d31ff63c3c7f78ffd0e9605a40d4919482271e9c76b8ee51d5200bc3a58169211245245c685a50c5e1de477382ef1dd503ee6658ec2818f1a1c71e401180223a4416880111d223ffc80980c7098636b46d7813d030604d48dc848f297a0f3440a90390b120992008c0c70b8e15cc09e81d900b200442a2814d04762ccc5f385b702310046063847f01f63a34740801103f23a4a07dc47f018e026c039827501f63fec12f8011205d03ee13a8183036a171c3a581131e1e3fbc294816916ba2e341cc8148818f03ec03987a7021240b407d80730f4e04247fd8e8d005e403c6cf8da3027a076402c80c704ea545c1e28a97103a2054148811910d24194417935b078e08dc1a982d2821300cc09e84c6818f03ec0398e8d1ff6403c815802f2a2e011c40a9065253a031c79140fb81f6151409e80730f4e) (ReplayFast.packedGroup 6 0x34e432f4039801201047d880d7001204240618fab00de009405f803904a200247d6844f2a5e22fc4078061022a002469b929925b602f40b180651182015c25883251df1030e06b810900123eac0e980bf090e002469c849900724a6496d83d3017a058c29293610432030a088c0bd2759035e06b806f004a002408f8e610082232c004802b020201947d685a32a82587c760816918023be206bc04100123ec4037802501ae062c91940d780123b040378025023e0b0c12e82510212010408880d70432032c1008ac6822312649a2847503a606f42e396a926c24822084c06f051902fe03780bf0049032e161811080df0b24016806f097e032a083c47b0771032e065806f0586024c08240ffa9d2066408440cb8012032c6fa40ed8c820a0c04040cb81965d6c06580ed001201047d8811f0432121c10685e308fa0024142951d0daa058c07f8ef8817f0b0c05f40eda9f2032e0048e6100de00240168041020e032c07684bf1dc1032e0d980090082046c0658ec082370024016844b2d9a45bc770901d1b32433c16c4107805a112c020810706e20f0c2f188cb2bf9046611c8c4e820f084c004802d08964fa4b6688bd04e6205c320864d03a63eac69c945101023be2076c02d08964fa4b6682151179032e2258489291605f445d82c525c902d6357804e812300dc0ba956f012211840ad408183f60ddca3b406f849e032c90b80cb00de0094016844b010201041e180b50012232c07682bd29ce22f440b889b0836107425885e301d250840b196d2816b019420a80c5054a09fc320826b003a08b405a84670b9a1ddc23c86730ace13342fb4081804a00240408fae81bb419410e40cb819609f403793c5019701bc012844b01ba032c42980410232041c08d814d028a3ae4ad985ab117a085489441458896214c020811902890536020811908963bbc0a2d46f117a0854b1f411b963646940ca811b215e087208dc1b71e85041e22596f110a5032e71c80dd004a032c01f844b03c9032e06e806f004a032c23c803f018e00b422585cd094631f445d84b120ca4f2c733929d1c8503b623c81728197009407680cb004a037408d40edad2239a206ec06f004a112c07488530012010406e8ee1089611e4298946f117a16fc48540dd8896214c23c8531082a122401f8b1b234a037406785bf0822019422981e315e50376225848910a611e429885c3121652b2065ce69008239aa038c70f020d01be038921701ba01c4012806f019603b402092371d6e16c4016844b082a532c67940ed819601bc06e8071004a48dc07685e9005a112c20e960d113a3ad445f974a81db48dc012844b005a105402094cb083a227445f96812e960c4c75d40cb80de037403880250196010491b803f089603b40a2973703610516016844b029903b622585730361032eb8b802480df037403880251d8a00fc2448041005a112c037923726c606a2037c489008201bc06597171ef63cbc58d933681971224016844b277e0654a7791a5022a208c9bb832480df0104065818100de3f04225908c80df1224016844b113a226c45f920500dd037608f8071004a03740768eca81ff102ca7380ff117903b6076828b08fa48dc01b8b7d16c2058c243802d0896102c75585b1274622f444d841d0bc63a9407fd18d0a524db41a540ed882a532c0a240dd823e01c4012844b007e48dc06e80ed02a23e0c0f693e101fe3bca0a8c03f08965d5cad797371e6603fe45e8a9f117d03b601f8025089603b407f973716fa061a07fc03f091201fc016844b081651bc45d88bf20ca088c40791a529764b9ca3d8299052e03fc1a9820a81db5c5c01f844b28de22f445f889b101e054401b919e81bb0094038811f246e5c5c06e80ed08962df47a397571e0503b62258f872eae4e9cb938f3481bb0094038811f246e5c5c2b9803f091201fc016844b081651bc58d88bb18fa05f40768801234a52ec2598253049a03fc14782990362082cbab8b7d19d20374b778b4a8417342486441b19e8a5d5c23693a683533decb9b903e829b10547c097612c1901c60388025089601040748853029a18941728064829b002402096692035046e063969280e3046c0a6802501d2047c03880a70896121c9de8065005a121c03e80090896102c06281b128de22f440b889b2842514420d84b10352058c18288790c5a33c415282ea836303140de80b080e3082c08f844b090e4ef47a2811f08961054062807108a604cc0d8816f066247b2105c0092049051601695ec8237009408d820b1f863b2c6aa8489163646940ca844b219e3d1c6ac814505b204cc7e7942102c60cc2105ce6b023700240a68025005a112c205848701d201f442981b328de57b42f285eb194622f445d8c7d102e4194a10820b277a12cc2a488790c6e09dc42a883311660c7c1918cd7023603b2105c44b10a63b740b184b101da353c08a828f27ce4aaa0f2ce512e6e399a0a6c025010359a40744025849e0b240a6802503ca4a7c04041e5a7c6047a0a6c0091f3600940a680e903ca1894032811f0a8e08448ab80090416176415e420ba22a10ec00484a1117a205c8df81651df1079614680e9029a00940f2820b00ca041410f803f0012089c7d6420b83ca082c76241e583ca04145708273054e191c1358021002e59c20f2cec515c209cc153864703ca)) (q (ReplayFast.packedGroup 6 0x3caa084c0031bbd041e0018f16820b000c784410180064052077c0031c2d03a60018fa881cf000c74040d78006403a063c0031fad030e0019016817f000c71040ab800638a2054c0031bd502860018e04813f000c7ce407b80063ef2039c0031bed01b60018f3e80cb000c7da40618006398a02dc0031f75015e0018d3c8097000c6a04027800639e2012c0031ce500260018cb6800f3b0c001c06500ae121c012800300ce004402d8009009600bc22482e928de31f41f888bd09620b9440b94e9004e015c025946f117a205ca108163090e00bc2248c7d096257b42f182e904e645a4003405b804a000c033824e80af001c0128003164e03a2001c00900063b02013cd91000e19340e985f10049007e1379279004d000e032805b00ae007c0048489000601847cd405b81d2015c00f8009000e0b547d5405780da012c02d801f0012001c12780ff00ad01b603980e880b7016c032c009000e01047d8405b80b6012c00f8009091201b4030c02f02023eaa02dc04b00da007c004800708f205cc7d9812102ca015e0bf8ef8803f007c02b805b0912018479c83f105d1018602d800700823d1c00f8057005e1224012844918fa077c258816300c241649534061800e01047a381df02c600bcaf685e32da5015e02b805b803e0184025802f004a002414f401f80b6007c032807b1e8601cc003802500624b6c0b180411e723d1c7a082950536305c25883211de501ee02d801f1ca101cebad800680cb016c00f8007004a4d1c728401f80060094003801f268e01047358003004a001c00f934700c212247308e651cce168c0d3406180060094858801e80b701940128003003e033409e85c72d8900f60cc92ea800f00247d7803d000e2cfc025403d80961124003804b00b60fdc01e405b800e122497b804a807b000c01284d1194a3af2003c007009600f4039805b004a329403081e902090186030802480e7016c0128ca500f63efc7638073196205ec77f407b804a329402d8073002201ec24495ef29ba000445d81f520ca0b7a03dc4bd004901ce01280111e8500f6012804b194a001c01e82c3002201cc733403d9cba012c0128ca5000e399c01e80739c7207a4728403d80961124012813d000e012c65295ad007a399c06380251cca38e429393e100fe02a445e8e6b1076226c20e8419054e001401484b12bd2390c0d1814f192a4c3a01ece5d009656b40128ca500e61124728803d1c7101ce858802480af000c79d400780da001c0258093023e11240128011043201942f4800919e603a4760800100ae5c9c5b2406d81d2016e154802480af5d5c050404b8012000c7cd404585860fac019805a800f14c40038497020e03a201ec4892bfa128c000803d1175001e8c48007000601b40048e711cee024c0cf8e3a807b419404f93a50a45001e0128cb301d1000e001804100123ebc0128045007a00440038064808b00949bd8025007a00440328009240201cc2d884510006011471d849b009a010401a864900963a142428527286222ec45b82bb2cde06542c2877b0d46177c087815726e1012e00480451c76009422880030082192401e82bb00ae0f2c2ef937100460e3403d4045809602ac05f80078012011406180071f55030e004803d1f1902ae06180bf004a042c27280aa81874dec01240bf804a00f4030c01100c9016e06683fb2e02060c09781bf00b64a3a025c04b000500f60018041032600f40128067020900f60fb8009017e000c15380c300ca00f465880608187000cb43801d0c62009205fc00928260092055ccb10012391a02dc01b00b5029e13d83732ed1011690080248007009490080091f56000c053400784ea00f2001c009090e00940018067002208640329295017e0404ae784a5000a09cc45e883b000e2e1469c814901563be4b578fac800f121c01280670022019408080072b9e3ebc012801100ca05ac10c804504ea0f24292941f1e0d02fe001802518323982055c49903f1000e08f800324ce0092037c0ab05821d840734003814e064c0018065004a00440669235020a000c0378065004a00442d080cd07f63372037c00300ca009400880cd2a4622f445d9065017e030c13991230c5e00240378ef88187548c45d9065117a205c00485292cee5bdc003896912be4a7489986ad0b923a12037c02500220fec03780c102e20ddca3187432a920e9432a828f0bc65254a70819501de48c205fd523117a019489186590e8618bc2438009004a033413d806f12a20d2c77c406f87f609ec0894003800600240378fdd1dc240942448cb11e3e05ecae88e8880df00240378ec102f616c4a91848729c602860048ef88007028401280091dc2409400193311d11000e00480bf0006408205fc16b091200242d884a51962339c0e28f1e814301bc998802480df002476084870b62129445d9065001232c407495cf02020004050828f00c309cc121403daaf2205c45e85b1094a115422b803c8033108c37f8018807b009401a957902d65192012c025059100e61bb9172804b00e403780250586002403080bf1cee523413a82511946550484892ad0902121476a828f007a0ad47f940bf80de009401c80bf04ea45f465181f3103a115c7ef8907048e195a05fc0e900c35d5408440578c8e0aec1e585df239100e60048df5032600e408481d30012) (q (ReplayFast.packedGroup 6 0x6540cc8233021e11cc2df853109964c7c2cb877509d65cf20e1c16302ca043c239920e8363123c92c807282cf02440afd20100c903e60008065016702cc04840d58122035410a937b02cd035607c809126f6026c06a40f981f2083c073821302be055613d82f481f3000407c809108ee125c0aa40f983620244000809b0012033c07084d3007614f416182ff153605dc48b83d126de454c07c81c305564c041bf8387079e0bda107c0910136083c11880d5037d08c600084970a2a0242107c451240246440df41278b7e083a000c06d044a069c04180910136068400080cf024e073c118824102ca046a120c493153206440eb412789a600ec04d8127048205ac03242418342124c0eb823180a201ca0ebd259017d00060d38083012248040d881d70002099413c41d7812248040208121036e04a60a381f28003024490080590342105403285a711c6075c40a884911b609b40f781f12b8600041a7874d0251075e83296dd04ed06c62728090834f02442698061248a059e04d809101ab11dc14380d5213504a63a888ec8123027c07480410122020c04d81292e6200440d841298122020c0eb8129005e01040b3847f034e10fcadf81e5076e09620ebc09100820a5a094c09100820a5c023848f005e059c21f81a72b7e04a20d3c1a703c5059e0208091034e059a093d2fd024e2d620d8c453291a09020d3c43f2b7e0be20c6c25f020d05d65a881fa815702a405f9243015505be1d080d72486030a0b3c02f03ca346412c412983da07940eb81b681e3022c181885281230244078809f008207dc089936905f1044e008807281e302442b68060814b05bc09980cd07f604a491095e88123027c0208091014a01840fb85f502f64624036818d05f2019407485e90236066407881670cee044c0af87930d422e1a089c19901e201ea06ecc2d1632460a052c09100c20294036811301d2063406e81990235037601b80dd00424922089d3bf032a03840ba803701d2037601f844119aa4d6a052c0610122037405282a903f102968c482a9015202fc08485e902261aa4055926b11c2236c4838839050a54e422b800b0149044e15480a9231202fc08480ef0bd2123c023843f014a226446d841d24d6001405595390b8a20f492f40dd80c20c1c03940a58332419441c80a52a7a0a3c1b6827d238902460208113034e06c4048815901ba0792048c09b0122016412f80d4836306c408941e9839e09740018aae8363089414d81f6834f39440898e672b8a208c44d8189a3c6087a06ed1e301ba22620aec40b2449044e020811282a704dc0bb81350311044e0a9809b00c2093408980a9034e09a406a81a10122073c084818d02ce2a62089c677013605ec11e81cf022607b40f2812103c606dc249852f02ce169c4a282e12be2063446d81f105260574b2d95c3069e0f740f4804f0fc61f4c25a8b4716921f5c38d411380da026c0bd81cf047a0a7c08981b102ce17a40c68230853f026c0bd81cf047a04dc0c680650b4e17d42f48ba116862cbc5ce8ab1172d04361ad810c853b011c063424d81360aa405481a7017e06842d38179039e04240b3818d02ba174c3548b4482f3026c12f4153899e054c0309099031e11c4216813725ea03ec00a85cb0ad61f6428e41538136133c0bc81cf047a018484c818f08e210b402781370f4e0a7421d811b02a607942f485f51741054e02787a7278a11ec0c780e9287e209445485710bfa09340a9856e853b063c09b84cf01ea4f14286835b073e5a64abe824c82f307d40bc82188537494cae24299889a052214bc09b2e610a4e0d09658847b0b7411e42918bd2027a146c011034d0a2e323831910290a163a5865484e30ddc15c418981c205dca198dbd06ee09c4ad386cb045a46741ea818881e3059c93588dd01e109e60b2810e84ef4d6c083423f80564bb20f5c64105060ddc133823f1a25021e10c802f010d06260c481ea84e7208c83e427181c205dc1bb8dbd160a0cfc19c904c84d3035484c80be84cb059c0b5821284c3052414a83f11261097e13d8377283e05dc2378dbd04de005c13d80e1283e337c2a0817706ee11bc29f82a3209a569c137833f270d09660f992ed024105fe0bf811a84a70d2c41193a4849f011cb88423b84760862065c05901950936237842e845308a496b424b8a720e72040cd190101091e1888348848717bc26e8b54810f028404381f88483000c886423d8382056211dc1f90116067a0d5c0cd00d905e629b81788007000c0d542398006324211bc003207108d60018c928467000c67b422f80063692113c0031969088e0018e92843f000c748421d8006362a10cc0031b9d08560018e568427000c724421180063a52106c0031b6d082e0018db28403000c6d541fb800616ea0fcc0031c4907de0018fb883e7000c80941ed800640ca0f4c003207507960018f7283c7000c7f241df80063f4a0e9c0031fcd07160018fe0837f000c74641b7800640b20d8c003205506a60018e8e834f000c711419f800638320c9c0031ffd062e0018fee830f000c7fe417d8006400a0b9c0031ead056e0018d7282af000c8004151800640d20a7c0031c4d0536001902e8293000c7a6414580063dda09ec0031edd04be0018f0e8243000c793411f80063ca208dc0031df5044e0018f24821f000c791410b8006) (ReplayFast.packedGroup 6 0x134ca5282c30d9a038a048c005009e06d407c802b00fe04bc2949133102a5a940c54045805603e4022826d102a419408d824500d901160029473009d001607c8045013a024404d800500960194074809f005e035c03680a52e62046c0d7827f02d2068c45388af107620ac911824929210016022809d08a2491c002806501d207dc0368527081a011c0b692f8808b027404d806501d20114036814702a6046a022c22500960114048409da40257d404e80910356027c07497290235027604890b1099e57d424a800100fe026c04e840b005e033421d885308f203f40c8877705125b4c2df856f2dda1974aa680c1039e149444c8823156e214433c80a2819b04dc9269702813b480404f403d805e00f2048c011019a033c06a80e9082a024417c805b013a0f340258d0d01d90276069809d05f1035600880cd019e57d406a85bf01f9035606980c126b6208c3bb85d9102e226c07d820481a710540488101018e0e8407f8ef8813b00bc06a92ed01a602741048efc81ab105404880eb1e8d034e017841501223c0c9768f46819b034c06780d5019a031c05581e2819b52f440a9065033a033206ac2f904ea07da069c0cf01a6035420a809104ea08da06ac0cf082a02440e940d3819e52f440c889d082a024411b95cd0201033e04d80830022034c04f8137006657fc22884d300360352061c02b007e2034411933a810359e4040404f8106026c06180e101a2418406782250106026c07080d10346013c0f440e1844a01cc06780c301f2012c16186cd29b2209c47485d900f62de403696f103ee038c045809e819f013c08d40c3809e046c03982250056586c03240c1832a504411e405181c24aac121822d0185013e1128d1900ca01cc02880f9092a030413080f900e6020c04d80d1005600fc33b8171026650f40f5804f17ba0be2060c07301f219dc041809b021a065409481030efa169406781711a260302067c0cf0ba615043ce8b148253026c12f817102660cc2086c07301f21254860882711d203dc08181790ba203e403984952182209c47480f702060ff416d92b319be0b8c09d410380a2051410692b281ef149c88940e389a604cc081827b030604d401080e301be03d48dc95d5062e03da07ec777082503e6000805a81af4ee406b881481ef08a41a040eb87e20f3206bc8b720ca125406b40dd8e121c2c21c821c81af169c29381a103ba19ec9c240cd800208dc14a90691f5d013e00086b1009e078c0f081ec8187030c48192770db24d14977849c81871b04367837d01f902ce141864108ea56dc184830a8157093cae6409d8aae411a04ccd5103e501a610a821f00c6088a00fc283003d00e609984d308ee060484e859d01ea000c12e80688003010400081f6800b00440668183081d00060488001000a171c01d84d3098604cc0c18103294a5a0c07a81350042037c18b91b10c790056008933d0441001601c80010122040c0108015000a089200ac2752d0e0be2002c0050346124c00a803901320192002c005023501ae13d9768802b0244ba4801480d30e7c57d4039807200040cb80908073000401c80110136009406882190266060ca1e80dc80730004048923900c1005604880010b9a132c01d8d9302660614b3880eb002a4d52002c0012e560242000c0010742069c020800103ca00140a4806901650006020806b03e601ac01c8069034e000406b8275018655e440a9065107202ac3238793092e03bc08381992a7a02741b6828f065e45ca061c06b0185035e0358005018d01ae01c8069034e010400084970122123c0358121033205940a3851503ad01ae01c8069000a069c03c827500d6476c0844079820a08fc050403980f20e8403c804103e601e4000853d00d200140d3849701f2031c13a9579102a4194055879323060654077809d051e191c35185df007102ae0d3854500d2020c002809b01a60374055407980d2069c002804100f207940a480b3a3b602a203cc069034e001402080790166078ca8a81f88167069c0868079808201e405981b680f301e424780010a7a01a40d3809104ea191c9c080bf22fa24c440a828f20ca03dc9ad40b38166000203cc005000202cc0e24069834e020c002809b01a60104000809108a2480409480690742035c06381f3020e05bc13a81990b8a54cc06c813706b20ef494b807880d304a4048920108a2000401a81a70106001404d80d3008201a40f2813d02923bcc13a816901122054323906520d20a3c2698f4f058e0f2a034c1290122480400281a7008200040348147024204149218275021655e42e28793051501a60db81c5021e070c13a8068825303a4036804103ee059c0d3810d82d60434000853d04ea55e40ea8815032a4194834828f04e1043600282f881ef065413840dd81f6032a06ac0f7021a01e2061c23101ad001603695eb01aa000402081b1000a04a4090400580020354af581b101ba083c0028199020d00160d8809105860bfc08381a5104600142e287930d520ff423587f10ed206e48ae828f013a03ba002c0050185037600080d52bd606c4048809b049a041c932846108c6001406182af01b90016294816b0b661d2cb6b926f11b6001441c9538849b035400095eb0362083e0a3811a8363083c04881c302ce06c406b82418b7e14c40c890a4841f024416182ff092e)))) (q (q (ReplayFast.packedGroup 6 0x1144003806705f201040fb827502be00d421585e3002201b40b58089103a241c32b845908ae205445b966f032a191caae82bb001a4a54013800f0236071c1bb8225233a58542d385830be6050426f808d0a3d003e0038067002201340a181d1001e42f2013c00700ce013419a832904b642f2012c06d03ee016c0b58254801f001c03382070795003619d832d000e019c026812d04b61b8a003c001000d0016033854500e6485c0ec802d043e4eec40a8839000a003411b967302420554911400d83b20262002c0670a8a01ccb39819500b20764016800503e635440fe8236800b01640ec9217001a018c00780050336084a007d21700c606540ec8059001a00b4161800f09a600ec36682a504f630c41058025004e12640e4837321ba02e418b813926c9009e035805a800b4eec40d9087109a205441c85a72b8658d437380052ce6047cb57814b0336036c0f884bb2aee0ed2002d3bb103655741528004801f056c0b9819303be485c152800f004e11fc03193bb02ae206c2ad90870a4a472c0be8313000a061a016c00d013e01cc020803b248e134c55f843b0bc600b401b82f880734cfc111402d84a203a4020805b27ba56a2006c00d05f200340498073008200b407496c300b500360068037008207da01bc0e91aa2016a006c073001e003440d889f2842193490b8188801f485c00782152ce60992007d673041100368438073001e105490b864d08fe0b0c03980370ab60c4c29280392396003201cc44d042100de3268036801f193490b800f006f1134034402582b2018c0a8400fa42e003c22681a8801f55741529217001e0016002819503f9003e5688214801b0a6410a40058c8e421c42682c30d9a169c93981ef0962045413d96f300d6029c114801729e60e240074001800a00fc8c4800104490016006806480030014000800d004a55b40a64005800a00960128037008a18bc01e877d058615cc0274005800200141114037807e00340328025253e0142012c039001a009401b807f09a6491405f818f00f101fe0068065004a00dc01c8573008a000404d818f2132020c0fa80790192074c08281df0c5e102c14e937280f311ec99980a0804b00e4249804500020034002807f044606fc10c80250c5e57d4858920104260854013852f081621e44738b790bb2084201cc00d000a00e403c81bf2402086203cc4d3001a4914ab680be807301e41618045000200340028223037e086401395f50022084c01c821480f30b0c006809b010e01e41344087813e05ec043956d008a0004006814d0072043a043c2c300220034186813c80a315cc022800103a60144317877d07ca031a041d1f1012e028203cc2c302250146022804f8002193405a40398a5e0b3a00ac53b0e760e5a006c03f002a48dc036817b01f20034022400f81e603d406f8cce801b046c027800d092a003c027401582f60114baa805101f20be414a84950c5e046c01c8079030e00540b9407985f203e429482a1092a18bc14a803900a20b9c1d080150519014617c80f9092a01fc028882b2ebe01e4090862f02ba5d54097407980025d7c2b980f905f2014441388e9092a068c07b80b480a30a54919935325aa042400881c0809f14a4317849504a60c3c00588412a7100e601c800d001f003c9834047a37204c436c404583ee5d7c01f403983320d2c1404015a9f2011c022923703c618bc00a801101421254205807f036a00e408240478002011491b81d2808b0b0c0088001002a01140778047029e01fc0da8181021214a413981db2a3a07e2022c415291a00b4410805a807314a498a845a802b027c01f85c7002a00e201fc00500c100f601f82950d05001602280f9092a00140278051098601e405f8235047214c423c85bf099e468c98f80ef0ad202a43af80470212020c01e819e80f3022c015804501f20014027808708f216fc26795e1264a15a40b18085102a419491980c700f20522045c2c30d9a00fc002804f0986011407c84950136021c23c85bf099e57842b4931f039a1d7c041808b020e0e8401e818a8117026c0228005009e021c2df84792bc2133c2b481cd05861b34261931f0ebe020c99281630149021e032805180a2022a041c4d305e5014604d80f9008a00fc048809d0106028c9dd881520ca1254888828f023600ac0b592eb032a021c36686770096014407480a587e6027a041c09d000a020c02740a3813a3bcc0bc8090813b03e424a802b2266205441c8d0f007e05a49758199114a205c022800501ba030c21d92472919024617c8087805603e424a8005009e0a5491989311046205c89993bb07e2020e0da811a808b020c043804501f20014027809b03c607e40488193024e4454a6b81f3024210ec9a781e481232f840f9403d82ca00f2041c005009e011429880f90b7e02440418127222a429c077810908764d3c0544083810e001404880a10106026c0cf823b005e02a407792ed04be0422048c091000a013c0228241013d024607c80ab01f200fc0438045092a001404d80c701e20e840489259007a0654857810681230e840b2818c810f07dc07c8495052a09d4498881f0bc60b0c0028045010646d4043819e808b03e4002809b008a022c04886770106034435780ca81230be4022c065008a022e0028072808b07dc022808b000a013c2e381330122) (q (ReplayFast.packedGroup 5 0x974212954d178d00b6b728017037a1724b54801125a612642818027a29a02f400c401f8932437200cc02500e5005e00c81bd0b9216643cb84990b2e14ec00891312d524b4c00f96ab189e007402a80170e42148430784530842178493b401f837a1724b548499003216643cb85970a76004496981c9003e1c8486e402581d2008e17c806115ce016a00fd6b10a3a1484229842100e900660de85c90b321e5c24c96a90255005e091913c8023450c0298055003a004c00d81bd093200442309649111224dc02e90dc802312641dc846f0022450c02a938b2412434415d83ca802301049c58093013d003e3cf81cb001d002e0058010801f0f5c05b400b80ce001a004c073000e002405d8b27194a079c04f4009804e01cc0168009000e126429e81c722da01342b1806707da002c1bb8c21056e0acc0728161194a43740a084ab013e1b8c00c845104c60da435788fe801300b4039800b0962001c00483772bea01940b5801f0c82341c133828304de008400b80af0046027ca1095db24e2206c21d85e3210e003c01283668047001c683804b005d007e039800b0046001a004c0730016002400f402f88a2013403782c101660a0c5c283d7015a0ab2004c22700e6001c004802d194a0a0c040402d80e6002c01684cf00c900b6030826500e600b404f800b0962152caed402d80e6134c005402780e6002c00380410045009611796350401008e652801f89a6027a006c49b0c4641da000c0010359002e006800700160104652809e8017008c0c8800d0016027a007c007194a019c0088641050613a408e852519da1d0c3b68095042d002e0038ca505062e140338137004605dc019800f00ca058c0269421102a20e400590bd023614a400f82bf29e5002e0038067002201b4007802302c610ecaed92e3000e508440a88a5107232940bb81b30816019403e85e5023603a402d8529091a4b2cafd88510016012431b93110805003e00780608047003404f800f00c2001c013813701ea019465292f3004241640268033076604940128317004614a40178007194a01340198067002209b440a8839003f190400f4023846619048e88022804f001c033801100da001c652800f25e6009c0048641050659b41234027800e3294033905925e603641e1800d005e00b4a878257004e042a016c007194a0f0c112402781f6010a012c00700ce0044b2b8208801f001c0078b271949003e0068007001e00945938192804b001c0338011006202ec1ae864d0316055c2fa86af0522183c8bd400fa83a001a006d245000e00d4033801102be00347a784510bc630e403082f903ee09d4012400d80c2) (ReplayFast.packedGroup 4 0xf44351927725de011c38f93012c71001600280068023001c24c8010802b14bc87e400380060182009c037000d004600382b117d6177c60140058082000c10f81b703ca05ac002400face6001a001d217000d00060038057000200440de849900064d2c2e38017017a04449b3961d001e006c009801d00e2005439d826f027e023c10d401780c2004402d96e505f24b4c0398ae701d1000e00096e501f65b949698003037a171c2cc84ed0032058c00b801f066a0094280850300ed00960b181bd0b8e166427696a900ae07fc5fc401f803200940de85c70b3213b4b548057003d00960b185c7027e0fe45fc4017837a171cb5496e500ae4b4c24c975d002e04fc1b08bf8803306f42e396e525a607642b9825d17262f0c5a98bd500322f4c0128175071e2e9a012c7b307362ea200cc7ab066e52640fd400180ae000200bc119068100069698001002e06f42e484f72dca01ccb548499229a02f4008802480035b942e487a725a606f40ec8573005a0064001825d08a652345da8b91175a2eac0fd88f111de248c42294d106360c740004019adca0044969802708ee0062013d6e525a6000c01680170496137c0de85c92d52004424c80272ebe08ac55f8073084a00a421d805b005e00e4073402f81d216f48f24027805e1404013402f8d5e))) (q (ReplayFast.packedGroup 3 0x65c0308003001601cc0cb800723b607da003c041000300040114005800e0004049400385f2000600380050c4a016c003800d000a0004001807d001e019c03981f70236089400a80e8801b001c00280011196031416186cd00ce01cc02d822501d2012cad488ab11d209fc30f8b8501621aac0ca913500f603dc20090b300c900160368005001e046a002c0070026000c0b2806700e600ac0428815107200140aa814a800b089402081f7000e0014033807300061134ba4809e800b0014aae8006800b001c00882c30d9a0ac424c800300ce01cc002844d013e003432382ed045209acbb48c3100be4c8401085df045a) (q (ReplayFast.packedGroup 2 0x1b40018007013e002402580570016203440b917d0cbe07da005c00100da000c8eb8008800f1514004802b00fa103400284410366010402d848d0016205440c88a5101e22742c8942506de48f41a285d5022e1bac003400b800a53a40bf4007a612080c2024001800e027c0058073000a0104a7c8000800f) (ReplayFast.packedGroup 1 0x3a4001975500020182001c09f000a06ec000c0070006000403680090056476403240078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36216 : (runProg 6 (evenMask 217) (s36216,get4 s36216 0) p36216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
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
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h52 h56 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7746 u104 104),(R u1 Z3 1)⟩,⟨Z811,Z4440,Z811,Z811⟩,⟨Z1649,Z5671,Z1649,Z1649⟩,⟨(R u52 Z2597 52),(R (R Z6805 u18 18) u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4696 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z1958,Z5968,Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R (R Z7001 u99 99) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1253,(R Z4870 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2258 108),Z6286,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2981 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4096,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u94 Z1528 94),Z5177,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2403,Z6562,Z2403,Z2403⟩,⟨Z3225,Z7480,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7789 u99 99),(R u65 Z31 65)⟩,⟨Z828,Z4516,Z828,Z828⟩,⟨Z1752,Z5767,Z1752,Z1752⟩,⟨(R u52 Z2662 52),(R Z6857 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3639,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),(R Z4758 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6030,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2857,Z7035,Z2857,Z2857⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3859,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1372 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2274 108),Z6348,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3097 108),(R Z7369 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z733,Z4168,Z733,Z733⟩,⟨(R u94 Z1545 94),(R Z5299 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2435,(R Z6606 u104 104),Z2435,Z2435⟩,⟨Z3260,(R (R Z7526 u18 18) u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,Z7835,(R u1 Z92 1)⟩,⟨(R u91 Z977 91),Z4580,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1822,(R Z5785 u56 56),Z1822,Z1822⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6899,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z384,Z3692,Z384,Z384⟩,⟨Z1199,(R Z4787 u8 8),Z1199,Z1199⟩,⟨(R u108 Z2145 108),Z6094,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z7086 u18 18) u82 82) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z611 108),Z3885,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),Z5066,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R (R Z7405 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z761,Z4244,Z761,Z761⟩,⟨(R u27 Z1570 27),Z5398,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,Z6666,Z2464,Z2464⟩,⟨(R Z3289 u56 56),(R (R Z7554 u18 18) u82 82),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3540,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),(R Z4636 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1891 101),(R Z5849 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R (R Z6950 u18 18) u82 82) u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3747,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1236,(R Z4811 u8 8),Z1236,Z1236⟩,⟨Z2181,Z6158,Z2181,Z2181⟩,⟨(R u57 Z2949 57),(R Z7143 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4024 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5111 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z6458 u99 99),Z2367,Z2367⟩,⟨(R u94 Z3193 94),Z7452,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z783,Z4348,Z783,Z783⟩,⟨Z1626,Z5474,Z1626,Z1626⟩,⟨Z2537,Z6773,Z2537,Z2537⟩,⟨Z3305,(R Z7661 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7757,(R u1 Z8 1)⟩,⟨Z816,Z4460,Z816,Z816⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨(R (R Z2641 u99 99) u116 116),Z6826,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3596,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 Z1136 94),(R Z4712 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1962 37),(R (R Z5974 u18 18) u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,(R Z7007 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z550 91),Z3817,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4879 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6295 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,Z4112,Z712,Z712⟩,⟨(R u94 Z1532 94),(R Z5183 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2415,(R (R Z6570 u99 99) u104 104),Z2415,Z2415⟩,⟨Z3234,Z7487,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R Z7796 u99 99),Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z4532,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6862 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1180,(R (R Z4764 u8 8) u56 56),Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R (R Z6045 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2894,(R Z7060 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,⟨(R u91 Z1379 91),Z4910,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R (R Z6356 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),(R Z7375 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z744,Z4180,Z744,Z744⟩,⟨(R u94 Z1549 94),(R Z5369 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2443,(R Z6610 u104 104),Z2443,Z2443⟩,⟨Z3265,(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3469,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z4588,Z985,Z985⟩,⟨(R u52 Z1830 52),Z5799,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6924 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,⟨Z1206,(R (R Z4795 u8 8) u56 56),Z1206,Z1206⟩,⟨(R u74 Z2152 74),Z6110,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2935 121),(R (R Z7092 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z640,(R Z3976 u8 8),Z640,Z640⟩,⟨(R u27 Z1397 27),Z5072,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2336,(R (R Z6381 u18 18) u82 82),Z2336,Z2336⟩,⟨Z3170,(R (R Z7410 u18 18) u82 82),Z3170,Z3170⟩⟩,⟨⟨Z768,Z4272,Z768,Z768⟩,⟨(R u91 Z1584 91),(R Z5404 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,Z6688,Z2471,Z2471⟩,⟨Z3293,(R (R Z7559 u18 18) u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z184,Z3550,Z184,Z184⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4652,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R Z5857 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R (R Z6956 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z497 74),Z3754,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1241,(R Z4843 u8 8),Z1241,Z1241⟩,⟨(R Z2195 u44 44),(R (R Z6239 u18 18) u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7149 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R (R Z4035 u8 8) u56 56),Z680,Z680⟩,⟨(R u91 Z1429 91),Z5150,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6473,Z2377,Z2377⟩,⟨(R u94 Z3197 94),(R Z7458 u99 99),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z790,Z4380,Z790,Z790⟩,⟨(R Z1630 u30 30),Z5492,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u52 Z2553 52),Z6783,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3310,Z7673,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R (R Z7771 u99 99) u104 104),(R u1 Z18 1)⟩,⟨Z820,Z4476,Z820,Z820⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5747 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2646 u99 99),Z6843,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z294 u69 69),Z3616,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1154,Z4728,Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R Z5998 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2842,(R Z7013 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z558 91),Z3833,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6314 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7356,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4128,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u94 Z1537 94),Z5198,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2427,(R Z6580 u99 99),Z2427,Z2427⟩,⟨Z3241,(R (R Z7506 u18 18) u82 82),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R Z7807 u104 104),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1775,Z5776,Z1775,Z1775⟩,⟨(R u37 Z2706 37),Z6877,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z347 u69 69),Z3661,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1184,(R Z4776 u8 8),Z1184,Z1184⟩,⟨Z2117,Z6062,Z2117,Z2117⟩,⟨(R Z2909 u104 104),(R Z7074 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z603 74),Z3874,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1384 91),(R Z4948 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),(R (R Z6364 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3123 57),Z7387,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z752,Z4212,Z752,Z752⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨Z2450,(R Z6622 u104 104),Z2450,Z2450⟩,⟨Z3271,(R (R (R Z7537 u18 18) u82 82) u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3477,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 Z1008 52),Z4604,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z1859 108),(R Z5813 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2762,(R (R Z6932 u18 18) u82 82),Z2762,Z2762⟩⟩,⟨⟨(R Z402 u104 104),Z3718,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4801 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2157 108),Z6122,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2940 121),(R Z7109 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,(R Z3991 u8 8),Z645,Z645⟩,⟨(R u27 Z1401 27),Z5082,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R (R Z6391 u18 18) u82 82),Z2345,Z2345⟩,⟨(R Z3180 u30 30),Z7429,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z773,Z4288,Z773,Z773⟩,⟨(R u91 Z1591 91),(R Z5412 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2480 108),Z6726,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3297,(R Z7643 u99 99),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z188,Z3569,Z188,Z188⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4668,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5864 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2803,(R Z6973 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z506 74),Z3760,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1245,(R (R Z4855 u8 8) u56 56),Z1245,Z1245⟩,⟨(R u108 Z2250 108),(R Z6260 u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2973 121),Z7171,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4048 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1470 u30 30),Z5155,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2381,(R Z6538 u104 104),Z2381,Z2381⟩,⟨Z3201,(R Z7463 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z801 u8 8),Z4400,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1636 94),Z5507,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2588 u116 116),(R (R Z6794 u18 18) u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3314,(R Z7735 u99 99),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z7782 u99 99),(R u65 Z23 65)⟩,⟨Z824,Z4492,Z824,Z824⟩,⟨(R Z1733 u38 38),Z5755,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2655 52),(R Z6850 u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1168,(R Z4751 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1999 101),Z6018,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,Z7026,Z2853,Z2853⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3840,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z4891 u8 8),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u108 Z2270 108),Z6329,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u52 Z3070 52),(R Z7364 u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z726,Z4152,Z726,Z726⟩,⟨(R u94 Z1541 94),Z5276,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2431,(R Z6595 u99 99),Z2431,Z2431⟩,⟨Z3251,(R (R Z7511 u18 18) u82 82),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R Z7815 u104 104),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z4564,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,Z5780,Z1791,Z1791⟩,⟨(R Z2722 u21 21),(R (R Z6887 u18 18) u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z352 u69 69),Z3670,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1189 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6078,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2917 57),Z7080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3880,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1389 91),Z5036,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z6368 u18 18) u82 82) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),(R (R Z7399 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,Z4228,Z757,Z757⟩,⟨(R u27 Z1560 27),Z5383,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2458 u44 44),Z6654,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3280,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨(R Z1036 u82 82),Z4620,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1885 37),(R Z5839 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6941,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3724,Z406,Z406⟩,⟨Z1232,(R Z4806 u8 8),Z1232,Z1232⟩,⟨(R u74 Z2161 74),(R Z6138 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2945 121),Z7132,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4012 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z5093,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),(R (R Z6395 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3184 u30 30),Z7447,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z777,Z4304,Z777,Z777⟩,⟨(R u91 Z1598 91),Z5449,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z6764,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3301,(R Z7654 u99 99),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z192,Z3575,Z192,Z192⟩,⟨(R (R (R Z1120 u18 18) u21 21) u30 30),Z4684,(R (R (R Z1120 u18 18) u21 21) u30 30),(R (R (R Z1120 u18 18) u21 21) u30 30)⟩,⟨(R u101 Z1939 101),(R (R Z5898 u18 18) u82 82),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2819,(R Z6993 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z510 74),Z3795,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1249,(R (R Z4864 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u108 Z2254 108),Z6270,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7311 u18 18) u82 82) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4080,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5165,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2392,Z6550,Z2392,Z2392⟩,⟨Z3205,Z7474,Z3205,Z3205⟩⟩,⟨⟨Z806,Z4416,Z806,Z806⟩,⟨(R u94 Z1644 94),(R Z5555 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2592 u82 82),(R (R Z6800 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3319,(R Z7740 u99 99),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R Z7747 u104 104),(R u1 Z4 1)⟩,⟨Z812,Z4444,Z812,Z812⟩,⟨Z1651,(R Z5676 u56 56),Z1651,Z1651⟩,⟨(R u52 Z2600 52),Z6819,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4700,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1959 37),Z5969,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R Z7003 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3811,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4872 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2259 108),Z6288,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z4100,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1529 94),Z5180,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2404,Z6564,Z2404,Z2404⟩,⟨Z3231,Z7481,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R Z7790 u99 99),(R u65 Z32 65)⟩,⟨Z829,Z4520,Z829,Z829⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨(R u52 Z2663 52),(R Z6858 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3641,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),(R Z4759 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6038,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2858,Z7036,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z592 74),Z3860,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1376 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2275 108),(R (R Z6353 u18 18) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3100 u116 116),(R Z7371 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z739,Z4172,Z739,Z739⟩,⟨(R u94 Z1546 94),(R Z5308 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2437,(R Z6607 u104 104),Z2437,Z2437⟩,⟨Z3262,(R (R Z7528 u18 18) u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z7836,(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4584,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1824 52),Z5788,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2738 101),(R (R Z6918 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z385,Z3694,Z385,Z385⟩,⟨Z1201,(R Z4789 u8 8),Z1201,Z1201⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6098,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨Z2325,(R (R Z6377 u18 18) u82 82),Z2325,Z2325⟩,⟨Z3158,(R (R Z7406 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z763,Z4252,Z763,Z763⟩,⟨(R u27 Z1571 27),(R Z5399 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,Z6668,Z2465,Z2465⟩,⟨(R Z3290 u56 56),(R (R Z7555 u18 18) u82 82),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3542,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4640,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1892 101),Z5850,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3749,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1237,(R Z4812 u8 8),Z1237,Z1237⟩,⟨Z2188,Z6233,Z2188,Z2188⟩,⟨(R u57 Z2950 57),(R Z7144 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,(R Z4028 u8 8),Z671,Z671⟩,⟨(R u91 Z1426 91),(R Z5134 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,(R Z6462 u104 104),Z2369,Z2369⟩,⟨(R u94 Z3194 94),(R (R Z7453 u99 99) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z784,Z4352,Z784,Z784⟩,⟨(R Z1627 u30 30),(R Z5477 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨Z3307,(R Z7662 u104 104),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7758,(R u1 Z9 1)⟩,⟨Z817,Z4464,Z817,Z817⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5716,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2642 u116 116),(R Z6839 u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3613,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1137,(R Z4716 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1969 37),(R (R Z5976 u18 18) u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,(R Z7008 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4882 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),(R (R Z6296 u18 18) u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7340,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4116,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1533 94),(R Z5187 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2418,(R (R Z6571 u99 99) u104 104),Z2418,Z2418⟩,⟨Z3237,(R (R Z7502 u18 18) u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R Z7803 u104 104),(R u1 Z36 1)⟩,⟨(R u65 Z872 65),Z4536,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R (R u52 Z2673 52) u56 56),Z6871,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z335,Z3647,Z335,Z335⟩,⟨Z1181,(R Z4765 u8 8),Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R (R Z6046 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,(R (R Z7068 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u108 Z598 108),Z3866,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1380 91),Z4914,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),(R (R Z6361 u18 18) u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3111 57),(R Z7376 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z747,Z4184,Z747,Z747⟩,⟨(R u94 Z1550 94),Z5373,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2444,(R Z6612 u104 104),Z2444,Z2444⟩,⟨Z3267,(R (R (R Z7533 u18 18) u82 82) u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z4592,Z989,Z989⟩,⟨Z1831,Z5805,Z1831,Z1831⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6927,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z393,Z3710,Z393,Z393⟩,⟨Z1212,(R Z4796 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2154 108),(R (R Z6113 u18 18) u82 82),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2936 121),(R (R Z7093 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z642,(R Z3980 u8 8),Z642,Z642⟩,⟨(R u27 Z1398 27),Z5078,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,(R (R Z6384 u18 18) u82 82),Z2339,Z2339⟩,⟨Z3172,Z7424,Z3172,Z3172⟩⟩,⟨⟨Z770,Z4276,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5405,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2473 108),(R (R Z6717 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,(R (R Z7564 u18 18) u82 82),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z185,Z3563,Z185,Z185⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4656,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z5858 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R (R Z6957 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z498 74),Z3756,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1242,(R (R Z4845 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u108 Z2197 108),Z6254,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2954 57),(R Z7150 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z686,(R (R Z4036 u8 8) u56 56),Z686,Z686⟩,⟨(R u91 Z1430 91),Z5151,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R Z6533 u99 99),Z2378,Z2378⟩,⟨Z3198,(R Z7459 u99 99),Z3198,Z3198⟩⟩,⟨⟨Z793,Z4384,Z793,Z793⟩,⟨Z1631,(R Z5495 u56 56),Z1631,Z1631⟩,⟨(R u52 Z2555 52),(R Z6785 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3311,Z7675,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z7773 u99 99) u104 104),(R u65 Z19 65)⟩,⟨Z821,Z4480,Z821,Z821⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5748 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2649 52),Z6845,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z295 u69 69),Z3617,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1157,Z4732,Z1157,Z1157⟩,⟨(R u37 Z1973 37),(R Z6000 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,(R Z7014 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z560,Z3835,Z560,Z560⟩,⟨Z1307,(R Z4887 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2267 108),(R Z6317 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7357,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4132,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1538 94),(R Z5204 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2428,(R Z6582 u99 99),Z2428,Z2428⟩,⟨Z3245,(R (R Z7507 u18 18) u82 82),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3434,(R Z7809 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨(R u37 Z2708 37),Z6882,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z348 u69 69),Z3663,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4777 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2122,(R Z6066 u99 99),Z2122,Z2122⟩,⟨(R (R Z2910 u104 104) u116 116),Z7076,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3875,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1385 91),(R Z4962 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6365 u18 18) u82 82) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),Z7390,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z753,Z4216,Z753,Z753⟩,⟨(R u27 Z1554 27),(R Z5378 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,(R Z6624 u104 104),Z2451,Z2451⟩,⟨Z3274,(R (R (R Z7538 u18 18) u82 82) u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 Z1009 52),(R Z4608 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5814,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2771,Z6934,Z2771,Z2771⟩⟩,⟨⟨(R Z403 u104 104),Z3719,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4803 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6130,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2941 121),(R Z7110 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,(R Z3996 u8 8),Z647,Z647⟩,⟨(R u27 Z1402 27),(R Z5084 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R (R Z6392 u18 18) u82 82),Z2348,Z2348⟩,⟨(R Z3181 u30 30),Z7431,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z774,Z4292,Z774,Z774⟩,⟨(R u91 Z1592 91),(R Z5413 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2485 u104 104),Z6730,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3298,(R Z7644 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u101 Z1936 101),(R Z5869 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R Z6974 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z507 74),Z3762,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1246,(R Z4861 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2251 108),(R Z6261 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2974 121),(R (R Z7293 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5156,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2382,(R Z6540 u104 104),Z2382,Z2382⟩,⟨(R u94 Z3202 94),(R Z7465 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z803 u8 8),Z4404,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,Z5529,Z1640,Z1640⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z6796 u18 18) u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3315,(R Z7736 u99 99),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7784 u99 99),(R u65 Z25 65)⟩,⟨Z825,(R Z4500 u56 56),Z825,Z825⟩,⟨(R Z1734 u38 38),(R Z5757 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),(R Z6851 u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R Z1169 u21 21),(R Z4752 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2000 101),Z6022,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,Z7028,Z2854,Z2854⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3841,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),(R Z4892 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2271 108),Z6332,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3075 u44 44),(R Z7365 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z728,Z4156,Z728,Z728⟩,⟨(R u94 Z1542 94),(R Z5281 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2432,(R Z6598 u99 99),Z2432,Z2432⟩,⟨Z3257,(R (R (R Z7522 u18 18) u82 82) u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3443,(R Z7816 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z970 91),Z4568,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5782,Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R Z6892 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z380,Z3689,Z380,Z380⟩,⟨(R u85 Z1190 85),(R Z4781 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6080,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2924 57),Z7081,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z608,Z3881,Z608,Z608⟩,⟨(R u91 Z1390 91),(R Z5038 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),(R (R Z7401 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z758,Z4232,Z758,Z758⟩,⟨(R u27 Z1564 27),(R Z5386 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2460 u44 44),Z6656,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3283,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z161,Z3536,Z161,Z161⟩,⟨(R (R Z1037 u82 82) u116 116),Z4624,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5841,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6945,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3742,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1233,(R Z4807 u8 8),Z1233,Z1233⟩,⟨(R u74 Z2162 74),(R Z6140 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2946,(R (R Z7137 u99 99) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z666 u69 69),(R Z4016 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z5095,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),(R (R Z6396 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3186,Z7448,Z3186,Z3186⟩⟩,⟨⟨Z778,Z4308,Z778,Z778⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R (R Z6765 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3302,(R Z7657 u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z193,Z3578,Z193,Z193⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4688,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1940 101),Z5954,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2821,Z6996,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z511 74),Z3799,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1250,(R Z4866 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2255 108),Z6272,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4084,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1483 94),Z5171,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2394,Z6552,Z2394,Z2394⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨Z807,Z4420,Z807,Z807⟩,⟨(R u94 Z1646 94),(R Z5582 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6801 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3321,(R Z7742 u104 104),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,Z7754,(R u1 Z5 1)⟩,⟨Z813,Z4448,Z813,Z813⟩,⟨Z1652,(R Z5689 u56 56),Z1652,Z1652⟩,⟨(R u52 Z2601 52),(R Z6821 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3594,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z4704,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1960 37),Z5970,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),(R Z7004 u99 99),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3813,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4874 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2260 108),(R (R Z6293 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7319 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4104,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u94 Z1530 94),Z5181,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2406,Z6566,Z2406,Z2406⟩,⟨Z3232,Z7482,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R Z7794 u99 99),(R u65 Z33 65)⟩,⟨Z830,Z4524,Z830,Z830⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨(R u52 Z2667 52),(R Z6860 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z326,Z3642,Z326,Z326⟩,⟨(R u85 Z1177 85),(R Z4761 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6042,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2887,(R (R Z7054 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z593 74),Z3861,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1377 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R (R Z6354 u18 18) u82 82),Z2276,Z2276⟩,⟨Z3105,(R Z7372 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z740,(R Z4175 u56 56),Z740,Z740⟩,⟨(R u94 Z1547 94),Z5317,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2438,(R Z6608 u104 104),Z2438,Z2438⟩,⟨Z3263,(R (R Z7529 u18 18) u82 82),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z4585,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1825,Z5796,Z1825,Z1825⟩,⟨(R u101 Z2740 101),Z6922,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨Z1202,(R Z4790 u8 8),Z1202,Z1202⟩,⟨Z2148,Z6100,Z2148,Z2148⟩,⟨(R u121 Z2933 121),(R (R Z7089 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z3891,Z619,Z619⟩,⟨(R u27 Z1395 27),(R Z5069 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z6378 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3160,(R (R Z7408 u18 18) u82 82),Z3160,Z3160⟩⟩,⟨⟨Z764,Z4256,Z764,Z764⟩,⟨(R u27 Z1572 27),Z5401,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2467 108),Z6670,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3291,(R (R Z7556 u18 18) u82 82),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z172,Z3545,Z172,Z172⟩,⟨(R u85 Z1070 85),Z4644,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1894 101),(R Z5853 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R (R Z6953 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1239,(R (R Z4822 u8 8) u56 56),Z1239,Z1239⟩,⟨(R Z2193 u44 44),(R (R Z6237 u18 18) u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7146 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z673,(R Z4032 u8 8),Z673,Z673⟩,⟨(R u91 Z1427 91),Z5141,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2375,(R Z6464 u104 104),Z2375,Z2375⟩,⟨Z3195,(R Z7455 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z787,Z4360,Z787,Z787⟩,⟨(R Z1628 u30 30),Z5479,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2544 52),(R (R Z6779 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3308,(R Z7664 u104 104),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7761,(R u1 Z11 1)⟩,⟨Z818,Z4468,Z818,Z818⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5732,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6840 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨Z287,Z3614,Z287,Z287⟩,⟨(R u94 Z1141 94),(R Z4720 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1970 37),Z5990,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,(R Z7010 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z555 91),Z3824,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4883 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2264 108),Z6310,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7353 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4120,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1534 94),(R Z5188 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2420,(R (R Z6572 u99 99) u104 104),Z2420,Z2420⟩,⟨Z3239,(R (R (R Z7503 u18 18) u82 82) u99 99),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3403,(R Z7805 u104 104),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4540 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨Z2700,Z6873,Z2700,Z2700⟩⟩,⟨⟨Z336,Z3649,Z336,Z336⟩,⟨Z1182,(R Z4766 u8 8),Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R (R Z6047 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7072,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z600 108),Z3868,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),(R Z4917 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R (R Z6362 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),Z7383,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z749,Z4188,Z749,Z749⟩,⟨(R u94 Z1551 94),Z5375,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2445,(R Z6618 u104 104),Z2445,Z2445⟩,⟨Z3268,(R (R (R Z7534 u18 18) u82 82) u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z999 52),Z4596,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1834 52),(R Z5807 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,Z6929,Z2753,Z2753⟩⟩,⟨⟨Z396,Z3713,Z396,Z396⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4797 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2155 108),(R (R Z6114 u18 18) u82 82),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2938 121),(R (R Z7094 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z643,(R Z3984 u8 8),Z643,Z643⟩,⟨(R u27 Z1399 27),Z5079,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z6389 u18 18) u82 82),Z2341,Z2341⟩,⟨Z3175,(R Z7426 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z771,Z4280,Z771,Z771⟩,⟨(R u91 Z1586 91),(R Z5408 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2474 108),(R Z6722 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3295,(R (R Z7565 u18 18) u82 82),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z186,Z3564,Z186,Z186⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4660 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z5859 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,(R (R Z6958 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z499 74),Z3757,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1243,(R Z4846 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2203 108),(R Z6257 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),(R Z7151 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z4040 u8 8),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨Z1447,(R Z5153 u56 56),Z1447,Z1447⟩,⟨Z2379,(R Z6534 u99 99),Z2379,Z2379⟩,⟨(R u94 Z3199 94),(R Z7460 u99 99),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z796,Z4388,Z796,Z796⟩,⟨(R u94 Z1634 94),Z5500,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2573,Z6787,Z2573,Z2573⟩,⟨Z3312,Z7686,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R Z7774 u99 99) u104 104),(R u65 Z21 65)⟩,⟨Z822,Z4484,Z822,Z822⟩,⟨Z1712,(R Z5749 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2650 52),Z6847,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z296 u69 69),Z3619,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1158,(R Z4744 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z6006,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R Z7015 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z565,Z3837,Z565,Z565⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4888 u8 8),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2268 108),(R Z6318 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z7361,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,⟨(R u94 Z1539 94),(R Z5218 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2429,(R Z6590 u99 99),Z2429,Z2429⟩,⟨Z3246,(R (R Z7509 u18 18) u82 82),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R Z7810 u104 104),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),Z4556,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1787,Z5778,Z1787,Z1787⟩,⟨(R u37 Z2712 37),Z6883,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z349 u69 69),Z3665,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1187 85),(R Z4778 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2134,(R Z6070 u104 104),Z2134,Z2134⟩,⟨(R (R Z2911 u104 104) u116 116),Z7077,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z605 74),Z3876,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1387 91),Z5005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6366 u18 18) u82 82) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7395,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,Z4220,Z754,Z754⟩,⟨(R u27 Z1558 27),Z5379,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R Z6626 u104 104),Z2455,Z2455⟩,⟨Z3276,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z4612,Z1021,Z1021⟩,⟨(R u37 Z1879 37),(R Z5819 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6936,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z404 u104 104),Z3721,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1228,(R Z4804 u8 8),Z1228,Z1228⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6134 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2942 121),(R Z7128 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,(R Z4004 u8 8),Z654,Z654⟩,⟨(R u27 Z1403 27),Z5085,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),(R (R Z6393 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3182 u30 30),(R Z7444 u99 99),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z775,Z4296,Z775,Z775⟩,⟨(R u91 Z1596 91),(R Z5414 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R (R Z6734 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3299,Z7650,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z1111,Z4676,Z1111,Z1111⟩,⟨(R u101 Z1937 101),(R Z5870 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,Z6977,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z508 74),Z3763,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1247,(R Z4862 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2252 108),(R Z6262 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2975 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4056,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1476 94),Z5159,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2388,Z6545,Z2388,Z2388⟩,⟨(R u94 Z3203 94),(R Z7466 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z804,(R Z4408 u56 56),Z804,Z804⟩,⟨Z1642,Z5545,Z1642,Z1642⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R (R Z6797 u18 18) u82 82) u99 99),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3316,(R Z7738 u99 99),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R Z7785 u99 99),(R u65 Z26 65)⟩,⟨Z826,Z4504,Z826,Z826⟩,⟨(R Z1735 u38 38),Z5759,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),(R Z6853 u99 99),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3635,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1170 u21 21),(R Z4753 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2009 u99 99) u104 104),Z6026,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2855,Z7029,Z2855,Z2855⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3854,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2272 108),Z6338,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3090 108),(R Z7367 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z729,Z4160,Z729,Z729⟩,⟨(R u94 Z1543 94),Z5292,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2433,(R Z6600 u99 99),Z2433,Z2433⟩,⟨Z3258,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R Z7817 u104 104),Z88⟩,⟨(R u91 Z971 91),Z4572,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,(R Z5783 u56 56),Z1819,Z1819⟩,⟨(R u101 Z2732 101),(R Z6893 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z381,Z3690,Z381,Z381⟩,⟨Z1193,(R Z4782 u8 8),Z1193,Z1193⟩,⟨(R (R Z2143 u10 10) u44 44),Z6082,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z7083 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z609 108),Z3882,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1391 91),(R Z5053 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z7402 u18 18) u82 82) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z759,Z4236,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5388,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2461 u44 44),Z6662,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R Z3285 u56 56),(R (R (R Z7545 u18 18) u82 82) u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3538,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4628,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1889 101),(R Z5847 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2781,(R (R Z6947 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z429 u10 10),Z3743,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1234,(R Z4808 u8 8),Z1234,Z1234⟩,⟨(R u74 Z2163 74),Z6146,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2947 57),(R Z7139 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4020 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5098 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),(R (R Z6400 u18 18) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3188 94),Z7450,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z780,Z4312,Z780,Z780⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨(R u121 Z2523 121),(R Z6770 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,(R Z7658 u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1124 85),Z4692,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1941 101),Z5965,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6998,Z2824,Z2824⟩⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,⟨Z1251,(R Z4867 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2256 108),Z6276,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2979 121),(R (R Z7314 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,Z4088,Z706,Z706⟩,⟨(R u85 Z1493 85),Z5172,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2395,Z6558,Z2395,Z2395⟩,⟨Z3219,Z7477,Z3219,Z3219⟩⟩,⟨⟨Z808,Z4428,Z808,Z808⟩,⟨(R u94 Z1647 94),Z5611,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2594,(R (R Z6803 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3322,(R Z7743 u104 104),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z7756,(R u1 Z7 1)⟩,⟨Z815,(R Z4456 u56 56),Z815,Z815⟩,⟨Z1657,(R Z5703 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2604 52),Z6823,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3595,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1135 94),Z4708,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1961 37),(R (R Z5973 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R Z7006 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4876 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6294 u18 18) u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7334 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4108 u56 56),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1531 94),Z5182,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2414,Z6568,Z2414,Z2414⟩,⟨Z3233,Z7486,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R Z7795 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z852 u18 18) u21 21),Z4528,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1760,(R Z5770 u56 56),Z1760,Z1760⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6861 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z332,Z3644,Z332,Z332⟩,⟨(R u85 Z1178 85),(R Z4762 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6044,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R Z7059 u99 99),Z2889,Z2889⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3863,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1378 91),(R Z4901 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R (R Z6355 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R Z7374 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z742,(R Z4176 u56 56),Z742,Z742⟩,⟨(R u94 Z1548 94),(R Z5359 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2439,(R Z6609 u104 104),Z2439,Z2439⟩,⟨Z3264,(R (R Z7530 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z4587,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1828 52),(R Z5798 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6923 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z390,Z3707,Z390,Z390⟩,⟨Z1203,(R Z4792 u8 8),Z1203,Z1203⟩,⟨(R u74 Z2150 74),Z6106,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2934 121),(R (R Z7090 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z3934,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5070,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,(R (R Z6380 u18 18) u82 82),Z2332,Z2332⟩,⟨Z3161,(R (R Z7409 u18 18) u82 82),Z3161,Z3161⟩⟩,⟨⟨Z765,Z4264,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2468 108),Z6672,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3292,(R (R Z7558 u18 18) u82 82),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z183,Z3546,Z183,Z183⟩,⟨(R u85 Z1073 85),Z4648,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1895 101),Z5854,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,(R (R Z6954 u18 18) u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z488 74),Z3752,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1240,(R Z4842 u8 8),Z1240,Z1240⟩,⟨(R Z2194 u44 44),(R (R Z6238 u18 18) u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),(R Z7147 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z675,(R (R Z4033 u8 8) u56 56),Z675,Z675⟩,⟨(R u91 Z1428 91),Z5148,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6469,Z2376,Z2376⟩,⟨Z3196,(R Z7456 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z789,Z4368,Z789,Z789⟩,⟨(R Z1629 u30 30),(R Z5490 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 Z2552 52),Z6781,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3309,(R Z7665 u104 104),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R (R Z7770 u99 99) u104 104),(R u1 Z16 1)⟩,⟨Z819,Z4472,Z819,Z819⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5734 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6842,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨Z293,Z3615,Z293,Z293⟩,⟨Z1148,Z4724,Z1148,Z1148⟩,⟨(R u37 Z1971 37),(R Z5994 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R Z7011 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z557 91),Z3830,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4884 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),(R Z6313 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7354 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4124,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u94 Z1536 94),(R Z5189 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2424,(R Z6578 u99 99),Z2424,Z2424⟩,⟨Z3240,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R Z7806 u104 104),(R u1 Z42 1)⟩,⟨Z936,Z4544,Z936,Z936⟩,⟨Z1773,(R Z5775 u56 56),Z1773,Z1773⟩,⟨(R u37 Z2703 37),Z6875,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z346,Z3651,Z346,Z346⟩,⟨Z1183,(R Z4768 u8 8),Z1183,Z1183⟩,⟨Z2112,(R (R Z6048 u18 18) u82 82),Z2112,Z2112⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7073 u99 99),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z602 74),Z3873,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1383 91),Z4931,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R Z6363 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7385,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4192,Z751,Z751⟩,⟨(R u94 Z1552 94),Z5376,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2449,(R Z6620 u104 104),Z2449,Z2449⟩,⟨Z3270,(R (R (R Z7536 u18 18) u82 82) u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 Z1007 52),Z4600,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u52 Z1837 52),(R Z5811 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2758,Z6931,Z2758,Z2758⟩⟩,⟨⟨(R Z401 u104 104),Z3716,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4798 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6116 u18 18) u82 82),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2939 121),Z7108,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,(R Z3988 u8 8),Z644,Z644⟩,⟨(R u27 Z1400 27),Z5081,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R (R Z6390 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3179,Z7428,Z3179,Z3179⟩⟩,⟨⟨Z772,Z4284,Z772,Z772⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2477,(R Z6723 u104 104),Z2477,Z2477⟩,⟨Z3296,(R (R Z7566 u18 18) u82 82),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4664,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z5863 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z6972,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z501 74),Z3758,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1244,(R Z4847 u8 8),Z1244,Z1244⟩,⟨(R Z2222 u99 99),(R Z6258 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2956 57),Z7165,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4044 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5154,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2380,(R Z6536 u99 99),Z2380,Z2380⟩,⟨(R u94 Z3200 94),(R Z7462 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z799 u8 8),Z4396,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1635 94),(R Z5505 u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2584,Z6790,Z2584,Z2584⟩,⟨Z3313,(R (R Z7733 u99 99) u104 104),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R Z7775 u99 99) u104 104),(R u65 Z22 65)⟩,⟨Z823,Z4488,Z823,Z823⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,⟨(R u52 Z2651 52),(R (R Z6848 u99 99) u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3620,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1167,(R (R Z4747 u8 8) u56 56),Z1167,Z1167⟩,⟨(R u101 Z1998 101),Z6010,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨Z570,Z3839,Z570,Z570⟩,⟨(R u94 (R u74 Z1345 74) 94),(R (R Z4890 u8 8) u56 56),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u108 Z2269 108),Z6328,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u52 Z3063 52),(R (R Z7362 u99 99) u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z725,Z4148,Z725,Z725⟩,⟨(R u94 Z1540 94),Z5262,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2430,(R Z6594 u99 99),Z2430,Z2430⟩,⟨Z3247,(R (R Z7510 u18 18) u82 82),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3439,(R Z7811 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z964 91),Z4560,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1788,(R Z5779 u56 56),Z1788,Z1788⟩,⟨(R u37 Z2714 37),Z6885,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3668,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1188 85),(R Z4779 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2138 u44 44),(R Z6072 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2915 57),Z7079,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3879,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1388 91),Z5020,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6367 u18 18) u82 82) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),Z7396,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z755,Z4224,Z755,Z755⟩,⟨(R u27 Z1559 27),Z5381,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2457 u44 44),(R Z6628 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3277,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3531,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1032,Z4616,Z1032,Z1032⟩,⟨(R u37 Z1880 37),Z5829,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6938 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z405 u104 104),Z3722,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1231,(R Z4805 u8 8),Z1231,Z1231⟩,⟨Z2160,(R Z6135 u99 99),Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z7129 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z656,(R Z4008 u8 8),Z656,Z656⟩,⟨(R u27 Z1404 27),Z5086,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),(R (R Z6394 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3183 u30 30),(R Z7445 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z776,(R Z4300 u56 56),Z776,Z776⟩,⟨(R u91 Z1597 91),Z5438,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),Z6745,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3300,(R (R Z7652 u99 99) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z191,Z3574,Z191,Z191⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4680 u56 56),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u101 Z1938 101),(R Z5871 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,(R Z6992 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z509 74),Z3764,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1248,(R Z4863 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2253 108),(R Z6264 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2976 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4060,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5161 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2389,Z6546,Z2389,Z2389⟩,⟨(R u94 Z3204 94),(R Z7467 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z805,Z4412,Z805,Z805⟩,⟨(R u94 Z1643 94),Z5550,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R (R Z6798 u18 18) u82 82) u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3317,(R Z7739 u99 99),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7786 u99 99),(R u65 Z27 65)⟩,⟨Z827,Z4512,Z827,Z827⟩,⟨(R Z1737 u38 38),Z5760,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2661 52),(R Z6855 u99 99),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3637,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1173,(R Z4756 u8 8),Z1173,Z1173⟩,⟨(R (R Z2032 u38 38) u56 56),Z6028,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2856,Z7030,Z2856,Z2856⟩⟩,⟨⟨(R Z590 u44 44),Z3858,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1366 27),(R Z4896 u8 8),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2273 108),Z6340,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3094 108),(R Z7368 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z732,Z4164,Z732,Z732⟩,⟨(R u94 Z1544 94),(R Z5294 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2434,(R Z6605 u104 104),Z2434,Z2434⟩,⟨Z3259,(R (R Z7525 u18 18) u82 82),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,Z7834,(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R Z4576 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1821 52),(R Z5784 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2734 101),Z6896,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z382,Z3691,Z382,Z382⟩,⟨Z1194,(R Z4783 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2144 108),Z6090,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2930 121),(R (R Z7085 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z610 108),Z3883,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1392 91),Z5065,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,(R Z4240 u56 56),Z760,Z760⟩,⟨(R u27 Z1566 27),(R Z5393 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),Z6664,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3288 u56 56),(R (R Z7552 u18 18) u82 82),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3539,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4632,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1890 101),(R Z5848 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,(R (R Z6949 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3746,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1235,(R Z4810 u8 8),Z1235,Z1235⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R Z7142 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4023 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),Z5100,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨Z3192,Z7451,Z3192,Z3192⟩⟩,⟨⟨Z781,Z4332,Z781,Z781⟩,⟨Z1616,Z5468,Z1616,Z1616⟩,⟨(R u121 Z2529 121),(R Z6771 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3304,(R Z7659 u99 99),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1125 85),(R Z4693 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1957 u104 104),Z5966,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2827 u56 56),Z7000,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3809,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1252,(R Z4869 u8 8),Z1252,Z1252⟩,⟨(R u108 Z2257 108),Z6282,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2980 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4092,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1527 94),(R Z5174 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2401,Z6561,Z2401,Z2401⟩,⟨Z3221,Z7478,Z3221,Z3221⟩⟩,⟨⟨Z809,Z4432,Z809,Z809⟩,⟨(R u94 Z1648 94),Z5616,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u52 Z2595 52),(R (R Z6804 u18 18) u82 82),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3326,(R Z7745 u104 104),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36216 ok36216)
