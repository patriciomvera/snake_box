import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s15366 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 2023494) (lf 1204359) (lf 1204359)) (node (lf 8120639513) (lf 130849266335814) (lf 8120639513) (lf 8120639513)) (lf 68726792429613) (lf 16913031292)) (node (node (lf 84122774184073) (lf 1062927586781134862) (lf 84122774184073) (lf 84122774184073)) (lf 827477) (lf 16980549845) (lf 1135023667417153620)) (node (node (lf 1859747) (lf 1071934784022298638) (lf 1859747) (lf 1859747)) (lf 14967038163) (lf 70926889590881) (lf 8412426952121298173980)) (node (node (lf 16040452263) (lf 15972810778) (lf 16040452263) (lf 16040452263)) (lf 140202833862871) (lf 3260753) (lf 1080958479172468766))) (node (node (node (lf 109962438189190) (lf 9933226064) (lf 109962438189190) (lf 109962438189190)) (node (lf 8389091381) (lf 1071977664975962192) (lf 8389091381) (lf 8389091381)) (lf 140203907735783) (lf 1144021518340046878)) (node (node (lf 2214830107) (lf 1343628) (lf 2214830107) (lf 2214830107)) (lf 1695939) (lf 1693419988264583224) (lf 1117019164512288870)) (node (node (lf 6912598055) (lf 96768030310448) (lf 6912598055) (lf 6912598055)) (lf 16711852185) (lf 141303956250849) (lf 9297933718055750565916)) (node (node (lf 132503030849705) (lf 999887084515360800) (lf 132503030849705) (lf 132503030849705)) (lf 70925010313297) (lf 3318163) (lf 1144046260170244168))) (node (node (node (lf 10134659219) (lf 11006967878) (lf 10134659219) (lf 10134659219)) (node (lf 8523341855) (lf 129757271130206) (lf 8523341855) (lf 8523341855)) (lf 132507124990128) (lf 963877534721294388)) (node (node (lf 52228882915351) (lf 14765097052) (lf 52228882915351) (lf 52228882915351)) (lf 7449731143) (lf 70926889492573) (lf 125354795368476)) (node (node (lf 6789194545579406164104) (lf 1212496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14832853203) (lf 3522841) (lf 9297996768450533867548)) (node (node (lf 1387172460663054386) (lf 11812503600) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 15504023779) (lf 3408249) (lf 16577036368))) (node (node (node (lf 5838725143) (lf 130851011412038) (lf 5838725143) (lf 5838725143)) (lf 70922862469153) (lf 2007157) (lf 131954483134528)) (node (node (lf 10625612834976808796184) (lf 9529671694) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 8043744303020015894674) (lf 70927023726687) (lf 16107765832)) (node (node (lf 15906218125) (lf 1343514) (lf 15906218125) (lf 15906218125)) (lf 139103322218653) (lf 3473719) (lf 9371909845535072895004)) (node (node (lf 1466519) (lf 96762392526896) (lf 1466519) (lf 1466519)) (lf 135255904018598) (lf 13087506460) (lf 135800693194784)))) (node (node (node (node (lf 1597587) (lf 2023504) (lf 1597587) (lf 1597587)) (node (lf 16711622837) (lf 1062970465587003462) (lf 16711622837) (lf 16711622837)) (lf 139104396091621) (lf 878307490654584856)) (node (node (lf 101715631349909) (lf 1212556) (lf 101715631349909) (lf 101715631349909)) (lf 1468229558850879559) (lf 16443416757) (lf 131955758227542)) (node (node (lf 125906229436579) (lf 9530114062) (lf 125906229436579) (lf 125906229436579)) (lf 16711868629) (lf 14167680482238421270592) (lf 6346436651858344083484)) (node (node (lf 131403384938639) (lf 1071946882005975072) (lf 131403384938639) (lf 131403384938639)) (lf 8265145767599913156766) (lf 3539285) (lf 1080969475228434476))) (node (node (node (lf 13691486349) (lf 130851816931438) (lf 13691486349) (lf 13691486349)) (node (lf 4362510365) (lf 1071978764487606352) (lf 4362510365) (lf 4362510365)) (lf 140203773452463) (lf 131954482937896)) (node (node (lf 88521223348365) (lf 9395896390) (lf 88521223348365) (lf 88521223348365)) (lf 1925315) (lf 1153058410315284664) (lf 139654084452478)) (node (node (lf 15503515811) (lf 130852890771566) (lf 15503515811) (lf 15503515811)) (lf 16711753881) (lf 9482770506747171700928) (lf 7895990175650529263644)) (node (node (lf 132504104607917) (lf 1153009474127659040) (lf 132504104607917) (lf 132504104607917)) (lf 12987084341976450695200) (lf 3359079) (lf 16577003590))) (node (node (node (lf 99516339626131) (lf 1343624) (lf 99516339626131) (lf 99516339626131)) (lf 17114341567) (lf 111830139851395718072385586) (lf 1135014320561684532)) (node (node (lf 105014166282383) (lf 15838838892) (lf 105014166282383) (lf 105014166282383)) (lf 7449731087) (lf 141304224768221) (lf 139648446742556)) (node (node (lf 102266259734690) (lf 999920073488187484) (lf 102266259734690) (lf 102266259734690)) (lf 1810525) (lf 3211553) (lf 7896107269240841109532)) (node (node (lf 1098979476296319140) (lf 130852890460230) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7852630117) (lf 3506553) (lf 1146999))) (node (node (node (lf 14429642899) (lf 129751499767888) (lf 14429642899) (lf 14429642899)) (lf 106115288670369) (lf 8121131061) (lf 954873085252239432)) (node (node (lf 106113677910173) (lf 8117288046444081840142) (lf 106113677910173) (lf 106113677910173)) (lf 1531287651155091538) (lf 140204578824415) (lf 138553498501216)) (node (node (lf 130303739076749) (lf 573466) (lf 130303739076749) (lf 130303739076749)) (lf 8265136760400524181660) (lf 3277117) (lf 9298167905236374257692)) (node (node (lf 1368215) (lf 11811815472) (lf 1368215) (lf 1368215)) (lf 8255283307) (lf 13087653934) (lf 1112518861070893088)))) (node (node (node (node (lf 10134560903) (lf 140749501890640) (lf 10134560903) (lf 10134560903)) (node (lf 12416524441) (lf 1153043558988234822) (lf 12416524441) (lf 12416524441)) (lf 9298240007368015970476) (lf 1135014318682636312)) (node (node (lf 101715631349897) (lf 120955675050010) (lf 101715631349897) (lf 101715631349897)) (lf 745551) (lf 974935) (lf 1135030264486920288)) (node (node (lf 125906229502117) (lf 120955809267726) (lf 125906229502117) (lf 125906229502117)) (lf 16711868617) (lf 141304358969537) (lf 9297915703657241051164)) (node (node (lf 26941189365801) (lf 8707655924293503942688) (lf 26941189365801) (lf 26941189365801)) (lf 9371950412022486253726) (lf 3473751) (lf 9371846814931498893376))) (node (node (node (lf 148439304486927) (lf 9127460890) (lf 148439304486927) (lf 148439304486927)) (node (lf 8389042205) (lf 1071986461069115472) (lf 8389042205) (lf 8389042205)) (lf 9372026984762365821102) (lf 900827139401121836)) (node (node (lf 87971467526284) (lf 129751768203334) (lf 87971467526284) (lf 87971467526284)) (lf 14832738445) (lf 8523833403) (lf 92369446043676)) (node (node (lf 1333096279248805926) (lf 9932767302) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 1117010369560772760) (lf 3162383) (lf 9297942725255005323292)) (node (node (lf 1080969475564863656) (lf 9445723845626832846880) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 17248821471) (lf 3195245) (lf 2023560))) (node (node (node (lf 117110136348821) (lf 999895883427070000) (lf 117110136348821) (lf 117110136348821)) (lf 12819226783) (lf 2007251) (lf 1116999922454822970)) (node (node (lf 122608365592719) (lf 81373390487566) (lf 122608365592719) (lf 122608365592719)) (lf 53331750412361) (lf 139104664527069) (lf 138549069316126)) (node (node (lf 128655344124066) (lf 15838904428) (lf 128655344124066) (lf 128655344124066)) (lf 68725718556701) (lf 3457321) (lf 9371846795140289593372)) (node (node (lf 319511) (lf 129753378816080) (lf 319511) (lf 319511)) (lf 129757741858980) (lf 3416479) (lf 135799215702030))) (node (node (node (lf 7895918115861830975622) (lf 14899282014) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231119024) (lf 7852564565) (lf 131954818703432)) (node (node (lf 123708011454617) (lf 90169483509774) (lf 123708011454617) (lf 123708011454617)) (lf 16443482325) (lf 9445881518900173848766) (lf 1080969473886257176)) (node (node (lf 61026184060943) (lf 120952453726234) (lf 61026184060943) (lf 61026184060943)) (lf 9298167940976408625308) (lf 3227973) (lf 9298185919634883772444)) (node (node (lf 1515577) (lf 8707854091473201627184) (lf 1515577) (lf 1515577)) (lf 16846266603) (lf 13423370312) (lf 1466532)))) (node (node (node (node (lf 110511187370119) (lf 1147016) (lf 110511187370119) (lf 110511187370119)) (node (lf 137451705688242) (lf 1153052355081388102) (lf 137451705688242) (lf 137451705688242)) (lf 69826438324327) (lf 1008913529384468508)) (node (node (lf 6789122479188201341064) (lf 87970326118432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1695949) (lf 2023639) (lf 1117018065000661092)) (node (node (lf 1026919682631049378) (lf 9932767258) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16711950549) (lf 141304224751809) (lf 8264916049926136627228)) (node (node (lf 1369129474381430824) (lf 1062937480237989920) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 53332690051105) (lf 3195229) (lf 1117024661869101120))) (node (node (node (lf 113260302033030) (lf 792721504474628128) (lf 113260302033030) (lf 113260302033030)) (node (lf 8523358271) (lf 9445732885811436437596) (lf 8523358271) (lf 8523358271)) (lf 132507192107185) (lf 1116999921649516590)) (node (node (lf 18144022454287) (lf 1146960) (lf 18144022454287) (lf 18144022454287)) (lf 6376005711) (lf 17114816699) (lf 105563585773596)) (node (node (lf 92919941079177) (lf 130851816718406) (lf 92919941079177) (lf 92919941079177)) (lf 8255152219) (lf 3326223) (lf 8264979100320919928860)) (node (node (lf 1532083) (lf 130852622024736) (lf 1532083) (lf 1532083)) (lf 15101304993) (lf 3482023) (lf 12013633562))) (node (node (node (lf 954862087519248530) (lf 120955406614598) (lf 954862087519248530) (lf 954862087519248530)) (lf 4362477601) (lf 2056403) (lf 963877535526600768)) (node (node (lf 999903581619609742) (lf 1071938084704993294) (lf 999903581619609742) (lf 999903581619609742)) (lf 184724396580942) (lf 1153060609606910172) (lf 138550008840236)) (node (node (lf 11879686285) (lf 10737680410) (lf 11879686285) (lf 11879686285)) (lf 12839492374438441811996) (lf 3391797) (lf 9150539909450900865052)) (node (node (lf 1515687) (lf 1071978768111616094) (lf 1515687) (lf 1515687)) (lf 61029808365639) (lf 3506559) (lf 12013649934))) (node (node (node (lf 1261038684137005078) (lf 1071986462813962348) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1153027619828400288) (lf 16712114405) (lf 963886881576763476)) (node (node (lf 1008911880453062808) (lf 990869989521670158) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1761367) (lf 70927023841345) (lf 6862900449926877265948)) (node (node (lf 16040468655) (lf 130849266335770) (lf 16040468655) (lf 16040468655)) (lf 69825498701855) (lf 3195211) (lf 1144046257217454108)) (node (node (lf 4362543129) (lf 120952453726278) (lf 4362543129) (lf 4362543129)) (lf 1958123) (lf 15302418532) (lf 98418102501424))))) (node (node (node (node (node (lf 1335431) (lf 140749501890630) (lf 1335431) (lf 1335431)) (node (lf 12953526453) (lf 140746078945350) (lf 12953526453) (lf 12953526453)) (lf 1639370194860933164) (lf 17047249022)) (node (node (lf 10805780631) (lf 9933258778) (lf 10805780631) (lf 10805780631)) (lf 178127595274312) (lf 16980549813) (lf 1144030866671910996)) (node (node (lf 95119098552483) (lf 1152999578522927118) (lf 95119098552483) (lf 95119098552483)) (lf 14967038103) (lf 70926889590849) (lf 9150296715071022415900)) (node (node (lf 12819226767) (lf 990882088713158688) (lf 12819226767) (lf 12819226767)) (lf 140202833862815) (lf 3293521) (lf 9371846796239801221150))) (node (node (node (lf 900812294652502150) (lf 120956212281436) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8389091373) (lf 1153042459476590672) (lf 8389091373) (lf 8389091373)) (lf 132507192058031) (lf 878307491728326696)) (node (node (lf 51129505521691) (lf 96766419058736) (lf 51129505521691) (lf 51129505521691)) (lf 1794255) (lf 1693423836756623416) (lf 1135033563021803622)) (node (node (lf 11745435815) (lf 11007066192) (lf 11745435815) (lf 11745435815)) (lf 16711950537) (lf 141303956250817) (lf 9371720694350722990108)) (node (node (lf 132504104607919) (lf 10738073632) (lf 132504104607919) (lf 132504104607919)) (lf 53332555735073) (lf 3375457) (lf 9372081006510169096264))) (node (node (node (lf 14161191059) (lf 11006967888) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 130856782774366) (lf 12953575611) (lf 12953575611)) (lf 1153054011731837104) (lf 1008913530995081268)) (node (node (lf 52228882915343) (lf 1062970467734618204) (lf 52228882915343) (lf 52228882915343)) (lf 5302181903) (lf 8658067565) (lf 16107405340)) (node (node (lf 828759099802173604) (lf 129752305074256) (lf 828759099802173604) (lf 828759099802173604)) (lf 16846135515) (lf 3162395) (lf 9371783744745506291740)) (node (node (lf 101716973625493) (lf 120957285662790) (lf 101716973625493) (lf 101716973625493)) (lf 15772459235) (lf 3424633) (lf 122057804316766))) (node (node (node (lf 10671562903) (lf 140746616209478) (lf 10671562903) (lf 10671562903)) (lf 106115691323553) (lf 8389599349) (lf 1116999922857476160)) (node (node (lf 10625756950164884652056) (lf 738678309348704270) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1744981) (lf 115457138711704186634747966) (lf 16107864148)) (node (node (lf 97318390243469) (lf 96762392346650) (lf 97318390243469) (lf 97318390243469)) (lf 121510330736797) (lf 3506487) (lf 8412724189696705167388)) (node (node (lf 1564839) (lf 999895880608301104) (lf 1564839) (lf 1564839)) (lf 1108016365720846502) (lf 13087522846) (lf 98417028759584)))) (node (node (node (node (lf 1597603) (lf 129754385449040) (lf 1597603) (lf 1597603)) (node (lf 12953526441) (lf 14898937926) (lf 12953526441) (lf 12953526441)) (lf 132507057823917) (lf 900827138058944536)) (node (node (lf 10805780629) (lf 87970325725210) (lf 10805780629) (lf 10805780629)) (lf 1646665) (lf 991351) (lf 1135024766928781398)) (node (node (lf 99517413531813) (lf 1062927584633421838) (lf 99517413531813) (lf 99517413531813)) (lf 15101255881) (lf 141304359002353) (lf 6862945485923151052828)) (node (node (lf 131404458745999) (lf 792721500045443104) (lf 131404458745999) (lf 131404458745999)) (lf 9371954918371161194654) (lf 3359063) (lf 9371846808334429126708))) (node (node (node (lf 13691617421) (lf 11006967834) (lf 13691617421) (lf 13691617421)) (node (lf 8389140533) (lf 1153043558988234832) (lf 8389140533) (lf 8389140533)) (lf 9372026984762366017742) (lf 1116999921246863400)) (node (node (lf 121506840682645) (lf 120955675050054) (lf 121506840682645) (lf 121506840682645)) (lf 1925339) (lf 2056315) (lf 1144052856904466556)) (node (node (lf 11745419399) (lf 140748495421568) (lf 11745419399) (lf 11745419399)) (lf 1117015867253227720) (lf 9482770506747171569856) (lf 8264925057125391384604)) (node (node (lf 132504104607913) (lf 8191345248612301635616) (lf 132504104607913) (lf 132504104607913)) (lf 15101321437) (lf 3408231) (lf 12013600848))) (node (node (node (lf 99516339658901) (lf 130852890673262) (lf 99516339658901) (lf 99516339658901)) (lf 12819325103) (lf 2023669) (lf 1144021519816441908)) (node (node (lf 122606352326799) (lf 15973056622) (lf 122606352326799) (lf 122606352326799)) (lf 16040845519) (lf 139105067180253) (lf 94568603549726)) (node (node (lf 128654538801314) (lf 14765162588) (lf 128654538801314) (lf 128654538801314)) (lf 68725987057749) (lf 3277089) (lf 1080973872201269276)) (node (node (lf 1098979476296319124) (lf 120957285662800) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 130307497681061) (lf 3539321) (lf 2023564))) (node (node (node (lf 10671546503) (lf 130851011412048) (lf 10671546503) (lf 10671546503)) (lf 141300197695649) (lf 8389566565) (lf 963880284506996808)) (node (node (lf 106113677910169) (lf 87970459942926) (lf 106113677910169) (lf 106113677910169)) (lf 14832804051) (lf 9445881521099734106334) (lf 16107995236)) (node (node (lf 1062946280693858444) (lf 129749620408346) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9298167940976811344028) (lf 3350935) (lf 9371954881531346681884)) (node (node (lf 2023591) (lf 1062946276331094064) (lf 2023591) (lf 2023591)) (lf 8255299691) (lf 13087703092) (lf 135801498533936)))) (node (node (node (node (lf 11208302727) (lf 16577708126) (lf 11208302727) (lf 11208302727)) (node (lf 16711622825) (lf 15838576710) (lf 16711622825) (lf 16711622825)) (lf 9298226494919463764140) (lf 878307490923020316)) (node (node (lf 10805780617) (lf 1146906) (lf 10805780617) (lf 10805780617)) (lf 876623) (lf 2040055) (lf 1144037463741677664)) (node (node (lf 810742502202319010) (lf 129751902421006) (lf 810742502202319010) (lf 810742502202319010)) (lf 14430052505) (lf 141304358904033) (lf 6862963500321660567580)) (node (node (lf 35737416622125) (lf 8781442900588476366880) (lf 35737416622125) (lf 35737416622125)) (lf 1843297) (lf 3490135) (lf 1080980471687053376))) (node (node (node (lf 148439304617999) (lf 122054918258714) (lf 148439304617999) (lf 148439304617999)) (node (lf 11658900736126495326236) (lf 1153051255569743952) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 9372026984762097385646) (lf 963877534184423468)) (node (node (lf 120957017759892) (lf 130851279847494) (lf 120957017759892) (lf 120957017759892)) (lf 15906480269) (lf 17114833147) (lf 94568469331996)) (node (node (lf 162731479343142) (lf 122055723565126) (lf 162731479343142) (lf 162731479343142)) (lf 1117015867118911640) (lf 3211535) (lf 9371729701549977747484)) (node (node (lf 434227) (lf 122056528871456) (lf 434227) (lf 434227)) (lf 15101321377) (lf 3260781) (lf 129751499767859))) (node (node (node (lf 810733705035423890) (lf 11812274224) (lf 810733705035423890) (lf 810733705035423890)) (lf 17114325167) (lf 2007219) (lf 1144021520219095098)) (node (node (lf 855771900802154638) (lf 81373390569486) (lf 855771900802154638) (lf 855771900802154638)) (lf 1513262256791076936) (lf 9445872513900345131228) (lf 16107503656)) (node (node (lf 1417261) (lf 15973122158) (lf 1417261) (lf 1417261)) (lf 12839366271999406669852) (lf 3178801) (lf 8265096193911231774748)) (node (node (lf 93696104730989123072213014) (lf 130852890460240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 134155788370084) (lf 3359103) (lf 98417297702926))) (node (node (node (lf 1253401) (lf 1071978766232567902) (lf 1253401) (lf 1253401)) (lf 1153027620231119008) (lf 7852564533) (lf 1117002671837872200)) (node (node (lf 864779649745649816) (lf 11007016974) (lf 864779649745649816) (lf 864779649745649816)) (lf 14832803989) (lf 2105473) (lf 9371846792941266337816)) (node (node (lf 11879702695) (lf 122052099571738) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3162439) (lf 9371972895929856196636)) (node (node (lf 4362543157) (lf 122057602613296) (lf 4362543157) (lf 4362543157)) (lf 1941739) (lf 14228676692) (lf 2023588)))) (node (node (node (node (lf 110512261243017) (lf 9530572814) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362559541) (lf 999920069864292432) (lf 4362559541) (lf 4362559541)) (lf 61030076833839) (lf 1144021518205829148)) (node (node (lf 1270064574955225115) (lf 990879888347725856) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1679555) (lf 2039929) (lf 1135032463510175844)) (node (node (lf 1368103) (lf 1212442) (lf 1368103) (lf 1368103)) (lf 15101239449) (lf 141304224686305) (lf 8412490002516081475612)) (node (node (lf 1369129474381414440) (lf 1071944679626948640) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 70925010329681) (lf 3277149) (lf 9371900862525073948744))) (node (node (node (lf 113261375774854) (lf 87970057601056) (lf 113261375774854) (lf 113261375774854)) (node (lf 8523341883) (lf 129757136912476) (lf 8523341883) (lf 8523341883)) (lf 141303419363505) (lf 1135014320159031342)) (node (node (lf 52229017165851) (lf 129751768203344) (lf 52229017165851) (lf 52229017165851)) (lf 7449747535) (lf 16846119099) (lf 109961632350236)) (node (node (lf 101716705222821) (lf 140747421515846) (lf 101716705222821) (lf 101716705222821)) (lf 6241869851) (lf 3375385) (lf 8412553052910864777244)) (node (node (lf 1466531) (lf 140748226822176) (lf 1466531) (lf 1466531)) (lf 17248821409) (lf 3391859) (lf 98417029251104))) (node (node (node (lf 954862087519273109) (lf 122054918258758) (lf 954862087519273109) (lf 954862087519273109)) (lf 8657575985) (lf 2056371) (lf 1008913531800387648)) (node (node (lf 999903581552427150) (lf 78070023405582) (lf 999903581552427150) (lf 999903581552427150)) (lf 184724396580936) (lf 1139548161054703836) (lf 123158187999296)) (node (node (lf 15906250925) (lf 11006427162) (lf 15906250925) (lf 15906250925)) (lf 139103322218709) (lf 3473717) (lf 9298113862040845713436)) (node (node (lf 2023609) (lf 15839035500) (lf 2023609) (lf 2023609)) (lf 13208400242012121219110) (lf 3211649) (lf 16577052686))) (node (node (node (lf 153935386189846) (lf 78074721386510) (lf 153935386189846) (lf 153935386189846)) (lf 1728707) (lf 16712114389) (lf 1008922877850550356)) (node (node (lf 11208532131) (lf 999877188910628878) (lf 11208532131) (lf 11208532131)) (lf 52232641470535) (lf 70927023808609) (lf 7379409283991684235292)) (node (node (lf 105015240155279) (lf 14764703770) (lf 105015240155279) (lf 105015240155279)) (lf 52232909938719) (lf 3178833) (lf 9298275991627431346204)) (node (node (lf 8120705081) (lf 122052099571782) (lf 8120705081) (lf 8120705081)) (lf 2056427) (lf 15436636262) (lf 12013928496))))) (node (node (node (node (node (lf 1597575) (lf 140754065293382) (lf 1597575) (lf 1597575)) (node (lf 12416622761) (lf 999920069864292422) (lf 12416622761) (lf 12416622761)) (lf 1639378441399517228) (lf 878296495538143256)) (node (node (lf 10268893321) (lf 11007066252) (lf 10268893321) (lf 10268893321)) (lf 56630687899719) (lf 16443547861) (lf 1008923977362178134)) (node (node (lf 99517145063587) (lf 990869989521752078) (lf 99517145063587) (lf 99517145063587)) (lf 1108007568553951382) (lf 70926889394241) (lf 9297870667660967264284)) (node (node (lf 16040583343) (lf 999889287967916064) (lf 16040583343) (lf 16040583343)) (lf 140202699579551) (lf 3342673) (lf 9298167906335885885470))) (node (node (node (lf 109962438312073) (lf 1212552) (lf 109962438312073) (lf 109962438312073)) (node (lf 8389091357) (lf 14898937936) (lf 8389091357) (lf 8389091357)) (lf 140203907735727) (lf 954870334661230632)) (node (node (lf 6241361947) (lf 11812306992) (lf 6241361947) (lf 6241361947)) (lf 1925327) (lf 17249018101) (lf 136355549569144)) (node (node (lf 15503532199) (lf 122056797749342) (lf 15503532199) (lf 15503532199)) (lf 15101141145) (lf 141303956119745) (lf 6862972507520915324956)) (node (node (lf 106114751766697) (lf 1062937480238071840) (lf 106114751766697) (lf 106114751766697)) (lf 70925010313249) (lf 3440993) (lf 12013600794))) (node (node (node (lf 945853788350218387) (lf 120957286023260) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953575599) (lf 130857722298476) (lf 12953575599) (lf 12953575599)) (lf 140753663541424) (lf 131954483036212)) (node (node (lf 88521357582479) (lf 14899314782) (lf 88521357582479) (lf 88521357582479)) (lf 7449862223) (lf 8658067549) (lf 136349911810076)) (node (node (lf 828759099802173576) (lf 130851816718416) (lf 828759099802173576) (lf 828759099802173576)) (lf 14967070931) (lf 3195163) (lf 9298023790048298139676)) (node (node (lf 134702322458773) (lf 1343558) (lf 134702322458773) (lf 134702322458773)) (lf 15504007331) (lf 3449251) (lf 1146931))) (node (node (node (lf 14429659287) (lf 122054918258768) (lf 14429659287) (lf 14429659287)) (lf 141300197744817) (lf 8121131109) (lf 1135014321366990912)) (node (node (lf 10625756967207516225564) (lf 720654010402734094) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6241820755) (lf 115457138711704186634616894) (lf 16107880534)) (node (node (lf 130304007577765) (lf 11811553306) (lf 130304007577765) (lf 130304007577765)) (lf 139103053717661) (lf 3359035) (lf 1080987066340999196)) (node (node (lf 1564823) (lf 11811733552) (lf 1564823) (lf 1564823)) (lf 1925227) (lf 13087604776) (lf 1112511164489383968)))) (node (node (node (node (lf 106663500726406) (lf 130853897093200) (lf 106663500726406) (lf 106663500726406)) (node (lf 12953526425) (lf 1062971565098647622) (lf 12953526425) (lf 12953526425)) (lf 139104396091565) (lf 131954482806808)) (node (node (lf 101715094446217) (lf 9395814426) (lf 101715094446217) (lf 101715094446217)) (lf 5436416071) (lf 1040503) (lf 1026943873429831776)) (node (node (lf 125905692598437) (lf 1071934784022380558) (lf 125905692598437) (lf 125905692598437)) (lf 16711950551) (lf 141304359002305) (lf 7379454319987958022172)) (node (node (lf 8781505959783715618958) (lf 8117360113933724549152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9371954918371161129118) (lf 3408215) (lf 9371846811632964010042))) (node (node (node (lf 112161730035853) (lf 96766150443034) (lf 112161730035853) (lf 112161730035853)) (node (lf 8389140509) (lf 15838576720) (lf 8389140509) (lf 8389140509)) (lf 9372026984762366017710) (lf 1135014319756378152)) (node (node (lf 121506840682637) (lf 122055186694214) (lf 121506840682637) (lf 121506840682637)) (lf 1053962173398220994) (lf 8523849851) (lf 16107372568)) (node (node (lf 15503581351) (lf 96766956011568) (lf 15503581351) (lf 15503581351)) (lf 1008923978503880856) (lf 3514795) (lf 8412499009715336232988)) (node (node (lf 864788446912544936) (lf 120957017227296) (lf 864788446912544936) (lf 864788446912544936)) (lf 141302345490653) (lf 3457383) (lf 16577003600))) (node (node (node (lf 117108525703317) (lf 96766150705200) (lf 117108525703317) (lf 117108525703317)) (lf 12819325087) (lf 2056437) (lf 878307492936286266)) (node (node (lf 122608365609119) (lf 17181016192) (lf 122608365609119) (lf 122608365609119)) (lf 14966972559) (lf 141304224719069) (lf 98966650126366)) (node (node (lf 128655344124076) (lf 1071977667526246492) (lf 128655344124076) (lf 128655344124076)) (lf 53332555767837) (lf 3293473) (lf 9150485866255372320796)) (node (node (lf 466967) (lf 122056797306960) (lf 466967) (lf 466967)) (lf 134706081079461) (lf 3187075) (lf 130853897338990))) (node (node (node (lf 14429708439) (lf 999920072682881116) (lf 14429708439) (lf 14429708439)) (lf 141300197630113) (lf 8389566549) (lf 1008916280780783688)) (node (node (lf 106113677893785) (lf 8707583856803861233678) (lf 106113677893785) (lf 106113677893785)) (lf 14295916693) (lf 9445881521099734106302) (lf 16108011622)) (node (node (lf 1433647) (lf 130849266253850) (lf 1433647) (lf 1433647)) (lf 9298167940976811278492) (lf 3547567) (lf 1080989265364287516)) (node (node (lf 2023575) (lf 8191345257408394657840) (lf 2023575) (lf 2023575)) (lf 16040960235) (lf 13087752250) (lf 12013830214)))) (node (node (node (node (lf 10134610055) (lf 15839158380) (lf 10134610055) (lf 10134610055)) (node (lf 1531963) (lf 15972810822) (lf 1531963) (lf 1531963)) (lf 9298240007367613317292) (lf 900827138327379996)) (node (node (lf 12416458905) (lf 129751768203290) (lf 12416458905) (lf 12416458905)) (lf 876635) (lf 2089207) (lf 1035953271707844708)) (node (node (lf 1026915284316102818) (lf 130851414065166) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16711868569) (lf 141304358904001) (lf 7379472334386467536924)) (node (node (lf 1369121227842879528) (lf 990879885126320160) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53332690051153) (lf 3539287) (lf 1080981571198697536))) (node (node (node (lf 1216014783430770703) (lf 1114138) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564735) (lf 1153052355081388112) (lf 1564735) (lf 1564735)) (lf 9372022478413690945710) (lf 878307492130979886)) (node (node (lf 120957017759884) (lf 140746884644934) (lf 120957017759884) (lf 120957017759884)) (lf 1695823) (lf 16980599019) (lf 95667980976156)) (node (node (lf 1333096279248805926) (lf 1212486) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 1794139) (lf 3244303) (lf 7379535384781250838556)) (node (node (lf 483379) (lf 9445732852826087604256) (lf 483379) (lf 483379)) (lf 141302345490593) (lf 3285391) (lf 129751499858028))) (node (node (node (lf 954848893111279762) (lf 1071953477465129008) (lf 954848893111279762) (lf 954848893111279762)) (lf 17114325151) (lf 2056439) (lf 900827140743299136)) (node (node (lf 999887088878010510) (lf 990873291412176910) (lf 999887088878010510) (lf 999887088878010510)) (lf 1513262256791076936) (lf 1153060609606975724) (lf 105564659515436)) (node (node (lf 7315267629) (lf 17181081728) (lf 7315267629) (lf 7315267629)) (lf 12839492374438441861148) (lf 3211569) (lf 8412670146501176623132)) (node (node (lf 1515699) (lf 14765293660) (lf 1515699) (lf 1515699)) (lf 134156258156708) (lf 3383707) (lf 806241099852414990))) (node (node (node (lf 1261038684137005078) (lf 15838806124) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1153027620231053472) (lf 7852433461) (lf 1135017070347386952)) (node (node (lf 1008894837821505688) (lf 96766553096206) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 134705007206549) (lf 70927023841401) (lf 6346391615862070296604)) (node (node (lf 12819243183) (lf 655386) (lf 12819243183) (lf 12819243183)) (lf 69825498701911) (lf 3227975) (lf 1117024659453181980)) (node (node (lf 3825639449) (lf 129754184122416) (lf 3825639449) (lf 3825639449)) (lf 16040943843) (lf 14362894422) (lf 130853897535598)))) (node (node (node (node (lf 92369178402950) (lf 11007066248) (lf 92369178402950) (lf 92369178402950)) (node (lf 8389140539) (lf 14764703824) (lf 8389140539) (lf 8389140539)) (lf 69826438291503) (lf 878307491057238046)) (node (node (lf 10404369013426501156891) (lf 10738565152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1794253) (lf 1693423836756623476) (lf 1144039662764933220)) (node (node (lf 3154452519) (lf 87970862989344) (lf 3154452519) (lf 3154452519)) (lf 16711852233) (lf 141304224686273) (lf 1080958479038251036)) (node (node (lf 106114751783085) (lf 1153009474127577120) (lf 106114751783085) (lf 106114751783085)) (lf 53332689952801) (lf 3293533) (lf 9371909869724328706120))) (node (node (node (lf 113261375897743) (lf 10738532384) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228243487) (lf 130856648556636) (lf 4228243487) (lf 4228243487)) (lf 141303419347121) (lf 878307492533633076)) (node (node (lf 18144022421519) (lf 130851279847504) (lf 18144022421519) (lf 18144022421519)) (lf 5436465167) (lf 9372081034554964132026) (lf 116558702215196)) (node (node (lf 97318121808009) (lf 120956211920976) (lf 97318121808009) (lf 97318121808009)) (lf 6376087579) (lf 3408153) (lf 1080966175619760156)) (node (node (lf 1466515) (lf 96768029671472) (lf 1466515) (lf 1466515)) (lf 1153045214564941984) (lf 3252619) (lf 96766418903088))) (node (node (node (lf 2080579607) (lf 1114182) (lf 2080579607) (lf 2080579607)) (lf 8657575969) (lf 1859763) (lf 1026927930309902400)) (node (node (lf 1318945) (lf 78070694494222) (lf 1318945) (lf 1318945)) (lf 5839167571) (lf 1153060609204256988) (lf 16107700288)) (node (node (lf 11611185293) (lf 11006509082) (lf 11611185293) (lf 11611185293)) (lf 123709890928797) (lf 3506485) (lf 8265105201110486532124)) (node (node (lf 1564851) (lf 15973253230) (lf 1564851) (lf 1564851)) (lf 135255904018658) (lf 3309953) (lf 135804451192924))) (node (node (node (lf 1261038684137005078) (lf 78074721468430) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1859779) (lf 16712114357) (lf 1035944475614822484)) (node (node (lf 1351843) (lf 9530032142) (lf 1351843) (lf 1351843)) (lf 12618104422856248672278) (lf 70927023808577) (lf 7895918118056491204636)) (node (node (lf 131403519221903) (lf 14898937882) (lf 131403519221903) (lf 131403519221903)) (lf 69825364418591) (lf 3211601) (lf 9372062967922403770396)) (node (node (lf 3825541145) (lf 655430) (lf 3825541145) (lf 3825541145)) (lf 1941613) (lf 1966275) (lf 122057803939910))))) (node (node (node (node (node (lf 1335443) (lf 1466448) (lf 1335443) (lf 1335443)) (node (lf 12416622745) (lf 14764703814) (lf 12416622745) (lf 12416622745)) (lf 1639378441399468076) (lf 878304192119652376)) (node (node (lf 88520954912905) (lf 120956212314204) (lf 88520954912905) (lf 88520954912905)) (lf 1468220762757857351) (lf 16443547829) (lf 1026938375871692886)) (node (node (lf 99517413499043) (lf 999877188910710798) (lf 99517413499043) (lf 99517413499043)) (lf 14430150857) (lf 70926620958785) (lf 9371657643955939688476)) (node (node (lf 16040452239) (lf 11007164448) (lf 16040452239) (lf 16040452239)) (lf 9371954918371161194702) (lf 3391829) (lf 1080959579623637036))) (node (node (node (lf 11544002701) (lf 129752305303660) (lf 11544002701) (lf 11544002701)) (node (lf 4362510381) (lf 1062971565098647632) (lf 4362510381) (lf 4362510381)) (lf 140203773485231) (lf 1026927928699289640)) (node (node (lf 6241394717) (lf 1062946278478807088) (lf 6241394717) (lf 6241394717)) (lf 1794243) (lf 16712114361) (lf 138554572824700)) (node (node (lf 11745419427) (lf 1343636) (lf 11745419427) (lf 11745419427)) (lf 16711950489) (lf 141303419248833) (lf 7822203199355556839452)) (node (node (lf 132503030833321) (lf 1071944679627030560) (lf 132503030833321) (lf 132503030833321)) (lf 70925010214945) (lf 3514795) (lf 12013600838))) (node (node (node (lf 99516071190675) (lf 122056797651038) (lf 99516071190675) (lf 99516071190675)) (lf 12953575583) (lf 140753663525040) (lf 1116999922052169780)) (node (node (lf 122606352326807) (lf 1153043559793819742) (lf 122606352326807) (lf 122606352326807)) (lf 6375989263) (lf 8389501021) (lf 138548935098396)) (node (node (lf 12550791341) (lf 140747421515856) (lf 12550791341) (lf 12550791341)) (lf 16846151899) (lf 3277083) (lf 7822320292945868685340)) (node (node (lf 828761849185206420) (lf 129753378816070) (lf 828761849185206420) (lf 828761849185206420)) (lf 1876069) (lf 3473785) (lf 1466508))) (node (node (node (lf 10671546515) (lf 1114192) (lf 10671546515) (lf 10671546515)) (lf 141300197744801) (lf 8121131093) (lf 1144021520621748288)) (node (node (lf 10625756967207516209176) (lf 720654011073822734) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 7852499029) (lf 141304358887647) (lf 16107962464)) (node (node (lf 130304007577741) (lf 122052099489818) (lf 130304007577741) (lf 130304007577741)) (lf 9298167940976811344076) (lf 3178813) (lf 9150593952646429409308)) (node (node (lf 2023615) (lf 990888681219424304) (lf 2023615) (lf 2023615)) (lf 7449976939) (lf 13087637548) (lf 12013797408)))) (node (node (node (node (lf 9597689991) (lf 135805658841168) (lf 9597689991) (lf 9597689991)) (node (lf 16711688377) (lf 1071978764487606342) (lf 16711688377) (lf 16711688377)) (lf 9298240007368016167084) (lf 1116999920173121560)) (node (node (lf 10268876937) (lf 9395896346) (lf 10268876937) (lf 10268876937)) (lf 1646728) (lf 974951) (lf 131956429316192)) (node (node (lf 125906229469349) (lf 1152999578523009038) (lf 125906229469349) (lf 125906229469349)) (lf 15101255833) (lf 141304358969585) (lf 8264898035527627112476)) (node (node (lf 1450033) (lf 96767761055776) (lf 1450033) (lf 1450033)) (lf 9371954918370892693662) (lf 3424599) (lf 1080973874617188416))) (node (node (node (lf 1171471) (lf 9127378970) (lf 1171471) (lf 1171471)) (node (lf 8389042221) (lf 15972810832) (lf 8389042221) (lf 8389042221)) (lf 8855513644349823500462) (lf 878307491996762156)) (node (node (lf 121506572181645) (lf 1146950) (lf 121506572181645) (lf 121506572181645)) (lf 15906611405) (lf 8389615675) (lf 86871887822876)) (node (node (lf 1384489) (lf 990888684977618992) (lf 1384489) (lf 1384489)) (lf 1117015867253227672) (lf 3383707) (lf 9150368772665060474908)) (node (node (lf 1080961229026328744) (lf 8781641058972081029152) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123710025212065) (lf 3178861) (lf 1466504))) (node (node (node (lf 117110136316053) (lf 990888684172312624) (lf 117110136316053) (lf 117110136316053)) (lf 17114325179) (lf 2007267) (lf 963877535123947578)) (node (node (lf 122606218043535) (lf 90169886752782) (lf 122606218043535) (lf 122606218043535)) (lf 16040714383) (lf 141304224653533) (lf 102265185058846)) (node (node (lf 128655344107682) (lf 14899380318) (lf 128655344107682) (lf 128655344107682)) (lf 68725987057693) (lf 3326241) (lf 9298059818845317169180)) (node (node (lf 516119) (lf 1343568) (lf 516119) (lf 516119)) (lf 134156258156770) (lf 3219847) (lf 140749501988992))) (node (node (node (lf 14429642887) (lf 1062970467466182748) (lf 14429642887) (lf 14429642887)) (lf 869299194036617376) (lf 8389566517) (lf 1026930679290298440)) (node (node (lf 123708011454621) (lf 8781370833098833657870) (lf 123708011454621) (lf 123708011454621)) (lf 121510330785941) (lf 9445881521099733975230) (lf 16644964472)) (node (node (lf 26941189316623) (lf 140746078863386) (lf 26941189316623) (lf 26941189316623)) (lf 9298154428528259072156) (lf 3195205) (lf 9150611967044938924060)) (node (node (lf 9076653869361316282518) (lf 120958090969136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15906726115) (lf 13087801408) (lf 16577232976)))) (node (node (node (node (lf 11208351879) (lf 16577822828) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751532957909018) (lf 1071986461069115462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1957999) (lf 963877533110681628)) (node (node (lf 12416393353) (lf 87970326036512) (lf 12416393353) (lf 12416393353)) (lf 181426532859982) (lf 2023655) (lf 131956697751652)) (node (node (lf 1026919682362613922) (lf 11007066138) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15101239497) (lf 141304224751857) (lf 7822194192156302082076)) (node (node (lf 1369129474381430828) (lf 10737991712) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 70925010329693) (lf 3178845) (lf 1080987068756918336))) (node (node (node (lf 95668115988614) (lf 129751499767834) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362592287) (lf 122060555403356) (lf 4362592287) (lf 4362592287)) (lf 141303419363565) (lf 131954482987054)) (node (node (lf 1302559) (lf 122055186694224) (lf 1302559) (lf 1302559)) (lf 5436465223) (lf 16980598971) (lf 102265050841116)) (node (node (lf 97318121824421) (lf 129752305074246) (lf 97318121824421) (lf 97318121824421)) (lf 6376104027) (lf 3260687) (lf 7822257242551085383708)) (node (node (lf 1482931) (lf 129753110380576) (lf 1482931) (lf 1482931)) (lf 17248821469) (lf 3309935) (lf 98415821291534))) (node (node (node (lf 954862087250813074) (lf 9127460934) (lf 954862087250813074) (lf 954862087250813074)) (lf 1581121) (lf 2056419) (lf 954870336271843392)) (node (node (lf 999903581619609750) (lf 9933275150) (lf 999903581619609750) (lf 999903581619609750)) (lf 184723389923400) (lf 1153060609606975708) (lf 16107536428)) (node (node (lf 11879686309) (lf 87966299193370) (lf 11879686309) (lf 11879686309)) (lf 12839492372788973043740) (lf 3309873) (lf 1080980469271134236)) (node (node (lf 1564857) (lf 14899511390) (lf 1564857) (lf 1564857)) (lf 1892455) (lf 3441023) (lf 135799216144398))) (node (node (node (lf 153933775577110) (lf 15973023854) (lf 153933775577110) (lf 153933775577110)) (lf 9445602264933327044768) (lf 16980582645) (lf 1144024269602144328)) (node (node (lf 1008911880453079192) (lf 78070694854670) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1098999269653364884) (lf 70927023841377) (lf 6420178592157042720796)) (node (node (lf 11879702671) (lf 129749620490266) (lf 11879702671) (lf 11879702671)) (lf 53332690001951) (lf 3162443) (lf 1135039057962696732)) (node (node (lf 8120639541) (lf 140749300564016) (lf 8120639541) (lf 8120639541)) (lf 16846282987) (lf 15033983072) (lf 135805659283566)))) (node (node (node (node (lf 109961364447366) (lf 96766956470320) (lf 109961364447366) (lf 109961364447366)) (node (lf 3959857197) (lf 1062970465587003472) (lf 3959857197) (lf 3959857197)) (lf 13503584176538450182222) (lf 1008913529518686238)) (node (node (lf 1286173) (lf 11007000646) (lf 1286173) (lf 1286173)) (lf 1925325) (lf 13872528070710259515448) (lf 131956831969382)) (node (node (lf 6912548903) (lf 990879888884596768) (lf 6912548903) (lf 6912548903)) (lf 14295834777) (lf 141304224555201) (lf 9150359765465805717532)) (node (node (lf 106114751783081) (lf 990879885126402080) (lf 106114751783081) (lf 106114751783081)) (lf 70925010329633) (lf 3162463) (lf 9371954905720602493000))) (node (node (node (lf 927837191354310790) (lf 96768030212144) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8523341871) (lf 140752253354076) (lf 8523341871) (lf 8523341871)) (lf 140753663541484) (lf 900827139937992756)) (node (node (lf 52229017165839) (lf 140746884644944) (lf 52229017165839) (lf 52229017165839)) (lf 6375989319) (lf 2072701) (lf 123155772080156)) (node (node (lf 101716168319113) (lf 122055723565136) (lf 101716168319113) (lf 101716168319113)) (lf 14967087323) (lf 3490073) (lf 9150422815860589019164)) (node (node (lf 1482805) (lf 96768029753392) (lf 1482805) (lf 1482805)) (lf 6913040483) (lf 3375481) (lf 12013633606))) (node (node (node (lf 5838675991) (lf 129751499767878) (lf 5838675991) (lf 5838675991)) (lf 35737953509409) (lf 9224480056518695862450) (lf 1035935129564659776)) (node (node (lf 53330676293657) (lf 990869989521309710) (lf 53330676293657) (lf 53330676293657)) (lf 14430150867) (lf 2089087) (lf 123158724870216)) (node (node (lf 15906218149) (lf 122056797306906) (lf 15906218149) (lf 15906218149)) (lf 123709890863261) (lf 3359031) (lf 9298122869240100470812)) (node (node (lf 1466535) (lf 17181212800) (lf 1466535) (lf 1466535)) (lf 135255434215590) (lf 13087473688) (lf 12013830170))) (node (node (node (lf 153935386247193) (lf 9530605582) (lf 153935386247193) (lf 153935386247193)) (lf 6778691657) (lf 16980549861) (lf 131955624009812)) (node (node (lf 1368227) (lf 1062927584633339918) (lf 1368227) (lf 1368227)) (lf 12618104419007622332438) (lf 70927023611969) (lf 8264852999531353325596)) (node (node (lf 11745419407) (lf 15838576666) (lf 11745419407) (lf 11745419407)) (lf 105785658228184424664121374) (lf 3244369) (lf 9372080982320913285148)) (node (node (lf 8120639529) (lf 129749620490310) (lf 8120639529) (lf 8120639529)) (lf 68726792478821) (lf 16644595832) (lf 1466438))))))
set_option maxRecDepth 524288 in
private def p15366 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcfc1d684e706ce0e1c24c82df06120bc4295826f03aa07641fa82ad04fa0f7c0c3843487eb0fdc1fa845e8aaf0cfc1588a19075a0db4057893886c7167407082bb06c6130c50b833f05620ad40c38ab086c70ad415d82b9156623ea070c59d01c20d8a2a6c9ff098e27e21b1c8b1098e22aa168c25901c903862ce80e105a227f415c88ac86bf0bcc1b8403f82a2000c01f42d191520af443d82bb05a2130c45842d1856a032c19f82d0860f0c2429542d1916a0ed445940e1952e22c4070859d0986167425f833f116a0eb41b685d506cd038607082bd13f9038654b88a90dd222c42ce829d097e03843618997031e0ad412c86b904ea149c28a836b0d7e0e1c16883070d75038647e835f154e0d8c15d85db031e0ad4149899704b222cc55b80b701a2033c058888d08060f1c0c3803b0002000c00b86d500ae01cc070854d0b42155c0cd812f022e227a36ac1b703de080c0e1816b0da92a5e54b89fc9403283c50082c513f5283e15d82b9141d16762ce89fc876b0ed454d4ac384fa117a560c3f9157f05742274abb81fa052254fc0fd0225271e106826e91f32a5407b48db8b9a150c468cabf0139095e12b8196911b2a7c446489781fa271a374cabb112d176e0aa88b08b3b0a4c15e82bb0dd216742ed88ff080a16bc2e68543057a236c43d8ac1014a23e452c88d095830af446d80b7155b0a4404d45db8b3a02dc15c82bb0bb6032c5078aad12ce16bc2e68543115a0ad41488abf013a02945028a5912652afe10a818707f20544001803a92d70cfc15880af075a218a41dc00f00751e9e0ae802c8a9716d42a545db857a0aec374859d016e1e9c41d825912d602842ed496b856a0a4c4b5882f080a003c2d8803b0b9e05b455ec555032d176e15a82930bb6101455c885e8bb70a442ed4abb8142223254fc2910b5e17342a1809d030e08541fc8151153e053241dc2bd05761ba42ce80b70f4e0ad441d8ab9801e2a3a52ac5cf0b3125b61fc843090c70bcc1b4485b842a1ea61fc815100160ab23d3c2bb05260a4450b899b12da101405085db8b5e17342a1809a8b3b0af447e82bd05761ba42ce82b9056a176c559885b10c21e9c3d4886311f60ed4273838d07160d1c01c803d002e00540c58a9514a92ade0c3803c94ab126407b8315012a14ac0f7845309b5176e15e82bb0dd2167415c82b505260a4455985db10be23ec20288590746029c2d98a5506a92ac601f800514130fe415649c782ba044a47dc85b10c2218c472c33f09ce0eb41c646e98dd2055447f46e982a605544e38a170db7061c1fc844e8bb72394559883a8b3b0a4c2ce840509e60ae415d82bd056a282436d890111f6096c2ed86e911c902b61d780ac8bb70af415c88fb0b6616d42cd85b10b9e176c15a8291074e142426f8ab7156223e255bc33f15511ba61d980ad11f20f5437440ad856202b419f838d06d20db4274848109a92ac605383548dd30e843744a09857a21ec36dc2930b3a10142d885cf0aaa0ad401e816d04b6065a2cec25b11621b6c5578a090742167236dc25b156213cc0c7827513320e9c36d4ab587f20542559c00f00712ac612d82b9141a0e4c2ce83ab141116762ce80a512d5167615e88ff056a0a441aa859d0b42155c0cb816d00792ab61498aad14192abe15880ad00512ab60aa840495572a342c14aa987560e32553c29d05322a9624c8495070d2a8e14f817f01fe052a550c0fd0019151e2da8546953f03f40b54a9d81fa054254dc4e707192a6607e8114952f0ae45054a9584ce09ac0f74a9385362a460de81bb00192a3e0c3803a951b16842ab43db818a03240f7438f823e0f6a1c5c38f05460e2a545c2a505560e222afc495049e157a277c49509dd174e0db804b040e072a2dcc5b90ba52a262e785b08bab0bcc05842778492145413b44a98baa174a109c493042612a2543c33d0186026a2b7c5cf0add2a160f480d28a6b15d42de85349507123c1ed4a81811e007a2b2c5d50ac929fe4f4828d13c9049609283de83cb12541c084ef03ca0c1253ec493095129ee049801e94f3022c0294a77841609240d5827094eb013c1b44a738916119c52584a10b1716e42c544d389a604522c3c5d10b0d29b6536807a94e306dc101848303950f0624b83c08b7317542df413583fe122c09a45518b721542537c40d07a9170e2e285c294db14b42e44135826a1284535c5510b72171a06cc1b70406072a06ac0d503ca0362534c5cf0a91134e23f8409079e115c26945918b2216b62dc85ac94cf124c23c83c103b212a2532c49308fa0824254453b94c214ea2acc5590a790f061e083de8ab317442ac455f897213ba297c52f0abe074a2d4c5d50b5114fe22d81ee8a5b14b429f4a638372125425c845e839306dc0e44a618baa162a26ec4b309d913661f9844f81fa052a0e3c1b7038d0f5626e844d09b10f4624084da84f30f4422783d484eb09e40eb827494bf12141e74a5d815200a252dc169056600aa2b8c5bd0ae1296615880af0051295e0b1802a949306f40338a4887c304941f04a558b6a166a529c1710065294617e84490b1a17442dd45738b9a15ca527c13d004114c62e68530949b17342a14a4b85ba0bf2524c497024a07ba523c24f09720862214c49508520f8e09683e286670c14032833287b70efc1ed41038206003224ec48b0939) (q (ReplayFast.packedGroup 6 0xafe15f856d856e283a2b5c2cb11c915062b685408a7315ac29c42978b9e0a5a2c9c5a70b2504062e881008af316842ee45758b7a15d22b1c5cd0ac515de2e6859e852f15e414b45638aee0a5a0e9c56303a515862b081d28b330b0c0194125892e049226ec49509b9163e28a8a7687c3125c1f044eb892a13aa276c49509d90b8613d82e089e312542784045837a01120e5c1b703950f7e24b83de87c7125c1f143dd892e0f72182c49906091516167854489b3057c26c456982ae113a044c1ef0112070c029454382ae04521a1c3430a85159e2d085b68aaf09a40094555896e053a009c011002607ba1d7c2cb067e0ebc1c4454f87f205e40a5454d898e0d522a2c017031200ea2a1c34108bd0afe50082bf058228a226ac5cf0a8911260ae86da888729a42cc44278372291a1fbc4c708090eb60c181ee849b003c00e42198372093410c42f585ea0284053889085eb226c052888a8527115c1fb83df0869095e0dc821881c309640cb403f81c200fc12b42918152022c07a4257856e0b0c484423382ba076607e814e815b2394056403f807e038415f82b703b208cc12b80cb12e62abc0528a1a84af0ad407082b7007e076455782c104662adc51080a512f108ce01f81d901c20b0415f82b7056a0a4c1488257016e032c5148a2712e62abc1198a1b098e101446d85ae84af00fc0ec80e105820adc15a803d030e0ad401c803d02da005400b8aaf05260a44518880d101e28840aa84c7080a16c42d985cf0b6a15542cd83550726060c0f78257012a03da0ecc03f01c20afc15b81d9019622da12dc3f9029908ce0aa842682d70eac43141018b76112201fc0e105820b0c15f82b7056a0a4c0b58101143628a451389071342131c053815504b210142d785b10b6617342e785b50a8615542b48233007e02dc15f82b705860bd4483410181c2040415b8a2c820305ac07082c3056e0a4c0aa825b02020eb448284c7014e10142d785cd0a860b0c15b80b70522026c46e43ad856e110c08080b702aa0adc14984d5080a16bc2d885cd0b9e150c2aa82f584b20adc15a819702da20ec5568830820309640aa82c105860adc15a82930522110c17a87d7120a243426384050b6216cc2e785b50aaa15a42cd823306aa08541c983a5121e139c1c682ab075a10d40a8810101fe0f7a221c0a1014e25c217ac2b504b2055416082b70526110c17a82b709ab131c50e4443856a2acc43542f5880a16cc2da856905e90db6001811484b705540b580e105820b0c15b82b505260a444cf88e7134e131c20285af0b9a150c12d80b712ae029446842f5846600fe10a818707f200fa12dc0e1056e0ad416188e705822adc4d341d981c20adc16088bd056a2ada0b5c0e105860afc15b82b5052605ac1c981d905ea28ac51389071342130c12d8155080a16c42e785490b8a02dc2ab80e485eb0eac0b541d9876e05ae07082c3056e063c0ec827502d60bd4473825906da028446e436d857e0adc1618907067e0b0448682b1056a234c1fc80af0c260ab217ac2bf056e0ad414982f51456289c4d084c302aa10142d785cd0a86171405b8557057e0adc148809b12e50bd60b5818f04ea0b0415b82f51462269412c836d084f054c36d89d086db0adc1608a31067e0ac415a8291084e02dc4bb80a106da12fc2218233013a29342b34443842a1ae21b6c2b705620db40578942884f0e3401e8425084e198415642f5867e05ac0c78275056e0a4c0aa82f50a9a10142d885b30b9e16d42aa8569088629642ed4443856e0964158818f056a1b7422185d5015e1d143098369055a12041fb84d48a9b0ac415b84bf09860db4057894685eb0adc4d1416b85860adc2ce887d056e0cfc44c88bb056e0a4c0aa816b016e22fc26184050b5e17342a1854e82d7055412c818f05820adc15a8293007a0e340b6816b098610142d885cf157905ae13a8a35102210940b541d981c20b0416182bf056e063c15a82f51016289c4858a31067e239406888bb0562076426482190d710bd607082c3057e0adc17a854d0b1e241c4b588d28b1f16942c745c5956621922d2c2b10526055420285b30b6a15a42d885cf0aaa0b0415b833f0b4a17144b585d48d73061c3d445d58bb609640cb816d0ba9176e05089188bab0ad442d82328b8b096415a819702da20ec43545a5856e25ac48e459d857e0adc45b454f8522223c050809a85eb038416082c3057e0adc15a84bf0a9a0ac42a78907121a0cfc17a454f8a9a12fc070854f0b1f0afc15b8a248aaf02844b9454f85620b0415b818f056a0cfc0ec836d015e25122a6c0e1056e22e21faca550af90eb60b6819683b3239406881d882d71e240b5818707f203f40a88a4708610d7e2e185a485bf17142c740e18b3a12fc07082df13fe1534261835f13f6280416388f7056a061c41d885686bf280c1d682b1067e0db4057893085bf167416f8a13098e281a16fc0e1155e038415c859d05be0d7c5064363801e00821afc2b90986284415884bf126602bc1db835e860f15ac2a742df81c20ac415d82bd0b3a12fc15a833f05be23fc48084c312060eb417ac8e509ce0d9c1c3806d01a6091c18342df857603842ce84bf06c6034416f84c314b224da16fc33f0562063c15a855703b209d44ce8803100a25bc12c80a1127602bc1b7861305ea0bbc1fa82ac83b3) (ReplayFast.packedGroup 6 0x2b7615d82b7133526d61ca83a113692b6e146899695b30ae42b1c33d0ac52b5e1ce83a714712b5614682d68b6b0a342da4ad3827e00722dec14f0b7a052a4fdc39d13f52b4614e82ab08252b3e16680cb00792b360f785cf002a0104150800c9597121c0e44ac9889a115c1e945cf87b6173a483c49900da07ba47bc2b7120d239610188e48867091c21944b185860a2211dc23b09610d160fb88f683170b3c0c542e1868a0b820b5c2b102d500b6158802c83b30fcc0ec4ac78906174a562c487079d218e19f88629587021c2d04a7b801e29ea271c00f0052138c14c85a6957b0ae446d42d585720b52558c27b15852ab6514859889df0e0c27742d5873a0b5254dc2bd116d0cd619a8a0885270a4c12b443381d60832216c433054a10b21c4c303071123ee0bc88fa90af0ddc03f404f8912013c42b4a9783fe127a4a3c201128d2a3e0ff84a29517118c24f4a87840629de24181c894d3012c0584a53895a1392526c4cb13f912c625884e4841308240e54a4b841211f40e44a478912014406c4a358bee00322a9c4790425065e4e8857a806b00d42a9819694632aac0cb4a2982da2b02510c3a305b128661548434838f081c0e34a1787f210d210ac21504650fd61fa835494230aa40064a0f811e0932454c159115102f605e803082fb15140be4a0d814e0b42501c13901f6044a500c0410102015a4fec3cd0796117a4fdc2b905b127e615d82d893a30b0c1b841d982be0762454c02b053222a24d3c2590335267619d80a3013515360538399066e1532487c83b0b4f223c48743e9877e0fa42d38a8286e315cc298828700620be41b84979867e22d615788b4839b07d403c407f80c2166a03bc07f039a01da195c333065525ce53584a085d30b74174455b8ab60702106c20d04e525c615d82d692df0b0c143496b857a0b524abc15d00551b0635d86bd04fe1b024a3c467093d24ee1bb82fc90132024146880092730c14147832a926f109c21a491d830206140f74905949a2a1a481c49909260cba034c0690019240610c88e701ed22b6033800c91370dd42cd487d857a00d2234c46910f916d615b82d687ff016c02a81b711590ed61f382bb0ac50ace15989ce86e302dc1c442b3924e24cc1b883ff13ae0ed404f82d70afa295445082b30562276c4ea89610b6a131c19d835487ff241448e85b5066e15f452a83ff130e240444d80a512c1226e52a835511420acc4ed82790982277c1dd889b0ec5240605488a087ff029c1aa88a10566131c4ed43b59266240c4ea891d0afa29542da88a10566276c13c83b5130e258419d80a3052e0d5426083ff13be0ec43b143b5923a15ec29885b512020ed2499c28d138924c64e78371856e27121b5c36b053a0dc248ec5b505a9243e00f80210246216a486c16112170fcc0a74907851a22da1dac3b5120b2754481c2b111410ed64b083b50afa0b544e743b586760a7452a829711420acc4ed83e713ba0ed44ef84c1014a0d522dac29d072a0e8c1d089d7130e277c16b857b0a6224041da896113ba0cec2b188a107ce16d2480c0b7019600c447945b58566276a271c5b51075059e159816688472994089441588ca1272207c40f053e10521f1c42307c5049e0068a91024e07ba11fc23f09c5062e0c580c9007923fe14682d491f70fe42b448f788d21282473c24304ad2396077827280670af416b85390065237619f82cb0559236e1ca82d2916b0edc45a441187ca12fc20848d38ac616bc20248d195160e1c12a84ec8ab715442ad48bf819603da04ac2ab06d100b6057802c8107025404181ee917b0b3406580388a7314e42c248bb817200c245bc3a305a922d626783668aeb15d42bf48b186760a5a2cfc0cb0b3d05f62cf817d07b609a409d81ac8aa714c42a94891890e22423a2c3f90e8922b602081ee9157003402481189153056445440cf819e00e2454c177005600ec14f80030295226e1ff829691330b0c018416b867e02bc0b5489182220722447cab304a220ea068c2cd01a22aca446c1710069222e1648a5290fb07dc24f486b82ba050a127c4b9049e13b20b3c167005521960ac802a90c70eac1b3485b812e02140f74857840e072a408c08f001e16821d6c17f0759163606780d103dd0426084800c85fb0b7417e82e90b0e1632046c08d0025203e16380bf00610b8618082e08a8703f42a1480d856605a4016480b80a6122402a4805896e0862401c0cb059a2aca3ebc2cf0a8a0f6c55947a9801e0fc61678a8e87df0fc41f7845e8f13014c02a848903911d160c381508d730b1c35c45c58a6217142cc4535851214d42cc46e9812a03e236dc4cb08bd1b560c384d88d73030c01845dd8566176e0b0802a8bab0b3c55945d1840a072a29ec1010a79173e01c801503dd1736049801c8b8b05b426c45bd8496095a26bc48109ad16ee0b180268a8f07bc035c06700d6003229bc5470a6e00c22dbc1590a9d02b616580ac8b6b0a6401445b3802600722d8c15d004d16ae0ac80268b4f04042d5409d867602722d2c405052a0d522d0c13d0039155e13185568b3f05f4167803c8b3b05c42cc429388aa0a4a199c49906650ed616583b4871f123c1c74217836a085a17ec49105f9166e2488a4a8947122c251449f8916127a250c48b09410bfe24882fe89cb123427244e3891a138a0e0c1b30381))) (q (q (ReplayFast.packedGroup 6 0x2af440f839310a2022c05480cb01e9097e00a8037031603444e0418b83160b0450982e115be097a170c803155e034417089c3157a15ec4e4817f12b50b8650282e112cd0b060c587a903fb1124420418b856e0b040fe818b04bf2abc19e802701520a4c1a98823157a15f4544825e86a721cc419886d05db0554176429380560a6406583b3117a000c149433d82a60574422884b10560bb619d8188852700ac14e829f071a053c25c85bc83170b3c0c58545030e0fc40018ab5084e0a4a172c499092a0e2a0fec803155e1ea406882e513aa2af42be8a8903fa2772173c155098e101a172ca3705c2257a068c0d102ba03f422a802b053e16f2170c9d905a30f9c0bf85af07ed0b0643a881701a2276a15ac0ab00a9060e28684dc806f00dc40c413f809e072c241836a8123024456940379142005404987c711121f2c007801d027e04e41ed8037030603f4566402d848a09c200ac015005a219a10ac3e504290a8e1f382c1052d0a5617382e514a109e6293827484c305540c4c4c711a501ce1768260805b00540398189005a09e414a883910aa0a8c42784e3107d0a8e15d83a305a615ec0bf882c852b00b4140c449138109e601689f484c3010c17040e794aa2a2407340e1853e2afa016c83d005a21d4070857d14aa2a2440e8261108a0e8c073426181c21614183816b108e0e7405d882a81c30b5c15b8840805b00b422480e112e221da12fc829104607f60aa84c707ce1012070c583151a15f45448155134e0384097816d0332100c1e381ed82ba2a620ccc3e5157d039e0aa84c7014e1692016c44910f20aec4b8857d104e0574016886f03da217c1f58295104e0574016886f074625c42c283070af615cc2c18a8d0afa295415d87b50f660a1c14483d90836096450680a7033201841a980e705ce0b740fe853d00f507b614b833b106d06562d685c68313206400ac01503121f040f687ee83130054039819503121fac0f6c45504f1062622a818904f21f820c4c25f0312115413c81ed05761fda0f6c2d70b062a3413081e703da003c41d8037059a035a13cc15d00560a6414f8ab3043208ca12fc1890fd2079c0ed826f04b2110436e41958f9600520c4c2cf092a125c0c38a16802b00540c489cf01a3003c0ae80fd00562a8c14c829b111e2acc41d800d00ce034412f8195003909860b680e08313005445c417f86760ed200ac07305a209e400a898704c206240078097010a060c0bf4261802a261c007801d027e04e40c4818301a2057407e802b05320a6c4568ab284bf048c09f80d0832b081c44b418990760a9455f417f82fe03460f7815d03290056068801503120adc15c89e28313034400a81891381066e3d484408313138c0c4857d14aa27cc2a689ee83130b4c16a83a313d900560c48097059a20ec00a87fb07590626007818900390656549802a831327043fd833c81a303440c4819b032a006c22186e1059e11020cdc2b5157215b20cac189025e003c00f82d70b062a340ca8299059e00ac22081530d5a066c06f825f04c21b9c18b832306161b8c37786e5128e017c536419585ae160c546812f001e223c559883b02da06540a9802b0566054c0158a93053621ac0338aa083130344007801d03120ad415b82b90ada223c3fe854510b506261b1800f003a0c7c192808501a20b5c2be8a890502062416784410dce0e741d18a3683130d8c007801d010a283c447818910750a06158802b02a60a0415182cf06ce110425f86e7080a0e741f38a428503223c06b8ab281a30b3422180d1007e0b3441d812f02da003c16b8583151a06540a9802b15260cf415940d1859a20ec00a80d1141e0626493800f15b6077c0c484410da509e6168807304f226dc55982990056054c007803702da175416682b5050204bc4fa82d715560652140c441050109e64db827914250cf616680d1002a21aa13cc7a913ea110415b8ad50dc215ec13c828107c21bb42bb82b7016e25fc5208a450ac60e7419e841906fd0a06370800f003a0c94373839d148109e615b8ad50b062a3400785fd15220b340688015107605b43698279025e09640cc427984f21bac00e831f05021b8a369c86b003a2b6c36983250652046c37386ef074e07fc0998a6b0945110e00784430be22a4256dc01d10b606dc0dd845308ba0f3c08b42d185a22322435c13f027207ba404c06303dd03860aa80e085a30b444524081801a01041d640718102010403842d19012227205dc0bb05a1202645782b715aa160c404815502da2a340704809915e0adc56a857b001e00ec44982cd059e231440488ca870b0e1429540e3827e038a404c33d07690b4605082d080e72024435807310cd0fde0aa83f690d701cc56d800f0516007c1b18211100e110c572829903d221ac0154ae5801e0a2c00f83630422110c14c82cd00560eb40ae80370286078c06b4adb917201ce146885d15b60a2c22182cd059e01ca571c28d115d2b6e14687fe92af0e44187838c91a70f9c46940af856202bc3d344e38562255a1bdc33b14420ed42bd40e38386044a039c44105160a3456d885d115e284c5058a15001e138c1ce89f9003e1b9c04f857b0b0a01cc18783b5060e038c1bd86e4921f091c1374443801e243a067c0a70732153422182d0802b00540674ae1851e17c256fc2bb056e2182126c0870499) (ReplayFast.packedGroup 6 0x14f2167c0bf059d096e0bc825a828b006c10881a10289114e0ae84528a8b048c0c64095853e02521f9c3f3029912ee25d85bc8a6b02fc05c897c8a13058454d44e7913214e41b142f185e2218a102c20514ed06f609181bc85ab0b5429c880e89bb203c29c89fa84d70eec13540e981d2243a23ac3a313691016107856c82b7296c0ad429388ea15aa038c0fd05250046008807087d3034c3f143c987920fa21e2c2b709ba1672170c5310ae60b821bfc0a90b550dc627382cb086210ac0b683d70a6909ae13586e882c305842be4353815216ea19ac16d157d0b6607e8352859f0b2444642b38aae03da134c42504a613b20dec251120d00b60cf820b005902b64e78961114202b44ed82b30bb502b615980ad06e2261a056c3fd015a275c424841f11e627ec2bd80a1120906261658435085e139c223416189aa0dfa0a9c531111502b6450892714b227541598961067600ac0a980ad13ba24c40b0818913b50396298857b12e102b615980ad013e00a445040ad939e22840de89c1015a059c4ed40ad837a270416580ad04d2277a056c3fd059613cc05689d509820b641ea8600815b27141fe88a105960cfc26185770b0615ec2c285790a620c1c056898704ba0e9c28480e509be1012056c1bd1382167c05682cf11e50b6649882b309820e8416c857d14aa0cd41aa417b859605ea0dec1bd130e0acc450837194ba249a0dec1bd11e60f144ea833f0b220a2c1658931139e0b5c2bd89c507560dc20dec3c513aa1644145818f05960acc3f987f10a8a00040de800515c200e42b4885b075616342ef801d0bee082c06f85ee8b230f144ea833f05960acc50482c50be115de4e78931058a0b5a1e2c8a1139e24c415980e70bb6276a073c3a31442039c2be412982520f141ef408181fa02022b6c52314f915ae0fa81c085b7222c29c82da8ad300ec12880388ac7092412184bc837b0fb446e4089836e06f4044455587da0abc46e453f902a0b4616887c6883f05dc000401582da0052069c0d3031e14fc000841e892f06ec0dc8744883f125c06981bb0372107c0b687b702e22ad43e6441f81a6063c20f8153092e1eec3db82bd0aaa096401a45558f6e02e43dc453f8aaa0adc06987e704b206ec1f981b902a205b429f8a3115a9155624b87be8a7f054c0dd81b91215125e16880d3031e000424b845b0fa5125e069818f0002125c22d87ec892f063c000828d08b606ec0dc803302da05c455a87f488bb09642f7445b82ba107a229c02b08870a7c119441f83be07740dd81b90292053c1fc818c85a306ec0dc890c82b7117422981bb036e058c1e7811881a71fec20f87e702b61f6406987c708861f7c0b182d08887034c3d241e185622192069c44303ba078406980b908b6114c0dc81b70d9e1b3426d84968a7b0af451044dd8a6215ec510449784421b42221c1dd03c2034c22180b9037206dc36786cd043e0564365444383ba078406980b904da1f3422188990f7d110e29884430af627e2136c1bb037209b2221c5310af60e9c1ce87cf0f8615ac3e687bf051a25c20adc7fb037606e40ad890a887f05b455a42d1827a0b4220fc7c711521fea20dc5dd00010d6605383588833288c1cc8a2a880b02dc554440391520c020bfc17f0af50c060bb8818827f081c09f42a5854a0eac18088d0826307fc0984359898e0d620bbc177102222a44504177915205dc007803b054a15a444243fb854a15a21f8c28d14290fae57188b887c3028444e43c385e622d21dac3a315ad0eb61d28a1a85df115429f413b85de010c02a4137827604dc0f7437f817226721b1c2b711fd049e093812b03dd0d4e2aa85bc80f3150403c42ab85560dba0d3c1a70342052a0d8c087003a155c0d8433d82ae04f416080fd0226121c1e782e588ae0f0c2de408d8042023401242e1896225bc44c859902422a0c2c8885682eb055c0ba81ae85a7092421840c5837a0312168c1b70376044a167c0b7113100de0db803684db05e455a4269887605ee273817912d900fe01f8866819706b4136843e802f2b3c0bd83b301960b9445e8017059a020c2e78269117d0b1649989ce858304f42a142b58f621ebc0f740f3815603ca149c157029d07f647d88d883171234247841e830f003c04887d681e70ee4179836a8193022c17982b4818b06dc02b403f851a217201ec3fb029500de10181ee802b06e40dd8ab4800300fc0008015006e062c48c8a5d011602a41488299058203cc1dd802d007900fe00a803703fa062c55780c50192272c19d89bf007e131c0aa88d313a503260628015006e07f40c580c90676131c2d8815d01520a4c0c340c9955e2872062c001059e2ada000c015006e062c000895d05a62462000c01503fa00dc0c58aaf00020314162833b0196248c054802702a6131c4e680c913a50b1619d80cb098e0b4c0c3c92d127e25140aa80c9858a234a062c9cb05a624f2000c015006e062c00040898152014a000c1870a8a0b3c06280c9107600ec3d587ad104200040548089108507f6516818b802a00dc0c5828b03fa29ec42941fd83fa0a341458a7b155e0b8442c886105a220ba0fec28d051629ec0fe42e1851629ec43a42d3815216c2160c0390002014c10180f285030eec47c425f8386016a0c5c015006e062c14089f504be2b7c42a8aaf105a213c0bf857b05a6)) (q (ReplayFast.packedGroup 6 0x2ce10387530e721da423880b30216050a059c6ff0ece1c3c059876a829b1dfc15a8769012a1dea0a0c0af040e029c0608019006e091c2d5847d0396023c18a838b06ee21c209fc7270dee1c9439987310e5a1cac238837909ee294c04a85d70e5e0b7c42b83150e5102be05380c10032011405786c2816712bc0da80b281f7029c0608019006e091c07f85ab008a00f409f83c7029a03ec057840f0eee1c7420088a681f7013c0d2847106d603ec0b9834b03221bd4391871306f202540a0871e832310041f989f082e71d043bf82b5012a05043bd414d807a03fc00c80a70182011402781a5029a05540b980af06d603ec0c8834b0d8d025627d809483230fcc46141738eee088c39e414d8032029c06086b28293022c13a41419576292a09fc0a70182006407f803d040e08342bb410788ce11b43bd40c181da29a2053c0a7056203042e9804b090e041c0e34137832204aa060c0a7026e03c40604137814e01140278275026e1474057836a826f029c00c804504ea04dc1db8764826f029c1c980c194b204fa053c019009e081c0538ac714ee20341ea851f0a3a1d943ab80a709062b1c1038a77101a136c255845907aa147428c851f006e13cc00c8247046a16ac01e80c102821dd4233813682830dcc1828376826f12742df84a904761de2060c6f90e861cfc1bc84e50bae170c20a8a8f0e76043c38540a7803200dc12385ab008a029c13a80ed009e1af413a80ed01e2081c04581cb08fa00a40a686bf0d8e0d2c06081058a0213dc3be40c1813228e2053c137011e029a059c11d091a07fc54b85bf0aca12a429782170182294a053c20701fe011401e80a7028204140858148814f06dc01b81e7152a013c0598019048e16ac0b980a7039202cc0a680288393081c02780b3039209e40f68a4a856b1da438283790efd09e6360831306ee28dc52084c70ef61c14388875f0ad61d6a0e4c80d0392292c2288938814f0c941878525007e1d1c3a8874d0e1a1bec053874882e7081c448802681f71ce407d8768826f06dc01b81e7152a02cc01e81c708861e9c0e340b3809602ca083c1ed021600aa057c0f104f1026635f86af06f21b2204ac49d008f16e411d4019808a00640788275076e028200cc09f01fe00f4027820702e6006417a836b012a04da00cc09f009e00641b581730141006600c820714ee02bc04f820714ee2034241803d09b612d4119401982e600dc12385ab013e04fc00c814d0052169200cc1c7040e026404f81cb08fa114402781eb0052009c14d8107008e003400c832a82e700f4045809f027e071c22985a4829b0a6414e838c826f2a7453b4037808a081c01b40ff808a081c122803784de00dc225808c81af03ac12380d6808f081c023858c81f7088c38c40b189ea1daa041c17301fe28440a84045810615b40224083816205340c7803d009e081c0db81c7039629c4225846108fa0ad404c8263010604dc08d80fb07c216443bd43e1826a167a15ac2070396121c16081c6816303b402580b30162071c155c2b114ad099644e88b902eb0b5446240fb831e067407d414d829a027c013817501e2022c0f5420d95762b2a0f5c09f027e16920a6c09f029a03c410681eb011604fa106c5bb0116071a0f5c14d038b022c2d2414d829a056417a414d829a027c022804f064a0daa0a6c09f040e29dc2dd81748257047409a40fb8d621af435a86c5023a04c40ff807188ce25ca022c20700e200f402281a903462aec0e44071808a120c24380fb025600f4025804f0352009c038808b05e901c603885ae8257068c0d4803d1576071a07dc487008a06ac0d4820701f6071c0f5813f06da03c4527809881f7013c2418045034606a401e804b029a0a7c15540718aee09fc0d24045809e01c42418487008a071c02580fb14b204ac3a5875704fe1db20d2c7170e6e088c3ad412b86d603c40ba407f86fa01fa07dc045038e022c0508071090e013c02281c700961b02022c071090e081c0e2820d00e207142288045040e013c038844b0906121c0e282650aae098c01b81eb0256293c07d85bb001a00fc4608615069e19d2095c207007a01c42258487038a155c131803702560692132c20703d604fc106c0f10aad07ae0768099027a293c1b68163016101c61038071011b022c0e54071811a081c01e81c900e20edc1068245034b055c55d4071809e174c0468207007a072404a807082eb0f8444940a783fe01841be8a72811b023405340a18142256405289ac814f081c053820d02ea0722053c20d048a00f410381c9034a2aea046c207039206dc132808d027a029c09b408d84ca081c0e5808d011e029e0f582b4811b081c0db8265039602342e980a7007e1aea053c2070392174c2e740a1814e02844bd45cf8b760bd22d7c74f0e6a088c38a440988120f3a2d5c495049200da2d2c883014a221a2cfc70b0e22088c38445918e3e088c39f458d8396114402245798e721cfc27d87428aef1dc439d82230e3514f60058150869f0d441a7867a807b081c01e853d039115b6047828e8aaf0b0404c403d8ada081c121855704de03f40ab8173007a239a2b6c20704860bbc47345578116155a1bbc56d06ee1d741be876a86ef0de41bb87608adb1bfc37e83750e0d15ae03081ff14e5155e10381cb0a7b11344734031857a02e401885310af6) (ReplayFast.packedGroup 6 0x23408e85fb024a179213cc0ab0a0617fa13bc21d0ca1095612a84ee84db0c9c01142658d2e09fc33f425389120bda10cc2190cce199427b865a849b125425980151561074613e81d0848b094c212854480df0154037424185520a8412282d28477002c2a741a3835209d202cc00900a60c6c02c414b83520aa400581a30295083613e820c846f00142e680c4846b09f41f14223823e04d210cc2190d5613fc34842198a0a13e434942178c52082c33041ef8aa607ba108c15104e1083621083dc841309f434a81250c4d00de24a84b3156100b6016858f006d07060e08634832f065c3164207851e0c9400e41ef84fa002c211847907a506c6194801c830f061c35141978c46140c31541878d42140c32f41778caa19cc281867482e70aa4153820f0ac609ca0b0c6a70d4a140c33040ab815623320a9c9d10af62b5209cc0050542169a096c2a70542255a086c125085d03ce110864c815702ac079410982da00ca055c0ab137602ac0c7827508b903ce4fb829b10c9031601f8ae081570a6c4668a5d12a9027e309864d044a1992039c05f040229b424f405b82be2b42021c88910321f2c3e383cd011e010c039820707de27f445788c1068e0fac02d83b3100622e443f82b7013e0e8446680ab114a03141b888cb01cb03942ce40c5856e10dc16b88cb02a615ea055c165027a10f40d8409f900621fc3e587c7013e0b2c46584e705b602dc45282b31585027e401887f032e25aa02dc7c70f96010c10388c107d601cc4fe88b9078e016c43f889d01232a6c0b0889280b722741a384ab115e0dcc3e487c502ee0b3445288b907460adc47b857d0af616142b78573060e0a0c143828905f2283405b806107220a5427483d91195010e1e388c5008623041f580c500b60b8c14185710afe024444e88b9057222da048c8c50f961f1c0c388b9057e236a02dc0c502ee003c462804311820cdc1f5808f0f961f1c055824d030e22e4048810f021a04e415f83951402016c0f783db013e15a41408abd053211140b9857c815705dc452889d117222bc1cc88f70b0a0c1c05d889280870f2c1e682f3008602aa062c87f118a04b406288c1008603ca062c8b9072a22bc27380c3112502ae46287cb0f8e0abc1a180f306ce224c44e8393117208240bb88a50176152c2c089fa80871f1c3e58207011e0f341e582f3018a02ac2658ab113fa010c02b8109001e0826096887e840f0bcc1578073149a218a0f6c40d0a2e0f5207fc21101fd073e1ba84a914c2294c0e7889a83d70d9426b41e3841606ac13b41d188f20f3a0e0c63b0a0618e204cc20114da077a03ac1f508e6070404c855d03a214b403a41df88ce128202ec05d046e14ba0e6c519020d03ee07d84050f41072e02f81cc81f711f43c5847b0f3611dc3d1844d094a129c0ef86f303c61e44110878d04860864139878301ba072c07d41df88f61e6c0ef878308ee1e8c193879f06960c543ce8461039624ea0f1c4770f4611f4115878a83bf129423e878b08ee1e8c219822b0f21072e02e80610de60c543ce41c986c2146c53741c786ca0f42076c0ed138d06ee23d8106811b123c090808c825b0fac13240d7885604b4218400d82520f7c13e800c80c7018c06b41a591f61b5400040ff824603fa062c0c506860abc09d86db06dd04fe0ae80fd027e07b20a8c2a90016090c12281508323120c0e5404b8096071a032c065060905ce52a829708220d520a6c129126d052628884ec80d301a40084141920a165a09fc5d1023101fe233807f0b16127a083c20f14f9040623382dd02010416128854681ff094440440fb852615640e640eb868e0e1a03ec05f00f903061be824100fe294c2c985d881671434138406f88fa0822034c06f00d101ee02f82dd05fe14ec03d409988e6156c0994025804a1fea00ac015004b1f1c0ad80ac802b005429f83fd088100563d7801505a2107c3ff802504da1f52012c1b903760b0c21f85990a6215ec56a826d0ff100563e38099004a0a2c00a80b2804b00bc0c781df03aa009422d8142804b0094403809301a502ce01988068163180c053c4fd0bfd026624b87d8811b08f402e852e808b1404251403d897a2ac200cc03d008a081c00c81e304de022c02282070032078c13780ed01e2071c2d881ea809f0de41208a52807b081c022801903c609bc076804f0d7a081c022801903c609bc07680f1014e023413880eb007a026428a86c2815f0d7c1d440998d7e1b1425f81070131029e0468045003200f410381e304de03ac13880ed01e2013c363850d0d7e02cc0d2408d840e011400c81e304de11f404640378542286200cc045015e29c40588037014e030400c804f01671af423386c4816314640a44037808a02bc05980b1014e030400c8037048e16ac01e86bf013302640b986b6816703c428f82748163006405380c10ece006401b8247014e03042d5803d0e7e1c0c3be8379032102be027803d0b5600dc1238019014e030410380fb112202bc0a080b10e761c043b987550ede1d8c1bc8107012902c60a080af014e030400c8037048e16ac01e804f01fe02cc2bc814d020a02c43b340b3809e006405380c1028202cc07fc46508e21d62059c04f007a01142d58037046a091c00c80a7018203ec05780ff040e224409f81410166069635b809903231b140b9c0950d91)))) (q (q (ReplayFast.packedGroup 6 0x28d42ef81fb008a17242968076807701e40808005018a007c2f885ef0bd229fc0c9822d0456179c2f085eb0216012a01cc0390c060a84002803b002a125409c80c48073040408a82a1000a00ec09180390046002c00480ef0c06143c289842501060cbc220807b03b2050c0f881170236037e2f78a3501be177a08dc11b0cb20874327411b80fa182410e8606822f008c27985410b962a2c13b866280f70aa414d827d04f6298c0a3807a822b008c088c5150c05020e041827b00da0c141d88384820304042fe82a90016069a080c101020f041c2ff41018c02040401185e5031e126c23181110a5203ec09a41118bca063c13e843b07ba088c2fd4101820e04042ff4107800a03140d880208203008c27985e5031e118c54b85c70aa204040ce812b0bd104062f2800b015a04c408a811b023e0f042fd40fb84fa047408f85e9085217ea037c34100dd03ce27b81ce81e3119c174404f89ee013a077c123028903a623b81cc811b09240c14023897e008a03cc1a1048901d6161837080e30f9c1e4406f88b20a92030c3f1145d00f63008023807a01c43528061004601c4354824900de02342318075031e09cc13e8217026a047408f863708521a7a038c07100eb0184037827480e3052c030403d807a0c64030820f092601bc011817304e607741248ab108f20c8c0f740578bf217c413f85f2807b01bc030820f004600f403a86a8807b0184037802301560a9c14d82a1001200f403881bf00f21a4c07d8329063a0c441b3868300ae0e1c1a5891f073e252203cc1e30be20014194801d051d01c6030820f01d2008c532864a807b0184107828b00e203a40e8801509260184037802305520a9c0f7864b08f601e401e40e980c201bc03ac24904e501c6030806f0046041c0df828b03a2002c23d81ef03c6045c16240618046023413e827b0cce01c431e80610cc2074432e807504fe195c23d8a6301e501d60468061015603bc32d866101d201c4153829b0012195418e865706ce015c1a58075074e24f2077c061011a0a0a030c08d00e218f4011866700c2157c079409f81862562030c08d0156198c280865b00e218f40fb81b30046199c1b983810706196430e80f300c20234331848b01560584011866704fa09ec25c8a63049e09a420b84210382061c11e81210ac2074c2d685931506166c32e84850cad01c6011808d0cce02ac13e827b14ca198c23185010cb601c40778a63013d03be046806f14ca198c23180ab0a02196c03886130046199c153829b089a122424382550cae0dbc32e861d06a209fc0bb830b077a19641b9806105f901c604686630156008c33380ef0cae03c40bb830b0cb201c4226848704aa197430e8061064a182410081df14e616fc1b985a9050213aa038c17704f609f4531864d036a12540db8ab109560c2c32c81610cc6122c1068187064a182410080710cba0efc0ef81010b8101c61008ac9021e065c11a8071026503c604680ef0cae198c05581610046199c13e827f0cba121c1e98111021e18bc0cb8137046a18d409a8425031e1112077c27b00a20d7412940e983a21974190865704fe0ca432a40758c7a1984004860900ea195c02b834b129501d60e8865d08f6084c03a862280df01bc041c08d0bdd01be0d182a7053601bc18c80ef06de03bc00480f100aa0a6c01483930b4a03a2037c1a30046020c0ee8249048601bc329847d0442192a041c0830346083c13840838376008c0a586a904c6068c1078005001207d40a484f10412020c1774209854e0a84063838883eb0aa411d819d0a7a06ee011814b084e1aa20d1c08d0bde17fc01180ab0a0203a43018225084e17b2074c0e901de1782074c00b000a002451a407b890a104a011c0230c0202ac27a85fe80f3080c121827280df0aa415381e7048600f2011c4df01560864011807900f60c640db806e80f702ac0118079063219fc322830d06460c9c34486710c1a09940fa8a670d3e0a1403d40798d4e13dc347402389be02ac153829b0542002401180e906520c8c18e861106221a44532868106ce1a2c1c3864900ae0dd402f81f50b3625242ca83a500f103a60e8802304f219d2011c1d1002a086426f80ab09ee03a4346831900de0c9c0e883230632002402b866f061a1a1c01182870411008e002812f00462092074c0ab09ee086410784df054e0a6c150800903460ca4191831d062229941b38685070e015c4a7894b09c20df41a784c112a2254c30f8619087203a20d1c0ab09ee08640d1822f04da06ec33d426d802a086426f831900de0c9c18c830d0cf2002402b81d104fa09b431281250cfa0a1e142893484db002c097826c845f19b418c8668834702ac27b821904fe068c336406f89260aa41538009064e11f455884bd0486239403741a384fe11ac055832714ca0c34305863f0cd6068c2c484c505d1068e13f8541045e072c31880dd0345086626f808d01560864141c3190cc2195c0e883230cba09fc32a428182c2105c21284210382061c0908a82846b058408f811d030e08d40e0408d811a180213cca650d36002c13f868108f6084c136c117015907be33b869d04fe1a0a046c279011a09b20e8c1d103dd09b6055850514ca08ac321408d84f20c8c18c85f1011a154c2f9827f0bf1074620581d0811b0c8c002826d007d01760fc827d00ba) (q (ReplayFast.packedGroup 6 0x17f400480ab003209f400584fd08121a62005c5fd002a006401b800b0d3900362fe8015003200342ff801b007600da00dc0090156013c27e8602801b17fc238804f0bfa00240558005003212842e085c90b0e14b4113825d0452003430b81c90c6500362fe8009003203c40e5834914de1812005c5fd003209f42044009800a006428d85fc800b00342f7800b000a002451a801b003200f428380388037006c00c801f06ca17cc13e827b0156133426480210bd607cc10d85ed03722014531845f0bc6180c24c84930bea01fc2ff401f80360064153829b0bc20da4240804d0156007c010c01900361324266827d04f606dc22f81db03220084179890280430a9c14d8ac714e9007600088d68037006414d801b005600a400682a7001609ec00282a1001217bc51a85fd081a07b453785ff09e6142c24580210bd600740d98469096e20140a385bf038e178c1c685e914c217cc42b805d0bea177c18983328043006c2fe8019053600a40158a6f0a16180c00685ef03da17fc279840d001600240028a3509062b1c01084db0bbe17cc2558053128d006e2fe80230156012c00d80190a2e142c027805100b2003400c82a704f60a8400e880501ee0e3402280650bfe180c2f185f300aa17d200ec00b000a002451a85ff0c0617b400e85eb008e11a202cc00d00322b1c10280f7021e20140058005001228d42ff86030bda00742fc8465012901560fd807e80a308dc025402180a20082029c2390b7e12a400e84e48047003402985ef004617da029c01908ee013601e85f6809702d400d403b890617aa00dc009003600ec405888880770134006801b007603e41f48019054e0a8401b85f70bc2180c025801d154a1f92025c27d04f6012c22f404d8bee02ac006801b01f200ec00c8009009e141c0298055007213fc1f48019006e186c026868280a702ac00c84810079013e00685ee809b0d3448f403d801a17bc00c84ff0bfa009612686028047141c2ff401f845217aa00dc01b038a178200dc2f50bc100360128019001a080c0a8801f04e1003600d8019001a17cc2408023004a002c0028009009a0d6c51a803d009e075c108403d801600240028019001a17cc0118481003601341ad8a35069217ac06e84f30a1a180c00e80af0079013e00c800d0be6120401280ab04e2075410780370bfe13ec301404d84f6002453c82f68037006400685f30902008c2f08025053600a413e827b04ea012c026845f03aa006a026c1db03ce09ba012c019003e0092025c4c905e900960c78019004a012c24080370c06013c15085fd035606a40c780250032012c2408037009a02ac011827d001609ec00484fb0bfe124c19083090846117c0758a8700a60074492404f8bee013602680230032002c13d81a90356012c1ad848105ee01642698a86809b003400c827b000a19fc1ad848105ee0c5c540803f0ce101160268044809700342f9404589020082011c0230bf900f600c80ab08d214642ff40238032003428e85f303d6291c1b284b70bd629bc2f6821f0bcd008613d836505ed003600680190042023401185fc807311dc2ff4023882e0064259849504fa09ec00a842108be17ec23f8477090617e42ff85eb071e06541a240218c0617f400c827d004211fc204402185c6008401185f7001a04bc002820700ad00b60e8832300ad008e055801909f603a42ff40218032007e28e85fc803b008c01c400d8bca00342fe801903561474222400d8bca006413e800d024a1474016400d8bca0034120801d041602cc00c401d855209f415081ab033e043200dc1dd04dd006600d85e5003603140028021003a0c7c2f9801b018a001400e8021064a0ca401e80190a561804279846d008a07fc24f85c70aa203ec099401980360014062801d00420c4c042809701260ca41928601007a13cc2fe81010a2a006400f804b008a0a9c150838703fe127c2df8061009e1904079864a80c31a1434980c1121e187a027c2310442013c3278617048603b2027ca6110ae03cc03186208097006c00280c5003a008418f85f2808b006c083402386e60dd401185f480730de42f1400d85520014150800901ae0034215401b8bfa006c300402384f601b4182401f88de118c323401b804613cc0058005001200e426f8045003e006c06e83bb0a560c741888a350be617d41ba834b01e6168c1d4401b803e006c022803909be008c153829b001600141508009009614ac51a803b063a0c441b385f30bea0e1c1a583751355012e00f801b0bbe008c2798521061617fc2fa846300e5007e01c827d024a005426f82a9000a0a842fd85f1018a007c025804f01fe10d42f4841d00c1013e2fd84df04f6178c09680650bea0a141be8a0a809712642fa82851001011601c84ad09be008c279827d024a0054153800b000a0a84004820b0a46149c02280c5003e17ec2ff8a3508c612742df84a9009e012c2f185e9037a03fc2fa838706ea204a022c0230a4e148c1058039095a13cc13e8125002a040400580050012006c2fd85ff146a177c10080450b7e1724254852d009e012c2f185e9048e06f42fa807d01ba09ba025c41d047d00e601181110046040401c86030a2600ec00d85ef0be2096453f403b8016001400480de8037006c14740398072180c011850f0a2600ec147801b0016001400485ff0bde) (ReplayFast.packedGroup 6 0xfe001802b0016003c06e80d310fe0eac19f8069059a0abc0318aa500ae0fbc03782eb12f100ae00183eb007e00ac0018175001d00fe00183eb00560b2c01f402b815a23ec001887f0056000201fc00b067e01b2015c00b001e00fc001802b09ba231201fc0ad00061b5443f400b801e0374005400f807e02b447d800e807f0084022800f007e16d42bd8531113202dc146857312de0be41d78003118a16d42bd853100061ae444940458006230400188a5008a00fc00183eb056e0b5c2bd857309620f5c4b784910afa2a24019816f02da0ff400783f903120fdc17387c5118a0bec0384045807e000c1f588c9015a0adc02a82d6807f01141fe803e808b000c464800310fe02b436a800f8006232c007802100060114023887f07d602b40228003103204f4019816d02ae032c0d7404780060c02022c00300020114452403f800200b6001887e801f00c40078021005a00fc01ec03d008b000c029887e807f024c056800302ca04f42d0804306d900f600188a4801f00b41fe853f015a000c3e5800e8063000c465402d9032000e1468002803f04a401f40038006138c056401d80be0fe4016401781fa16f4006c44d08ae0f3c09f40038016013c00180ad001a0074028815b007a007c1f389710af62b6446a80171291007e0ad8163007a1f7446a817d129900760568045001b02b4001804f07fa000448883fd000200f403d80311299000e01e891b009e0174006803d003a058c00f800301a207f2001c13d0b9a000c1b68113090e036408481ac803f23ec414401d809e0ff401e801d009e003415b85b50066007c2be400d807a011c48d800d007a01ca006c03d001a249402e892906760294024804d1255011e01e8061008e245a030c3fd0002233a023c03d1242017419d84c7014a0554023401f803e22c2028c8a911bd013e01e85dd12a100f652c803c807f05e412d8427085900f600580a90b6202b201cc25f07fd009651480ac8047055405287208017008401280ad0016008c1f581a5012221fa012c0ad00162304011c0250042008c02788f6804723ec010802500460adc073844911e900960288024806328a4019402588922442011c0210046009452d807e804b28ec14682d5146e00e44bd8a3f01720e9c27340238892034c03c89130fb605a446b802500c1002e056802100ee00f401183fd10fe2304465800b067a2062005c3a313f215ec29882b7017a0f9c2c18567031615f415183390ae6295426e83c50f7a0a34005896f07b20a541ac40238042034c1fe802300fa00c44c083c5007e0cf44b2407d947a0a3402989ef008b01140194023856e2454488837b11ae206c1fe87d1004500f60568077007a008403e80431182232c43f83c5114a0b0440c407d918622041468509112900f6010807d007a244c03fc28d0a1225fa01ec02101a601fc0308167051a00f41e2850912c900f60b3880d02d200f446b40618042206c01fc03f00c101fe48a828d0a12260203ec911147628f40b3805313dd01ee497805311a901e652d8a3a80ef02b403b80d300d21f2c40c800f801e222203bca5b00d101d61d3839d118d01ce45488d680db0eac00c406b860a0cb2034c4030001019612c825d13ed018e26882f080230c0c00840618a1220d2002c00500d5017e0028a0880af0014156404b800a040a01dc4751361003e002800f01fa057c26c80e3010100ae00285548043008444e4023800a16c40ae845301fa00ac071829f089e16f4125844d08ae004c1e788aa8043008c0f08997000a008c158802b007600841fc815d11ba015a010c023056200ac010815d11c500ee01d898e8047008c02581590b6e05e41fc886504b60a640a6404d887605ea025c83d004601344cb816700960a344ac89b700ba0cf44c4405d82fe25c2025c28d0066260c022c16d01c22192011c99700461774026804512b20a3402540238bba008c4ac405982e200ca028cac102da01442cc4057930a16d42bd85310d72256202ac5c50af5014e2ce80518a7216d2027c57b0a622ab2026c02111d5012e05282b705ae012c1fc82b705ae15ec29885730b3212c40b683d7031226ca025c9050af500e61f68038809313141d083f512d5011e15b82d70afa15ec52a8a8906ae0d541708406808b00844ca88e9051a00cc5148982807310dc03a400d81860032012c00509b203f40718181123a041403440238046262c4c9898d132205fc2da402395ba0084011899b132a0bb44cc4023804a0cec01c8261004623b201cc8ef051a16d401980390afa05b40cc8296807b001426c81d901fa038c1258257031a11540f48a030092049a01dc02111d60a3407289b8807303944c4403784a22a140c6402d8976053a014c5370139009647489af0047167429c8ad4804320f42ee841e803f0f9419a401b8a720b3a00cc2b702a500361ca84e680170adc1b185750511002602f8098800b17f40048005001a002c2f985fd002a00642408037009e002405880aa801b0c64016400b85c6002c002800d064e006c02b400d80160014006830d003e006c171804f001202ac2fc81ef04fe13f4339401f8012001400c827b0966079200dc04f001202ac05385fd003211fc012400d80160b8c2fe8009000a00b4198400b809e0014191830b064a002c0fc81fb0c1d002e00c800d001611fc2fc400b809e))) (q (q (ReplayFast.packedGroup 5 0x6e00089a2802700044f0401180022132006c00110850026000892280072424000c0010bba014a000c00314260004008841f0026010c006801b001227ec2c28307073a02ec470401b801a00040298013008627ec2bd8531017e21f40b68003015a017400d804e801b0044009804a800300440098005001a0004010805500ba000c02688fc802702b407e8012801b0cfc00682cb004e014a006c00d007a00fc022805d006600040aa800302ba110447e8021000605c43c38969006e011a019c00100060084019803b11e205c400182bb04b200d405c895a807f00f401f80031146000443d83eb00b100f601e82ab00a500f60f0803c8027004409e82c102ae0b9400940578b6e053412d404b800a0082019c1551379007616580fd02ba0072013c2b100bd0056220804a8027150c5628a9e8023000c42e400d955e014a003c0571459001600985dd000e066c00985dd0026001402d800c800b297414e82990152021c003806100220eec55285b10009004e029800d9172106c45c85dd0019004600380610882024c00a80a9004e004c008400d9172001c0308093077600cc22985b1015200344804033806622e2008c011000900ce04980070882018403189410023001c03083bb01260fe400a8a5d01520a440088aa704d6033448e87890b6629240194063928200161dd80a9052209ac00280f880c3003c223405b800624d2003c00f009500161338789000e0012025c04b00b6017600189e480b7012c4f4401b873a006a027cac11429006e00d89f88097016c02780568027024c1dd826b01ea03e413380130b66012c033886a80b728b4027c0ad009e002a02bc003142501560018a0680a7000c4574051817e033a027c15502ba1b5a026c2bd01cd01260218a24808f02e43c0404580062852021c003141500fe00188b2807b000c44f403b800626f2005c00b115d00660518018805b0cec0164033801e0622002c00501b5003e0568a5b001e22ba018c031006600ec1d689a0806300c420c89a880770e7c1cb899e80670e9c23a839b135500c61da803a805b028c05c83990176152426a809a8023031c008401985860062015c0bf013d006605c8028801f1774005c0031171002600088f4800700ac007800909ba002c056800307d62314019833f07560062015c031001200bc01e4019803205b41fd4009805a00fc2018069051a00ac005800f015a000c0218047008a0bcc0478009099e016c1e1400981ba01d4222806504ea1e4c3cb878f0de20c2c191879500121e62023c28d0056002c0078003051e1b8422283b70dbe0e74462404580062222021c0ad0006010a018c02b0061) (ReplayFast.packedGroup 4 0x460b38005800a177400a400d87ce0b2401d4001800200160098005001602b402d808b011202a41d982cb001e0fe400e815d158203f4119829d154e06140c085bd084e0e1c1c6803908ae241c52f81c30231001600980190016016c002801f002200140064011800a003c02c805b0152001401f83f902ba0b6426380110046009a00fc08b01520ee417980c902760104147806a800f003c003401980b6004c1bf800a8027003c00f8025001602b402d816b0142004c019804300aa013405c82c3005600a2009c16b0036004c0aa803f098e0fe402e40138042004c02282c3003200ae10a803a804b002c00f82cb07f205e40ac8056803f003c02f800b003e0094029804d0066011c0168042804b006c02480a1004a01442a6814100410096163802b008a09640aa80250069007e017802b01aa007c21d83bd00620f543c2803d009e010a00fc159003e16da02fc05b14b2002a015c535005500f626184c7007901760ae82d90db1013e262804e807722c429988ba805700ac01d4001800228ba02dc00112810166000886880ab00044ff40538002289a027c0011465013600089a4809700044a14047800227aa022c00113cd010e0008a1e807f000450e403d8002288a01dc001134100de0008974806700044bb4027800220c2010c00112c5)) (q (ReplayFast.packedGroup 1 0xfa000c00b00220004006804a8003001c000800506fe0022006c00506fe0002003c00500020d4c52b829f02c60ff400b40018036000401b800d000d) (ReplayFast.packedGroup 0 0x800f00d10006001800100be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15366 : (runProg 6 (evenMask 217) (s15366,get4 s15366 0) p15366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h30 h34 h38 h52 h56 h72 h77 h85 h94 h98 h99 h104 h108 h116
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s15366 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1404 27),(R (R Z7774 u99 99) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2771,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z593,(R Z6898 u6 6),Z593,Z593⟩,(R u34 (R u2 Z1732 2) 34),(R u121 Z2978 121),Z4616⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7143 u99 99),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u108 Z2197 108),Z3276,Z5067⟩,⟨⟨(R u85 Z1187 85),(R (R (R Z7393 u52 52) u77 77) u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2414,Z3692,(R Z5218 u56 56)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R Z6756 u4 4) u10 10) u104 104),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u30 Z1507 30),(R Z7806 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2837,Z4252⟩,⟨⟨(R u30 Z674 30),(R (R (R (R Z6955 u6 6) u18 18) u52 52) u116 116),(R u30 Z674 30),(R u30 Z674 30)⟩,(R u101 Z1894 101),(R (R Z3076 u44 44) u52 52),Z4700⟩,⟨⟨(R u27 Z954 27),(R (R Z7203 u10 10) u18 18),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2265 108),Z3307,Z5100⟩,⟨⟨Z1234,(R Z7463 u104 104),Z1234,Z1234⟩,Z2449,Z3756,(R Z5785 u56 56)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z6797 u4 4) u18 18) u99 99),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1572 27),(R (R Z7843 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2908 u104 104) u116 116),Z4440⟩,⟨⟨Z737,(R (R (R Z7023 u6 6) u52 52) u116 116),Z737,Z737⟩,(R u37 Z1970 37),Z3172,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z1036,(R (R (R (R Z7268 u10 10) u52 52) u104 104) u116 116),Z1036,Z1036⟩,(R u101 Z2307 101),Z3439,Z5136⟩,⟨⟨(R (R Z1331 u10 10) u18 18),(R (R (R Z7508 u18 18) u52 52) u116 116),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R u121 Z2516 121),Z3859,(R (R Z6072 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z6854 u4 4) u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1626,Z2946,(R Z4540 u56 56)⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7064 u52 52) u77 77) u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,Z2112,Z3219,(R (R (R Z4864 u8 8) u56 56) u72 72)⟩,⟨⟨(R u85 Z1131 85),(R (R (R (R Z7316 u18 18) u52 52) u77 77) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2371,Z3577,Z5171⟩,⟨⟨(R u91 Z1385 91),(R (R Z7652 u99 99) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2645 u99 99) u116 116),(R (R Z3980 u8 8) u72 72),(R Z6296 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1424 91),(R Z7784 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2790,Z4080⟩,⟨⟨Z603,(R (R (R (R Z6913 u6 6) u10 10) u52 52) u116 116),Z603,Z603⟩,(R (R Z1788 u3 3) u33 33),(R u121 Z2982 121),(R Z4636 u56 56)⟩,⟨⟨Z918,(R (R (R Z7148 u52 52) u104 104) u116 116),Z918,Z918⟩,(R u108 Z2252 108),(R Z3288 u56 56),Z5073⟩,⟨⟨Z1193,(R Z7409 u18 18),Z1193,Z1193⟩,Z2430,Z3715,(R Z5460 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z6762 u4 4) u10 10),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1512 30),(R Z7810 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2850,(R Z4300 u56 56)⟩,⟨⟨Z708,(R (R (R Z7001 u6 6) u99 99) u104 104),Z708,Z708⟩,(R u101 Z1899 101),(R Z3100 u116 116),(R Z4720 u56 56)⟩,⟨⟨(R u91 Z977 91),(R (R Z7213 u10 10) u18 18),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2269 108),Z3312,Z5107⟩,⟨⟨Z1242,(R Z7467 u104 104),Z1242,Z1242⟩,(R Z2458 u44 44),Z3784,(R (R Z5996 u4 4) u99 99)⟩⟩,⟨⟨⟨Z491,(R (R (R (R Z6802 u4 4) u18 18) u52 52) u116 116),Z491,Z491⟩,(R u91 Z1586 91),(R u57 Z2929 57),Z4464⟩,⟨⟨Z758,(R (R (R Z7031 u6 6) u52 52) u116 116),Z758,Z758⟩,(R u37 Z1974 37),Z3187,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7278 u10 10),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2329,Z3470,Z5149⟩,⟨⟨(R Z1355 u94 94),(R (R Z7537 u18 18) u99 99),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u34 Z2558 34),Z3863,(R (R (R Z6087 u6 6) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z6860 u4 4) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1649,(R u57 Z2950 57),Z4556⟩,⟨⟨Z806,Z7076,Z806,Z806⟩,(R (R Z2140 u10 10) u44 44),Z3251,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1140,(R (R (R (R Z7366 u52 52) u77 77) u99 99) u116 116),Z1140,Z1140⟩,Z2377,Z3602,Z5176⟩,⟨⟨(R u91 Z1390 91),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2708 37),(R (R Z3996 u8 8) u72 72),Z6340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z6626 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1428 91),(R Z7790 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2803,Z4116⟩,⟨⟨Z608,(R (R Z6926 u6 6) u77 77),Z608,Z608⟩,(R u37 Z1879 37),(R u57 (R u27 Z3015 27) 57),Z4668⟩,⟨⟨Z927,(R (R Z7159 u52 52) u116 116),Z927,Z927⟩,(R u108 Z2257 108),Z3297,Z5086⟩,⟨⟨Z1202,Z7431,Z1202,Z1202⟩,Z2434,Z3721,Z5716⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z6771 u4 4) u77 77) u104 104),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u30 Z1519 30),(R Z7815 u104 104),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2856,Z4332⟩,⟨⟨(R (R Z718 u77 77) u94 94),(R (R Z7006 u6 6) u99 99),(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,(R u101 Z1940 101),(R u57 Z3118 57),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R (R Z7257 u10 10) u99 99) u104 104),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u108 Z2273 108),Z3382,Z5113⟩,⟨⟨(R Z1253 u72 72),Z7478,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2467 108),Z3811,(R (R (R Z6016 u4 4) u52 52) u116 116)⟩⟩,⟨⟨⟨Z504,(R Z6824 u4 4),Z504,Z504⟩,(R u91 Z1596 91),(R u121 Z2933 121),Z4504⟩,⟨⟨Z770,(R (R Z7044 u10 10) u99 99),Z770,Z770⟩,Z2016,Z3201,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z7287 u10 10) u52 52) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2348,Z3512,Z5156⟩,⟨⟨(R u27 Z1374 27),(R (R Z7543 u18 18) u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R (R Z2590 u98 98) u116 116),Z3875,(R Z6108 u77 77)⟩⟩,⟨⟨⟨Z560,(R (R (R Z6874 u4 4) u52 52) u116 116),Z560,Z560⟩,(R Z1654 u94 94),(R u57 Z2954 57),(R Z4576 u56 56)⟩,⟨⟨Z822,(R (R Z7086 u18 18) u99 99),Z822,Z822⟩,(R u108 Z2155 108),Z3262,(R Z5008 u56 56)⟩,⟨⟨Z1158,(R (R Z7371 u77 77) u104 104),Z1158,Z1158⟩,Z2381,Z3635,Z5181⟩,⟨⟨Z1394,Z7675,Z1394,Z1394⟩,(R u101 Z2734 101),(R (R Z4012 u8 8) u72 72),(R (R (R Z6386 u18 18) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z176,(R (R (R (R Z6727 u4 4) u6 6) u52 52) u116 116),Z176,Z176⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z7796 u99 99),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,Z2817,Z4164⟩,⟨⟨Z612,(R (R Z6938 u6 6) u104 104),Z612,Z612⟩,(R u101 Z1889 101),(R u121 (R u91 Z3041 91) 121),Z4684⟩,⟨⟨(R Z934 u66 66),(R (R (R Z7180 u10 10) u77 77) u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u108 Z2261 108),Z3303,Z5095⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z7458 u99 99),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2439,Z3743,(R Z5747 u56 56)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z6781 u4 4),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1560 27),Z7836,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2889,Z4412⟩,⟨⟨Z726,(R (R (R (R Z7012 u6 6) u52 52) u104 104) u116 116),Z726,Z726⟩,(R u37 Z1960 37),(R u121 Z3144 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7263 u10 10) u99 99),Z1018,Z1018⟩,(R u37 Z2284 37),Z3390,Z5131⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7484 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2474 108),Z3830,(R (R Z6038 u6 6) u77 77)⟩⟩,⟨⟨⟨(R Z510 u66 66),(R (R Z6850 u4 4) u99 99),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u30 Z1620 30),(R u121 Z2940 121),Z4524⟩,⟨⟨(R Z774 u77 77),(R Z7051 u10 10),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z3208 u94 94),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u85 Z1124 85),(R (R (R Z7303 u52 52) u77 77) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2355 u38 38),Z3564,Z5162⟩,⟨⟨(R u91 Z1380 91),(R Z7559 u18 18),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2606,Z3885,(R (R Z6154 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u44 44),(R Z6881 u4 4),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R Z1658 u94 94),(R u121 Z2974 121),Z4592⟩,⟨⟨(R Z829 u72 72),(R Z7139 u99 99),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2170,Z3268,Z5061⟩,⟨⟨(R u85 Z1178 85),(R (R Z7375 u77 77) u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2392,Z3663,(R Z5189 u56 56)⟩,⟨⟨(R u27 Z1400 27),(R (R Z7770 u99 99) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 (R u85 Z2742 85) 101),(R (R Z4028 u8 8) u72 72),(R Z6462 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z6598 u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1421 91),(R (R Z7775 u99 99) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u108 Z598 108),(R (R (R Z6901 u6 6) u10 10) u77 77),(R u108 Z598 108),(R u108 Z598 108)⟩,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R u121 Z2979 121),Z4620⟩,⟨⟨Z910,(R Z7144 u99 99),Z910,Z910⟩,(R u108 Z2203 108),Z3277,Z5070⟩,⟨⟨(R u85 Z1188 85),(R Z7405 u18 18),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2418,Z3694,Z5276⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6758 u4 4) u10 10),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u30 Z1509 30),(R Z7807 u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2839,Z4272⟩,⟨⟨Z675,(R (R Z6973 u6 6) u99 99),Z675,Z675⟩,(R u101 Z1895 101),(R (R Z3077 u44 44) u52 52),Z4704⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7207 u10 10) u18 18) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2266 108),Z3308,Z5101⟩,⟨⟨Z1236,(R (R (R Z7464 u52 52) u104 104) u116 116),Z1236,Z1236⟩,Z2450,Z3758,Z5788⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z6798 u4 4) u18 18) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1580 91),(R (R Z7844 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2909 u104 104),Z4444⟩,⟨⟨Z739,(R Z7024 u6 6),Z739,Z739⟩,(R u37 Z1971 37),(R u30 Z3173 30),(R (R (R Z4764 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1037 u116 116),(R (R Z7269 u10 10) u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u101 Z2310 101),Z3441,Z5137⟩,⟨⟨Z1347,(R (R Z7533 u18 18) u99 99),Z1347,Z1347⟩,(R u121 Z2519 121),Z3860,(R Z6082 u6 6)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z6855 u4 4) u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1640,(R u57 Z2947 57),Z4544⟩,⟨⟨(R Z799 u8 8),(R Z7068 u18 18),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2117,Z3233,(R (R (R Z4872 u8 8) u56 56) u72 72)⟩,⟨⟨Z1133,(R (R Z7335 u77 77) u104 104),Z1133,Z1133⟩,Z2373,Z3578,Z5172⟩,⟨⟨(R u91 Z1387 91),(R Z7655 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2646 u99 99),(R (R Z3984 u8 8) u72 72),(R Z6318 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6618 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2792,Z4084⟩,⟨⟨(R u108 Z604 108),(R (R Z6917 u6 6) u77 77),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1818,(R u57 (R u27 Z3003 27) 57),Z4644⟩,⟨⟨Z920,(R Z7149 u104 104),Z920,Z920⟩,(R u108 Z2254 108),Z3292,Z5076⟩,⟨⟨Z1194,(R Z7425 u99 99),Z1194,Z1194⟩,Z2431,Z3716,Z5616⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z6765 u4 4) u18 18) u77 77),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1513 30),(R Z7811 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2853,Z4304⟩,⟨⟨Z710,(R (R Z7003 u6 6) u99 99),Z710,Z710⟩,(R u101 Z1901 101),Z3105,Z4732⟩,⟨⟨(R u91 Z979 91),(R (R Z7214 u10 10) u18 18),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2270 108),Z3313,Z5108⟩,⟨⟨Z1245,Z7474,Z1245,Z1245⟩,(R u108 Z2462 108),Z3786,(R (R Z5998 u4 4) u104 104)⟩⟩,⟨⟨⟨Z497,(R (R Z6804 u4 4) u18 18),Z497,Z497⟩,(R u91 Z1590 91),(R u121 Z2930 121),Z4468⟩,⟨⟨Z759,(R (R (R Z7032 u6 6) u52 52) u116 116),Z759,Z759⟩,(R u101 Z1998 101),Z3192,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z7279 u10 10) u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2341,Z3472,(R Z5153 u56 56)⟩,⟨⟨(R Z1356 u94 94),(R (R Z7540 u18 18) u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2574,Z3864,(R (R (R Z6088 u6 6) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u91 Z555 91),(R (R Z6861 u4 4) u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1651,(R u57 Z2951 57),Z4560⟩,⟨⟨Z809,(R (R Z7078 u52 52) u116 116),Z809,Z809⟩,(R u108 Z2144 108),Z3258,(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7367 u77 77) u99 99),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2378,Z3613,Z5177⟩,⟨⟨(R u91 Z1391 91),(R Z7664 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2714 37),(R (R Z4000 u8 8) u72 72),(R Z6356 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6676 u52 52) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1429 91),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2804,Z4148⟩,⟨⟨(R u108 Z609 108),(R (R (R (R Z6928 u6 6) u52 52) u77 77) u116 116),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u37 Z1880 37),(R u121 (R u91 Z3029 91) 121),Z4672⟩,⟨⟨(R Z930 u66 66),(R (R Z7167 u52 52) u116 116),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u108 Z2258 108),Z3298,Z5090⟩,⟨⟨Z1203,Z7432,Z1203,Z1203⟩,Z2435,Z3722,(R Z5721 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R (R Z6774 u4 4) u77 77),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u30 Z1524 30),(R Z7816 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2857,Z4340⟩,⟨⟨(R (R Z720 u77 77) u94 94),(R (R Z7007 u6 6) u99 99),(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,(R u101 Z1941 101),(R u121 Z3132 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1013 u4 4) u18 18) u52 52),(R (R Z7260 u10 10) u99 99),(R (R (R Z1013 u4 4) u18 18) u52 52),(R (R (R Z1013 u4 4) u18 18) u52 52)⟩,(R u108 Z2275 108),Z3384,Z5114⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7479 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2468 108),Z3814,(R Z6017 u4 4)⟩⟩,⟨⟨⟨(R Z506 u66 66),(R (R (R Z6825 u4 4) u52 52) u116 116),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u91 Z1597 91),(R u121 Z2934 121),Z4512⟩,⟨⟨(R Z771 u77 77),(R (R Z7045 u10 10) u104 104),(R Z771 u77 77),(R Z771 u77 77)⟩,(R (R Z2032 u38 38) u56 56),Z3205,(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨⟨Z1095,(R (R (R Z7288 u10 10) u52 52) u116 116),Z1095,Z1095⟩,(R Z2351 u38 38),Z3545,Z5158⟩,⟨⟨(R u27 Z1377 27),(R (R Z7544 u18 18) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2591 u98 98) u116 116),Z3880,(R Z6114 u18 18)⟩⟩,⟨⟨⟨Z565,(R Z6876 u4 4),Z565,Z565⟩,(R Z1655 u94 94),(R u57 Z2955 57),Z4580⟩,⟨⟨(R Z824 u72 72),(R (R (R Z7091 u18 18) u52 52) u116 116),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 Z2156 108),Z3264,Z5020⟩,⟨⟨(R u85 Z1175 85),(R (R Z7372 u77 77) u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2382,Z3642,Z5182⟩,⟨⟨(R u27 Z1395 27),(R (R Z7678 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 (R u85 Z2736 85) 101),(R (R Z4016 u8 8) u72 72),(R (R (R Z6388 u18 18) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z6744 u4 4) u52 52) u116 116),Z187,Z187⟩,⟨(R u30 Z1501 30),(R Z7803 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2819,Z4188⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6940 u6 6),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u101 Z1890 101),Z3052,Z4688⟩,⟨⟨Z936,(R (R (R (R Z7184 u10 10) u52 52) u77 77) u116 116),Z936,Z936⟩,(R u108 Z2262 108),Z3304,Z5096⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z7459 u99 99),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2443,Z3746,Z5760⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z6784 u4 4) u99 99),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z7837 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2894,Z4416⟩,⟨⟨Z728,(R (R Z7013 u6 6) u104 104),Z728,Z728⟩,(R u37 Z1961 37),(R u121 Z3150 121),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z7264 u10 10) u99 99),Z1026,Z1026⟩,(R u37 Z2285 37),Z3432,Z5132⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7485 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2480 108),Z3835,(R Z6042 u6 6)⟩⟩,⟨⟨⟨(R Z511 u66 66),(R (R Z6851 u4 4) u99 99),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u30 Z1621 30),(R u121 Z2941 121),Z4528⟩,⟨⟨(R Z776 u77 77),(R (R Z7059 u77 77) u99 99),(R Z776 u77 77),(R Z776 u77 77)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z3209 u94 94),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u85 Z1125 85),(R (R (R Z7311 u18 18) u77 77) u99 99),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2367,Z3568,Z5163⟩,⟨⟨(R u91 Z1382 91),(R (R (R Z7561 u18 18) u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2616 u52 52),Z3888,(R (R Z6156 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),(R (R Z6892 u6 6) u99 99),(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2975 121),Z4596⟩,⟨⟨(R u65 Z859 65),(R Z7140 u99 99),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2181,Z3270,Z5063⟩,⟨⟨Z1182,(R (R (R Z7384 u52 52) u77 77) u116 116),Z1182,Z1182⟩,Z2395,Z3689,Z5190⟩,⟨⟨(R u27 Z1401 27),(R (R Z7771 u99 99) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 (R u85 Z2746 85) 101),(R (R Z4032 u8 8) u72 72),(R (R Z6478 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z6600 u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1422 91),(R Z7782 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2777 u38 38) u56 56),Z4064⟩,⟨⟨(R u108 Z600 108),(R (R (R Z6903 u6 6) u10 10) u18 18),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1773,(R u121 Z2980 121),Z4624⟩,⟨⟨Z911,(R Z7146 u104 104),Z911,Z911⟩,(R Z2222 u99 99),Z3280,Z5071⟩,⟨⟨(R u85 Z1189 85),(R Z7406 u18 18),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2427,Z3696,Z5296⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R (R (R Z6760 u4 4) u10 10) u52 52) u116 116),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u30 Z1510 30),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2841,Z4280⟩,⟨⟨(R u30 Z681 30),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u30 Z681 30),(R u30 Z681 30)⟩,(R u101 Z1896 101),(R u108 Z3090 108),(R Z4712 u56 56)⟩,⟨⟨(R u91 Z971 91),(R (R Z7210 u10 10) u18 18),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2267 108),Z3309,Z5103⟩,⟨⟨Z1238,(R Z7465 u104 104),Z1238,Z1238⟩,Z2451,Z3760,(R (R Z5966 u4 4) u77 77)⟩⟩,⟨⟨⟨(R Z455 u77 77),(R (R Z6800 u4 4) u18 18),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1584 91),(R (R Z7849 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2910 u104 104) u116 116),(R Z4456 u56 56)⟩,⟨⟨Z755,(R (R (R Z7027 u6 6) u52 52) u116 116),Z755,Z755⟩,(R u37 Z1972 37),(R u30 Z3174 30),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),(R (R Z7270 u10 10) u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z2313 101),Z3443,Z5146⟩,⟨⟨Z1353,(R (R (R (R Z7535 u18 18) u52 52) u99 99) u116 116),Z1353,Z1353⟩,(R u121 Z2529 121),Z3861,(R (R (R Z6085 u6 6) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z6858 u4 4) u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1641,(R u57 Z2948 57),Z4548⟩,⟨⟨(R Z801 u8 8),(R Z7073 u99 99),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u34 Z2122 34),Z3234,(R (R (R Z4879 u8 8) u56 56) u72 72)⟩,⟨⟨Z1134,(R (R (R Z7339 u52 52) u77 77) u116 116),Z1134,Z1134⟩,Z2374,Z3589,(R Z5174 u56 56)⟩,⟨⟨(R u91 Z1388 91),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2700,(R (R Z3988 u8 8) u72 72),Z6332⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z6622 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z1426 91),(R Z7788 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2794,(R Z4108 u56 56)⟩,⟨⟨Z605,(R (R (R Z6923 u6 6) u77 77) u99 99),Z605,Z605⟩,(R u34 Z1819 34),(R u57 (R u27 Z3012 27) 57),Z4652⟩,⟨⟨Z922,(R Z7150 u104 104),Z922,Z922⟩,(R u108 Z2255 108),Z3294,Z5078⟩,⟨⟨Z1199,Z7428,Z1199,Z1199⟩,Z2432,Z3718,Z5671⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6767 u4 4) u77 77),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u30 Z1516 30),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2854,Z4308⟩,⟨⟨Z712,(R (R Z7004 u6 6) u99 99),Z712,Z712⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7230 u10 10) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2271 108),Z3337,Z5109⟩,⟨⟨(R Z1248 u72 72),(R (R Z7475 u52 52) u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2464,Z3789,(R (R Z6000 u4 4) u104 104)⟩⟩,⟨⟨⟨Z498,(R (R Z6821 u4 4) u104 104),Z498,Z498⟩,(R u91 Z1591 91),(R u121 Z2931 121),Z4472⟩,⟨⟨Z760,(R (R (R Z7033 u6 6) u52 52) u116 116),Z760,Z760⟩,(R u101 Z1999 101),Z3196,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z7281 u10 10),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2342,Z3473,Z5154⟩,⟨⟨(R u27 Z1365 27),(R (R Z7541 u18 18) u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2585,Z3866,(R Z6094 u6 6)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z6869 u4 4),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1652,(R u57 Z2952 57),Z4564⟩,⟨⟨Z815,Z7079,Z815,Z815⟩,(R u108 Z2147 108),Z3259,(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨⟨Z1148,(R (R Z7368 u77 77) u99 99),Z1148,Z1148⟩,Z2379,Z3620,(R Z5179 u56 56)⟩,⟨⟨(R u91 Z1392 91),Z7673,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u101 Z2729 101),(R (R Z4004 u8 8) u72 72),(R (R Z6366 u18 18) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z6690 u52 52) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1447,(R (R (R Z7792 u52 52) u99 99) u116 116),Z1447,Z1447⟩,Z2805,Z4152⟩,⟨⟨(R u108 Z610 108),(R (R Z6929 u6 6) u77 77),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u37 Z1885 37),(R u121 (R u91 Z3038 91) 121),Z4676⟩,⟨⟨(R Z932 u66 66),(R (R Z7168 u52 52) u116 116),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u108 Z2259 108),Z3299,Z5092⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z7455 u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2437,Z3724,(R Z5728 u56 56)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R (R Z6775 u4 4) u52 52) u77 77) u116 116),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1553,(R Z7817 u104 104),Z1553,Z1553⟩,Z2858,Z4380⟩,⟨⟨(R (R Z721 u77 77) u94 94),(R (R Z7008 u6 6) u99 99),(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,Z1958,(R u121 Z3136 121),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R (R (R Z7261 u10 10) u52 52) u99 99) u116 116),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,Z2276,Z3385,Z5128⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7482,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2471,Z3823,(R Z6019 u4 4)⟩⟩,⟨⟨⟨(R Z507 u66 66),(R Z6827 u4 4),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u91 Z1598 91),(R u121 Z2935 121),Z4516⟩,⟨⟨(R Z772 u77 77),(R Z7047 u10 10),(R Z772 u77 77),(R Z772 u77 77)⟩,(R (R Z2033 u8 8) u38 38),(R Z3206 u94 94),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u30 Z1110 30),(R (R (R Z7289 u10 10) u52 52) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R Z2353 u38 38),Z3546,Z5159⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z7553 u18 18) u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2593 u98 98) u116 116),Z3881,Z6122⟩⟩,⟨⟨⟨(R (R Z586 u4 4) u10 10),(R (R (R Z6878 u4 4) u52 52) u116 116),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,(R Z1656 u94 94),(R u57 Z2956 57),Z4584⟩,⟨⟨(R Z825 u72 72),(R (R Z7114 u52 52) u116 116),(R Z825 u72 72),(R Z825 u72 72)⟩,Z2162,Z3265,Z5058⟩,⟨⟨(R u85 Z1176 85),(R (R (R (R Z7373 u52 52) u77 77) u104 104) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2388,Z3645,(R Z5187 u56 56)⟩,⟨⟨(R u27 Z1397 27),(R (R Z7682 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2738 101),(R (R Z4020 u8 8) u72 72),(R Z6394 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z6750 u4 4) u10 10) u18 18),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u30 Z1504 30),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2824,Z4212⟩,⟨⟨(R Z642 u5 5),(R (R (R Z6942 u6 6) u52 52) u116 116),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 Z1891 101),(R (R Z3073 u44 44) u52 52),Z4692⟩,⟨⟨(R u27 Z941 27),(R (R Z7194 u10 10) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2263 108),Z3305,(R Z5098 u56 56)⟩,⟨⟨Z1229,(R Z7460 u99 99),Z1229,Z1229⟩,Z2444,Z3747,Z5767⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z6789 u4 4) u52 52) u116 116),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z7838 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2900,Z4428⟩,⟨⟨Z729,(R (R Z7014 u6 6) u104 104),Z729,Z729⟩,(R u37 Z1962 37),Z3155,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z7266 u10 10) u104 104),Z1027,Z1027⟩,(R u37 Z2291 37),Z3433,(R Z5134 u56 56)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7503 u18 18) u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2485 u104 104),Z3854,(R Z6053 u6 6)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R (R (R Z6852 u4 4) u52 52) u99 99) u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u30 Z1622 30),(R u121 Z2943 121),Z4532⟩,⟨⟨Z777,(R (R Z7060 u77 77) u104 104),Z777,Z777⟩,(R u57 Z2067 57),(R Z3210 u94 94),(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨⟨(R u85 Z1127 85),(R (R (R Z7312 u18 18) u77 77) u104 104),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2368,Z3569,Z5165⟩,⟨⟨(R u91 Z1383 91),(R (R (R Z7562 u18 18) u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2641 u99 99) u116 116),Z3891,(R Z6212 u10 10)⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z6893 u6 6) u104 104),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2976 121),Z4604⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z2193 u44 44),Z3271,Z5065⟩,⟨⟨Z1184,(R (R (R Z7388 u52 52) u77 77) u116 116),Z1184,Z1184⟩,Z2401,Z3690,Z5191⟩,⟨⟨(R u27 Z1402 27),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2753,(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z6582 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z7783 u52 52) u99 99) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2779 u38 38) u56 56),Z4076⟩,⟨⟨Z602,(R (R Z6911 u6 6) u10 10),Z602,Z602⟩,(R (R Z1787 u3 3) u33 33),(R u121 Z2981 121),Z4628⟩,⟨⟨Z914,(R Z7147 u104 104),Z914,Z914⟩,(R u108 Z2251 108),Z3283,Z5072⟩,⟨⟨(R u85 Z1190 85),(R (R (R Z7407 u18 18) u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2429,Z3708,(R Z5427 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z6761 u4 4) u10 10),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1511 30),(R Z7809 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2847,Z4292⟩,⟨⟨(R u30 Z687 30),(R Z6979 u6 6),(R u30 Z687 30),(R u30 Z687 30)⟩,(R u101 Z1898 101),(R u108 Z3094 108),(R Z4716 u56 56)⟩,⟨⟨(R u91 Z973 91),(R (R (R (R Z7211 u10 10) u18 18) u52 52) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2268 108),Z3310,Z5106⟩,⟨⟨Z1240,(R Z7466 u104 104),Z1240,Z1240⟩,Z2455,Z3763,(R (R Z5994 u4 4) u99 99)⟩⟩,⟨⟨⟨Z488,(R (R Z6801 u4 4) u18 18),Z488,Z488⟩,(R u91 Z1585 91),(R (R Z2911 u104 104) u116 116),Z4460⟩,⟨⟨Z757,(R Z7030 u6 6),Z757,Z757⟩,(R u37 Z1973 37),(R u30 Z3178 30),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7271 u10 10) u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2316 101),Z3446,Z5148⟩,⟨⟨(R Z1354 u94 94),(R (R Z7536 u18 18) u99 99),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2541,Z3862,(R (R (R Z6086 u6 6) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u91 Z550 91),(R (R (R (R Z6859 u4 4) u52 52) u104 104) u116 116),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1642,(R u57 Z2949 57),Z4552⟩,⟨⟨(R Z803 u8 8),(R Z7074 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u34 Z2134 34),Z3245,(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨⟨Z1137,(R (R Z7365 u77 77) u99 99),Z1137,Z1137⟩,Z2376,Z3598,Z5175⟩,⟨⟨(R u91 Z1389 91),(R Z7661 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2703 37),(R (R Z3992 u8 8) u72 72),(R (R Z6334 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6624 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1427 91),(R Z7789 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2801,Z4112⟩,⟨⟨(R u108 Z606 108),(R (R (R Z6924 u6 6) u77 77) u104 104),(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R u57 (R u27 Z3014 27) 57),(R Z4660 u56 56)⟩,⟨⟨Z924,(R Z7151 u104 104),Z924,Z924⟩,(R u108 Z2256 108),Z3295,Z5081⟩,⟨⟨Z1201,(R (R Z7430 u52 52) u116 116),Z1201,Z1201⟩,Z2433,Z3719,(R Z5713 u56 56)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6770 u4 4) u77 77) u99 99),Z300,Z300⟩,⟨(R u30 Z1518 30),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2855,Z4328⟩,⟨⟨Z715,(R (R (R (R Z7005 u6 6) u52 52) u99 99) u116 116),Z715,Z715⟩,(R u101 Z1939 101),(R u57 Z3112 57),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z989,(R Z7232 u10 10),Z989,Z989⟩,(R u108 Z2272 108),Z3341,Z5112⟩,⟨⟨(R Z1250 u72 72),Z7477,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2465,Z3810,(R (R (R Z6014 u4 4) u52 52) u116 116)⟩⟩,⟨⟨⟨Z501,(R Z6823 u4 4),Z501,Z501⟩,(R u91 Z1592 91),(R u121 Z2932 121),Z4484⟩,⟨⟨Z768,(R (R Z7039 u10 10) u18 18),Z768,Z768⟩,(R u101 Z2000 101),Z3198,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z7283 u10 10) u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2345,Z3475,Z5155⟩,⟨⟨(R u27 Z1372 27),(R (R (R (R Z7542 u18 18) u52 52) u104 104) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R (R Z2588 u98 98) u116 116),Z3868,(R Z6098 u6 6)⟩⟩,⟨⟨⟨(R u91 Z558 91),(R Z6871 u4 4),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1653 u94 94),(R u57 Z2953 57),Z4568⟩,⟨⟨Z819,Z7080,Z819,Z819⟩,Z2150,Z3260,(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨Z1154,(R (R Z7369 u77 77) u99 99),Z1154,Z1154⟩,Z2380,Z3633,Z5180⟩,⟨⟨(R u91 Z1393 91),(R (R Z7674 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u101 Z2732 101),(R (R Z4008 u8 8) u72 72),(R (R Z6372 u18 18) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6692 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1473 u21 21),(R Z7794 u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2806,Z4160⟩,⟨⟨(R u108 Z611 108),(R (R Z6937 u6 6) u99 99),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 (R u91 Z3040 91) 121),(R Z4680 u56 56)⟩,⟨⟨(R Z933 u66 66),(R (R (R Z7174 u10 10) u18 18) u77 77),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u108 Z2260 108),Z3301,Z5093⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z7457 u52 52) u99 99) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2438,Z3742,(R Z5734 u56 56)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6776 u4 4) u77 77),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1559 27),(R (R Z7833 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2887,(R Z4408 u56 56)⟩,⟨⟨Z724,(R (R Z7011 u6 6) u104 104),Z724,Z724⟩,(R u37 Z1959 37),(R u121 Z3138 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7262 u10 10) u99 99),Z1016,Z1016⟩,(R u37 Z2278 37),Z3386,Z5129⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7483 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2473 108),Z3824,(R Z6030 u6 6)⟩⟩,⟨⟨⟨(R Z509 u66 66),(R (R (R Z6848 u4 4) u99 99) u104 104),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1606,(R u121 Z2939 121),Z4520⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7049 u10 10) u52 52) u116 116),(R Z773 u77 77),(R Z773 u77 77)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z3207 u94 94),(R (R (R Z4809 u8 8) u56 56) u72 72)⟩,⟨⟨(R u85 Z1122 85),(R (R Z7299 u77 77) u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2354 u38 38),Z3550,(R Z5161 u56 56)⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z7557 u18 18) u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2594,Z3883,(R Z6140 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z6879 u4 4) u52 52) u116 116),(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,Z1657,(R u121 Z2973 121),Z4588⟩,⟨⟨(R Z828 u72 72),(R (R Z7137 u99 99) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,(R Z2168 u98 98),Z3267,Z5059⟩,⟨⟨(R u85 Z1177 85),(R (R Z7374 u77 77) u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2389,Z3661,(R Z5188 u56 56)⟩,⟨⟨(R u27 Z1398 27),(R (R Z7684 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2740 101),(R (R Z4024 u8 8) u72 72),(R Z6396 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z6752 u4 4) u10 10),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u30 Z1505 30),(R Z7805 u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R Z2827 u56 56),Z4228⟩,⟨⟨Z671,(R (R (R Z6950 u6 6) u18 18) u99 99),Z671,Z671⟩,(R u101 Z1892 101),(R Z3074 u52 52),(R Z4696 u56 56)⟩,⟨⟨(R u27 Z945 27),(R Z7196 u10 10),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2264 108),Z3306,Z5099⟩,⟨⟨Z1232,(R Z7462 u104 104),Z1232,Z1232⟩,Z2445,Z3750,Z5773⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z6794 u4 4) u18 18),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1571 27),(R (R Z7839 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2906 u104 104) u116 116),Z4432⟩,⟨⟨Z733,(R (R Z7015 u6 6) u104 104),Z733,Z733⟩,(R u37 Z1969 37),Z3158,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z7267 u10 10) u104 104),Z1029,Z1029⟩,(R u101 Z2304 101),Z3437,Z5135⟩,⟨⟨Z1307,(R (R Z7504 u18 18) u104 104),Z1307,Z1307⟩,(R u57 Z2490 57),Z3858,(R (R Z6066 u6 6) u99 99)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z6853 u4 4) u99 99),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1623,(R u121 Z2945 121),Z4536⟩,⟨⟨Z796,(R Z7062 u77 77),Z796,Z796⟩,(R u121 Z2093 121),Z3211,(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R u85 Z1128 85),(R (R Z7315 u18 18) u77 77),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2370,Z3572,Z5170⟩,⟨⟨(R u91 Z1384 91),(R (R (R Z7563 u18 18) u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2644 u99 99) u116 116),(R (R Z3976 u8 8) u72 72),(R (R Z6238 u18 18) u77 77)⟩⟩,⟨⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z6897 u6 6) u52 52) u116 116),(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,(R u34 Z1726 34),(R u121 Z2977 121),(R Z4608 u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7142 u99 99),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z2194 u44 44),Z3274,Z5066⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7392 u52 52) u77 77) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2406,Z3691,Z5192⟩,⟨⟨(R u27 Z1403 27),(R (R Z7773 u99 99) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2758,(R (R Z4040 u8 8) u72 72),(R (R (R Z6586 u52 52) u99 99) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15366 ok15366)
