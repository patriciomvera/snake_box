import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 7084387479601361141788) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 129752305074196) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 1188972292462395396) (lf 878304192388087836) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93091568007182266614972436) (lf 882803942382665736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868617) (lf 13153992772) (lf 16711868617) (lf 16711868617)) (lf 16846119099)) (node (node (lf 6641530511650192507012) (lf 963877535123947578) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 1112485875990003748) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 1062958370958999622) (lf 53332690001951) (lf 53332690001951)) (lf 17249067257)) (node (node (lf 10478164998020038606868) (lf 810733704497758236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231119024) (lf 8707655911099364409352) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 131407143526599) (lf 3391797))) (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 163834346455074) (lf 117658348077086) (lf 163834346455074) (lf 163834346455074)) (node (lf 5839167571) (lf 1153002877057892372) (lf 5839167571) (lf 5839167571)) (lf 8121131109)) (node (node (lf 17985404932) (lf 1026927928028200990) (lf 17985404932) (lf 17985404932)) (node (lf 93696104730989123072213014) (lf 882803943187972116) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 17180917840) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139105067180253)) (node (node (lf 14429642887) (lf 1144019867797536832) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 107764152664132) (lf 139100906021045) (lf 139100906021045)) (lf 8265145767599913156766) (lf 3252619)) (node (node (lf 122606218076303) (lf 12886081600) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 84671925010446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 3547567))) (node (node (node (lf 172037) (lf 1179715) (lf 172037) (lf 172037)) (node (lf 855780697969049742) (lf 136352327729216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916693) (lf 7305793443383040573466) (lf 14295916693) (lf 14295916693)) (lf 16443547861)) (node (node (lf 7600842271574581174410) (lf 13087703092) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515577) (lf 999883785980239898) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8117414159328276348964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 828746454143238280) (lf 1144030866671910996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341883) (lf 7305550239107557474312) (lf 8523341883) (lf 8523341883)) (lf 140752589668572) (lf 3162383)) (node (node (lf 10773132748219717271556) (lf 1116998270368809024) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490495625) (lf 8191093037137563779086) (lf 13490495625) (lf 13490495625)) (lf 15906726117) (lf 3178833))) (node (node (node (lf 2617319431) (lf 878294296514854936) (lf 2617319431) (lf 2617319431)) (node (lf 11879653521) (lf 1008916280176803898) (lf 11879653521) (lf 11879653521)) (node (lf 14967038163) (lf 108863462883376) (lf 14967038163) (lf 14967038163)) (lf 17249018101)) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 2023504) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 1062946276331094064) (lf 121510733455517) (lf 121510733455517)) (lf 9445881521099733975230)) (node (node (lf 6862900449933387776138) (lf 1035953271707844708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356260913) (lf 108860778528776) (lf 35738356260913) (lf 35738356260913)) (lf 130307497681061) (lf 3490077)) (node (node (lf 1026919682362613892) (lf 1144050654458658936) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794243) (lf 8781641049076476379150) (lf 1794243) (lf 1794243)) (lf 17114718439) (lf 3277149)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 1008916278163537948) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 738671708118220820) (lf 7449731087) (lf 7449731087)) (lf 2007219)) (node (node (lf 92919001391241) (lf 1008913529384468508) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716973625493) (lf 12013649934) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 130855037943876) (lf 16711950549) (lf 16711950549)) (lf 70926889492573)) (node (node (lf 7822230220957683957892) (lf 1144021520219095098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064504349) (lf 135800692539428) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 8781650087062056714310) (lf 69825364418591) (lf 69825364418591)) (lf 17249050873)) (node (node (lf 121508719730837) (lf 1026906486611935260) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 8191201120230085984264) (lf 581699) (lf 581699)) (lf 1108012517094375590) (lf 3408183))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 13423149096) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 96767358402586) (lf 14295916691) (lf 14295916691)) (lf 8389566549)) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 98416223453204) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 140752253354076) (lf 6376104027) (lf 6376104027)) (lf 141304224719069)) (node (node (lf 1261021641035644936) (lf 123158725681248) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139101174472861) (lf 135804450734160) (lf 139101174472861) (lf 139101174472861)) (lf 9371950412022486253726) (lf 3547567)) (node (node (lf 855771350710796430) (lf 16912613500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 96766553096206) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3260741))) (node (node (node (lf 4630683653) (lf 105562781081664) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 17047289982) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 96768029491236) (lf 16443482325) (lf 16443482325)) (lf 991351)) (node (node (lf 9731948680) (lf 1638595) (lf 9731948680) (lf 9731948680)) (node (lf 4362543145) (lf 12013928496) (lf 4362543145) (lf 4362543145)) (node (lf 51133398294557) (lf 8191237164420267802660) (lf 51133398294557) (lf 51133398294557)) (lf 70927023726687)) (node (node (lf 50031738724379) (lf 1117010368419266646) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 6051198663690790535176) (lf 12953575611) (lf 12953575611)) (lf 15772475619) (lf 3326223)) (node (node (lf 10773348927599102173188) (lf 123158725263456) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 745539) (lf 8781442890692871716878) (lf 745539) (lf 745539)) (lf 15906676941) (lf 3293521))) (node (node (node (lf 4765048839) (lf 109964250251288) (lf 4765048839) (lf 4765048839)) (node (lf 434227) (lf 1117018065336205412) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 129754184122416) (lf 14967038103) (lf 14967038103)) (lf 2056315)) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 14898937907) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 7305793462074738245692) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841377)) (node (node (lf 8043618172539877081226) (lf 1117019164512288870) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11806492703664571351088) (lf 129751499767816) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 130307497435301) (lf 3309861)) (node (node (lf 6912598055) (lf 8264898035527627112476) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 6936669407425293664276) (lf 1925259) (lf 1925259)) (lf 140203773485287) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 9150593952646429409308) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 8117450179329202356244) (lf 16040845519) (lf 16040845519)) (lf 2056419)) (node (node (lf 6198790635083801870468) (lf 1144021518205829148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134702322458773) (lf 882783600276701198) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711852185) (lf 122059079008326) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419804)) (node (node (lf 5838675991) (lf 1008911878976176192) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 1071955128611618852) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862875) (lf 1153042459476590672) (lf 140202833862875) (lf 140202833862875)) (lf 141304224555201)) (node (node (lf 990895282651873428) (lf 963857191340261406) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1859779) (lf 8191246156226359771144) (lf 1859779) (lf 1859779)) (lf 6913040425) (lf 3506491))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 102266661453876) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 10335420442) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852433461)) (node (node (lf 1216014783430770703) (lf 109964250382376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466519) (lf 10335182874) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 130857722298476) (lf 14832853203) (lf 14832853203)) (lf 141304224522429)) (node (node (lf 1261038683667202056) (lf 138551888470140) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9298023808194401697948) (lf 999920069864292403) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70925010329681) (lf 3227913)) (node (node (lf 999903581552427150) (lf 109963243552820) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8486466157489772093634) (lf 9530114062) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846282987) (lf 3211591))) (node (node (node (lf 13221568645) (lf 123154967126112) (lf 13221568645) (lf 13221568645)) (node (lf 167130062790696) (lf 139652339056726) (lf 167130062790696) (lf 167130062790696)) (node (lf 16443416725) (lf 11006509092) (lf 16443416725) (lf 16443416725)) (lf 2040055)) (node (node (lf 11812348040) (lf 15302418532) (lf 11812348040) (lf 11812348040)) (node (lf 8120639529) (lf 16577429564) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 999889283538616356) (lf 68725987057693) (lf 68725987057693)) (lf 141304358985951)) (node (node (lf 10404369013426366930962) (lf 1035951072684589152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819325103) (lf 6051225685288554807304) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 3408153)) (node (node (lf 125906229469349) (lf 139651399680126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695949) (lf 7305793436785970806798) (lf 1695949) (lf 1695949)) (lf 1957999) (lf 3490133))) (node (node (node (lf 13355786375) (lf 1026927927625547800) (lf 13355786375) (lf 13355786375)) (node (lf 1482931) (lf 1112467182413004808) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 108864268189756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114833147)) (node (node (lf 83418980840616371454885892) (lf 1026927929504596020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001528627387) (lf 16577822828) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265136760400524181660) (lf 8781541999571487998020) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023611969)) (node (node (lf 51129237069845) (lf 1135043458626453624) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557171377) (lf 7231862342004387381256) (lf 106115557171377) (lf 106115557171377)) (lf 1062975421309026468) (lf 3244331)) (node (node (lf 15503532199) (lf 98966515908636) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 90169885884436) (lf 15906611405) (lf 15906611405)) (lf 17248936113) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 9150611967044938924060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184724396580942) (lf 8781541973183208931348) (lf 184724396580942) (lf 184724396580942)) (lf 1859763)) (node (node (lf 7379454317793767399558) (lf 878307491057238046) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 9002839869819446395028) (lf 693635709898276884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711753881) (lf 14764703824) (lf 16711753881) (lf 16711753881)) (lf 114852675792886373586534460)) (node (node (lf 10671546515) (lf 1116998270033264704) (lf 10671546515) (lf 10671546515)) (node (lf 11658900734477227950108) (lf 96762392371248) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202699612375) (lf 8781650099156684619868) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506747171569856)) (node (node (lf 10551960982613777367054) (lf 109962438246440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1459221259480481796) (lf 8707863076682223829000) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1621361843396968488) (lf 3375425))) (node (node (node (lf 73733) (lf 85771571781660) (lf 73733) (lf 73733)) (node (lf 131404458762415) (lf 105565599039546) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509879316) (lf 130852219371546) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114357)) (node (node (lf 113811198828687) (lf 1035935127954047016) (lf 113811198828687) (lf 113811198828687)) (node (lf 1368215) (lf 792718200235491354) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 792723699739787300) (lf 16846151899) (lf 16846151899)) (lf 139104127525053)) (node (node (lf 101715094446217) (lf 1026937276360065108) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592315) (lf 6051171642093026263048) (lf 4362592315) (lf 4362592315)) (lf 15101321437) (lf 3244301)) (node (node (lf 15235063971) (lf 109963646206010) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 130851414065166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 200118431989860) (lf 3244363))) (node (node (node (lf 882795696851320965) (lf 138551552508028) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12953460911) (lf 138553901154406) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 130852890460196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 13289021510) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 8781532981377116962864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204578824383)) (node (node (lf 120407194837147) (lf 1135030264486920288) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 90169080578056) (lf 17114325167) (lf 17114325167)) (lf 7315693637) (lf 3162395)) (node (node (lf 1026919682362613922) (lf 1117015862554853472) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1679499) (lf 8781532962685419290638) (lf 1679499) (lf 1679499)) (lf 13503584176538181550126) (lf 3490135))) (node (node (node (lf 13355901063) (lf 1144021517937393688) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 12013600776) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 129754989428796) (lf 14430150809) (lf 14430150809)) (lf 17114816747)) (node (node (lf 117110136283283) (lf 1144021519816441908) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065261234) (lf 17180917811) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976408625308) (lf 8707854102468317904964) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926620958785)) (node (node (lf 4093878293) (lf 109961364504600) (lf 4093878293) (lf 4093878293)) (node (lf 869299194305118384) (lf 7231916385199915925512) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892455) (lf 3211569)) (node (node (lf 15503581351) (lf 123155772080156) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 108861583835156) (lf 6376005711) (lf 6376005711)) (lf 17181819056) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 9297996768450533867548) (lf 3288670245) (lf 3288670245)) (node (lf 5302181903) (lf 130851816718356) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 1188972293469052934) (lf 878307490923020316) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 93091568025196665124454420) (lf 1071955126732570632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430052505) (lf 120959433146436) (lf 14430052505) (lf 14430052505)) (lf 9372081034554964132026)) (node (node (lf 7822122132367603810436) (lf 1008913531397734458) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738222026805) (lf 1112492473059868708) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 1071965570347958342) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969537)) (node (node (lf 103914386186389) (lf 837755302262030364) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620096901296) (lf 8781442887394336833544) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 131407143297191) (lf 3506485))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 163834346553390) (lf 123155906297886) (lf 163834346553390) (lf 163834346553390)) (node (lf 6107619411) (lf 8191345242015231868948) (lf 6107619411) (lf 6107619411)) (lf 8121131093)) (node (node (lf 2195460) (lf 1035935127282958366) (lf 2195460) (lf 2195460)) (node (lf 1515699) (lf 1112496870032703508) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 122060555403356) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139105067180221)) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021021) (lf 1071964475467087940) (lf 139100906021021) (lf 139100906021021)) (lf 9371954918371161194654) (lf 3260675)) (node (node (lf 122608365592731) (lf 1638544) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412634141899923931268) (lf 6051225688587089690638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449976939) (lf 3178821))) (node (node (node (lf 303109) (lf 1597584) (lf 303109) (lf 303109)) (node (lf 1071961176731410598) (lf 138551351017536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 882790194729222170) (lf 121510330785989) (lf 121510330785989)) (lf 16443547829)) (node (node (lf 7600842271574514024582) (lf 12482797626) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543157) (lf 12013830180) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 7305793448880598712356) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 8190993954647226564616) (lf 4228243487) (lf 4228243487)) (lf 6913040483) (lf 3211535)) (node (node (lf 10773348927599102173218) (lf 1135012668878323776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 110514207752328) (lf 8707601871202370748430) (lf 110514207752328) (lf 110514207752328)) (lf 16980484331) (lf 3211601))) (node (node (node (lf 4764803079) (lf 878300893584719896) (lf 4764803079) (lf 4764803079)) (node (lf 12953460881) (lf 1035937878343729216) (lf 12953460881) (lf 12953460881)) (node (lf 14430134471) (lf 11811815472) (lf 14430134471) (lf 14430134471)) (lf 16712114361)) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 14764703795) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 1071953475720052784) (lf 139103053766813) (lf 139103053766813)) (lf 9445881518900173848766)) (node (node (lf 8043492070650799079562) (lf 1117018065000661092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 70922862567473) (lf 9127460872) (lf 70922862567473) (lf 70922862567473)) (lf 125909316706469) (lf 3359007)) (node (node (lf 1368103) (lf 1144052853481914492) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 8707863079980758712334) (lf 1925315) (lf 1925315)) (lf 16040911023) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1026930676673052700) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 7231970434992514236436) (lf 14966972615) (lf 14966972615)) (lf 2056439)) (node (node (lf 110511187435657) (lf 1035935127148740636) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996881045) (lf 16577052686) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101239449) (lf 140750642741316) (lf 15101239449) (lf 15101239449)) (lf 70926889492541)) (node (node (lf 7822230220957885309060) (lf 109964250579008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570860085) (lf 1112510065246175268) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 8781713137456840015942) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751809)) (node (node (lf 103364630364308) (lf 1116978479159509020) (lf 103364630364308) (lf 103364630364308)) (node (lf 1614019) (lf 882780299124572168) (lf 1614019) (lf 1614019)) (lf 1108016365720617126) (lf 3506487))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 1026930677478359080) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 103364428267546) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 25840603750407) (lf 13087604776) (lf 25840603750407) (lf 25840603750407)) (node (lf 2023609) (lf 999880487445356564) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 129757271130206) (lf 6241869851) (lf 6241869851)) (lf 141304224719037)) (node (node (lf 1261038683667218452) (lf 125357748936804) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100905971869) (lf 135804584968272) (lf 139100905971869) (lf 139100905971869)) (lf 1843297) (lf 3383707)) (node (node (lf 999886538786652302) (lf 109962840899630) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504854511682) (lf 103363622961166) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 15906726115) (lf 3293509))) (node (node (node (lf 4630814725) (lf 13422952587) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 103365099356196) (lf 14832803989) (lf 14832803989)) (lf 1040503)) (node (node (lf 96766755192968) (lf 14228676692) (lf 96766755192968) (lf 96766755192968)) (node (lf 4362543129) (lf 11812134960) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 8781532974780047196196) (lf 68725718605853) (lf 68725718605853)) (lf 115457138711704186634747998)) (node (node (lf 10404224882845128286226) (lf 1135024766928781398) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953575599) (lf 8191020976244990836744) (lf 12953575599) (lf 12953575599)) (lf 15504007331) (lf 3227925)) (node (node (lf 99517145063587) (lf 126457260146790) (lf 99517145063587) (lf 99517145063587)) (node (lf 876611) (lf 7231970431693979353102) (lf 876611) (lf 876611)) (lf 16980484301) (lf 3342673))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 483379) (lf 1117019164847833190) (lf 483379) (lf 483379)) (node (lf 14430036119) (lf 130853695766576) (lf 14430036119) (lf 14430036119)) (lf 8523849851)) (node (node (lf 46732801155093) (lf 109964250480692) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124059) (lf 14899634270) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 8117450201319434911804) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841345)) (node (node (lf 1286173) (lf 1135033563021803622) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 130851011411976) (lf 106115691421873) (lf 106115691421873)) (lf 134705543946405) (lf 3326245)) (node (node (lf 11342766243) (lf 8412471988117571960860) (lf 11342766243) (lf 11342766243)) (node (lf 8634058124478226382986) (lf 7231817312605183361044) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 9372022478413690945710) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 9298167905236374257692) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972559) (lf 8781532965983954173972) (lf 14966972559) (lf 14966972559)) (lf 2056403)) (node (node (lf 7379382255801213173892) (lf 878294296917508126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936804533563976614036) (lf 891790796242968590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950537) (lf 129755660517446) (lf 16711950537) (lf 16711950537)) (lf 114852675792889672658419772)) (node (node (lf 5838725143) (lf 1008913531800387648) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311901) (lf 1112519960850972708) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 1062971565098647632) (lf 140202833862871) (lf 140202833862871)) (lf 17249018081)) (node (node (lf 120958896808084) (lf 1008893187614048286) (lf 120958896808084) (lf 120958896808084)) (node (lf 1613893) (lf 9445624753240890982408) (lf 1613893) (lf 1613893)) (lf 8121016361) (lf 3277117))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 105565196386356) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 120956614574106) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 87420906365063) (lf 954870334661230632) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564839) (lf 12013748250) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 140753327095916) (lf 16846135515) (lf 16846135515)) (lf 139104664527069)) (node (node (lf 84122774184073) (lf 139651400097918) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671898730652) (lf 999920071542030428) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 70925010313297) (lf 3326217)) (node (node (lf 1335331) (lf 1008905282241953844) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 120955809267726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1126030764565946594) (lf 3227975))) (node (node (node (lf 11074183301) (lf 123158389719136) (lf 11074183301) (lf 11074183301)) (node (lf 97318524493969) (lf 126458870415456) (lf 97318524493969) (lf 97318524493969)) (node (lf 134705007206597) (lf 120957285662756) (lf 134705007206597) (lf 134705007206597)) (lf 2089207)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 13154803780) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 1071946878650286116) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887647)) (node (node (lf 10404369013426501148690) (lf 1117015862219309152) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819325087) (lf 693629114774667272) (lf 12819325087) (lf 12819325087)) (lf 6778806341) (lf 3424537)) (node (node (lf 125905424130181) (lf 1008923973939626070) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679555) (lf 8117450176030667472910) (lf 1679555) (lf 1679555)) (lf 13503584176538450182222) (lf 3539285))) (node (node (node (lf 10134610055) (lf 1035935126880305176) (lf 10134610055) (lf 10134610055)) (node (lf 1532083) (lf 806225706286743560) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 12617121852) (lf 15101255893) (lf 15101255893)) (lf 16980599019)) (node (node (lf 86321931657363) (lf 1035935128759353396) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393243) (lf 15972810803) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344028) (lf 990899676335702084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889590881)) (node (node (lf 4093878299) (lf 1144050654123114616) (lf 4093878299) (lf 4093878299)) (node (lf 141300197728441) (lf 8191093033839028895752) (lf 141300197728441) (lf 141300197728441)) (lf 1099004218327990436) (lf 3309867)) (node (node (lf 11745419427) (lf 102265050841116) (lf 11745419427) (lf 11745419427)) (node (lf 129757137707204) (lf 96766955749396) (lf 129757137707204) (lf 129757137707204)) (lf 17248919729) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 9150620974244193681436) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 22549241934) (lf 990873288056635412) (lf 22549241934) (lf 22549241934)) (lf 9224480056518695862450)) (node (node (lf 7379454317793767399556) (lf 954870333990141982) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 9002857884217955877012) (lf 9932529684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253227720) (lf 14898937936) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224768237)) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187765) (lf 990888681219186736) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 8781713149551467921500) (lf 122610245099679) (lf 122610245099679)) (lf 3162371)) (node (node (lf 87421577519247) (lf 11678122030) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910645915652) (lf 8781713103371979554824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 197918938923048) (lf 3408193))) (node (node (node (lf 1409359877) (lf 86871083409438) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 138550948364346) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 140747824168986) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549861)) (node (node (lf 6420178585566483398790) (lf 1116999921246863400) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2023591) (lf 846761396367941658) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 8191147092427720228900) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131228)) (node (node (lf 10268876937) (lf 1035944475614822484) (lf 10268876937) (lf 10268876937)) (node (lf 4362592303) (lf 6493893499862860808200) (lf 4362592303) (lf 4362592303)) (lf 141302345490653) (lf 3260685)) (node (node (lf 1017911383462019235) (lf 1135009370343440442) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490512069) (lf 140747018862606) (lf 13490512069) (lf 13490512069)) (lf 200119438647402) (lf 3260747))) (node (node (node (lf 1105927) (lf 139647641542782) (lf 1105927) (lf 1105927)) (node (lf 11879702673) (lf 138555109113976) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 140748495257636) (lf 1761367) (lf 1761367)) (lf 8658034805)) (node (node (lf 14161191059) (lf 878307492130979886) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 16577511494) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 891809488611885104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 1144037459983581280) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 96766150443016) (lf 17114325151) (lf 17114325151)) (lf 7315693605) (lf 3195163)) (node (node (lf 1026913085091496068) (lf 1135030261064368224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695939) (lf 8117459183229922230286) (lf 1695939) (lf 1695939)) (lf 16040943847) (lf 3539287))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 33538661720085) (lf 9127780360) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255881) (lf 130854501072956) (lf 15101255881) (lf 15101255881)) (lf 17114816731)) (node (node (lf 99516339658901) (lf 878307492936286266) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150620029082) (lf 17181335680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 9445723865418042146884) (lf 1826911) (lf 1826911)) (lf 141304359002361)) (node (node (lf 6241361941) (lf 711654512695427100) (lf 6241361941) (lf 6241361941)) (node (lf 9445602264933595545776) (lf 7305703361494888349704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 6913024039) (lf 3244337)) (node (node (lf 15503515783) (lf 6862999529118679597084) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 9932767252) (lf 7449747535) (lf 7449747535)) (lf 17181802672) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 8265006121918684200988) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 6936714443421567451156) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 1188972293469052932) (lf 954870333855924252) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 103916265447589) (lf 1153057303420731400) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 122058944790596) (lf 16711868569) (lf 16711868569)) (lf 2072701)) (node (node (lf 7822230220957885309074) (lf 1116999922454822970) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026781) (lf 882803944261713956) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451415) (lf 1153030364848586822) (lf 69825364451415) (lf 69825364451415)) (lf 17249067233)) (node (node (lf 121506572230805) (lf 864776900026302492) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 7231970428395444469768) (lf 1597507) (lf 1597507)) (lf 1108016365720846534) (lf 3522869))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 163834346553378) (lf 139648580960286) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430150867) (lf 9445723839029763080212) (lf 14430150867) (lf 14430150867)) (lf 8121131061)) (node (node (lf 2195484) (lf 1116999920575774750) (lf 2195484) (lf 2195484)) (node (lf 1564857) (lf 891794094777851924) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 129757136912476) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139105067049149)) (node (node (lf 1253401) (lf 116561655914580) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 108857020432435) (lf 106115557138589) (lf 106115557138589)) (lf 9371954918371161129118) (lf 3318163)) (node (node (lf 122606218043535) (lf 15033565280) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670170696942895236) (lf 7305604285601620901902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 893035) (lf 3195205))) (node (node (node (lf 565253) (lf 98965711314996) (lf 565253) (lf 565253)) (node (lf 1071953480082833550) (lf 139650862661696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 117112149942421) (lf 8781541976481743814682) (lf 117112149942421) (lf 117112149942421)) (lf 16443416757)) (node (node (lf 97316511015049) (lf 13087752250) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 16577232932) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 882795692287361060) (lf 68725987057755) (lf 68725987057755)) (lf 9445872510601273245884)) (node (node (lf 32437673631771) (lf 1026938375871692886) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 8707502788712033533960) (lf 8523341871) (lf 8523341871)) (lf 15504023779) (lf 3244303)) (node (node (lf 10773348921001831055364) (lf 1144019868133081152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 745551) (lf 9445471634152094990350) (lf 745551) (lf 745551)) (lf 139104127639781) (lf 3244369))) (node (node (node (lf 4764852231) (lf 878304192119652376) (lf 4764852231) (lf 4764852231)) (node (lf 864788446912512144) (lf 1035951073020133472) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134423) (lf 120958090969136) (lf 14430134423) (lf 14430134423)) (lf 17249018041)) (node (node (lf 1220629) (lf 1144021519413788718) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 14765416540) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928845) (lf 8191345257408394657840) (lf 123709890928845) (lf 123709890928845)) (lf 2105473)) (node (node (lf 8043618172539944263818) (lf 1135032463510175844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11806492703664705601592) (lf 120955406614536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 134706081079493) (lf 3195173)) (node (node (lf 3154452519) (lf 9150395792063801491480) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 8781650056275731136526) (lf 1925339) (lf 1925339)) (lf 17114718415) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 1117002669220626460) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 8117414150532183326740) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 110512261177481) (lf 1116999920441557020) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460773) (lf 1112479277443743758) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711852233) (lf 13288210502) (lf 16711852233) (lf 16711852233)) (lf 70926889361469)) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1112511164757819428) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 1062970465587003472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249050849)) (node (node (lf 120956816408724) (lf 1134992877669023772) (lf 120956816408724) (lf 120956816408724)) (node (lf 1630403) (lf 8191237149027105013768) (lf 1630403) (lf 1630403)) (lf 9076870067985174806694) (lf 3522871))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 3288719375) (lf 1035937876733116456) (lf 3288719375) (lf 3288719375)) (node (lf 14430134419) (lf 107762474844186) (lf 14430134419) (lf 14430134419)) (lf 7852564565)) (node (node (lf 1216014782356905990) (lf 878300894658461736) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564851) (lf 1112518860265586708) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 130856782774366) (lf 6376087579) (lf 6376087579)) (lf 141304224653533)) (node (node (lf 10330428896601853558792) (lf 126457260564582) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864795044787683484) (lf 135805658841168) (lf 864795044787683484) (lf 864795044787683484)) (lf 53332690051153) (lf 3178761)) (node (node (lf 999903581552459926) (lf 837768496401563700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664488512300269574) (lf 107761669537806) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16846266603) (lf 3342661))) (node (node (node (lf 10000343173) (lf 13423370384) (lf 10000343173) (lf 10000343173)) (node (lf 167129056133160) (lf 123159664394326) (lf 167129056133160) (lf 167129056133160)) (node (lf 16443416773) (lf 107763145932836) (lf 16443416773) (lf 16443416773)) (lf 974951)) (node (node (lf 11812348046) (lf 14362894422) (lf 11812348046) (lf 11812348046)) (node (lf 8120705081) (lf 16577331248) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 891802891542118436) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634616894)) (node (node (lf 10404368998033204142098) (lf 1144031966183538774) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575583) (lf 8707529810309797806088) (lf 12953575583) (lf 12953575583)) (lf 15772442787) (lf 3277077)) (node (node (lf 125905424130211) (lf 136352864796792) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 7305757407988951777294) (lf 876635) (lf 876635)) (lf 139104127590605) (lf 3375445))) (node (node (node (lf 10134560903) (lf 963877532842246168) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 1135033563357347942) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 140749300564016) (lf 122609976631495) (lf 122609976631495)) (lf 8389615675)) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 16577708126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 891820483728162884) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808609)) (node (node (lf 1946378261) (lf 1144040762276560998) (lf 1946378261) (lf 1946378261)) (node (lf 141300197744829) (lf 140746616209416) (lf 141300197744829) (lf 141300197744829)) (lf 1099008066820260036) (lf 3162411)) (node (node (lf 11745435815) (lf 8486258964412544385052) (lf 11745435815) (lf 11745435815)) (node (lf 14832738501) (lf 8117261028144852451348) (lf 14832738501) (lf 14832738501)) (lf 17248936173) (lf 3375457)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222793) (lf 9371954881531346681884) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714383) (lf 9445615752638705991700) (lf 16040714383) (lf 16040714383)) (lf 2056371)) (node (node (lf 7379454313395251101828) (lf 13087522846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 9002857885867424759972) (lf 891790799531458574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101141145) (lf 130855172161606) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672658288700)) (node (node (lf 10671562903) (lf 1026927930309902400) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810909) (lf 891809487940640816) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 1071978764487606352) (lf 140202833862863) (lf 140202833862863)) (lf 17249018049)) (node (node (lf 1302559) (lf 1144001176435408926) (lf 1302559) (lf 1302559)) (node (lf 1459221260487139394) (lf 990866690986868744) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8120999977) (lf 3309885))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 122056126218266) (lf 51132995510293) (lf 51132995510293)) (lf 16712114405)) (node (node (lf 96217938927759) (lf 963877533915988008) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564823) (lf 16577151002) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 7231916400593078714404) (lf 14832853147) (lf 14832853147)) (lf 139104664527037)) (node (node (lf 10268893333) (lf 963886881576763476) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429913244) (lf 5460875831733246869512) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1585337444088922204) (lf 3178765)) (node (node (lf 303139) (lf 1135006071808557108) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 122055320911886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 3162443))) (node (node (node (lf 13221666949) (lf 136349106659448) (lf 13221666949) (lf 13221666949)) (node (lf 11879702697) (lf 139653010145376) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 122056797306916) (lf 121510330671253) (lf 121510330671253)) (lf 2023655)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 16577495108) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 9445732855025110859812) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358887615)) (node (node (lf 87421711769747) (lf 1117015865977405536) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325179) (lf 8191047997842755108872) (lf 17114325179) (lf 17114325179)) (lf 6778806309) (lf 3490073)) (node (node (lf 125906229436549) (lf 1144031962760986710) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 8191237152325639897102) (lf 1794253) (lf 1794253)) (lf 13503516619794991923246) (lf 3359063))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 1112470480947937288) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 120958896275516) (lf 14430150857) (lf 14430150857)) (lf 16980599003)) (node (node (lf 99516339626131) (lf 1116999922052169780) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001528610971) (lf 15973376110) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976811278492) (lf 1071964470836330564) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889590849)) (node (node (lf 6241361947) (lf 1144050657881211000) (lf 6241361947) (lf 6241361947)) (node (lf 141300197728433) (lf 8707601867903835865096) (lf 141300197728433) (lf 141300197728433)) (lf 9003074083391570215076) (lf 3326251)) (node (node (lf 15503515811) (lf 105563585773596) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 103364025614356) (lf 1695823) (lf 1695823)) (lf 17181819116) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 828759099802157192) (lf 9298275991627431346204) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 184724396580942) (lf 999880487445594132) (lf 184724396580942) (lf 184724396580942)) (lf 2007157)) (node (node (lf 1171595) (lf 963877533244899358) (lf 1171595) (lf 1171595)) (node (lf 466967) (lf 12013699092) (lf 466967) (lf 466967)) (node (lf 1008923978503880856) (lf 15838576720) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224768221)) (node (node (lf 10671546503) (lf 1135012668542779456) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187741) (lf 999895880608145456) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 8781713150650979549278) (lf 140202699579551) (lf 140202699579551)) (lf 3195139)) (node (node (lf 122606218076311) (lf 12080775220) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377215173) (lf 81373390077966) (lf 125908377215173) (lf 125908377215173)) (lf 1621361843396968488) (lf 3440961))) (node (node (node (lf 2483101701) (lf 92368641548328) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 13423345728) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 7231970438291049119770) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 7600770206283894702214) (lf 1135014319756378152) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2023575) (lf 891797393312735258) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 8707655926492527198244) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196)) (node (node (lf 12416393365) (lf 1117009268907638868) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 6936615357632695353352) (lf 8523358271) (lf 8523358271)) (lf 17248821471) (lf 3293453)) (node (node (lf 1351717) (lf 109964048859200) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 6493992582353198022670) (lf 110514274869385) (lf 110514274869385)) (lf 1639378441399517284) (lf 3293515))) (node (node (node (lf 1006706695) (lf 878287699444989976) (lf 1006706695) (lf 1006706695)) (node (lf 106114751733905) (lf 139654620758136) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248672278) (lf 103365904662576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034745)) (node (node (lf 10403111059) (lf 954870335063883822) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 655411) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 8117459201921619902512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 102815008776339) (lf 1144037459110920259) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371810785588751483038) (lf 103363220307976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 6778560549) (lf 3277083)) (node (node (lf 8412526037914533249156) (lf 1144037460319125600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 8781541969884674048014) (lf 1794255) (lf 1794255)) (lf 17114718443) (lf 3178845))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 16577003528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950551) (lf 140750105870396) (lf 16711950551) (lf 16711950551)) (lf 17114816699)) (node (node (lf 117108525703317) (lf 109964250529850) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126003273486450842) (lf 17181892736) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034775) (lf 9445732872617296904260) (lf 53332690034775) (lf 53332690034775)) (lf 17249067261)) (node (node (lf 51131384569877) (lf 756690508969213980) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 8117360100739585015816) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927751) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 120956211920916) (lf 5436465167) (lf 5436465167)) (lf 1007733) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 9298023790048298139676) (lf 3288670217) (lf 3288670217)) (node (lf 6375989263) (lf 7231862348601457147924) (lf 6375989263) (lf 6375989263)) (lf 2007251)) (node (node (lf 110512261111941) (lf 963877533110681628) (lf 110512261111941) (lf 110512261111941)) (node (lf 103916265447573) (lf 9529876494) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239497) (lf 129755526299716) (lf 15101239497) (lf 15101239497)) (lf 70926889607277)) (node (node (lf 7822230218758660702340) (lf 1135014320964337722) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311931) (lf 1112497970618089508) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909938719) (lf 8781641079862801956934) (lf 52232909938719) (lf 52232909938719)) (lf 17249067201)) (node (node (lf 121508719730843) (lf 1008892088102420508) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 8117414143935113560072) (lf 565315) (lf 565315)) (lf 1108016365720846502) (lf 3359031))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 1342130966965370914) (lf 105564391079976) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698586323) (lf 90170288537626) (lf 14698586323) (lf 14698586323)) (lf 8389566565)) (node (node (lf 17985404932) (lf 1135014319085289502) (lf 17985404932) (lf 17985404932)) (node (lf 1515687) (lf 81369229582356) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 130856648556636) (lf 1794139) (lf 1794139)) (lf 141304224719085)) (node (node (lf 10330428896601853558792) (lf 117661167542358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472885) (lf 120958292295760) (lf 139101174472885) (lf 139101174472885)) (lf 9371954918370892693662) (lf 3514795)) (node (node (lf 122608365592719) (lf 16644178040) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172895966150788) (lf 90169483231246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 909419) (lf 3227973))) (node (node (node (lf 2483200005) (lf 102264246198330) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731410574) (lf 15436677222) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 990876586591518746) (lf 14832804037) (lf 14832804037)) (lf 9298276040562678857908)) (node (node (lf 96766755192968) (lf 13087801408) (lf 96766755192968) (lf 96766755192968)) (node (lf 8120639541) (lf 11811577904) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 8117450188125295378468) (lf 53332555816989) (lf 53332555816989)) (lf 2089087)) (node (node (lf 50029859676187) (lf 1035945575126450262) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 81372987424776) (lf 8523341855) (lf 8523341855)) (lf 15772459235) (lf 3293455)) (node (node (lf 10773348927598900822020) (lf 116561655496788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 876623) (lf 7231916388498450808846) (lf 876623) (lf 876623)) (lf 16980484325) (lf 3260753))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 1035953272043389028) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 122057602613296) (lf 14967038151) (lf 14967038151)) (lf 1153058410315284664)) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 29139004497941) (lf 29139004497941)) (node (lf 9150449853405299277976) (lf 16577691740) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 8781650074967428808752) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841401)) (node (node (lf 8043618171440365453450) (lf 1144039662764933220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568816) (lf 122054918258696) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 134706081079461) (lf 3227941)) (node (node (lf 6912548903) (lf 900812294920142876) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 84672327663636) (lf 1794187) (lf 1794187)) (lf 17114718383) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 8412724189696705167388) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165199) (lf 882786896194338836) (lf 13893165199) (lf 13893165199)) (lf 2023603)) (node (node (lf 110512261243017) (lf 1135014318951071772) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460757) (lf 882783596854009870) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295834777) (lf 120959567364166) (lf 14295834777) (lf 14295834777)) (lf 68726792364093)) (node (node (lf 2080579607) (lf 963877535526600768) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977629) (lf 1112518861339328548) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 1071977664975962192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17249050817)) (node (node (lf 120958896808090) (lf 1144000076923781148) (lf 120958896808090) (lf 120958896808090)) (node (lf 1728707) (lf 8781532959386884407304) (lf 1728707) (lf 1728707)) (lf 8121016421) (lf 3359035))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 1117002670025932840) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 108861986488346) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 1216014783430647814) (lf 878307491728326696) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466535) (lf 1071938083161489428) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 140752387571806) (lf 14967087323) (lf 14967087323)) (lf 141304224653501)) (node (node (lf 1261038683667218440) (lf 136352865214584) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1135012671898730676) (lf 140754065293392) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 70925010329693) (lf 3211529)) (node (node (lf 999903581552459918) (lf 864790094165835828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736546106338197510) (lf 108861181181966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943843) (lf 3162439))) (node (node (node (lf 11074084997) (lf 116557897359444) (lf 11074084997) (lf 11074084997)) (node (lf 167130062790702) (lf 126458199326806) (lf 167130062790702) (lf 167130062790702)) (node (lf 14295802005) (lf 108862657576996) (lf 14295802005) (lf 14295802005)) (lf 974935)) (node (node (lf 96766755192968) (lf 15033983072) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825541145) (lf 12616958003) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 990882084149657636) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985967)) (node (node (lf 10404369013426501156891) (lf 1026943873429831776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114341567) (lf 84671522357256) (lf 17114341567) (lf 17114341567)) (lf 8634112179769926238370) (lf 3375385)) (node (node (lf 125906229436579) (lf 138551888052348) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486246157188972610) (lf 8117414147233648443406) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1135037413930598604) (lf 3391829))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 417811) (lf 9150621006130030886998) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 107764756545596) (lf 122609976533143) (lf 122609976533143)) (lf 8523833403)) (node (node (lf 83417800140907063963435012) (lf 1008913530995081268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 15839158380) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 8117459212916736180292) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808577)) (node (node (lf 33537051025429) (lf 1135043454868357240) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197744817) (lf 6493992579054663139336) (lf 141300197744817) (lf 141300197744817)) (lf 1099008066820260004) (lf 3195179)) (node (node (lf 11342766215) (lf 9150341751067296202780) (lf 11342766215) (lf 11342766215)) (node (lf 15906480325) (lf 9445426601454356086804) (lf 15906480325) (lf 15906480325)) (lf 16040960177) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 8486529180390187106332) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 891794095449096212) (lf 184724396580942) (lf 184724396580942)) (lf 1859795)) (node (node (lf 7379454317793297612932) (lf 878300893987373086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759956) (lf 1153057303823384590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950489) (lf 140750776959046) (lf 16711950489) (lf 16711950489)) (lf 114852675792889672121417788)) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 11658630518499585720348) (lf 1112497971423395888) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202833862815) (lf 1153052355081388112) (lf 140202833862815) (lf 140202833862815)) (lf 17248821441)) (node (node (lf 52228882915343) (lf 11275468840) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463387459588) (lf 1152996279988125704) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 197920146899044) (lf 3350935))) (node (node (node (lf 1089541) (lf 83572548526104) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 138550545711156) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879364) (lf 129752707727386) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712114389)) (node (node (lf 113810124972175) (lf 1008913530189774888) (lf 113810124972175) (lf 113810124972175)) (node (lf 2023615) (lf 738675004706947098) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 7305703376888051138596) (lf 14967070931) (lf 14967070931)) (lf 139104664395965)) (node (node (lf 10268893321) (lf 1008922877850550356) (lf 10268893321) (lf 10268893321)) (node (lf 1135012671898681500) (lf 78074452492296) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 1585337444088922192) (lf 3195149)) (node (node (lf 11208532131) (lf 864793392700719162) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 129751902421006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639378441399517284) (lf 3195211))) (node (node (node (lf 13221798021) (lf 138548129915004) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783057) (lf 136354877866086) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704470204565) (lf 129753378816036) (lf 134704470204565) (lf 134704470204565)) (lf 2023639)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 13288128563) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 8117450194722365145136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 102815008792731) (lf 1135030260728823904) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 8707556831907562078216) (lf 12819226783) (lf 12819226783)) (lf 59930162520101) (lf 3522841)) (node (node (lf 810740302977712260) (lf 1026943870007279712) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925325) (lf 8707745986390446866446) (lf 1925325) (lf 1925325)) (lf 13503584176538449985582) (lf 3408215))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 1466515) (lf 9127223304) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 122058407919676) (lf 16711868629) (lf 16711868629)) (lf 16980598971)) (node (node (lf 117108525670547) (lf 1135014320561684532) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 16577839214) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298154428528259072156) (lf 1153029265336959044) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889394241)) (node (node (lf 51131384569883) (lf 1144052856904466556) (lf 51131384569883) (lf 51131384569883)) (node (lf 141300197695665) (lf 9445471630853560107016) (lf 141300197695665) (lf 141300197695665)) (lf 1099008066820014244) (lf 3178801)) (node (node (lf 11745419399) (lf 13423050780) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 107762072190996) (lf 5436465223) (lf 5436465223)) (lf 15973843120) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 163831125229602) (lf 9372062967922403770396) (lf 163831125229602) (lf 163831125229602)) (node (lf 22549364817) (lf 1071938082557263892) (lf 22549364817) (lf 22549364817)) (lf 8389599349)) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 516119) (lf 16577101844) (lf 516119) (lf 516119)) (node (lf 1117015867253227672) (lf 15972810832) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224768189)) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665309) (lf 1112497972765573188) (lf 103916399665309) (lf 103916399665309)) (lf 9371954918371161194702) (lf 3227907)) (node (node (lf 105014032031887) (lf 12483428410) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 7305577264003856629774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 197920146898984) (lf 3522881))) (node (node (node (lf 4630585349) (lf 1179787) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 126456722931776) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 8117414153830718210074) (lf 14295916741) (lf 14295916741)) (lf 16980549813)) (node (node (lf 7600842263877932630150) (lf 1144021519011135528) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361316282518) (lf 84667764465690) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 7231970443788607258660) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345000124)) (node (node (lf 12416393353) (lf 1135023667417153620) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 7231763262812585050120) (lf 4228341791) (lf 4228341791)) (lf 17248821469) (lf 3326221)) (node (node (lf 55528894308389) (lf 1008911879311720512) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 7231862345302922264590) (lf 13490512009) (lf 13490512009)) (lf 200119438647396) (lf 3342667))) (node (node (node (lf 1543577607) (lf 878288798956634136) (lf 1543577607) (lf 1543577607)) (node (lf 12953460905) (lf 139654889193596) (lf 12953460905) (lf 12953460905)) (node (lf 12618104419007622332438) (lf 107763951239216) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872528070710259515448)) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1466448) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 8707755012281399296048) (lf 123709890978005) (lf 123709890978005)) (lf 9445881521099734106302)) (node (node (lf 120409073901723) (lf 1144037463741677664) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (lf 130307497681093) (lf 3293467)) (node (node (lf 1026919682161262724) (lf 1135043455203901560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1925327) (lf 8707854072781503954958) (lf 1925327) (lf 1925327)) (lf 16040943791) (lf 3195229))) (node (node (node (lf 1188963496369373188) (lf 878300893853155356) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93091568025198314593337364) (lf 1112479277041090568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255833) (lf 108864805060676) (lf 15101255833) (lf 15101255833)) (lf 16846250171)) (node (node (lf 117110136348821) (lf 954870335869190202) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078618) (lf 792723702357032996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 999907975236288582) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 6241624093) (lf 10470162460) (lf 6241624093) (lf 6241624093)) (node (lf 1153027620231151792) (lf 8191147077034557440008) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 108203214782563297027211302) (lf 3375413)) (node (node (lf 1384489) (lf 9297969746852769595420) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 122055723565076) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p25998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38541fb8c7e8ebb20243ae4e2f814a1cd4410875905d6053a714c4670a3d38561da8e1307f60ff42958e151c511aae02880968d3f1a7c355861a9c5b01c41de8d769c5709042f54d6f840635ba714c3d507a60f44233851f0da638a403b8d7f07763222714cbd907da2f8270ac3fb07fa14ac1ea83d307a2130c1f984670776147c1d986d300ee2ee26f1c7f9100220843f587590e7a378a3f1c7e301450ed670983b51c29389e22781029c471a3c7114e25889e036402a81029c4705fc2dd8e219a66029270fc3d307b2387613b82750069386605087e39a6616ea1dac3f707f20fec1fe83c7078a14ac1e983d11c3e32446568aed15d632ac5da83bb00ee0ecc1da846308d616042c18e190fc638742528aeb15da388415f813f0be20342710c3d307b208fc690819f0be230d4068817512a604ec2a88e0f17fd38761ec8665057e1b5411f8e1d1a411f8e5758aed07ae0f542198477089e11345ff861b008205ec36780a10e7e1e5c3f184db0d0a1a3c38c868318ee0d241b982be9c3f0fb46514e1d87ae0f5438486650cc20afc30d83530d05386e2a88e0e9c33178c6b94d6d8072081c6b64e1387f20fbc6428e1307e20fbc6418e178a66322a3bec7eb0ef9384e1f78e130bda0fdc1fd846719e138561fc8c849c270fbc1fd852b07aa0f4428f86d31911375e0228dd69c2301541f684550741383e02080a71b3f34cc2dc45278fd62002291c52707ba148a2f2c3df07ca14822eec5e50bba0faa4b7c65306aa367a370c6530dc1254e02883c107490b96172821a85ef09cc17b4919836a34c20d7c919035e25bc4a94e0d82ea3192705c73f0b4a1e5c3dfc7bf079d38263d287c29c0f0114702c0a31c071064700c73f0f2e1f2a17bc35305ed37fe05187391bfb0204398c8130e6137ee04e8df9819a20fa6fbc8230ff537d631b86669be70d3c38383809be311fc2944def854e0e02176c26b028a0bb26f6c26b05d920be418882e923306bc48c4deb895a065c0a64de9856a0e026f3c0d5029937966ea80a29bc70284001814c8f4b208c3d24de18f5e1fe26efc0d51bbb02840a68ddb9a721cd26ebcdd70141376622584f09baf0e5c6eac73f0f2e1eb26e9c7e510421f02416cd3b01591e7e3cf87a11059374609d8092818f0274063427f81d609fa3c7c8310f1d373e13080cc9b9b05d45f54dcb82ea2d3a42dc84910aa1bbc42d4dc983e216226ccc6511b31371e23385209b8b171c2fd4db7887a186a063c08d018d25ce32882e51b31244631d8db690370acc152821a8f0b1e144b946678ca20b9433348198ca2199a3eac81b0fa91e1648888188e531ca43c2427f84d209fa36ec6530ce21b726e1c8290f9d37066de812c9b47043c097495b84e20c9c16a863f052d248632a8da2903720c440a481992421be44ad479d8f3a206c40c4dbf825e36f6393881c853709c414d49118dda1bbc4884dbb8ce21af26dcc27105aa0a5a6dbc5c70d79255e5f3817317e924763c08816835f06bc4ab86f5122106be37986f9123906ae0d582b5035d36d631d85c70ada303630886ba97d32fa40ba8c0c9b670bac61a4db18c7e1afa6d7c75517cd36b62a2856c8ea7206c3a94dab8ca218d46d182a70ccd36a6328863905b6199a6d3c0eb0255203641487508e571cac40685fe9b4b1e043a84da38a8a16226d0c79b0f0320a43c04d9f8cfa1b823c3c72b0f0e0a826cec12b1a8b0a846a2874e9b3707e42f1858a9b3318cc33346158c2a0afa6cbc64305311d560ba8bfc8e4f1c9c3aa4d2584e634926cac2730ca619f430d429584e20a5214cc2710531364e015801903b5364609d80969a4b19f4692496f8dee25ba5a0c09d168208b45bd4d8f813a03326c6c5a50b75362e41887d4848f19c436f4245848a0acc1234d89836e07f23a6c8090e991b1625a8162852709c414946c18d8a180c3604d8784e619dc17e4d8584e60bda1b3c33b06ce15de1508d450f3115c632a81f50a96161a1c1c5710c0a15da1bfc383054a0dfa6c1c0d902c53606320856c86ef0b8c10d436f86ee0dbc15f4d7f88ce0eca3fbc7ab0b361c9639287f69afb1ff43d3c8130f4d35ee16e821b1af30acc1bd4d77871a0ed24b9c97312a61bc448c4d7584ee0464693421d83e2162a10cc219054e08726b9c09d017d35c60fc85450b0d35be0218d6d814609346b5c73710461de26b4c09d017a02fc04a8093023e0d5c1718d269acf20843b64d6582d613da6b1c3870ab200fc1cc472181461ce439087a7073135862ac85b89abf1cec3f0c8090fc11dce39287729abb16a41f54d5b8f561da63f587688edf208c3b74d59846202ba69acd350edd355e25d83ea9a63010c69880a29aab012c1008d5380c602026a8c5a7045e08826a7c04b040615740e24d4d85c6085a6a5c829101d1ebe41087ae9a9316942dc4d4785421dfc6a2c8310f0d350e10880949a831db441087349a7f019405746ff86b619c437f4d3d878e088269dc7350e8320843a04d3990421d6269bc75b1a6b208c3a14d3390021fac39e4d31838a34be39c876790261d9a696c29d053e0d92695c4cd0c521a523f7c7f10fdd34a6210845c8dff194c28b86ff0dc1349e32a81f1057d34961aa82fe9a470d5433e82fa9a43105406141d3839a074c01a458d83f2163268fc1f10b0d29be326864f14dd279616182cb13c9) (q (ReplayFast.packedGroup 6 0x162632a85888b1b19542c645858caa161268fc6551a3d161e32a85868b1719542c543b7871a0eda1d9c38d0765153e1c8854e873f0e2c1cf43a787160e9a1d2c38b07490e8e1c583a2837709d40dd40c1813a030205ec09d017911c632b8470988b0e2c74440bf882a02fa307c60f188938461c58e109d1b1c244b94a6f8c9229ba404c43309e11fa640487e89d170efc0494e8980ae0fb4229856b074d3a1e20683ea9ce712cc7394721870e1c82742c38d07763842718c3ed1c61371e2058dc69d0708d46c44e81846a0afa405c7eb101539fe1f6838b088e0e9a2ebc6c90bad39f602883ed0716111c1e083a080df014c0ed406d80da01bc15f4d7d873235f42dc4e79808a39e273dc0391cf11cce3cb87329cf3106c73bc7c301371cdc05040998132005c04d4d4b87160fb4223805707411e2634784d883c30a842ff8d4b0f1107660f0801d03b102fe04e8075047a02fa73ac19b057d39ce258861a8cc7198c30d4d099a120ffc2008d149ce3063c4bf4e6f82e630c2736c7730ebd1e3615087a10f191d6e411875a9cd700bc0834e6998ea05d46154e678e5e1cde41187369ccb0e3c1f54e638716015c1d1442580721092719c09f1c65348e1398d229c8b244c49186ed123519ee33d86e09ad700e410380a31ad609423b6ce450ed9398600282209cbb01ac02680909c77395427a42fb84e60d4c17d4de382fe05cc6194c418c2216c42c485ea937f27144df86ed13812e9613982fa884b081c6a9415382a60fdc2128c72901f203c2ff480182a2003c112442582a60fdc21283c7193a388c64c442582a6109420183f718822ec41fb809d078e3274650868b0b7620043f5873d014a05ac0b98179186238ec5fd442582a60fdc64e815308060fdc6208bb102a60f1c21285bb1cba0fdc1fa8ba5032a068461881731bc5397620083f7193d31061fb83ff193510960a9840307ee2ec40a98c410d0a10041ff83f7193609241fa8c9f084a06845d24c4187da0fdc6208c808e4301142ac87208eb31d643e147fb8ff6208c3e14425813a2e940d3842482a7054c638408587da3972041c0850002020a72ec38b1cba13ba72fc27905d20c5a72ec453088614ea72dc0f10e97204c3a54e4b81aa0542722c8210f4539060f6824285f309cc17c4e398da63912717c53f09e914ee68583ea884b12bc29d86d309de147c32b842508ee112438c83790546342c1f583910c3636143414d0b8b6216bc30d415382a6342a710c09d1c81342e1e38d0b191d310602283c71cb6028a5e6c017004a076a0a9c1531c411f7e1c5805107820e8a0a9cc8d19260ff462087df0d162ebc5e68c971c72392429d81530e69310662083fd191931067108c8d1c5e31046494e2f9c962eba620c3ed078e31047178bd09c4332341fc8c9098830fb43ef868b179a06540d08e21078e3102717ce5b014934264068d03080a33fa406c3fb07f234223e7c80d0f9d31067178d61188138be1e28e2e9cb71cf43f588011ac139662a8827903bd395e01883ea8db71b6c2924e558cee0be2729c3910c35394629784d89bc70f146f14e4f82720afa726c43309b51f7e3ef8c8c9c77068471d4e4b813a392c0d08173185d392e0b5817f02e605e46478c2f1c762fe23c9c8090f251cfe3cb873e8fbf1f7c1fe8bae9c9305cc0524e31888e13c23efcc7107f21f7c6484dd98ef2093a5cfc76d10421dda3efcb9f032a0f147188e3902e6378a3acc8230fbd054e4108759095e06541e28e3905d6054c0a780d502d637645fc4b9f973e31c2723c20701012e7e5cf8bcc9c8b14f42924e43895e1492720c0c1018638de03580d0974b12bc3698ba4979b0fe41fd83f5078e325c6488c951a161b4c64784af174b14ec2924b9f878e324c2dd88010fd61cf41fe8e37179a38540528e2302e601040b58bdb174a2e7c71fc09f1c7538de1e38c930b761fec411877907ea38da71dc0d90d8938de04e8e3b00d638dc0614e3d8072385271dc09d049203440608e378452093c1b18c709c67036425d81629c630f1c2dd8c929c2f00e40514e15878e1f8a709c6570ca614a26f3c3d507a2360e32b86530a3d311615786190b0d1fde109809687e71fdc1cc43b587e60fb41da83fd1766379c1f98c4500ee0f4c1e88d829bcf0fcc1f683b507f2328a1f9cc451c260fe41fd83fd078a32141f98077175937760b68de687e714ac6ee83f28cc71124331849e9bbb0f541e983d1175a322456a8ad308ce35fc290851f07720efc0ca81a5034e068436b85810b062d7c15f8c2d0072377430d84490cc6127c09e8bf71bbf05b46ef4ddd87aa0f4c21e843101a6036c5fb816d1bb90ed662283b507f20ff42998e17177601dc1e983d1195e360e1dd8d7e988b0ed41fb8c450a66325a622c3f71c6631fa60cc03901010ed670983b51c2a38c41f68c19188a0fdc64783f7078e342e7118c92988b0fdc6384c1987ee0fec1fe83c7078a38cc29583d507b20f446858baf014a05ac0bd81751c7214943698c191b063112685c52b07aa0f4439e87eb100238dc26881751a161b4c2928baf1c7306846174d0b8b76342a71bcc9519260f541e8852b0da6147c292873510421d6439e87eb10020f4c2dd85b90d0a15445d78195034230bc0a680d301aa2fe42278055074a120424187191c6b040c19281069c670fb41fb8c8e9c63) (ReplayFast.packedGroup 6 0x58a409c40f00e235dc40983b29f4b01c41c683bf0fe935662048d589f4717b41bf4f7b872e10cc7bd4fa18572090a7cfc4670b0e0ee27cec7b90fb93e6e27a84f10c7a19cc30d45e9895e119c29c83b90bd2147a1aac67d06aa1b7a781c35302cd01260248f029f3312fc25e8f978abe159430d4f0f8e5a1ebc74f475b8eb63c3a7cac4471f270eec1d04f9183ea152c0dd4f8f877a38427c5c06b018a3a046208f8a9f1b14e42774f8b827239727c4c5a30b713dde028838b07de3a241d0855f1de63ddc7784f87827e04dc15f4f858c7615ba7c1c4050e4535862d28d609d0302f47408d729f030b6414b4f7f86b617aa7bec23d047e0afa74ec06b018a3a727bdc53909e13de60d281a7057d3a061ab8e809a87013c03580c51a853dde25f83ea9eeb061406c81669ee70fac0b3867f05f13dc60ca80c29edf1ce43d38d629edb073c01a4f6b8a7e13ba7b4c5a704413d9e0398075057d39d60cf8e749ecb3cd41f54f6387de3b8a7b0cd290a513d7e02a8f5d87de113c1d04f5b827a04d415f4f598f1a1f6a7a0c38d1e8135a609d8d689b2301346c84f57830a35a27aac04f0126025c10880cc9ea704cc15f4f5180f60afa7a7c0d91e9b0134225813b02053d2e23084309a7702b469d80a09e9316a46abc09f1aad3d1e1a987a09e8b08146a94f4380ba01fa79bcf3701413d062d48e869d5337547544f3f813e036408081cb006924661018918875710042be83aa9e7b011479dc55d1e73028c79bcdd507313cd62d685ab0c353c8e1f88f229e6701141168f1b9e3634fa798c1010206191414a4f2f8c860a6a6f5c0d502da37aa796c1d703b6159c14b4eb98b4e06d475c4f2b8b4e385c39f87be9e5339cc30d85ad07d51f9e3da87e69e4f0e2c1f783ea9e4b169c3da4f238b9e1ab42fc4ee988023ba2713c0551c4d042e1f7810a9e43118c06d84309cc700bc0ed410b8ad2398a037c06f052d0416085801b02093c7e1008f1d9c2e399c60c4f1b8e861cdc0514f19801634c22e2c3ef0abe15941ce8e7309ee17141f54f17897a186a732c6b30d4239cc732861a884b3c5c2124f139e26028278bce671c2d3c560bd84351bad3c4e39c873100fd3c4602b85691cfd3c3e3f3850c9e1b0e8c1d083eb0abe159421384b90c353b7e0288ede90531cf439a87730e8220a2785c00b015d3c261f783bd0ad23a22783c043036a029c782cd411aa13c0e21a8396904f209c780c7430e6e029277fcd671dfb1cd40534efb80ae15a41d34ef98a8a161a71dc4091c753a7e2008e9e9def113c1d34ef58ece1ce40534ef38b5a16ac778c43f089a186a777c4ab02a13ba62ae8ee89ddb11ac0914eeb8aba0e62774c3990afa1e8c3d783ae9dcf0efc04a4ee587de15942e7863d074d3b8e028844f1d953b8631e86be9dbf0ef403880929dbb1dcc1104edb8da6147a0b8c0d502e2053276cc68105f5047608c811d00693b5e3a080ac9dab1a142de4ed38d1216fa768c02301253b3e0da82209aaf10446ab4ecd8aa20e8a765c3c107413b2603880349d8f11e41d94ec588ce0ec2761c22d1d861d0c0574ec38ede169411687b500260882760c5a50f693af675e82209d7f01b40484ebd8eea1efa75dc17501493ae611982209d6f1cd40524eb5836e00d2759c4ab029d3ac6222861a9d5f05ec02080a69d5b0f3426c4eab8ac615ac30d45778aee0d92754c43507353a9e31a85450add3a9640585d49d47014403883bd01293a8621984d69d3f15f41d74e9d809e08440484e9b85d2089274cc0d902c53a5e01c80a09d2b0fb402a8455074d3a4e2d287229d2312b44074e7b80ba02b272ac40d076538ee02e8233015d377e02e80ae8d2b1e7c34a4d7f881e01dc0614d6981b2040a694c67d06aa0be2684c1971bd600240564c41841a085415f4831881e01dc05e4829815e002c1104827845a34fa411c22d015d20861398e3a87e70e1c1f9481380d635a2408c60b1881203e0208dde901b0fdc73d480587ee106a36dc4110db51d560b687548feb102c6bf457f8c9a15fa1cbc387072d0e6e1c3839a872b0e1c1ca4399870e0e6222ec64f08b91fc63278d288cbf192432f445f8c9e117a366c64b0d991b2e32586ca87570e241d543af87120eba141c269050509f6134827c850309a414043ad87120eb23d0c2731ca91e5e68483f710191d5e3d087568eeb1e5c3ba476b8f2e1daa3a4c7970e911ed641187b48e3b208c38e476590461d923ecc7f10fb11f463f887d08ec31fc43b047eb9052203a3f2c829104d1d8e41887628f2b1fac3ca471f90261c7a3dec8130fe91ece40987b28e472084391471b90421c6a3ddc82110091ee641087e48bff20442ff43cf8f760f3a3dbc7b9079d1ed63db83ce8f171ef41e747238f6a0f3a150c78b0541005639180148e3b1c7400a471f8e3e005238dc71b00293a3e04f809d035535f61c38559007e35f269fc4031a7d3a2602883a292a70e2c4a940c784c2031a6e4c6551b91091e32982469b3719546cd46c5813e1b126b8c6551ae1087632a821c82cb027c0b24161813e05820b3c09f02cd05a604f816887730e341dc43b1871a0ec205dc09d0175348604e8d208187027406149e5859a279217fc27305fd0bf613982fc8dbf194c36f4163813e058a218c38f08610e861c583a08dc7194c37140e384ee038a14bc271052d))) (q (q (ReplayFast.packedGroup 6 0x3fea69fc22d1a7e201286ec17f0149436e0da8d509aa70ff402e82071aa5436635b861aa0ff017c83f50d78b060afa82fc40720bd1dde11688230eee0932825c741209543561f185eaa1a70b741c04ffb8b4e3fea868c0d11b79433e1df8d768fef013c3fb4ec588163b12842c467210943360328e9ea19712ac85d47598eb21362864c4f7090e13d2396c3e3006901fe396807ea01308ec80450c7804a15c46bb4f45807a3d12862c0711aed430e2a28584a1831cf43b98eb8a17f3ae46a08eae9e1f3f3c20d473387fa017420d87330101354e20d873318311d7e30886de87971d0471d43c980c63c3c6a94011879200441e590bb05d61d7c85ec773044942ee175817702a142e614581d6a16f060c71950b581ae04cc083414d82ea0532859cd5f014942262d39088a163159c2b0861aa15f19646d4859f0b2e07fc2a881d8a15b104c05e4e039c063aba83dc52d20f50ed620d83b5083d42ae02883a4a1530b1c14050a78d1e168c70c50a587f601247048fe4a14709ac19f878ca143105403b85811aed411e1fd841c9caf027c25f82f31cad0eb620183aca06b40d4823475d83b607640dc828d0c350f3e2d282eb079e1e2c3ae877302a2003c80a509f89521e2284ec03f072d409e0228396875b1ebc3a08065075a02b422d9026a1370fc41f285c309ed20260b58808a133351c6be509781c210c284ac38d07761fd2849c38d0fe93f6e2578da787e23f6a14ec2c51b4d04c608987f0825304c414e81289ea30b1c32f4edb80723b6a03cc0791ea1424602080a1211f3804402508d8572086a845cd090e69422636485d2a10f106c1fc83f71956119c6494ff780ba0ff403f87311fed4216257840b0a3d414e02e83fd0e6a1ce43a08731015e02b40409053021e0d0c0f282cf1b39420e0b98d089db701741fe8edb00fd420609d84a4a0ff01843c3507d805e00740834e6b80a639ac0ef507b87f2106283cc26306fd41de2108438a0eb1f1c20c50739c060282743c38d1d0d41c639b87c3083d150e600817918f107862a181e0a0df01dc20783b2a0db262c4c4859512f9395e72b8166a0d70eec1cf491d923a0a02834c3ed074d419e0ca8d20a0cb012c775506388060eb2830c3fd0831417e0cb8e7aa0bb0fb41cf505b8d721adc2b650598312041282bc6230cbd2f0e273863d0d7528ee28b8a3986b61b8a519ca33177e15645e14a338aba156c5eb49f380ae0e9a4f8c9f3146627c418189f4946727cc1828309146528c602e872d010127ce4f98a31061e28e251bd057148628dc1818a3aa0af415c51c830b1465415e1838311146141567048418a0a700fc03f5051808a028a827c3fd015d413635884f2a0971f0420d4d099a721d042038d08a0931cdc3e1841aa08f15641cc4f37808a3cda822c11b0069410e2c083b8a0830f941ee903f8caa194c2f5503d823200d22ffc7290bfd40ee27f87f0a07320bc3f6503787fa106a81ace09083540ce0228de5072d40c602e8080a05f01e46bb502d80a604027e1c053020a040c1388fc2a05701b404b50298b460fec391482d80ba20b2813c1950a4140960ba84ab0299408e0bd8eaf1abe135a810c4ab09b113e625483f90f6911de23b83b289e713cc1ea84f8a03f0d5c121501d8d92143a1d6c0650759406e02883bd102505c625581708eeb0bac3df87750445406609c8287850e040280bc73d0e8e028c00080aca02b1694112501380c60eb2808ce09072d403e0ba900d808a0282805c093012a04546205009882a35ca803c3bf012e12141d950059b52075a801c5e303f2161a800c1ed042d3ffe25d81648ceb00d470e81f3057d19ce339867507d53d7602a83bb1eb93ff600b802503bd3fee11782229ff30e2c1f683ea9fab010c2ad8fd48cdf19bc6f64dbd80ee103c6b94d7d8c520b2c188827e94d3320c3448c8694cf01c41d9847f01251bf637e83590bce091a517c623025636f432f4a2d8dd60cf41b245dd8bba1b7a17dc15705f528ae5338a2f145a163c5154a6794d216542c98a6694d329ac2c88a688f3b1bd4166865f0f3a0d926b1cd631afa1e9c1e38ff78f8a106a7fac6710dc139462548e509fe712bc20883ea9fe339cc35084ee9fdf010c0514fed878e16e27f5c3fb08351ede1c487b69a7f1d2469f4fe980c63f9e74f8fd910093f9629984169fb714fc7ed4f0384661d0c69f45e587be179428f835b0dbd3ac67818e9888af115c7584edb8e66106276bc4111db51cb676b872c9d371dbc39b85a50f6a028c25380051d36059a0a4c76f0e6e16943da80a50146052400282248e3f1c7c39c4fe38f8610623e5c5ad0b56114c221861a8e931d243e54fe18b4a156c2dc8fc50ed71dac40147b79d3e168c3db47338e661f2a7efc6d30a453f761028d309fb71ab42774fd98f661f1226ec75909b93f5e20985209fab16e469980a29fa700e47e8c8051f9f38040514fcd8082028a3bbc7410eed1fde09c87f69f97002c7d44fc98046025a7e3c8070ba938ce0d08e329f8b06d40e24fc381ae0afa752cea50f153dc61148f709f831a142e74fbf827639726adcd5b03893ef601a80f503bd3eee2008f249f733a047dbc1a501793ed62a2861a9f6712e425b8f969f63019420180ac8f6f1ecc3db4faf88d60eca7d6cda9093d3e4e2278f929f5708b410f4fa98b4a08827d3c1671e8e) (ReplayFast.packedGroup 6 0x9b639b90b4843f2b7438d8ae31bb60c6455890510e7a1dcc6eb8685207a09ac13690bd03423884114821e9a83382420f471b8e360fc435c85cf0b4209ac13680451a811c6e38d8adca1c70f541f285ce8e372b8c6ed871b1562060c71990bd808a2ba47e7cfcf20f542d63e1907a863309ac134804515c62b3c0bf8318a1531f84728509d803e00cc0eb50898826030a830c28503b1410e06c8168a07b0f441ef85ce852b190c14a501d8c0618442b95019a01e0ee280bc43d09ed403e32b811f057d401e1978157066d3f9616a90e29fc7157413345d7880a175a7d5c06b013a3104043903c9f3f18ec2b94f93826639727a7c52b083d3d2e0228f3f9f9e3faa78ac3991dd3382483d4e5b851607626adc04b1ab536e60298f3e829b05d40a646938dea1a4a592c40521112c660389006945f0b4c5174a67877e299a58ac3fb1fc92b5e0258ee8957f102c7cf45e9881617a2008c01300212aee1c38f149557013485a4a99858e43ca4f1c625215119be206904286830d04337478b896e3d2a3b8c0551f25089e20981a706b2030a0a3c3251b7102ae19390f0802b02ac2a88015008a2a644f18b18815702ac00a8aab0d720fc4135826d0b9e16842d48af3153208cc11387730f923fac58c4015802a051c2d48af307ca168405586b907e20114135826d0466089c3b887730f4e1cf4806816b09ee10cc1cb414781561ae41f88045070e09ac13685cf0aa217bc57984090466169c11387710ee61e9c39e87470f160e6c80680b1028e10cc8818abe93c70ff455c49c593c2271437a89e295732c9420d40ab9532375c00a8ad7162a0fc405580451572027c25a8f4115752c5654c8b1480df01bc0ec4dd79bae17bc5794dd7808a09ac13685a71a83028c6a08224957f099c55f4b259c120e6258dc73d0b4e42f256bc045070e09bc1368065222d005600a8ae29583065480b4abb81462bcc39e85a70ee609ac13682248e3f06147a740ab957a0e1c137826b04da1c7c806873d0e6a1dcc69c814b02a202ac55d4abd82e62b3a55dc3cd044d2ade2a885ce9557005454c8b1a954f1a1427b4aa5808a09bc1348dd720192a660228fab0e7a028a530c6b92205099e1cc8e091fd5005600a87a70f8a099c5798feb15b91fd6254850c8e37396c54d4015a0c21fd400a8fa50e36396c553471b84ce2bcc2048e5b1556169c296838709f23f8a00ac0150e36396c5524015808a2a9c592817b00ca00523facadd20c204ec6ed9061009a01141cb8399206e10cc2ae87c30e6e40340b5817f0206041406c8a60850f14bc80e413d827a0a1a38ec6430ad9099e022871d1cb6376c56e90610e36099c55e8a99071a01c43fa813b158241ec3e187370f4a40341cb839902d605fc219855d020a298655d828b156d099e72d8a9b15ba1c6c830871d201e099c80687370f8641ec56b909315d1099e06c804d04ce09ac0b5817f159e2b5c80c813b1b220e3420683b30fea040c6bb846b15d211cc693852d05de2982807c07115ad1c6e1fe8045070e09bc13680650e361c7c3d187c1201e0e5a830cadd07fa01141c3826f04da445438d871f0f461f0453b909d201f133c20c4eef82763d526edc175201e376c777471da21a44640ba817b02d601141c3826f04da2b7488990270866133c83087c30e3a0194888910f1ad301346b4511384de09b43d1871b00ca444a88cc045070e09bc1369115222f1c6c39a80a2a21b0e1c886871f222b017453b510da21a444e1df8ad6a2230efc552510f877e2af2777c26f04d63bba886c38700ca1c7e137826d008a1c7c8064ecd809e3b3268fc5451a3d442e1df8d909cb7011413782691d5e10d472d50b980a642e2754c0451d523aba7d5c7731f55396e0bd8dd79cb61ce2404d027101240323a6c3871bad0056137826d070e442c3a68014a21709bc134843501e138fe0c28e3ea2130ef4744510789663e5a7d5c26b04da3eaa882c3f10d72440c0d68f8d895e3e32881c4b5030e13da82ac3fb20aa3baa811c4a9204544067c38096a1ff1e9440343f38afa0fca745c0711d153f2e3e087410f861dbc1168fcb104543f676087c2a1f7399c0414fdd836a15747ee50f987d6394e1c78e529edf00fc7b780a29fc30f1420c453b807a3f820e2c00b0389137e1c5844309be14ea87bc077212943d61c484a907fe1c8a83ac5170dc13f861028fe09def015477b44d789ae0fe43f090749df70fbc77d509f80a20ef41d04f95840a00f43994ed987da3e520afc15f1db1356e6ad83989a7b08b469e8822a01301ac06290088fbb14b481487dd213d058606c81609d6b0e3403d8eb49b67027c6d94e699856065c63b4de39bc639a286fc0fb21bd415e16990568f3f12440804693859a187c183866d06ca1e7c34950f38c4a09f2878c2d521df18fc14a50ed813e0274623cbab05d62e8260dcc4702da306a875c6f91ea318947a84ecd8422076a6f6c66d1bd91b8e1ac86e29acf19ac3664d2f9d9a3f12416c82d1d2d088e6b38d390446087c1e6800f02a1071e69781c68f3b187c3ce50e98d3e1c620a6c4ab029a376c05250e785160632872c5511e6d438e1a6837ca1c30b6c14b479385b618e414a4319814e0c643c9873a9b73191407f8db8a1bf027c0c54853801a02ba428c85310a200d26e8c04d1ba142ee31a86669cdb12ac17590bb1cda)) (q (ReplayFast.packedGroup 6 0x443a33ac3f7083107de33a81f7057d11962328430900305d468442cf80e20efc04b866709490796167805d1bbe02b40f28d9c878b0f141e38800a3a305fc5d5412b8eae04aa5f2c3fb17c9469e2d391a69b3b043c1a18d9ca1cb05ac87251cf994a05d461b51cd827644928e5c28b217200bc8e4c13b02013afe0998ebe9a8335041cc51c78d720fc42e74dcb9b962d928e2c6b9221d442e038910aa23b4474639518984ee462274cc1831d31469e02291a6a3870bfc1974fbf818a3efa8e0c27104ea075a8dfc413034202f28decabb16c944a61b882648b6f1a142db4f738036007c7b94f759576314a7a3ce3f1eea3d1c89451bb80ee08242c18e829daf14f476b51b9822a05028dbc6c7137e1bbc37889d8a36b13041f551b395d205fc77e50a99c2e05fc854873aa363101c39151af8d1245427c0c6431f0146b603883b68b6f168c2db407f80ba01fa00ec02f003a0422058c3fd206e1d240584f4382f205fc6124b8989522e22345c68b02f23862733ce171cce3d0a8d5c3fd1e1d40d602283fd206946a6188899ca34f10248d2c233105320a405151a3863205a2785c0a30e7a1cd43b987411e163ea2808d0110835429e0bf90a6a3430bac111c17304463bf2404c7370f4a20228cfc4ef1b6f11246db4dd5808a13bc27a843302d637528cec4b5030e13d2892c28b224944a60c29128a33705b4050519982da353c77e50fb840243ec7f74e33830a38ca8cbc17318f141360c4904ca2bf035c8af5195845235b28c9c17b23231a2470c5087a10e1c8464e518f9cea35fa8c6c69f065d462e1c881b90069462613881069fbf14f47ef518780120eba81cc63b0ae91b3636690390a69460614282e6a2f30fec8bc5087a30e1c8484380d1230236f4114804501461cf43be824d040e2da26adc55d1ab5460e0a487c2a10f1c848434d1d87f23472843d183077e01ac20783b3008a028c39b87c3210d461e3908c68a30b011481a415d808a05728c1c721230345f4649517f831a27da8bec0451fa145ee03b840f1aee07e66de81f9203d353e2028d4e88a311441488106a2f3168c2ea5177821e28ba8bac289020943f61fc90fca2e741ec57487c08a47195c3298522a2e31a3c2df4ebd845e169c0da8ebc8b3715f42cd516f8a66107a8b6c6e10bd543f687e907aa2d71a1438c516986960dea8b3d0ef020945961028fc4a2c70d8c6505161805e40b28aec5a308021c8a220c44122b9392e2c183b882df05bc725515f81b206b28aec0db0f15454e8a9872e8bd30e342f4515b8f8a3faa8acc52d16cd455e03b915588ce0ee28a9c7a520c945462d185baa29f1b5c34145e98bd23fca8a6c109229700bc0ef514980b635ca0aec3f72069055615c82b3036e055209cc13902b93e8615a8fa08fbb12a43ee51478ede3ea206ec0dd00694516138827503b9450e2d290f4a2832014704ce0920c9447e2be911ea27f084c10582bea27b060c0b3513b822a0afa0aec2892059046608c815c82ef12ac0bb83ce84870d44121511f8b4e447a893c04f0426449a86bc02f03ad4166145905888df0ecc6bb87f708de435a89cc1a7226f08fc6bf5111881e444254dc41303422a6c0b45135845236f2899c5a51f8a1dac2de5131801e03c2897c23f034e3482896c04d027603640c18102a25703740b45129896a13da893c28903ad449606c81832059448e23984f6a2430a1480350438976410a7cdcf9b07d5407e418901f1b79447e11785d482ab06b40aa803482bb0d4c0ae81ac8d6f447c27886b71ce5447e27a84f3089239ca7bac4b51ee944760bc8bfaa1930274035804f1c3936be1ee83d121911d563aa8daf02f630ca7b6c1d51ed9398e00d8e62a23709c413a81dea233083c14481d8a22f1574628511582fe32627dbc1932086063a6afcd5f014d2e4e0398fb697232e4c2988b90a22708dc06051118caa195c03b83b8a21f0fc484d85cea21b44340bf817b17e9443663a817917f943ce63d817f194d37560538dd5072d2c6e022817305d62c6c05350f1895612a45aa4d1987f60fe468c50bd87ee0fe45c84fab808a3c3a7c9cb6d0a662d927c5c3fb07ee32527c1c5170a3a127a7b4c073034a11a406b8135024532be2968533195d3ce62ae8e5d836a356a043c087018a36f411b82351062103c1c6806b013a01347c98e5d1c3a04e47c5900f102719541dc4087818a36f411b8831081e402403582151026021c6bb83b30c1e047c6934813842a03146de8237046a20c4207838d201201ac04e8e1d1026403c1dc86550ae23eaa794caf515ee3e1a78bcc53194e3bd60da8f689c430fc47944ddb8ae2076c1078d269baf15746254d4f895a1c8a57cc1d91ffa098412a8d7295d312a42d38f8295c7018c74f4add841e4182567c0c50276397410a841300d603147dc4ac784ee09cc0b34abd823204548164ab198a62a960ba8c26950f1e840b3421f8a62106200ac015043e2a1a54dc023017920860228ef51a9d1c6e06c818300a60a2c0844319897e3c5a10fc21f062f1544137c0451e71087e10f871b15ba09bc1358045062e028c39a87371a721f0c5588abd02a20f1420d43179bae2b1c1358269008a12d418c8acf01461cf43ca8a9b02f22a9418b843306c6369c57c4319896a0fc402280d9030a38fc0b38e33033e028c39b87c315d20fe420e852b1041) (ReplayFast.packedGroup 6 0x2ee3db80bb1397021c5b147b7810e03145c543c98342410a031c06308021eda062c03d040a0f2205dc06315ad02e603185a30ab63a7c6f085b8810f021c6a183c10176021c6a183c1018a021c6a180b9077e31fa10ac0d91d35031652980871a860f045764087a012021c57b808722222b6c10a80c5010e19542be83c113952b3e1c4855b22ba1fe47c44215810e02e456a4087817201ac804809d010e08543068b22842b01ac0628acf150e08523adc4ad0eb6377210ac087201231640439009180640240438acf0086014403580c5078239f404a8093194e07fc10a81371d5e3a0439e83d10ed234ba567c0870177402405c8c88810f021c04e806b017618361c580511c3902ee05c8ad2810f02ec5678087017201ac06290090c1a37441e0879719da330c578c0431e1d183605d806b018a1834543c3c11ba1284e02180a68c1b02e45298c808b67151c2d986030add13f63e18fea8177031427e901b00a201ac509860d1ae602ec209819517f232447488a87185d284e529806b018a13f430680bb032a35cc209805117f6326c1e0900b033e3a44618460d818a01ac11a823700a20f0450944fd817213f43068f3f1989183603580c515da0fec578840f1b7a18342bc90ce8c1b08a4306876f0b4e3f1a578caed0172294c63f4aed81723202543c19f0782402a529c3fb149f3c3c0008fe694273e1c0494957918206fc468476d8ab6383a306c2291de913f60218041180d071e0bc827b038e029a241c7fb1f110fce2098b9287bf013c8e0437d80963f8a149c60d037509963e09046843f05b461f420d866e401c0c6415f8cae127a09fcbe902e605fc5f640b982be3a7405c813f046e08d439091da82bf02e409f82290e42402462b815f18ae3bd465841438d720fc40a14155808a1cdc3d280a107320e5c0b58d9c8287440c24390d8817304fc12a813f046e08d405c8e9d009e47040a18fbf043d050e05c804f23823a7409f8237046a050c20984af0a72360c7c341438172013c8e08e9d027e08dc11a822923ba0e1c80483bf142612542418f871e521e5c56d8aed0afa169c5298a4f09fa3a9205cc13f0452011403580c5201202e420980bd0342050c0aa8fbf041a1d5477f415587e212bc35c85391ba9050e05c806b018a104c05e81a1027e08a402290091f7e05540c5814307e212bc7bd40b9827e08a48ee90091f7e02e41328f7502be0832132c3bf046e01ac06290090d7209941ee83e5096a12cc05e91c7035a0bfc12c82a91b2e0cba132c3f10986011462d8dd5014e121c6b2415f8eda419205cd009027e08a47df823723ba011403580c5013a055405c80bd04ca057c25a81ad0316050c15483990526375c12c89f084cb0efc0aa83f10986011462d80a702d6099427884950122007c84d83ea84cb0114219848f072e02447b98142817308a40aa84c3008a0f7420780b918b6029c0b591e50f4205944ab420d9eea3c5c55d91de82ab01148868f75014e1cf439c87730f4e3c5c02491de82871eac3d687730e7e029c8f191df17e104fe062806b1ae6104c1ee83db07a202ec8ee8721008a0e1c80481431d3a013c10890c9041a3efc09f848f092a300455d809d15e232c46558ca50b4e46642788c3702aa39d2106c06b018a02ec0a18e9d022a35cc1ed90c90422013c6de91dd201209947df85f3069a0b7c247837d220a0834741821fa3d63e1a106d0c31bb5050e0628dbd0e4201148048b2503fe0fcc0628dbd23ba2c94047820d042a07fc543804d00d602ec0ca8d7308260f7c1fa80452012397488b81431ab617cc8f491c7043e1f0c39b87a5014e0e642ae8ab09ab70f740228d5b0986112c62d80a702d6459c6d74d5b828601140c78de31e62029c069873518b634e48124b259f7e2a1e062806b1ae6104c1ee80bb1b7a1c848048a8703fe0854106919d1ab52a1e0628dbd23ba40240358d7307ea104c8f080bb164a0aa4152813f035a024400d912907ba011454380a723ce130c62d4a8787ba05ac54391e4964b03146de91dd201201ac6b983f50826478405d82650be60d341be91ed193e31446468c9b194215f483290ff164947b61ef83f523d2471c10f87c30f4a41947bacf7517e1087e20b8caf043d47ae54f8abb15cd47a61fa80450aa2171c1cc87ad0f4e1cfc3e280a7082e05ac6578daf043f328c10f8ca8a3cf011488680a70e72316c3d38abb20ca2fc28f2c16b1b5e44324abc95723c705b40bc8c2aa3c31c841c38c571962324c65585a720ca15f43d587a310161ebc39185d30a0a0eaa1f9cc570aba32c41f98c929427195450951df9dea300a8eec0c51345476e5788aef1f0d47661a982fea33b445c8ce8f3917e146760228abb02da316c05351179e722b145618e75184d397662891171cb9436635c919c98b71cf439c880b0f4e0e641cb84330aba313c6298c5518b2369c2be8b2518b5356e62b8cb11926356c0058ad69ab7356c62b4e0f8b46383a509c60f1f0d1a9635290d88c2b281450986eb1429182e3058614a3a312d40c5510fa3a22eca0a7c28b00a6443a0a5c14b029e003c1e68224a32f465c61b4ddf9bbe475e0228721235632728eac7c3206d10f621e84309b8f12bc6e351d3841e082415f514d98f205fc652510f87320e5c2a8843322994136225904c9bbf1c845db431d863a05a26cec5510866)))) (q (q (ReplayFast.packedGroup 6 0x146c3e18737014a3f3470b80a302d629cc5408037089e042228dc2b1049203442e98659210e3fac402841b076a0fe456c83f5013a0e3403b8dbd10623874114803701461cf43be824d0b3a178c1dc85df07d6146c575459d8b3a015c59147658b4a3f52263c09d098d196654482b1045a0ac412480cd055e0ab4120899a8c3310546908e37018118160ac818e87bf015c1ef45d38562092415782a304e2174c569804501461ce439b87a70f86106c83283f907ee0e645618aeb15b215440ec8fa50435174e1f785d3153a3f3439b87c30562092415782a3100a2b641dd810b1586085c101860500a201c42828d8f01291816158824901a226622e9c7711dc62b647e98a788b8b26bc4db830b1385167654182011621136e1e684da8b371f0c402442380723c3a1efc27504e215a40ef42b185622a245648423206e1f0c39b8fef07be2b0a211ca7900720ac4544805d1592108c569859b158608146ff459b8072166c0ff87328b37015c8e0442388462b0c0228ddf1fc61712211ca891bbe108c2e243df84220f7a211c04504ea3fac13387c10aa21d047668e3b14f10ac6564859d010e29e41588ad3007e0e1c30c82af0e422bbc2cd8ad908462afc57a8aeb07f6169c8198e07014610cc29685310e6a2b9457d8723094e369a2cdc2b10b362b4a2e2c5ef15e9167656482b115a601dc56c859b80c62bd4211c7210bde2bba158c08714f209c413b80390562005c02d807715b2108c54e844f0b364622211c42310190ac61c5808714f2027413a8277006a015402b8a9d1586108c74b87390e620ac47a28ad88563021c1c5809d04ea09dc01a840f077642546bb8aeb07f215e41dd8a7900aa2a742118e970e7a1c9402b8ac305620a8c0a085490a5614b4572844720ba12942a88659040a1672211c16b02f605b457284231565166e084812502d63c4a2cbc3f11e81152602090728a0b09d413b838d1d91137625d8a9a898f01ac306445d940e0c2c5004423896a2b1a20bc045014e2c6c39a800f1a72432a1d7cd331f110eae5c48b8686d3154476a84ee841301dc20791110412083c1b4439d8aa210cc1d2437581b20bcc89e43699ef2094a1a2c83104b635fa168c0571db10a0e89184f4818b15242c340bb8c86186a04dc35b1afd019e23180e080c7026c1d485d1010e02740318b6314fa29e405d8067018a2d64021828316d20fbc2e28ef716ca430c2be8a47073a17cc2e38a4b16da296458a84d31ced0a0e0218401159e156c2538f891006149c39f87c9014e105c0b5852b098e38c45b240c58176018c04d8087018a018c04383a9013629e453e8067017613745b285d100aa087414581bd16c616d4180857d01ca17441248a3515aa17d42278375149628fc31882c3050636841b440678176021c0318b6301362d740338b5900d3010c7e840678afa019c5b28069018b1adc5b440698802429c347800122a237841d7406796c615f453b8a7b08020e2474a8f110aa22da42d18be90ff21ff43d787bb20521ef474f83ab22f2174c21185050b36165c0348067068a11741688f588177021c0318b6316be011405d8fe316b102ee043806307522d8c5af872116d2026c1e180bb008a15f453c8a7d0ba2014c145821d0b4e17cc3028b6d1cb62b747fe89f304c21e2c7c9854114c902ee02280870afa0ea42e88b5d01762d6482a90650aba14ac3d587a30f5a1c943d7873f0b2e0eac509865908b6126c0bf844b16c902ee029821d148d02e67039033099e3cda031c0bb1fd20e4c04d809d15be2b843b28c7300c632742e28a63018a3142031cae115be02e40318c51187e137464c476595c61ec43b280390726026c5368c9d07de3bdc2a8856922ca3142536c0390172429c6288a6d193130fe25484ab193642dc61840bb9fd202ea603c0391e7d02ee04d83a90ba2021c05d8053078608742be8a46817702ec6284be99d2a15447c44b938f4a053a10ec21d218615c40ed4b8b81b2063a2e2c3ef0716062435c8e1108aa3a542e28b2587ba13da35bc56907de3bda26ec28b0312384422a8e9507da04142b184950d6d10f627c90b481c3038421e409b89ba021c04d8b6295f33bc41d049cb8342030a04dc4dd01361c8464e8ae30f621cdc3d289cb201a055435c911c93972fec0248c98813713744e5809b14db320457187b11bee3c4464e85a314d615442dc4a6b80ae39fa04dc4dd17f6137401c8c9915c605ec04d87b094c70e2404e8c8115be2b8464c8c9d07160fbc77d8ae30f623eec77984a709520fac2098c9a8f17104c7dc458b897606847eb44dd89ba0e4c4e583a9010e0f0c7f48045010e1c841d485d116d215f42d3878b0b1618162be8401075217442a890c307321eac3d385f30b8e202c3e28b6d14da174c37490468b17021c2f98b6d13e6291c10e858b0b0a15c4153860500dd27ce35c91c7207a16ac57c85851b5229ac5368a2b0dea097c531478ba37a2d1a2dbc0e10f1513764e580871fd22d7c5a384dd16d2021c57b8b65188a0fb453c8a7d088e27cc2a885631ce642447f5816b0f8613dc6fb85b695ef05ec84844dd94f22d1c53e8efb07de15a421984471de617cc5b28f930b9e05ec823868509b92bb61f890d89397272c62880871fd22d6256acb150ff646ba529c4b1220d094e06182530179272e0628a5313951ede25d81a102c5) (q (ReplayFast.packedGroup 6 0x8963aa8de318662ad4559816b083e372c3ea87c30f821cdc6fb876f0e82028c7f78005000e01145588c2d051636342d28af50a2a08943428689099613e43da8ba118720ba41988c3b186a0fd41fb806b06da30bc1de846e883f30cc70b87370f86106c20f84d11c791f5661987aba0f6201461a8fa5185d14563d580a2888b0fbc28a8445213d188e351861a867f1334374833e8263188c09887d50cbd28be07486f50f3a0a7c5174a2d85c2206234ac4d10d2a28b23f5c62308421faa1abc35722750b6e315831104f901be16d863900de1e4a6d2ca011b4a0a7273bc4b90a3d34b6088812e8f370c947f243478a120d1c0988d670fb220d2093c2cb0ea21e6c69681269cdf18e48704e6982ae0bda733c63905b60a62090c121208904b6088812c9cbb040c083828b031d392e2d384010f7d38be1198043105138a629e8e288e8b00fc71d87430e8a1e943988e2f073138e61dd87b09c6f3ae469a8e3a9c5f1644818461782d6185a6f2cd35209d374e1fc8f0e937703446b9450d87f214c420e8dd30a1926d64da830313751fee3fd841c98b714741ad811f0dc2184c2384a0b8aca316a4eec533190114be2978c9a8a33146433d49db93b2276c37389dc8b83319c5058c6487d30e2c1c88572873701146f2839a83ab0e3c1c583d309ea11620e7c1d5039e190c1388f6d07d2378470e45478b82151a70ec6831ca53846131838084af0d2c12b83809c1f0d2c12c83809c130d3c3704703869e1c0c1c04b25809e2c92703c3d507a20d341a7852899f333e42ad8cc69bff320c0bd8bf69bd7034432c80cc8e5b00fc7fb43e987d21cb26f0c3e707c200d2612c06b01852c96105821e8853046c0718429093528666f88540942f05ec6538c8319320df462949ef82ea05b461249ed8eaa41b2366c3d307c6173a19fc66b0a060d1c36642ed867e0bb24f5c9eb13de28624f5ca1713d6163c4f64a178b26165450b4a1d87b64352507c6230c522872505c52d18c527a625a84ee93cf279c50549d59422283c2ca89e8932b0f44592499387a20f542924991932627544ca84ff13212756280850313a9377603d840d1c9528360b98c2c843f06dc0ed413f941a04fc0bd821e9bb7018c5b04dd78812168c8d249d39cde31ca098c5090261264e4ee89d30a12264a6ead1ad076610342b84daf871615b250dc38b0b8e15b2506c179027d279e4f38595141927be50d859113dd134e26984d1126d368601c8e668b7b1a3c2de4ad195ce05fc5684d9d8082429a0f7c5a31c4507ae0f781ea9b2f16c41f54ce98d12394260cc5e31afd2e260328b891d3d2f2e0098fa8970b1d0439881e5183107266398ce90e423f4c5c28087179640dc3e187370392028c3de804101b2302a674c72119d107ae0f5803494e7102c84a83bb14e601ec0628ec49acb113c8404d5d870e2ba26adc09d082a35726a1c6ad09e5185e1d780a483931c845e58ce9187a0ff481b83892305070e0e480050385184630b8611098134f601e91649a6f0bac616454d98f20bac61b41bb806606ec30b86110a9a46d2699cd3318ae15746434bab9cd22eaa699c5590ab63132697cfc50ed6352262dc38b1f663d923a4c3f71cf119d67d887490ce930fe35085c30d6643e2606c5a908223c9a5f4c3ef213d2e7e79287c284cb40a41324b899fb240da5c3cdeb1a6e417a52ac17b0a5a0fe42a444838906411a528c3fd1cf129362248f8c8d3308fc6904697a2a640c22fec6970bfa1a62512c27105ae0afa511c7010dbd28865108a4d1446142452a4a2194a2288427f8a2494a314042818a5096db01c41de80511dbe025423c8d1f23592c8e1c5855f1c4114561f78514964301441de8071012d2c6e020919a88a3014c228469386721a4a2b0c3891f75153e2b0854e95bf03647584a018c622802070c4b101c1019e25e806689cb0ac456f44df89ca137a3aed1450eb92c560298fbc8cf319e41f5480d897606844064b119f4a31da57dc3bf1ba12bd600080051a792bbe88490ab07a23b1a575c3fd15cb382420d4081807a0804040454f837216042a74ae38e6e475256cc3bb02150f2e7f583cb0f812b56239906e95a708c46b74acf8bc635c2564c01b1da12b0e30b80e2875b0eb439a46df8bce0d661ac86de953718ec6068574951309548004a83896a06142784375897e0dd2540c6ad1c5d29ee238849e8a8f151c2b74a79845a3c2a53bc0131aa129ce1c5801700423c32536cfb71ffd29963e58ff894c7027c7bb40c1a37e068426e80750486030252cd095002e3b62525c0390e6e26ba523c1a10a4928d64208722940f01ac844454b83ea152c2c445bd814a1cf439d85270fc23ab42de4a01858a03ac14049f380a60a2c0ef49c38dce270a4dcd1b713b9153e2d5854e88ef123423b49b7a28e1d0a28acf97221114466b983570179037628a851107d501b602781db05ae44fc03680dc935f05d4050480d882238e208dc42d0236038a401c2b116411ff602191aa8ff3169471147bd8e6e0ff405180a5000e05ac74d41498e6e028c00381488f77010c7ea83c71e1d1ec603b840f1aed1eb61168d6e8f5700146a8478b8b520fc47f94659810e421a2efc9b913620c0c4de45d39aa208bc2cecb9f0499146e29690228563196428d82b10492174c84384c715a5146e15882490ba61964843827104ee) (ReplayFast.packedGroup 6 0x257c2498a489da322f437588be9d6323844694e818ca619c472949739236163c48a48e191c23ac436689731d010b6e16182da9d0323542c788d091e323c449c8871128a0b147404eb191c223442c888aa91c315e44708ec91d493a06075843a925f133444448e18b8e285485d884311c22f6449748e1942a23845ecc38b071a02341e1492f925e24c437a8c311215238649789310dce24ca46dc8e111b5095601383db0bde3ac42e38ed11da6098412a8e811ae62f62769ceb10bde3b247694e9f9d3e22f2769c38d07223ab2768ceb10b8e0e341c885ef0b0a3b4450a90bb04be3a72768c96b142a0e2c00f8027071a3b244b48e9d0de6098c4968951078612540484ec987220e2c019801f200a3b0e31a85729d630e341c885ef0b0a234c1f183d30b9e17bc7618eb09d8f0f0c24c80909d870e2c019801f071a3b340ed83c312e624ac2c7892e9d6323441c5838d0b1e16445ec8087078624bc74688b0999700cc00f8d6699870a8c304881897b30e2c1c68bd90afa330c67687fd17a12f661c58cf517b21ff46654e9d9d3a25aa756c5851d4b2354469859311553a7e45786f511753a764b486f5122d3a6e4b58e8392e2164c45e4e81942a0e2c1c682112176097c1e18e7f921624bc37a893093bb27746414d5f91de1bc447c44d99abe136250ac38b1916011450a8fd1194139e620182209cc30bac0a54e3f9b9222ba50ac38d192d0c561f0803111060c5450a891e9c5716444964df588f614a26f6c8c7060e235a460c8c7060623026f4c655056e0aec3298e2a911715f44454de5910623ec186891e9b2f104c04e84b91b2d282e1f78a0a9b8304441698dc10cbd280e1548de888bb117418183111405284e0bc8a129b9b0fb4223906a9b7f027c25a85969b4b00c47d34d67a176401269ac531194533660b68c759b9a304254fc17b153d0f7600b801b08c610c41ee83b2987712dc8584c39897242c261bccd9045a2f6261ac651093530ce11791a094a329441f783a286af101c2548ec285c70b8c1ab482f8ce218cc37d86bc853f13fc4178d8b1ace0a7c81d4c3185ba097c6f94c2f864e1c3c16a825922d130b60bc8bf68d8719dc3614c2b8c6a15b2470c8e30dea2382523d127005e04e23cec61f0f3a197c14f8dbe8fcf12ec2098a468f9f3984051443b884204b43e7843a8e171c2c516450f8fce143a614c1111b49309e22384f2981b0f043554beda09202920c0cded03021d843c84be780f20ee22eec6790bb92f2e0b68bec974305b40c04b4f9ece030a431c0ed01d2218a57ac16d17ed2ace3018a2c8e47169439e87350ee62f2c3914a7987de0e8252ec54b0b120e4401a4a418d1214cc5594221845a29e42d280050002088469a88228ff7290452e44a3893a37d425147e98a661fec76947b38fd21eca1abc1ed06ad0e6e219839a95bf10cc145801d13e52ad61fe8e04956738547024aa78b4a1f8a545c4431ce63e6a1d8c6570caa0ec2529ca5321c5297e1168d6c82db05b40474a5b9ce6110c6858ff89483296c52186e71481296e37786eb14b5297652f8a450dea2972528cfb31819287e01f8ab8942b3e9c6c34a118faa1b32353c497012d1a6e34d86a71ca51f5635186b51ca51f1e31f82968bb30cec3ce450b8d92175c2ec83cd0af2142c22d91ac8f53153c790861a89ab1ea43d387e10f8a3f8426a47bd8976058a3dac53318e9135e29684a909ad1ece3e3907a8e8b168c1fe8233105200140008de51f51175671d87471016169c11984090e8a17520c2c185096a38fc56f81b08f5703643de46978b463f522cec2070e6513e654584eda2222b6a268c4d1143e1bc450844d18dde1be450a408f811e30c2112c5110359053e03d85831aed023e0478c271fde1ce43d3814f20ca30b20a7c08f184e3fbc39b87c3100a30bc26884ec811f053c6148ab51566023c61b8721185a13e461788051fa21f0c02087371bee2f9c052816b044a0fb462284551d2a15442b185bf1ce62a9a27cc08f186e1c8461684ed09f21cdc3e184d19f4a39f42688c3489f313b40a78c29011e30dc3908c2d1f9a02945f38f8f0449023e0478c2f09da3c2461680451e1e0fe47d28c3489db053c6148b4f01a2354c6b691351741023e0a78c291fa620148be8b4f1fa21f0c61680410e6e3bec5f380a508aa023a237c41508dd13861fe8fcb0835137e2ce90da89a341ec619414f9862053c5a7808717420ff420d84d117ce1f0c39b8fcc89a31344613814f169e30c42708c2d07823d7c3dd8c3689a3137c61b84e1185a13445f3814f169e021c5d08c3107fa40dc3e187c10e6e37dc05185a51b1a02942dc80070aa21c8c74a84cb1865137e2708c2d1862137c2f787b322b630e2270c045029e2d3c0438ba1235630c226fc14f169e021c5d085ef1e1230e48668c2e89a3053c5a784d1185a39f46198eaf0e6e1f0c0a78b4f1cfa30cc3d58c3089a32aec619814f169e021c5d08c311bbe29440bc8c2b0d7205548ea446f89d213842768084883f081434b414f986200e420f8c2f01461cdc3e1814f186e358c81b8c2d1e1e2e841fc90f71869053e618803901461cdc3e1814e883f3f4c618433188a6137a0a7cfeb0bde30e2047c08f0f861f52047c755009a08948e78de302d61cdc3d28fef15620a2c0a78c2d0ad2042c0ef81d9011e45820a7c045029d))) (q (q (ReplayFast.packedGroup 6 0x122427b4315942a1a241c58c82861309f40b581c9003e00c4080838b10ee23dc176c0e717ed07266d4814591aa05140e482ed06121c74138863f1d010bb60a28a150dea0724018827d02d60f841768167143a095432d88b91d3a163c4b28437185d05160e4803104fa05ac1f082ed02ce287412a8a1507220e2c48d8315123e379464388b90d0e1a243798e9d1226051444c835b0a2e1b84301856d12e50c5650e891b03921394740863b122a16542c7865c861309f40b5801f00621bb42ab41c9806209f40b583e105da059c50e8a150716072448d89230dce247c1a08309062a3362184ca1d03920d04474891b142a248c373891f09d209f40b5801f0062139c08483088683285450e81c91236248c37386ed123d072650a827d05da09541c5838d0dfe23543778909060a1394643834109e207242fd44f187220e2c1c786a520b619544b3858f12d90d0637683150e390bb613e816b143a095450a801f00620bb4274878f0dfe19dc1a08bc302121c7446a44e989d23912176ca1d142a0e441c78d9505da13c432d891b10e6247a278c27d02d609541f083d30716007c01883410c7a04242788dfe85db09f40b5877f1a49051647d814505da1e443b08ba08eff0f840188167186e058a37fc8e10dea1bbc4bb46ed943a285446386ef04e218fc74088d88aaf0424225831584fa05ac00f8031021218f450e8255142a1aec5e3867109d21ffc4894309942a287413e84e502d60e2c37f89230dda244c273890d01da155c6058309062a23ea37fc6710ca605ac1f083d307220e2c1c780310d4a394c31e890d09e203b437f8c0b02c60c2469188fa8e3b28541c8838b071e1bbc38e863d08b2139c27486530ce213946db471d84fa0e2c38e8dfe8e570e2c63a471d84fa05ac1f083d3071613c438e8bf702d60f841c580310de21bfc0b18d230e561dfc47380ed11fd1dfe18289468e57225c076889a8e3b0e441c785570de2194c27286a48de3250407688f88aaf0e441c5838f15462a821a0c63f0cee0c8435e427d8de2235412a838b142a09f41c8856d0c76155a13ec27d0efe0d0221bc39107161c7213ec255142a1bc443e827d086e1e3a394c6f511a91bf61c8838b18551bc637e834184fa21f41a086f10f26062473346f186821e3c13e887d04aa285421bc8d50dea235c50a84eb065618fc6dd84e8868310dc46a8341142a155e3c786f511ad0d0650a878f086e21f413e84eb0682155c37c88d48aaf25542ab8595116d155e1c8838d1b92163c4a844e989d2257c377895489d31be43788974886f1e3c13e887d04aa285421b84eb0c6613a42ab882f0cce22dc37888be8aaf194413e8391071e330c35244e9886e21f413e84eb068215443c78255142a0e2c2748957160913a6319865107220e2c1c786a51ca620bc33b8d5f037e32fc18189030de2242221bc437126209f41f083d3091a124c277443786821e3c13e8a1507c20f4c21b88d111e613bc2c888b9091a24b221bc3410c4e1e3c50a86f704fa130c43e82550716321c3438a69115a22dc13484e908fa22cc45a864f084210dc3e687d30e561ca42ab82da94d30f841e986670c6e13bc468c49311910d063c7827d10fa095450a88d114d20d044b286f7129e2a26249892a94d30e2c1c189650dea258a468c391071613ac4689039129e1be44b148d187220e3c3288341129e1bc46bc89668fff1bb4491427d84fa1e3e50e88c68eff00cc00f81de8dfb36a4019801f1996077a13ec27d0c5f285412a838b14d109f613e88d70c5e285401383db11aa1be437788cf11b21bfc37e80c31b9e210a317c8d710fa09543608033065609f41c5801f03ae2a6c61e434187220e2c1a0427d84fa235a1a0c6350ae909f643e82550d8218cc35d86771b5636bc6f788d1065600cc00f86331b5e077c1c5827d1d1a22b44ab8c4c84fb0cac019801f0c6636bc0ef830107160b0c3178a89118a3a344558957198e09f42d2877f0b761e3c3ff83410fc240826d7c3911b5d37be31982550d7619c446c4dab942a0e2c4ee4d998d7619dc1964d7989ca1a944174aa195421a9261ec8d5115616544684c378a2e25ba617c38b15ea2f1e00f80310202122c0844a1d943a210a45cc391071a22e2544c38b190d287613182550bf5284619a8349070116361c8838d0bc616324a3c1451879245e47989770de22562479c6f70dd6257a32dc65b12e21be44ac48e192ea1bac4b8424786b6091a469cc37046608bc5e348738de6244a32dc6f50dee255221dc6832162284212acd9911aa10ec470825507220e3432d859510e6234c45cc5e10b0921ce2e384e5142a21cc377865d11e622e448b8a1d0bf1245e16e8033003e30bc0ef8a8891e70e441c686550b121f541538d7890e70e441c6896d1b9222fa32ec391071a38fc48b465b8b8e139450a8391071a258432a85850b1217843ea82a70566259c1bd86ef122910ee1c6839104aa23846cc843b0b0a16242f08a150ff60acc6f7443b942a0e2c1c689691d3a25ac32e865b0dce1bcc496896d12a20d3c24a83c3090e11ec439807d1276251c21d838101d60b544794d9984aa28541c8838d1d6216146e48589200617846d582a7056636647688381123e248c374890b0926244a768cda9003e00cc0ee8a1507163b44769896511c6092c65a81bf11ed3b4e50a86f70dd6) (ReplayFast.packedGroup 6 0x1922326c8b3121a092c46e45098c7618aa281c891111a1bbc44144ff8462011478d449189fe257c24888a889ff140c44f84ff1139140e28185091285163e1c8838f0b1d19260eb838283ab0f840ea463d8ca602ec33e88c483ab19040ea46378c763a022c9c4e50e02164c0a2462f923625cc48a85950cb918ae1c88a1a8c4b03ac54e458f84e218fc30d415f8ca2057a19ec93d1276163c49c4339867a0ce44844131859a04c22bac3910716171c2ba46218ca2194c27445ffa21a27aa2f2c90f09fe248a2c9c6331d01163631e8e8089eb188427a457b92c6164c4b0455789f6140c27f88a7023e252a2a9c62509e902ee1c8838f04e202ea280c2a9211913d6163891d1ea1047e1c7838d023e11c2169c2d30cbd13c616982cb1235139e08486e512262434266829f0fda14d224bc497121e25243498900892f34b443388650d2621d20a2c1450212247a095c109025625da248c5011299071e1c8838b1d85011e02381c6858b0f942f2425f869e097a14fc6e9053d09fe162827e89170c4c517443b8712392a20bc0711ba90dee1e08d64868701141cc42e185c21c0a1a0c5391b8d0c56319870a829f10340a741098d0a0422036c27100d90c3601f9052861701048cc42ed8962405a150c0410d150a76020919284f30f04531411382e6105a084c12b11b2044c0848c3111723a920a1d0870342050c2a0410984f2124c084425d92ae22aa084c12b1492044c13c82e10e06097414e884d02260b8413c802707b6095c06480c31566042214ec01f004e1a9a12ec25d109909e6089812b07c20f4c00f8031053a09e4150895f14921264246887909de250408380eb099a2ff2150c2e11be630c4131884d04c60e2c00f8027071a3b1a14ec11305c20a740958da911f10a760898df303d3098c4214113828a044c176830d0539044e0a2891b142a04ac491830d11d218ac16386f31226044c4b788fb061607a473f4269832e023a0f4c47b0a82243c2618495090e219c48680eb04fe41dc3e887828227051450a891b0de6244c18688e9058e18ac134812b124613ec2898517121e226408981e911f619b4185831510ce39fc1a087f105410d060a2891b058e1f5c3c0827f0543121c48641e98226051448d8649142a04ac4918391071e19f46ca83550dbe178446d8e9d068607a415087d90b1e1fc448a864112190c560a2812b1246285448d86f31226144c48785171132044c27d830d11d20b1c3248269091624343f887d70fb61fac85188b90af63a72186cda9028a28540958923061a190c45c89731d390c3632982711ca6246c45c8e9d12e60e2c80e81d10b263a7a176c49912150a764748255122a03b4433829d121a242c240890f0aba30a214ec48d121509f643e830d118907861a482d506360dea095c12b142a078437388d484bf0f8c1f082b7069238720f0c145123e09f40f0825e84fb09f44b5812b1d05097e0a2891f0d8e13941f183e1071e0b7412f82170bf60e041bf82b7069210ea13ec145123e0e441c6858903c3216415982a71c2107262ca8964825707240f084990926123443b848112b236a449f894b11ee13fc08880eb058a1fc409587da83c324c40e4c255142a1ba40e4894f04aa2a220e4c66b142a1ba432580ed0c4e078424c8493091a21bc2408da9126e250c0e488ee83c3285437481e11252122449241e18cd62854374864b125203b431384971b5211f443488eb124e072621082690aba154c2ff8a00828b28541af81450d8e1bac24881e10dfd05160e48a1506be39fc0a281c912e228541af897711723a742c98e9f17b221620e4c255039107862498930839305144bb88b912d619346d488f704d20b0c498848d127e072433384810932180c4a5887714460444471829d067607a46a241c992ca164445e4145942a1bdc0a281c903c2245c36f86030cce0bb20f0c1c9028a122412a84930b1a24cc23e86df0c0619a433e84970cce22c4492892b10d2249c47e892d0592079c31481110c9e1084135833903c107260a281c904fa0c541a0849312650d0651d849304aa22c449585e11c550c5624989330212180c333427d942a1bdc1c8838d122e237c62d833b1286193c13e8da90cce3724477863712a209a4161893703d224a424c886f0222426213eca1505da245a0e4c145142a1bdc0e4891711be227c13e82ed85da09544a742ed916e22e42c8895084fb0cec50a86f707220e346d486671b9223bc31b895104d20b0c49b864d03d224a424c886f1afa043c6a34255a1763b220e4c8d1028b1ca450a410986b641d2073c86311da039c43540ed942a0e2c12a8a1d04fa05ac0a280ed0392042418a83410922321c17689770d12304424486f085db285418a878f071609f408481c90dd623dc27382ed10ed139e0a28a1501da0c5450e84970923245c491891f0dd2244a18ac109028a194413e816b07c20e441c5838f006218cc18a84e51ca61a9433b816702da302c0b98bea862b051431981c904fa05ac50e82551b321b02084c1c9028a09f40b5801f00621e7c08440ed81da0514319830999863a02076c14504fa05ac12a83e107a60e2c184849109ee0c5413e816b003e072401881450612124408483d307c213dc1c588f7127e03b460884cf12b21dfc3954309861209f40b58145068218ba18ac315190d0d061f083d309ea)) (q (ReplayFast.packedGroup 6 0xb44218391071600cc00f802701ce098c4648143025619042b9825f03ae0b540a3810903a904ae421802d07a6098c1f181be823f12344644109a1720de2073c027090e2322055c49f1f06047a024c049127e223c26789588093134c4978884804f07a44648143004e0b8401687071172042474d4027805a04ac38b88c910860e2c1c6802701160f0a013c02d07c202ac024815f1086098c0a184e507c6009c0738e530d060c6c016884307c60f4c019801f03ae37ac1f485ce81cf00b41f083d309de02ac024884304c602d6016884307c60f4c6f580b50b9d0126421826307c2007c1c783db00620e34083804905aa039a013c843005a0f4c13183e3004e190c0dfc5cf1bd5039e1bc82b5069a149453d4027805a0f841e984ef0156191c01380b58aa2443479b4027805a0f84055838d0256191c24f86011086098c0a184e5071e0f6c1b98deb019a17b48618027016a14947d08470804f00cc01383db018607f47bc811e815700b438a812a8093007c0188e34805b1a1442183e107a60e2c019801f005a0f6c018838d11920c2407381bf0156285427486211d1a0954246826b09ca0f0c6d481dd0116097426a81070cb630fc3ea8cc118e60124602426b84e619dc2ff40ab8156039c46483e107220e14019801f071e0f6c27281430a1209ac19581db0d5e1ac434f825d1b062c3c5858b0d161212a487e426b9192039c055816b04d61c240a1884307220e346f585f11d5909fe2bd85950b2225a2135c14309ca210c1f0838b0066007c1ed838d0d5a1a6c2e383c30556360c0ed808b21de057c12e843316162c3426b8b08837f02ac42183290e1e41e2055c8c901561634421412d810e377a055c8c907220e3427281430b8e04b405586ad0d5e17b434d858515a227aa055c12d1192050c00f80330b8e076c27280e70612210c50a84e904c602ac1bf825d158a1f52096c8c90286007c01985c703b60f4c272868510860f841c5802d07b600c41c686510e1217fc61f87d507860c542468da9142a19dc045810304ba189426a863700923302073c8c90612039c09681be83cf1d5479b41bf8062125400f84870206256c31f827107c20e44019838f0e1a124c3158a150a06050c0ed829b05320c8415581670d4a1d520a1cbd9108504b638680e70c7e13ac421832b1192125418483e1071600cc00f802d004e0f6c018838d142a36c42a086c10cee124c23d85290f36171c1e18bd900fa076c0a1829b21de039415382c114ba29bc3178339037e21d4482894912d204b4135811103cd06fe377859512cd050e45f88bb0dde22ba073c8c907160e341e188c91086023403e80e709d61254184801f0062124c243847b020e050c19481928287050c47488f904fe23d20a1c2e70062007c0838143102e20743c08727037e0a04075887910ea219c13fc6ef04fd0a0631d827f8e1a28520dfc27f10f221d443388610dde278c0df8a150ada21c213fc4f1025a23320a1c39107160b0c318814309e203ac13f87510f020a040de8f9f04b9050e43c88750286219a161c93d0c763d4213fc27f1236219c48782c7025909fe4f2827f025a21e40a1887484ff25344a481438dde3d42073c8c9092a163c0a180e70cee121c442887f11062174318830f058609fc07587830e4e0c1403e812d08f6221a182c38b071a0f0a073c305119200c400f8101090e039c0a186770c06163c5f9884304c20cb484e85750c6d189626a832d18e50c1612488c90062007c080848701ce050c33b858f0e1a124c3128305065a2fd2312cdc50c5d050e464801f0062050c24a8101090e189407382b115511896018801f0202221443f862510b9050e464838b071a0f0c2c783090bfe1c3450a85030c66050c464884307c20f4c00f802d07b600c4045808d020219742e384d5065a427412e813f160630fa32ec031003e2324421808b020202342c783090bfe1c3450a85030c662f0c073832d122218da31dc941127a1bbc48646378066007c0ee84d504ba30122b6c63b07220e2c019801f0ada15cc3578f2c8c67050c3198a1504e60e441c782ff05fa0adc34f463384e6050c421802707b618cc12d82ff05fa0adc1a987d50186377a319c2730dca050c46483e107b647643198351174a18dc3ea86b91c26150231bc6e50bf518ce13985ff1086009c1ed80c305fe032c15b808d1ca618ec61e414387c22b1c0188391071e050c319869f1f4d18ce0a186330a7e2f1c57385f315761c84556463387c200c44218deb0d5e3e9a0a1c3e10062210c0b181950a5623243198637019a050c7d346378c021954184884307c60f6c1c6825b04c217ac84e857504ba2c4c5838b090cea018c546463387c22b1c018816307220e3c31987d50d4a15040d08dde8c670f846d245ff8ca218cc729458f90861c44272858f0bfe1f5415582b71c2117fe421871120f1163e42188c90b1b0e2c1c68deb1bbe021c1e144d591822312182c30f10fe0c14473430f861e0c0c4404049886a012429984d48613194c338858f1192210c1c5801f00620e341e18bd901160c242728e530b1a18dc08388b90cb61acc3ea81930bfd196e32c8dde861318cc37d830883cf079c6a2443787c60f4c1ed87551cae44321c1c843071609842f98383086e4272327c8d911ae233444a83471195097e156825e8c9310dc1c58033003e) (ReplayFast.packedGroup 6 0x18b449f406f809218a431389388093012405580270e1203b2024c0ab0ca2232401380ed07c60f841e9839107160e3405d82710c72394c24987010d061234277806f190e17b42c286cd038e00c6018828b063e0bcc02480b519b2222c677403187c202ac4648481091a12641f182710ca218e47298683003e00c47378103004e03b43728e690c9d01be05588c9093212340a185b50dfa02ac019801f006201bc0ed831f0206399a05dc0ab11920c1403e8481119202ac2498843004e03b4182808b071612341f183e10e020f4c27783db0a3e050c84e81c711e2173c12e8cf9198a332429688ce815702ac01380ed07220e3405d85ed0b0902ae4648143015630f205dc8c902863a9205ac02707160e346788c1319ea05b484840ab9192210c5ec8648805b195c61a40278156047c08480270156164c32884e5016a00b40a286e50cc2394c334810d022202ec4a08939116624fc48688850c4e0b2409440bb804e02ec08681110062049400f8103005a051405587130092139432888c90cc2394c33483e10b260f6c240851f07a613bc37280e90c52049c487894d110e0b2c094c3130d2903a64bb888f0aae03a461141278222043427280ab0ca200b4013814511920e2c1c686611ca619a41e1807d090202ec38985930dca049c49185e509cd049e1658d2d0e9e1d4414f87e511220c4c6954111805a009c0a280ab0e260434024838b071a23241e1807d090202ec3728913126e25644a188890c52108418980e90872370c093410d805a0f8c1f080270156164c2728651028a23241c5838d0cc2394c341871307b6120428f83c30dca0434088812912be25644a18347113d04460168027028a0e441c680ab0b261c4c05d83e1071623241e183db0902147c1f184e50ca219847298683021a04ac09785850be216240f190030922042437289411166243449a864d11ba192c1648111163a0d9a094c02d004e05141c8838d0156164c38980bb07c20f4c277838b11920f0c1ed84810a3e0f8c27286510cc2394c341810d025604bc2c285f10ba2400c248866900fa042437281290d96248c4bb88bf11ca13341258ce4825320cc41a87530fde04a421a8534825f228c4b5896d12760cfc4a8412b805a23241c5838d0156120401381450e26164c1f083c307b6147c1f184e50ca219847298683021a12440168027028a02ac38983e10b260f6c464838d0902147c6488c9b0afa201465687c30bda37dc6b08caa821b02d401683e307a6055c0d580870b9e421a084c143119102ee0168027028a02ac3898593016a1b9446484990902123443b886f10f221c4436886b0c52133414f866b104a156434840ab816a210c1c5838d1192050c1e1808b0256009c05a862f1192050c05d8027005a051438c88b90156232405a810908ea0cf2084c02709e223241c5838d078601f4421808b021200b40a28719021a02d4097410d805a009c0a286e5028e1e7440e8301060e0c4c3938d2d1b462404443889d0cfa0bea084c0b5005a0422055c8c910860e2c1c683c30116009c01681450e3210cc055849f00fa02d4372813109e2043440e9057025f09fc45d410d8fde1c9c0168027028a1b941c7838d025e04a4086810f086a11c444f84fb0a6904c6464884307160e341e1808b016a04aa05dc8c910860e2c1c683c30116050c05a80bb025721d4438859510c102ee464802d028602d405d8109917a07244b840bb9192121c0a180b5017624e449e8595116502ee46a80b5004e18bc464814308f602d405d88b50b2a251205dc8c907160e3442183c30116121c095848b102a362c314802d004e051403e86e5084204446e0845f086a210c464814307160e341e1807d011600b401381450e0a121c23d853f0176065429580b507c60f4c019801f0b9e076c32c8f37071628cc2ac86751a1902ee05a80bb0212009c278802d028a1b94087812f0eae207c095893d12e225d41a38948825700b401381450dca415c0a3893e821322844528595112502ee0168027028a1b94435887510ce21e4436813110bd02d60188391071602ec2b986410c86007c4648843071a0f0c0458107005a009c0a283e107a63dac1c190e5066e02d205dc551021202ea073cd5d0f8102ee464884307160e341e1808b00fa050c0168027028a04ac07383e107a63dac019801f0062040c0df847b03aa075c0f38437153e02ea0f3c02d004e05143728885141e221c446885d086a37020eac02d004e051407388c902560e0c421838b071a0f0c04581bf0a5600c400f810309ca0f841e98f6b0aa2210c0228f371bd6350421b85671652394a0dfc031003e040c0168027028a0f841e98f6b0aa21c64055816303cd04ae464802d004e051407383e107a63dac2a8884307c600cc00f83db00620e3432886611b5e1264240849317b213942c985ed1ca6147c0eb879721ca040c0248e6f1cae011479b8ab9183504260b58f3681cf0e2c1c88d810b6a19042198551005a009c0a288430066007c1c7838d1192123c5ec83c3090e123423a807d0e32139432988b91b2a17b472981d70da21e5c07380ff08b2130c084863d005a009c0a286e51bda17f441587530255051e0168027028a1b9430f82d30cbe0b34433412b892e13c443a869310cd04260168e9a81cf00b40138333072a1e9c3e2841b18e609f46f68906804f))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc53b87be825b01a404e815716c204b46478181060a32441fc8148830301a40ab8b611f1605267d581439cfa31fa096c14300d204b463f90510e6e1f0c8b785ed192d050e0348f8b1f5631fc096c3ef02ae01a45b08051013a2b6c15883c11ebe3a241d08bf9086610fc28d82c9192104ae028821107da3bec2b484430f96173c350812a80d304b40c0814300d20fdc1c48e7d02920c7440287c31bee09fc7608d8d09962fb213fc73704fe3f345fe431d900a0f040858e7d194a084402887c30f821cdc3d78eaf20c6300422d844f0276364424e84a1004a1c4c80241498782042c73e8087176e20140a487c3089e37dc4a982158aa23522034c12d0302050c10a8069010e0c8473e83f718ae201418e827f0f850c865d387bb176d08560a1812d078239f4194414997662bdc5ce41438302055c0a183f7071217bc5b4880517da1f0c7e8816b029201040478215168d0b0e8ac8b648287055c0a1818085831d145b44181825a0fdc0ab82c3030203341608b5b17520c8463490370f861cdc13f80a300822fca190c3ef00a22b341588e7d07823b8c6328a7910962fcc2198a510a36319a160c181019a04b40ab832105810cc6227813b12a6026456481d1020d0c861e089a2858334fc59b425f85ce1302115cf7d058106061618415025a055c158825f03022d6c566806b1cfa0f0463288050f761f0c62487371d5e2fcc771844f1b221fdc1eb8953041607444908aab1efa0afc7bf86188303097c161812d02ae08ac73e832106620ce457b833907ee0e244028fd117da1f0c002818086732ff40208fd086630f0403583f70276113c6c8895303a204140b58bec864304b40ab82c304be08ac73e8321025a39f409d806907ee2fb40b58e2515610c560f4899284570fdc1c482b114fa20143dd8fd117da1f0c5ac803700822d1c227822b16ca372c0bf871b16b9097e09683f702ae0c5473e83311fa22fb40218041239e097c8a64331825a0f0473e810b06533d7c190c069063b314c57b8bf0862b2da47e8804300822d6435b8b46803f007c6cb4313803e177208ec01f023907de00f81f68243007c09041eb803e07aa187c01f1ab50c2600f8f4881bb007c06e406d803e01b2182c01f0f150bf600f90c885f7007c71042e7803e19ca170c01f16290b5600f8d56859b007c6dc41d3803e074a163c01f07d500d600f803485870b0c2da85f6830305fc0c042c3825a055c16182cd058d0b4e0ba808e859b0fdc1e0810b149e32c2163c069058d0b262098a0a858f0fdc5278c5885870fdc5278b6a84e31dcc86d422b9bee105404e8ec11a92363425385510d0a41a4198808482bb0f04085412d87ee055c096822b02ba2d7c0438bad0b361cdc13f8fcd17ed08ae096827102ba08ac62f42c185623de430c422b86020fdc1c488051e1e2fb43e18005008206063b78df71b1a05247608fa9202a132c115818084ff05243d5808e84e30fdc1c4815d18de20145f687c302d6283410a8c2c825b055c1608271025a321a138c2c102ae09c413f8b5e853f12ec18e87bc84e30a7c13886b9059109c616085ef04e10a066578ca884e30b0414f8271010e1d240b58281058e450416142c784220b1a140c04507ee404414085f317122eec5d990a517390b1e02691ca858731645c48ba684e317bc13842c1858245f464342c182ae0a7c16083f7058e1ae416482c317da3c3c0b58043008231345fb828b0bda291c5088336859305542cd42c787ee45f46418af1189a2fb46ff8175239a023a161c3f7149e3222160d17d16bd0a7e0ab917d16be321c637829f04ff09fc0438b8917590a7e62f829f19120b045d6882702d62834616817f01b23d3464142c1803e0fdc1608c8307e2356c25a8a0d17d90b060bf908f01490a7e62f829b9fd60a663e182958e6e1dbc28a427182ae050e0a1827116d50a066538435180509fe2f78c88825b04b45b4427d8e3e023a139cde31ce109c65c48b3684d739f462f425f9802473462b41e78ab6080c0f3425d8d020bf20bbce7d191d0046008817684ab10bc858424b803e31141f68415013a0e8c1d0856308de0cc4545421d807a107a0fecf79169d07ee2588443212d0756183901483930d8c12841579fa6055c62781d503921eec2f78c9283eb05fc3c441f18d1214cc71e841c83d306540d08171011d079e2df81c3062209420f1c6070981055e0ab81c918fe1c8464985ef03ab301c64a41c980fa07220abc07d02ae072663080d11c2e1cdc3e18d53040e35b420d8baf1e3a08a41fa9148838f01841158576837f1d1464941b9807246aa0abc057180e32542f78c930b4a385c39b87c30e7a149c6b18c7f180e32541da85b90aa20e9c77b8bf9088e323c14e81478be2325a0a2c73709f9050e0438ddb16d504c6064897e825f08bc10084de8257076c0ec81b90c8a186a094c01f01b2015401a412783e2248208fc74b226104466428e9117ed043623c8b208213156c65d40ed8dd61bbc4ef40e985ae074414a40bb819a309406840b5803e07d40fd80348157007c33d86790dc101be31a844d21550126706808e80673e1c6064031877a41ba013c207040a32ea00fc38d003e00cc1c583d307c20f8c01380ed119202ac32880490c3a13940a184930e121c047298683091a13bc03786fd038e17b410e803103ad01be024806f12ca) (q (ReplayFast.packedGroup 6 0x5460268ebe815717bc13c80ab02a20c8473e8c8082a30d9c190843704f202ac1b38f3d06420f8c1f8806b061e06fc17e84a7096a110c1ff845918e6274c806873d0e6a1df469c87af0bda328404781c905d63cdc2c8918702a111661f8830f096612c42d486b9238e17b4858848b08bd110e13c80ab064206fc64d44379e662ec213cc32104f2318a217c219132d0fde8288c8087d326bc04743c387de16a477285cf0bda0fa2055c0ab0bde0d9e1908c6281570d9c0558321086e31421b3c0ab04920f0c77d810b015205741b3848d01960c842f68425134e26945cb86f9085d0f0e055832107863ccc67943c381560f0c7998321086e33121e1c0ab06420f0c639817f104d0f0e05580a904920ea41fb83c30196268a1fbc3211e66209c0bd8175181e47346214347819e2662170c28b1cd502ae0558279864210945b140ab85c20f0412480ab019a268a055c32107de0c3c20a83470b8e3b8c1e085ed09ca09244d183f7061209e4055845e87ef1d548bf42e185c2092406883a90786268a170c4910642110c1708bb1082a02742f682490b520c842e7868508b20dfc20f83f688b32c9419085ed00d61054247830f013a013c27282490b520ea422c848b0926030c82085eb092a132a22cc3210bda123c18784e50926281c8208496888711bc62842e187b212442f6824906420ea42478bb100d6110c639837f083e445451e89f5134202340c982e1144e152c2c88a3e888717b42d484a30a8201ac592804f07b20f4427283a9092635cc061903f092a132c2f58c5b06b6131422186e11cb6184c30184588997152c2c480b513e6047456144c5964a139462d835b08863e1c7d681d8892b066c0cf8b25092a39d2251c2490642128c639837f083e445451e89a113ea0294046818f03261cf40ec81a120861e5472f44a387a213942498a07207e125e0d381a5164a3de424ad13f20c1124e19083a90452366c640804501461cf43be8725049a16542c890af14ad12462a88321091f09bc640448b882a179c0558d7288df3cf4640445f8556194459790411c1e1fea221c08d0112128a06dc0db01b2130221cc09f01b200d221bc20300ca100c3bb442f80ca100c411822d0e8e1df412741e385ce078c35f4421813e3e64163441f98e6458c631431d80a6041c5c5831c87ef290c51e89a11b6a172c1738db1011a07621f4c2e70d7d06ee1f48b6281c706ec01a842f01c50fae2978c9887d3081c1028cb88157105404e85e701560d6c05d401f861e007c61d43e3864231421f0c09f01b2139402b828b0722462c2b18ffc87b71cdc75d41f783ee2d3a1e9c3ed08aa3d1a082c3c1089e389c082895303a204aa1e4c2f10d050e566c48f86820b113c09d810487230dd422b871a871f05b42a4438d89a228121c5c69d1ed50e161f88a60870742e40c4828b00390de685891c686cf042c2438efa862b16b418a40b5816a29721b1cf97073d0d1e1f787de867f14fc6a1433d86b61a6219cc68f09b6388a198c53115690ca6254852d0eb241ea190c3a900d10c768ba8fc2862b12e416342c98826272a13fd0b7079212ec0d08f6083a7194c06c91a31a52365438d84271d3106fe04e83050cb1060604e830482ef12bc20982c682af0af415b81a90a4505263598a4c828704ec06c81831c4d04ae00d8fc880d3055c0348b61025a021c5d783fd02560524647412b80d204b40a1815716c208440438baf07fa05dc64991850b4a31fc7118c71025601045fc828b2172051e227813b20f904ae096806902ae2d840438baf028e04aa0a1c18100d2313c021815716c2028c39c87a71dd6050a0c0c069189e010c095815716c204b40438baf191e051e55a8533028d05de09585ef025904ae034815716c204b40438baf192a06fc0ab806916c232540bb8c4f025a021c5d783fd15b60ac40c08c8f02563eac63f418180d205dc627815716c206040ae8c7e8303055c0348b6102ee313c027812d0422021c5d783fd008a3fac133901115761f0c2a8843317f21cdc731813b201a040e0b5810282ef01a40ab8b6106fa31fc34b8c9302ee01a40ab8b61025a021c5d7837d18fe0fbc77190bf17f104b60348c61025a2ebc1fe81d3030108ae1e080510661074e0ab806916c231840968baf07fa3eac63f83c102161eb462741818442324a096c06902ae2d84096865918fe05dc034815716c204b432c8c7f192601ac56d82b1078206040e983c707f23f546488c4f04fe01045fc87f71b223da4105822a84ff055c0348b6107822b6c15880a314821cf439a8c970a4e34e429e86d30b720b242a88bf9062a3a220e9c181082a055c0348b61025a196463f83c1192601ac04e8adb056209fc627831d00822fe422787f71b22254c10581d103a615442b1856b1556036c3f4861b1efa325c3678810863b01a413f8c4f0302055c5b0812d0cb231fc6498adb0562028c5208e050e6a325c295852d1a72324440686d3011e12ac1648bf903d21864114872285930f040358ee30fee36444c9820b1ef109fe0c08069025a324c63080431fde35bc101855b1482381439a82291a62325c2968d390c32003c6488195101a4094047418180d2055c5b0812d0cb231fc6498c611f1632542d18fd51c46313c638818100822fe4227813b0516254c08285510c2d06062d180a31c0a1f8c39e873f098a) (ReplayFast.packedGroup 6 0x48a274cd1118423aa467b44e78632058a1c6cc7718fa14c41c644df80a63ad415f807908d63d6c09144db88ce14a226ac4872125132e79b8cfd19f6295460a438f9dda0afa18bd07d1556393a182cf371909075e8e981d6845b403c03c8e54844b11d41dc41c98d6a173a0dfc68105f106ee03b87b108f60ee20c0d139222210342c185e303f904461dd906e821b0c647a0404b933a267c18189a0804f009c02585ef0376012c2f78219132e012c058c5ef01a102ae2f18e38804f01a40868dbf0156012c0138b510bde2dbc0888fab16e2060459c80b114b22dca058c197045a02c20c0c11114fe0fc4158809d061e0c1425984b116e63e5c2f68e9516ee0e3c5a4411187f20ff45b981811671009e055810d004e044401c82b123563c3c54683f9037e2f02088c3f1013a44441878305096612c401c82b10996374c66440278096043405585ef0432009c065803903723c3c5de83f9040e2f0441e8304804f16a404e85ed004e0c5c8e34027860a00e470b8f0f0e7a0fe43be8cbb004e31dc0e48cd48157012c0558111044a04342f78b7b1fde35bc39b8b410f860c1485e841d0bda2e42269c0d10259089608681110096134c2f780cb044a135441f830489ab1ff45a144d3821a36fc08883f10096027418785ef060a129c25984b1044a134a1c7c531071d134e88882b116fe2d546b78f3d04522e346bf8f97032a3a544078b4a822301a4112810d0bde012c26980cb04323cf4102883d060a081426a811107fa15446e68bd489a7089426944d5807a3c3a269c10d0bde027418280271fba04442a88dcd1909132e7cb8dcc82233c6478e410d809604345ac8111021a314a088c0690072043408885ef09a63f3c26d84d51aa617b426544d589b60ac458084d489b732ec6a98bc089a717bc0888039021a3f3c02584d321a208a488882b11ada135621b8cb489a732ec266d19521a1132e2d48bbf178a0fbc8b782d50f86292c5d141bf886e2efa088c10d0bde044400a8abb174e00e41fe8d531fee1ccc8258aff03c904460df804b21a201dc20684670bc60ee2086c04b021a2d94088822587f22bc2088cf95021a01a402580ab0ba217bc1028219022208940658f3d13320eec5e94225840a043403482b10096444486882291ade3ce421b8cd6822308140218b31166633947f78d6f044a43ec78f873d1ad6002c02f80610ed21c94165833b1a62070483f878d0aaa20543f990eb0afe167a086c0690096044408680b90ffa010c1588a7116863fbc39c87a71dd610dc59f44c58a261502086c111040a043411285330bda2eea248c043156911e628e83b8822301a402581110bde11e41148d6f16b511e62f790d088bf010c051873d0e6e1dcc3e18ecf078e1072088c0690096117c29985ef21a208a46b7811088df0eec514445f80d2012c2f7804321a208a40da8e171c0a1cf41e38edc886f42541dd801700422942112d0711fdd043602e8f1c81c71f0c39b83e8809704340258f3d18a1012e0258e7d021a3202025c10d18a23cf4025810d044a44440358415013a16a42728c8107de014484f83bd08be3c9c0188479089e038a112c10d015632320dfc1bf18a904360868069009608947d583f904d73e9462a4225844a39f46264225813a08941588c4d18a60fbc84f8479154a10cc26b8c54844b10542d48437189906fe1fc8faa821b3cf4086412d844a02f2088c5ed18d904360968fa5025a06fc025826b00d6021c6b782291afe065404783bf1caa053c23581ad054a085c885811107de043484f426b88de012c043826b18c911be09681bf009612447f787370f861cd469c84c31ade08a483d8d7f032a023c237817107de427c2278bfe8923130c0218087011e0fa423780490b8212ac39d83ef213e1f84750447980a211e2096c04b010e04b20dfc04b037e10542d48069086e3e9479e846f9906321405cc26d1fdd012e05c8459009636fc237816d0bde124c5fd446f88b23e9405c846f190211640258dbf011e2ec42488c9a88df39f40254437813e01c41f7860d086e3c9a025c459017231442378c81009632645d884c5011e0fa40ba87351a123e9464d44c5817211bc640845918a2157464c8ea917f601c424681b30bde318c1018d3089470efc72a448f877e4312071c14f01c511e620683bd07622942071c46b01c510de88483bd07623e6205cc0b9086e011479d8ba6886f123c05cc4591f4a11e422c80b91b7e10dc0474493819a125a21bc3f10b52124c35c843689272bac62a8c4b02e61246845900c8013002469d44798926116405c8dbf0ffa023c62a8c4d04d212b47c7880f17e102e622c8fa5092202e423c449780e22bea23ccba717662ed4025847889273e9422c44918172123e2378bac891b013421c448b8976264c6948a6c817311647d283fd091602e45728c528173122c22c840d00e202e462a8045157641ec5f887c3009a1cdc1df83e9218a3e4421c40b989160ff405c448b88de31342458c8288df11bc22c448b808611642378c850a5a2ad223ccee91dd511be03883bf1caa0fbc84f84791dbe373c590445f87de108488444598156110e0348c8c886f01141fe8ab7157102e62ae80b887c701148d54367877a3b7c751814f1a99047e0c8813f1071011e13d8a13008e047c39c41eb83d6085a13cc2e71b6106fe1f884b5061d))) (q (q (ReplayFast.packedGroup 6 0x24e26584e8812301ec0c7408b8036435a03dc09f021901b620680bd0a2202fa025c04b004e17b4045807b0bde024c0c9815900da04fc4bf406d839601c404887c721c639bc08f840d03a601b4139811503c20d340b2415980e2013c773409380f6022c0258027009e17b42f781df0126064c0ac415b81da0b320acc1590b9609cc1bf8317071e0c241f1409380e20efc0498485082d05661bf840d03ba045607683168123013c10982d90121012e01385ed051217bc03d808b023e10342e582e71dc23bec6d88f410d0a06746bd85a9022a05ac0c8815902b60b54418804b065104562f7819d103601ec045811f0512172c7a085ed004e10341738db11ffa04541c68d7b062e0f0c1f1c13f130a262c377898e878701ec04585ed0bde06746bd8289023e10342e582e71b620c5c40d8f41004e3ff408a838d0b520b541c7d10d0a8213444c242cd98fa26848d489a8851301ec0c985ef0bda06741c68d7b00f6022c2da831701da34a4166813f05110b3616690e302c90e361728ddd0902053a18bcc7d1e8625fa166c81b0a02103401385a901f6438c0b3801b005e077c16b8a25052e35d46ee81ed0c06119c8b6419d8bde01ec04585ed081a0674013427993421bd44d4411f813e047a0cec37f221a064c4c2897d131220e41668279131a0c444c08e6f033909e62e5827903b10b3662e820716b908b60278e8a8303053c116408b830201ec0588071011639542428089032644344f341e387be0ac44018aa915762c9a0c0c5a9059a172c01383170162013c03d82130f8e077c0158e87011a103486285ed09ca17bc1c681e3030203321c6c40d004e0c5c058821300e2023486285e303a6082c27285ef231e0332194cc7318ee0ca45e783e319d50c762158427093d0b3603d819305990bde08d8034859b17b42f7837f00f60b3473785ed081a02c418b808d218a17843fd8c7d1e8627da166c027016217b4272807b0bde10341bf910d019a0e3418e8213011a43142f185e1030202ec2a082f7059a31cc63e87b50c290e3606684e5081a01c40e98027063a084c046820b1cea3064862431d80e2009c02782f4862f009c058804f00e20bd61df8096859b11744fd89ff060e27f2076c9c501da270c4e0429190762154427883710b645da144c98313162634349898484ef0ee423d8d7684e710340eec5e1091d06c6206846d096e0ee42f0852882a312e48a7412393ae276427a89b2822b10342f08519077103f620685e108f103e64e686e713a1035e0cf869880f7035c013807b0bda03f42f7829100a6442c0e5849700e20334044809d227200d42a080f9059d035e013807b00e203f406b8115031d035e206807b00e2074c2f680fd1b52009c144829109ca17bc2a7812302a2378c0ee81b11072035c89f41dd881a033405d809d1efa035e06b84de83a7195c4094151804e13940918de3051201c402981d3017e06a441c8151039604720e9c28909ca442c105808d0459048e0388115891a072c88540fd80f617bc07e84eb01fa01ec2f78115031e067c249411580f6442c24b802700a602248a5902c82030e3463940fd8b5217bc013805301f601ec03884e50202063c04f80d9091a3ad418b80fd022a442c776913e822b1394013807b0b5217bc02980fb0202063c04f80d91d6a076410983bf045903ee20691111bd101ee01385ef02460a2407d807b04362f3207dc5ed024636a401382910bde0344272854f01f60adc40d81150362063c07a80ff0632468c17a87a8836307740d841158bde03ec40d82b70bda048c6d4802705220344272854f0b520d6c1a98115031e181407f809f1d0e172c34187a8822b06c406c831902cd03ee01381230bde034402980fb039610e413940fb8bda048c6d48027051217bc06884e500a6153c20685a9022a20c46f481d3031e03d407d809f1d6a0e3a0e9c0d104ee05840d8cde320d906762ca898a822b17b46d48027051217bc06884e500a610342d480bf1bd204540c780f501fe03ec04f8eb5201e0afc24f819d0a8104560688027051202fc2f684e50a9e10342d48de9022a09cc144829101a20dfc029809f01b20c6475a8fa702ce0afc694819d0a820b8c4bf81390502445209cc54101a2269208ac289017e13940298c7318fa1ed409c81a91bc60ae406b8115130e08b42438e5c827331cc63e87b505120a441bf8053013e036418c8eb502ce0afc694819d0a8226e205fc4e5081a36f405f85e32031048e0138ffd0bde04e440d802700a603442f6837f09ca153c20685a9024620c46f481b102d6063c04f80d91d6a0f0c1bb82e5063a10cc1668541134a11440e991a30f420b8c140874d19ed0b8e8db89c4859b135424582d4836303441bf827702c2378c4c289811306107c18181b084ef0be46c2860303bb036427341b198ba05846f18983188e354c5ae41238bde04e4280881b004e014c06885ed06fe16a413b81b10352027c06c82d51d6a172c1bb8e6b059a135473481dd024631f43da89a484ef17bc40d80d109ca103401391111b7a02fc2f182e30f620ee423a831c844b01dc11287b083bb17144da8307062226b209cc1d9004d048e20f89a08203014c080820b0426048c15f82772391048e03881228203014c8a281dd005e06dc08081391ea513ae0388699092504ce24383b28247035c2358133157a) (ReplayFast.packedGroup 6 0x1ee03d813907d5025e013801f009e4704048c40d00e2074c1df814f220101e6013804b004217b42a0801f00e2013c03c821103a2073485d8091012e047c04e8029019a214442488550df201ea04bc6a305e20cba048c02709ca082c109840d00d901e6013804b0042153c00f8567009e02c4013804f2382103403881d3077e442c0a78e55012a025c231811b1f0e42c42f786a30db20bc46c781cf065d01b603881d3077e0402015c1a1053d0086013801f0096008402780711c3e17341ea840d03a616a41df814f0202395423190b10db20f22010c01f004e0a94153804f00e2387c1ec840d03a60efc08a401f804e012c2a785a900da17bc010801f0bda026c03c85cf09ca1ad43518091019e00aa048c0fb08da12dc6ee8e870436364a015c5a9004e173c35186b509ca0c242a7840d05564184142861b1ffa11b425b81b107663a1c0158517018e216a03cc0270096007c2f685ef00da01e4067838108ce381a03cc027009617bc048801f0bda026c010806d0a9e10342d4807901ba172c06884671bba086c0ec8e5b179a0a340e9861b02a20bcc18f89ec81db1ad431140dd881a11b46ee821b026501e61ea80270096007c01085ef00da10341539061050a0ddc7fe85cb09aa119c13b82e10bc20834294401f8bde01b4013804b081a17242f68091003e032c03c810d1be60e0415b834d08ce048c2944079809601b42f785c9004e024400f80cb0bda159c01085a9021a20642e3883f1e82037409180ed15f900862f7806d004e012c2a785a900f2055c2e784e50d6a1a8c01080fb81f6186a010c40d08da12dc2908e870a3e008407e410d8b520aac086415780da01e41848027009617bc04880d1003e055c01385a90219007e888801e821b0434091c4b71871043641f8e8680f317bc036804b004e0f542e485ed00f2033c1c0834d0db5033e16e906080f31724013804b0bde02440368de707aa172c067807910361b6c72d81a306a6063419940cf881a0aa415282851ffa45542f185e121a2264c80381a880f3103403c84670a4203f428f409b9b520e340ec406d8bda15040364093881a053c1d8810080db17bc03680270096026c2f6840d0b52024404985cf0d460c9c704810d03b1024e2f7809b019e01b42f6840d012601dc50184d2821b0b7408640938bde032c01385ed0ad215444d2807b04de2772036c5ed0a82026c2f780cf004e012c2f685a900da024c2e786b50d46048c01584c10856377418e83771cb60764195815b01a225fa015c5a9004e173c2f68e87061e006401580cb13e6077c0ad832b1071024e2e380270096026c2f780cf00da05942f685690aa20644049828b065e1a040ac82fe8323032c049828b066e0cbc0b5868112de06ac260842b13220c120b2c09b0bde16a4743830f01b7032c41f40cf804e012c2a785a9013e3d0407d84bd097e024418c90b10391024613a82a3055e078c10d90b880db17bc013804b013617b420685a90122173c35a86a30246033c7a084c10856377418e837720c22f341dc85e101b6034403640db819626fc8db89b90df22782067c01900561e140ed881b1fe902462e380270bde012c04d85ed02ca3d04048805305160cbc340896f01a2130406d819101da109c24c81068123026c013804b0bda05947a085670bde033c04887fb1b52206419782a50d020bfa0c8c9cf13921bdc4de40cf819e06343aa898d130e1bdc4c24165803200ac6b381ae827332bc69a409b8b96026a099c3d51cc62f340998430824736a433381d88137009c02585ef02460a1409c8df30b5217bc013804b024604e418d83250bda36a414285c909ca026c1ea840d021a398c0b380d113d904e62f681231b52012c0138285051a17242f784e50a9e103409c86530bce17840b2881b17ce03440c884c51349064603d8279134d0596329840d179a36241dc846b08c60afc36c861a827317bc09185ed1b521fec03d813882b727bc0b68bee82b30d4c89b41238b9217bc2f6802703b2206c86985ed0a8217bc01385c9009607642f6832f12de0e3406882e300f62692086c81b0a02086c69381ed0bd5024e0498cd913de2f2c7548bee820301e47d782be8137009c02581bd0b52039414584e50bda17bc2e485cb0a82034472d89f301f60e34280881b036e0afc16e832f12de0b8c03d81228123179c04d867a80f70a04650404b804e10342f7804b0122013c086807b02b2009c2e385ed06fe08b47c0810082b301c47458485027f0efc1d9407b8bde3e8c03d411f881a01c40e9804f0a0a00d412a8f4080f704340488071004e013c025807b03a23e0417a407b821a0244013804f0096159c2f7854f081a17b42e480b1032201ec85d8b18822b3e1c206807103a6013c04b8e55039a048489f410d821a17bc7d1410d821a0244013804b03a2442a080c5ed020104360138091021a01c4025818f091a0734885410d8122009c02585670bde17b42e38a47103201ec080c27302b501ee013854f0ace103403881d30b92139403d85ed019a378c187801f04e609742a089f1020102fe4f88c728163103403881d3013e141403d40918bde17b41bf85ef0b5203ec02580b10b92139401385670a9e0242058c04b0b8e17b42f780b1017e1944329911101da31b45428b2f1aa62a5a05fc0270a9e012c2b385c909ca01ec0588de312fd)) (q (ReplayFast.packedGroup 6 0x256272809505822cda04ac27522b2130c04a90f11b9609940718f5d01f5038e8788b4501c62e6204ad159012a06ec07dc3bb01f506ee8ac83bb1ebe113c38d81ba81f70fec16680fb0216380c3a28b4c81f70abc07d82cd87f6380c59a42af87f6380c5a441bb855e06ec59c42af87f61d14156cb750547169c71740e387f614b483d80e30f82001c400902916ad038e071841c853f016c84a428da0f607be3e087410466214c5744095851a0324261910d03260fec04a8b6903de2d7204ac4c30be603cc701898714ea0fbc2f980950a810a3614682919eba2da2132c3fb04ca001c839428d83de1d1459e4289876209e2137cc0704dd0a061fd907284ff0eec837846b0f6243dc207809d068a06b41598587018a1844793427987de159413c40f785f219fc07b427587de0eec13a42799e6a1082137c1f104de09e403490f704e632b213cc1f104de09e403484e521ee00e411d8d7f032a09fc1f4808f0e6e09b4255880f0f862ffc1da877084ff0eec0a790f7007208ec6bf91111cea09fc3dd8c550b4a388c3f18c770d0a0dc4890427f877641bc22d823b1afe065413bc7b304ed09e6034801f1c2e09b487b8caa84ef0fe429687f484df09bc0f8427588160ec404a427387f2108a137c06901920eec4d1425d89ae2ed212bcbb704ab007c5dc4241881e01dc23584670259089600f8c86843734dc63741f183e22d7a109c0432182028a0f8c1f1180e084c62687bb190d07c60f88b5f180e322470b873d0a4e007c6378c870d1e36320f8c1f10435059e06b816683e307c45d683fd048107c65af81f100d2103c03b85d10072014c7f587c30e6e0fa438d84390ae208920f8c0391912007c64380a30e6e1f0c0f8822d8be2322a10dc21b045a09541fd84c319b2321c5fb808f031a3f34255887b1c15095612a8bf700d232240478077047612ac833880e84ab130c66c818d026108b611683fb0483108c5af422d8436321c5af8c8917ee3f3439b87c303e2322c81b907b175a2034642421b8986084c6ff8b5f028a3a5a109c01f191103c672c80f0841b12ec536420b8b7e16ec2a883cd1c9a0e920f6ce931df9078e0bf80a50e7a1cec29387e102fe07868b8839d0671011e020804683bf0fec5e441c987f2072204dc531013504a613d82030ab604a20eec5fb03a7007c2fc409b813610720e8c6c106ea1aea004c175029a000c00441cf8766431c17b41cb87da0da483441c987fa2f920c8c2310812169c14a88290e8606420e1c071094506fe2838e928377411c7008fee82b716940ad80a2836f156478a41b18caa0eda0d7d111163d06a689f809083472834637419da1061cd47244197807e1cca0c8c0011ab1059e7ad912482cb14b4652415b800e10f20abc5d90b31054625485a506ae00348d84149a0de4284231869e817f05fc85981f480970cb405f404782f2011a017c02f009504fe1b9836d012504e66e68d710f6104ce8388e16825345c43b581c2824714fc826411f8ab6080c0218d2e822b0fbc8848b6d17d104360b59072820b08bc14a8dd88203051480640ff89923c9207ec0a71aba1cd204dc7c90f82202c3dc809a81f708cc22f40f9808a46ca07bc1bf1b0a027c16340f389863e4a025c01b009503b62058e2881cb04ec08240dd89660e2a06dc41304fd033e1f88a80818f103c0dd40bb87e20522058c09f025101be1e0806e81371014285409780a6397204ac43714e502362728c3e8113007c79140798b4a1f3a036c2ab0576086a00fc01f08b1012e2168020804f03e44e74021824211c200fc01f1f4a008200fc4e5009617bc2f6840d004201c40e98027003e153c2d4837f238e159c7398dfb0b2d012e2f7801f1b7e01b4044809d009617b404483e7013a01b42f7801f019a01e2044c5a9004e10342a7801f00420fc403881d31cca3a1c25984b12162173a036c5ef081a008403881d3004e007c1f8854f0b5201b48e3402189ca0082025ce8f019a361c41d884721da023c5d581971b65008600f85ef0042012a03ccdbf07e2165c1878e8f10ae212441d808f175605cc188830710722114423818b1b52437c07f8d2301ca0a42010c02700420fc42a7806d8ace39cc2cb830f1bf1012e013801f0b5200841f885ef0a9e10342e784e51cca027406d4021856e10342d482bb222240fc2f78240803f007c7d285ed0a8201ec4d280270096008403680cf0bda01ec2a0801f081a095c044821100f20d3405d40898bda076472d8e631b52256c18d832521c6059c3aa89d480db012c01085ed00f6150400f806d012a2694013821100e210340468089218a395404d842b012e172c1878f54812f178c04b409b804e013c88d840d00e2074c2a785e301da025e013804f2236103403881d3019a02ec24a8159065e439c1994095881a012c0368021003e01c409f8027009e103403881d30b520efc86284630eba178435182f121c61a0a036c0270042007c027911b164a103404b821300d901e6013804f2236103403881d30426084404690c50302178c05d4021803e3e94013854f003e159c02780210162012c2f6854100f228b404a821103a2084c0e68a0307020ab41a4834f0b8e0cd42b3840d00e2074c02785a9077e395423190b10d06378421480f301ee0b3a04ac40d00f2025c1a6834b00960dac013801f009e01c41df80bb0129) (ReplayFast.packedGroup 6 0x104c11d91bb225e35fc0fe915703422b7414283711b5a151482d86032385052e0348d630a86403439e87350ee634e429c84670682162c0ca808f0a9a052a0cbc0690412065c2258382832f38cc0348209064202a427c808f00a600fc6b18c79232e468479b82290aa235fc88c821f1ef1059e0d08340825b001c6b18fdd18ad042600381091bbe007c0e48faa823b12b43ba41098032001c6ef801f02122ee41f884af1fd61f0c29c880882130ff48258e7b032a0d04034410380ee20c4120812d077215c408e40ff803e2eda00cc00709ca006407f8103003e377c6b1806900ee444455d803f072630046558f1504da34cc80683e92376059c8a6410380d21394003801901fe007c6ef84150476358c01f8393222235fc8ab81950342160c8e783e91ef23cdc39a8d390aa2023c6998eb315ba153207fcd630581006600c8007007e042455d80ff180601a4081819702d643cc6568fdd20f631645c987c2832f403439b87c320f632b2081c41322ae15c40818abb180600fc1f487390f4e0e642a8819713e6419462c4197807e0fa439a8d390e7a1dcc8798197011e31ec17583c4832f41241f44139828a0fa207fc03f07f60e1c7f587c30e6e1e9480680ff072d04266038ca6820706841a240198032001c0848ca704ae2aec57983fd209604e41fe803f08362ae480881970e5a1f0c2a8843303fe04940f287371cc62abc8068053020504e610e8c5882130fec003803f070e3fac3e190110e6e403407f83cb176500666b18007803204245bc800716fa0c845bd8139003e2e042d28fd5052104e600c810903720c845bd8b79000e04e45be41b9803204245bc800716fa0c845bd81b904ea0a461688b6e84eb042400c801f0eca2e020dcc01902120c845bd8b79000e2df45c182d10032042459d83fd05462dba084c0190212317a086c289039d04260dc8019021a09d41488c450212105400f809d09ca0c8458b8cdf14d6158c73982af08450a4600c81b9021a09d4084801f064232dc3dd8cde82130b4400f8109197a0864102846e82130b4470b873d0a4e43dc21183c707f204242dc413982724342086c019000e04341398ce4821b0064003832119ba43dc0dc4019854e2d7c03482a7000e2d9400c82d1003e2da43b28b588033139400382a716ca00640868b37013a103c8888290821b0fb41dd84471b9a29646a58b370f6241bc23581391df215146bf82b31f0a06b425a8f6b0be9006627282a7000e2d941fe82cd07763b642238dcd1a96005c00c803707ba06c4156802d0aca157c7cb852b05f61a840868994855b0ab45cd42cd854e1d145b542c5936e02ba160c01f19490a9e15382c109ca001c0dc8069058a09cc64242c5847635fc03b8321035e02742339139034237747bc84670cde377464182790bd21b5c1628af51d2e1cdc3e183b4858b14e42208f5b0cc50b0615381b9000e01a420a809d003e01dc1dd8d7705820b1465284b50bb63fe2162c01f0776428420a809d058a0fb42238dcd1a9612d42a88f851ff213dc2d0816b1b3e3a5a160c3bb20de11ac22d823b1afe065420a80771aee43dc00f81ad054a0b0465284471b9a3a146a581411d4e12942958cab011e30041fc875a85830b146e6855105810b1687b827319450abe01c80a31c7a1cdc34287c31e9e02120dcc2af03722eb2157c2a7000e01a4157801f1b9a15440dc8bb70583385c39e85271fda108a157c1b917650a9e13a8c07191109fe1f8840f013a12bc18a82c70b5614e42338db71fb60b1213cc539210909d60348275013a001c272840f222209e413f90f7052200e41f682af1d0a3b641dd8dcd088e04e402b87b120de3a9c2a28d7f1df211ac7c282a7056646e40d684a5220614ac2a19072855f0fec68e42919db20eec6e6844707ba1594591427f84f20b441488dcd0aa209fa148c7bb18b104e61dd813884f343dc68c842284eb001c13c827505220b0401c8321055d0b0625785391c6205ac5718e9684eb09e400384e505820b3452c827517bd0b36003827914b20b0427283cb04ea346a160c2c114b200e479f8be0858329643a28ca6855f3cfc5ee429186422f6c1e58d0684ff0ebc70b41b18cae06c213cc1c9084500b62af8565088e0fbc0168ff11f2d03ce22a8a82800f001c5ad806901e6001c62f40f3800e03cc0dd83bb04df1ec406885e31b7909960ee85e10cca43a20f8ceab0eb9077e0fc83b8837703441dd917a81f70fbc2d68ef306c503ce00380bf83722ea204ac3fd03bd001e03481f104de001c04a90f7017e023c5b3826d1d7502fe04a8077047634840d080bf16ce29545a340bf80ee08ec69081a1003e444405880bf07c203ca05fc4c3017e0f341d584a91c462e6205fd15916ba02fc5b4400783e209bc003809516d643dc261827f0986372c878915904ca2da2003c4e503e209bc04a800721ee02545b5915901f60fec7018b4681f701dc88883e1016203ce7c88e38800f2dac00380fb21ee03ca07dcb5d1b3a2d1a079cb6922b2130c0038193221a103c88883ef077641bc2318279073e11cc5044007a1ee0a445ae8b6702fe429c00387dc812b025407d80e301922dac5b48b3709860ff40798dcb0b4a02940478735095628d2079c3fd0eca29f45ac83e1168e17c40798e0282b741ec3e1873702b503ee0718b5d0ff22da2071c01f16d5)))) (q (q (q (ReplayFast.packedGroup 6 0x6540478e91095a2ff4286813b089e03946548097031e03d48c6406d800e3e940344061800e01a473e804900c22eca024c0a9000e0124158801500a201a41de8071081a39540d88e2d0b0201b403c80cd1eaa3a8c08b913f08c6299c24281dd0daa0db487440798152001c0248069019a01c41de8e7d1ba244340c9897e80db00540038049019a0d9a024c015003e001c0438049176e001c03483bd00e201e400a81b107fa01b4024801f010617c465985331c06107460087c307c20f6c0474083802a007c024800700d201b4261914d014a1cdc3e18fa520f632aa03cc00700d2005403684c30092007c62b8fa519560594248406d8092017e00a801f000e39f46524049800e021c034804900be01860ad8fa51769017e0248007010e0182024c007010e01a403883bd002a395401f8f5500be08441fe81b109ca01442d2801908c6012411c836b03e2154436c82f10b720d742938ac0807f001c034803f0b4a056c7ea826a80bf017c03480070ff2056c58840619cfa2eca02fc007002a01a41de80711caa021c01f82111eaa39f47d2910b08fe44340c985f100f627e201fc0071cfa1d94629401988d631040484015800e39f4034803f0562001c0288015022a02540664015807e005400c8cab18d232c40b28299208d016e4f98d1f217100fe0038087002a072400c805b194a2ecc6538f09007d016e00a8007010e006402f8257196232b4784852d00b5017e0038087002a072402f8061000e2fa421982b1077a01c40d88bb504ba146c0ba910f173a01b40474061800e3c24146806080db0dd422240618546315202fc007010e00540e48019176e32ac0b281ef0839016e2488c58807f0a8c62940198b6a17dc00c8ca7003200fc3a28bb28033005400c803f002a016c29687451769016e0038071077a120c2a880490d56098476f404980e20ef4577403f8b6a001c01bc0870bed00660ad8cac802b3e94003c015000e00fc5af4007807e0c845b0800707f200fc5b3800707fa00fc87b8b36800f01a405f8015000e006412485b5077610341d8804907da3b642238dcd1d0a352c00b803707ba39546bb8e0508d61604753852b1f0a15bc2528c2713d218240a0818b05be0992024c0490a5602fc20683bb076200fc1588f9305861b4c84a84671d8a03b400b8e770b020f5457c4049809200540038019007e088459b4049802a001c00c841d0f861cdc3b7824921a208a403c403f802a001c124832100b6012410384231aa635b478e83f5007e2f42024c05b002a001c00c80391c2e1cf439c87730e6201241038d6b0846354c0998d6d1c8e020c1658e1515222a3c19d800b00be01843c386f70f3207541b2405b802a001c19080190b6a01b402d80391c2e1ce439b8731040e35ac2118d530266391c05580831c2a2a54549805f06020b2c37b80e280b700540038249040e108c6b6805b1e39032e22383ed013a104c25785391f1a38c47fc868502d6168470c406d802a001c12480190b6a081c08480cb0776266427285f703ba086440d850100da053c37281bd1a96024c1bb8a2505ca0b744bc89b1139a26f42a98f5101d6205c4e38781089a0b6c54c89cf06021b0c2ef4109802a001c1248019077616d413785f681c7005400382070e5e1de4723824d038e094205fc0190b6a005408680068157054c211405b87ea00fe114805b137500660348019007e2da200cc03f01c600fc0558015000e0924065801f166e08c400c40ab807e2da400f8015000e042400f8015000e0a6c5c7403f815600fc00a80070492032c05f82d1023902fe00a8007015602fc01f8d5317be00e405187390e6e1cc43e1907b1c8e0a7c5f140bf807e2b64055803f0776005400382490432081c1a340ab807e005400380bf049203446de80ab021904761248207085d043612485f6821309240dd40bf802a001c124803f003e06ea04ac3bb20de118c7ae83ef00ee103c04e810d074500fe00a8007009200fc6a98bd6807f00540038049003e092406588d3003309144cd4015802a0064270803e802b005405f403f8032025400a8249210e2cda00ac03f002a16743908015049202548438f4b04ad02fe5b48095812a007c05f8b6a81cf169c08e40bf8536006204ac069002a012414d803f23560952024c0150492133200cc049002a001c00f8018809300540038f4b16d500663908b68802b001c00c8015210e31a481a8ba8802b005400c81d2802b001c00c801f0092042400a8a1f0aa200fc80884330d5a438c6d34049803e0064635801900920f2c5d4404980d2005400f84e50295005600c8015000e319401f8049003e31a40db8c6680931704084841918d6039c6334015803203440038c65002a421c05f4015957600fc00f8015025a14ac04a8c6b00d20a0403b91bf009104b655d8139025a025604a841915962ea43e087c500ba2e1476d412d807e31ac096806882732aec01f806918d62b2c1fd812d17520c3480684cf202104b6233858b027104261fd83f919cd00660848019000e1394096806902ce007c01f81451ba632b20a2c40f013a44441fd83f11fd605143e184a7011a05520b3c069003e052e888827e825b001c0968d6304e632aa0a2c387173e3faa096c1090032001c272812d00d20c8405484f9032e0e4c0a581b91ac630046588167011e051458d41b980ee) (ReplayFast.packedGroup 6 0x29439e873b0a4e1f841054019843a00242f880e5001a038c00f813302860824080400d803e04cc73e83ed088e3e34044868500722a9a004c21d00ba023c004817501c639f403f8088801301740d8811d001a023c2038008801b01740d880a903560474006821d01c639f4064801880bb007c099821d001a113c02a80a901b204d40718091011201740b58e27024a368202ec0a9043a003400f813300aa113c09a80e30122022401c811d0952101c41680a1032a1cf439a873b0a4e1f8402e815b0d1e02b422183bb041502b6054821d001a007c0998055089e04d407180910112047420384a90072088202ece9900ba0f543b884428123036409d8e2702d6113c4a985511cfa0f0409d805501b2050c083815b01d216f404c807b0be2033200cc40712f600640c4815b080e067441680c4803320b4048400d803e08740068101011204740998041170e023c00c816702f6038c1f6844722061a145534019823a040402080a9001a006407180c9003e04cc2548407108207b202ec01f02660e247494019823a0034044801f0266040402080a901421cd43d7805d080e34ec5c3808f0192087400c80ad0776110c8098389037d02b60ad844707da04046a5839f00da3cbc13d89b08033061c098400d8202047400681b11d22023a006c101043a39f4071817b003e04cc020811d07820144757873d0e6a1cec29387e119d203941168443001a07840ad400d838611ac10e83c1029e1d0473e80e30952007c099840709ca052c02885a502a207b44148015001a08a400c836f015a0bbc36a81d2845b047400f81330952101c110c38903d9087e2199032843b045400f91d6830b007c09941359eae04d40c242198e4204ca0f5c2d703d508262d2829c83eb1a3c0538e190e760f343f081f483f731140fd861a8407169434487e283fb382c70b41ef9d263ada03fc08f007204740ce8407170e09a40ad8101146201fc22a8205024a4164036409f813e12d416341e784be0b1a0f2c779049907662ad8d3c83ab0f5c2d885af08ae0e9a0e9c19506b9000620482331bae001400082c48393059c05341c78ab600f410291328207103c0814149a22205220b9c1731cc106f6200911e81e70fb4079402f897a425a014c029005d06ee2298a5a83730fbc21041b780ae092a046c5cb011906c6134811c835f469c08a41a386aa0832025c2b90b0e40ba01fc03f0a41001e003804a832f001c20f4191800e0fda0bcc00713a5059e003911c82cb001c88a415b800e31ca0acc007193d055e0038b2e82ab001c596414d800e2caa0a5c00715c1051e0038536828b001c6804139800e344a099c007193904b60038ce08247001c671411d800e326a08bc00719d904560038c80821b001c60e4109800e307a080c00717f503fe0038cf481eb001c68a40ed800e343a075c0071a2d03960038ca081c7001c64c40d3800e310a062c00716a502fe0038d028173001c67f40ab800e305a04dc0071999025e0038cda812b001c6824091800e2e52044c00716c5020e0038cd080f3001c65c406d800e3142034c007199d01860038c0880bf001c6694049800e2ec201fc2470a3d00566318007802a0124003803f003e01a47d583f91f4a32b2024c061002b0a6c0038015010e00fc00f8049070e01140348fa5077e1ec402f82670aa22c94062808900f2319a02fc00700920054043837d189101260038015010e017a00ac3fb1f5601b402483fd007e007c00a8fab1911018601f801f00c1012601f801f015201240038069077e03340484049807e020c003821100d20efc0248045003e099c2a88ecd03b217cc2b88da914550126003806907fa00fc00a82331f4a0efc6428049191617cc00a819118bd024611982451355020e0488aeb0105024601f801f18b2020c02283fd002a001c8088101086605ac0488a17156235a45f84091807e007c62c810102d601141338551000e4714625817902e609f45f8408387fa00fc00f801519120a8c6264079a2e6319201fc0070cb600fa024c09b000d00fe01f8015190d00fe3908015009201e40038083009e00540348fa5190a0fe401f806d00d60efc20783b308d6116c19081af056206a434c815901ae056c0ca808f190612b4748850d17ee322c0918c6f034634dc46183ce8107012400a8007189a3fbc39e87250ed21df42938069077e00fc036806b081e35dc2bc8d330b7e35bc10181e702ae094203cc29b191101b600a8bac809300540038049010e317a024c015175a00fe27083fd230a017c81a800700920844034801500da00fc0308c8522162fdc02083310459018600a8c88807f174401f404987fa4614024805f802a317a024c3fd230a01b400a8049008632141988697191617c46444049802a313201fc0150e8a322200ac069002a012400383bd214201ac0d8805f0986007c036803f056232ac1fc816520f602e470187c318ae300439b90dd1d7631e41c8808e809300fc02480ff0029017e02f803f800e0ac400a805100d20ef40388e550362116c030806d007e01e40f1808304ee065423591370351020e04e8071077a06c472a805118ee11ac0d4869901ae065404784ab029a203c0698bff006a0a2c0a34079802a001c030806d00d200fc1588e7d081a38b42c08071077a395422d81b100a2328c235846303521a640ac80d7069a)) (q (ReplayFast.packedGroup 6 0x12407184e501ce040401881590b46024420783bb02220d143b690c708d6067c03691d300ae386c0ed40e78092021c04483e101bf14ec03640dd8be617c40ad81330092021c044803901c6429c0ac40db881e0242038c68d080a01c472840a580721362012c049082602941f9818d0326068425d84dd237e384c18f8017004a075a03fc07f0091027604e804881a70fbc2b48efb1de6173a066c1a10fce34a410640c98d92291205ac22f016901be0248413088601dc7d2846721ee02241dc81150ae201bc062cfdd00d901be2098077077201bc55d810080df056406d805b00de023a000c10f000102d614a81e4815716948c8404ba222157c6b8804b0b0e183c6bf82b3037206b2054c041186502960d39112805b111c016839e812713b403181548103007c048406f8226056a030c413009100660ac801500da006408e405d881e4444532404580c204bc084404380ee077a01bc3ff202500ce0dd83ed0b5e027a014c2bb052500862278002803702740bb400f8602034c10d8222800f089411780fe800300040cc4003800e01240148049010e000c00a4005a3423dc40b9400382b20014072822f0b4e001400180070092021c08a865907e20a540828807032e175c35c8f8d0239001600380490042000c092800700920084001853f07e23f6c6d3833f01ba05ac002805d02b1001600184b107ca001c02482fd000a056c08a8159011e04741c3822f080a039a002d1c72162195c15e82b70ca605340d68a208007000c00380e3000a06d40078f07104203fa007c2d302ca00c4896815a800b0124043801480070124043801501c6001c001815b02b200dc0028115008a003c39a8d5d0239003e05380a500610016003804903423e9485b84bb0062064414a873d0e72201c3b9874b1ff60ba40b48005037a045a002cd510366003c0028fa5003606f404d401b803600cc21a80f11d5100de0ac800701c60b4c01b8115023a011407e403785a6001c7d28115011e110c0228080806706f4055400382b200cc00180e280670c040718049010e01ac019811d0826068416484bb041a0d441218d2901ee39040f987e70a5201bc246847b032604ac3db4033822a0e1c07c4029803e008632c8114800f0f04003805107420f5c1ea83a5009200dc20a80430042131c043806b013a07740a580a9006634842f58127016a24846068d910566031401484850e123b5c04940c58a7a11fc3868093823206b434180928053126c214880d005100ce263806b047e08f489f8032815301ac19e87010e0a17842f3913f072a1292049c02f1d55001e01b8043004239f4028909f077a0f541eb8007074900c60bd8100800f15ac0249111077a00c42638051010e01ac0d48463054a44dc06b834d06b60d4c755868303ba1c240a4870d031e0dec14b8006806f010c77d8037009101e614a80a8808701444a983c114f201b42a88049010e010c051873d0a4e085448c812c80df0f541e88df11325008601082b905520124043806b026e085c60640218092021c77d85f7009200840d2806f078204dc23484a080df0aa403784691fbe2062010c13700420aa4028804900d602744a983c100de303440c81cd02421c4c24e4021818a0f5402484c7013a0af415a82a900a2254c1e0813700f2024c250902b039a0082062c0511d9502be0b681008093000402440a9900e06f204cc3e50b5616b42e1919e812f0af4155814102bd01e606f846480cb0d547ff400980da110c00a8d5502290006064810100120004044404d8816136a000c001018a38dc03686b70baa0452004c00902b203a4032804d04220324885810080cb110c032809700f210240648101011e04ec119912502b6059478080ae812f0134108814f2216025c25584430ac23c0a04bc0e300f339f40d740719f3a050a026c09900e2013405480cd092e0e4c10e809700ca01e204bc09b017e2b4c04b40798726087403c84ff1e7a017a03cc12315ae01e2038c0a9020e01c41df8eef013302640264107809a041c8d38f330261041e0268393043a31ac8d3804c8133469c1c9821d0269013608a80a9019a0324080813b009a08ac7718a870782113c1ec8023013207ac083414f819204020a1c4a9050d04d60648c028263002464a40bb81763cd2092c4b51b4d032600480c902b103a6109806c819306bc064800101d2057404440e9818a0324044806d1cfa42fc07140c981921d0c39b8eaf01c603243a1876f000200242238efb02b23ae403640c9801238ec0ac40c580120562060c3bb088500060008132815b10fc2db4001801200040ac40a58e3601b2048c15900c6110a040c4ab014e1cfc21d407f8826030202ecf0700d9000e0ac8003011d00f604e81f68033101475e400b840e002c00285d2801708bc103824d0ba61dec0058dfc800708bc73680032341004e100803d0e621d9c0e28080801b00e420284a91e56028c0098f0480130024006801514be0222004c0091f4a110c006801f026639e400a400d8032038c00f8133001a022401c805c801b003404780090032038c2558175003e3e942218389080607bc0994019843a00242088e7d0a7212bc52c8089088600e41d680a2801b08740048019011200e400680e3003e04cc02ec5f10406039200cc21d00120034071801f026601441e085f101ca1a2400c815b02fe) (ReplayFast.packedGroup 6 0x1e400a4005800a01fa021c0050086012200cc0050031006e00d804880130014004408180920274081407b800a07e40244077a2ae012203ac005032d01ce0f4804880e343dc024406f901a0122035c7b10091019e02480050c310196288804880c700148bd804880bb001480f804880b7027475a40559b7a0122026c8310091012e00280d0807b030c0244037800a077201ac0050bed00560028014806700141bf402f80d60122015c09d0069008e0d08048803b103c024401780ee0122002c049002e023c00280910886007c00e8389023a12b41ff80490266021c0fe8088800b0124002811d21ee008a002c0050266007c01581150092021c0448387003e056400b808f0072169c7ee8d4f00da1cd43d180a10686409c0b580af02f2154456f40058092021c0448e170092027439d87e10e6a34e439e87730ed2021c0448f6f022a0eec3d88077081e005c047803903b20014036815b00ae352c071817519d203942f890c700b6073a015c049013a0eec3d880170222118c87b840f012613941f780fb1e4e012c6e681e721c5009e2ae806c8047045410c8049013a17cc00e841301220ea41a2806f034e038c1f884af062609e200ec01f0266012400e8087011200e47b780cb0229007602481850be2021c0448039002e023c07280e302ea02aa00bc023002e007c01e4017809202440118115010600dc0728017004e007200bc049068a012404e8097096a103c1f88093002e056c01b81a1033e28e407b8095011a28dc6d487fa804f012400b815b02ca06840ca80870112009c015807101c500ae02481a10239009e07680f50d1a42a2011c049002e00dc272802307da009c015802f188a29ac2b180e7082a027c2d886bd009a00cc0ab404d809202741f68415013e16c425a81b703f611ec04240338092008c1f680270056005c1e980e7082a027c2d0815b02660a84080402f809a0122015c0490102009e04e8049004612d400b815b09ca021c0448e85004e017477d810100da00e410281b504f607043b4873d0391009e013802300920fb4207809f0776176c3d84027804612d40134023806e139400b8023003e024c017854100560fbc0ad816500661dc40c989f8806701240408022805f027402483ef0826068425d80ad041a0b1c1aa80cd1bea03ea015c0490a5601ec3f381a10345008e0248017006e008c29580cd00f5008e024801702b6021c044813302ca038c01c81f4803b0d1402440178046005c0c38049013a12d400f841509ca021c044814b0266020c06f8115188a06dc0198ff91a1638c423d802e802f008c00f8037002e03940718101041204ca00bc049004608ec00f803709ca42dc2a0807b003a005c03a8073005602cc02490b706ea067c370818301b204f473a86010ca2055c0e889da8057060c06c8e9902c24104177813d057d00760248375216e00ac011823b003e00dc27280d70dc20074014c219022900760248183082a02c402a844f0a961c6c00e85eb00520a3c2a381d480570124011823b003e00dc043808900ee0b240158063007205ac050873b0fc204cc072811d19d2038a031c023003e00f40248023047601dc6bf84e5082a444407880d7077604440c0846306e2018c8e98057050a0cb417981f080c7012400f804d810e022406f813280570124011818700ce12d4888801f09ca013406385810d4a009427b83ed00790096024848715a9008e012802301ce12d401e8027809202742078ed91b9a3fe402b85b2804701240118093004a061c0158037147212d427283f115da1ae41c282ed0506121c244844920de3cd4031809f016e009a011c04901b6012401281870d8a008c05e825b0185013625a81871c622bb401ec083022900ae02480370826068429c80651c85009602484e5009a026c20981a10976024c012820f04a6008c00b807302d20bbc01e4025809212ec0d08037004a0d5407481690046022c1648227050a08d43058358804b012404990b709760684209803709ca1f9c29480a5143211f40628163005600948c0825b169d031602481a100460b2412d90ac814b012411b836b05de0d7204dc0370a8201ec04d80e701c6012401b80e5023a056425486c9080a25741a281950b4e143a04dc049006e1b8c51c8d7f012101360718049006e026c0d084bb014a08dc11a80e700ee01343af8abe814b012425d81a1082600dc6bf82c900c6008c0b4816300560d5419187fb0fce11f4294409b823a12a4073809b009200dc03d9111081e13940438089018a04541dd811107de3d7c2318031051203ec7e080a4813700dc2fa4063809200dc03180ea812f00dc0724095809209641318dbc8127024c024406380c6025201bc04901ba14fc04380ff022a111c0798097009203fc08a80dd01f21aa434e84e5006e0eec0338dcd1f6a1ec201bc0490122012404e8087011200e406e84b501fe045429f8e3102d6111c07c86a90d0a17cc2728415101a3fe42d08d0b01c2116c053873d0e6a149c3d78037028a072c0e38057013500de34280371b1a04e207cc0dd096a03e408a80ff8be6020e02480870106022207cc44707da3daa078c04905520ad40cd8b4e81bb01242f980dd010e022408a80839ede04ca02fc08315d2017a062c049010e031404440e98092066c89540e78122012206ec5f30be2037402481330126))) (q (q (ReplayFast.packedGroup 5 0x1b402b80790182078a002c159000e00340714001800e002401080130076056c071817d00ea000c1b0811d0a7a004402581931d5e00144c387350e72023c0a38d390e9612ac06a817102de1fb41818763000203ba008c00701c6056c00f806f026600a40478071009a0042010c15b004204cc0148023800e0144071868f002605f4757873d0e76149c3f0805f0415008600380e30026008c010805f0035008e00380e30026014402780270229008600380e300263abc39e87730006064c00f815b004204541c38007002601040ac80e300ca46cc7fd811d05d2008a013c0271d51008600983ef021629e41d1806d08661544023401b9576045200cc043001a0082007c00701c500263728036800f001c004804b00f2003c2214007822a001c10c400f80aa0eec6e68acf00d50026009804101461cf429380070266169410c811500a20fb42dc855100be0e8a003c0070a7e00da003c14b007e12d42da80190072002400d815b005a00cc003800e8067002401b821f067d00b6223833f006d006e00a8019007e12c425984e500ba007c1bc804500121ae42798433184e00fc08a84b502da1d32004c019000600fc25a84b10966139402e801b003e05ac0168115201a1ce4398803306f2012c02c8081001100ce01f800323a100b601f84e309ca294a00cc003007e12d425884b3094e139402e803303160de400c811500be00b200cc01b003e0e1c00c40338066004c00d811d003e056425a808f184e04541c385a7061500ce00d801f0d5a1b74019403f8092369c01b40338d72007c072803f00ea00cc06481588093111c2198037019e05ac3a68114803713941f8801b095e14e4024805c80cb00540ac815b011e02a4009403f803e1ab41f884e50296047400d84af007e118405d405980fa0162025c07d0095017e1e0808880a30144044404f809e0222017c02f011101160018044805b0fbc016405d87ae026202dc3df01a500fe030803e80a735ac00a4007800e005200ec01d08ed01360a98014809301846c1402380463ffa021c0030219008600181088027000c080400b9ada0052001c00304320454010807f0006086408a804b00aa00d42f183bb00d5000e00a80490886000c00f800b221607fc05a81588017005c00e8053003e012c026806500f6017403b915f00b5000e00581150106007c02484430006004c7ee80688007002c08a80890006009c1cd4013803a0e1c03e804b20a2010c39a873908ce017c01380128017007c0248f631eba022400580be8107005403f844b00060224025919500a901fe22180498092022403cc4250029012602480210229012610c801f02b2) (ReplayFast.packedGroup 3 0x540148133002604740118eaf02b6017c39a8009027e450c221400d8776018a005c015017e003405c400186be000400a8021006a00260048007004204cc00b811d01c6004c00881151d5e1cd469c80730e7a1dcc072800300de019c114800b005e01447d481b30056046c7ef4017800e002407180131d5e1cf42938735004204cc008811501ca00d408f806d00ae16946a48d8d21ea15442218017077601ac1d285e1003a00948b540218012001c00881150296039400980e3003e1abc0ac8eaf00b61cf4138806c8023001c0098abb01c5001607e811c800300540ad80210002001400f81330052001c00980e30252)) (q (ReplayFast.packedGroup 2 0x104053873d0e6a1df469c8073007a08a412740098002014a002c009003e003c00a800b00260564757873d0ee6001408a805f0216436c03640058006002400f800f0026056402080310009002e025800f0022002400f8079001a002a008c009003e003c00a80190036003a004c00100a600d401b84e5001e) (ReplayFast.packedGroup 0 0x38001000a018400a8003001200bc07180130062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25998 : (runProg 6 (evenMask 217) (s25998,get4 s25998 0) p25998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h36 h38 h52 h56 h70 h80 h85 h86 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s25998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z5127,Z1001,Z1001⟩,⟨(R u37 Z1970 37),(R (R Z7199 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z4144,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1331,Z5990,Z1331,Z1331⟩,⟨(R u108 Z2257 108),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z506,Z4484,Z506,Z506⟩,⟨Z1500,Z6356,Z1500,Z1500⟩,⟨Z2389,(R Z7773 u104 104),Z2389,Z2389⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z694 u16 16),(R Z4755 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1657 u80 80),Z6826,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2632,Z3564⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5214 u22 22) u86 86),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),(R Z7271 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4232,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z6194,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3192⟩,⟨⟨(R u91 Z558 91),Z4550,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,(R Z6538 u104 104),Z1533,Z1533⟩,Z2430,Z3322⟩,⟨⟨Z765,(R (R (R Z4802 u8 8) u22 22) u86 86),Z765,Z765⟩,⟨Z1760,(R (R Z7053 u16 16) u80 80),Z1760,Z1760⟩,Z2700,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3991 u8 8) u22 22) u86 86),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1195 u85 85),(R (R Z5461 u22 22) u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2147 108),Z7353,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z350,(R (R Z4320 u22 22) u86 86),Z350,Z350⟩,⟨Z1394,Z6273,Z1394,Z1394⟩,⟨Z2325,Z7516,Z2325,Z2325⟩,Z3208⟩,⟨⟨(R Z612 u80 80),Z4620,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1566 27),Z6739,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2485 u80 80) u104 104),Z3382⟩,⟨⟨(R Z904 u22 22),(R Z4856 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u108 Z1859 108),Z7090,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u120 Z2780 120),Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u120 Z1246 120),(R Z5665 u36 36),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u108 Z2197 108),(R (R Z7425 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,(R Z7664 u104 104),Z2362,Z2362⟩,Z3260⟩,⟨⟨Z665,Z4676,Z665,Z665⟩,⟨Z1608,(R (R Z6784 u16 16) u80 80),Z1608,Z1608⟩,Z2574,Z3456⟩,⟨⟨(R Z935 u86 86),(R Z4902 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1898 101),Z7161,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2837 120),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R Z5150 u36 36),Z1016,Z1016⟩,⟨(R u37 Z1974 37),(R Z7207 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z184,Z4164,Z184,Z184⟩,⟨Z1347,(R (R Z6110 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u108 Z2261 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3172⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨Z1506,(R Z6372 u104 104),Z1506,Z1506⟩,⟨Z2401,Z7789,Z2401,Z2401⟩,(R u120 Z3301 120)⟩,⟨⟨Z716,(R Z4762 u8 8),Z716,Z716⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6834,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2644 u116 116),Z3574⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1148,Z1148⟩,⟨(R u121 Z2100 121),(R (R Z7295 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u91 Z1381 91),(R Z6202 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R Z7478 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3196⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4564 u36 36),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1542,(R Z6608 u104 104),Z1542,Z1542⟩,Z2434,Z3339⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4811 u8 8) u22 22) u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R (R Z7070 u16 16) u80 80),Z1765,Z1765⟩,(R u101 Z2729 101),Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,(R (R (R Z5472 u22 22) u36 36) u86 86),Z1201,Z1201⟩,⟨(R u108 Z2155 108),(R (R Z7399 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z4332 u22 22) u36 36) u86 86),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1399 27),(R (R Z6302 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2336,Z7526,Z2336,Z2336⟩,Z3219⟩,⟨⟨Z628,Z4640,Z628,Z628⟩,⟨(R u91 Z1580 91),Z6750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2525 121),Z3390⟩,⟨⟨(R Z909 u22 22),(R (R Z4861 u8 8) u36 36),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1882 37),Z7116,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u120 Z2791 120),Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5776 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),(R (R Z7431 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3105⟩,⟨⟨Z472,Z4428,Z472,Z472⟩,⟨Z1447,(R (R Z6329 u16 16) u80 80),Z1447,Z1447⟩,⟨Z2368,Z7688,Z2368,Z2368⟩,Z3267⟩,⟨⟨Z670,Z4700,Z670,Z670⟩,⟨(R Z1632 u16 16),(R (R Z6790 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2586,Z3495⟩,⟨⟨(R u27 Z954 27),Z5081,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z7177,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2843,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5175,Z1027,Z1027⟩,⟨(R u101 Z1998 101),Z7251,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z188,Z4188,Z188,Z188⟩,⟨Z1353,Z6131,Z1353,Z1353⟩,⟨(R u108 Z2265 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3179⟩,⟨⟨(R u27 Z522 27),Z4526,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,Z6394,Z1513,Z1513⟩,⟨Z2411,(R Z7807 u104 104),Z2411,Z2411⟩,Z3306⟩,⟨⟨(R Z722 u70 70),(R Z4776 u8 8),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6851,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u52 Z2651 52),Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R (R Z5431 u22 22) u86 86),Z1158,Z1158⟩,⟨Z2112,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2112,Z2112⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4276 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z6233 u16 16) u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R (R Z7486 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3200⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4584 u36 36),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1549,Z6653,Z1549,Z1549⟩,Z2443,Z3353⟩,⟨⟨(R Z775 u80 80),(R (R Z4828 u8 8) u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1812,(R (R (R Z7074 u16 16) u80 80) u104 104),Z1812,Z1812⟩,(R u101 Z2740 101),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z5487 u22 22) u86 86),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2159 108),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R (R Z4348 u22 22) u86 86),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1403 27),(R (R Z6308 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R Z7541 u104 104),Z2345,Z2345⟩,Z3240⟩,⟨⟨(R Z643 u5 5),Z4656,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1590 91),Z6765,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2541,Z3433⟩,⟨⟨Z924,(R (R Z4867 u8 8) u36 36),Z924,Z924⟩,⟨(R u101 Z1889 101),Z7128,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2806,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5960,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,(R (R Z7435 u16 16) u80 80),Z2222,Z2222⟩,(R u121 Z3132 121)⟩,⟨⟨Z484,Z4448,Z484,Z484⟩,⟨Z1477,(R (R Z6340 u16 16) u80 80),Z1477,Z1477⟩,⟨Z2377,Z7739,Z2377,Z2377⟩,Z3274⟩,⟨⟨Z678,Z4724,Z678,Z678⟩,⟨Z1643,Z6796,Z1643,Z1643⟩,(R Z2590 u116 116),Z3521⟩,⟨⟨(R u91 Z971 91),(R (R Z5089 u22 22) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1939 101),(R (R Z7188 u16 16) u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u120 Z2894 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u116 116),Z5180,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7263,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121)⟩,⟨⟨Z192,Z4212,Z192,Z192⟩,⟨Z1357,Z6169,Z1357,Z1357⟩,⟨(R u108 Z2269 108),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3184⟩,⟨⟨(R u91 Z550 91),Z4542,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1525 u22 22),(R Z6461 u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2420,Z7835,Z2420,Z2420⟩,Z3313⟩,⟨⟨(R Z749 u16 16),(R (R Z4789 u8 8) u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6875,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R u52 Z2669 52) u56 56),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3978 u8 8),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1183,(R (R Z5443 u22 22) u86 86),Z1183,Z1183⟩,⟨(R Z2140 u44 44),(R (R Z7305 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z346,Z4296,Z346,Z346⟩,⟨(R u91 Z1390 91),Z6245,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R Z7504 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3204⟩,⟨⟨Z605,Z4600,Z605,Z605⟩,⟨(R u27 Z1554 27),Z6734,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u108 Z2462 108),Z3375⟩,⟨⟨(R u65 Z866 65),(R (R Z4839 u8 8) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,(R (R Z7080 u16 16) u80 80),Z1817,Z1817⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3665⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4044 u8 8),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u120 Z1236 120),(R (R Z5501 u22 22) u86 86),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2168,(R (R Z7409 u16 16) u80 80),Z2168,Z2168⟩,Z3052⟩,⟨⟨(R u65 Z437 65),(R (R Z4368 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1423 91),(R (R Z6314 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),Z7650,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3252⟩,⟨⟨Z648,Z4668,Z648,Z648⟩,⟨(R u91 Z1597 91),(R (R Z6779 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2553 52),Z3441⟩,⟨⟨(R Z931 u86 86),(R Z4886 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1893 101),Z7135,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2831 u56 56),Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5970 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u108 Z2253 108),(R (R Z7441 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z495,Z4468,Z495,Z495⟩,⟨(R Z1495 u85 85),(R (R Z6345 u16 16) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2381,Z7756,Z2381,Z2381⟩,Z3283⟩,⟨⟨(R u6 Z688 6),(R (R Z4741 u8 8) u36 36),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1653 u80 80),Z6819,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2594,Z3546⟩,⟨⟨(R u91 Z980 91),(R (R Z5095 u22 22) u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R Z7193 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u120 (R (R Z2910 u104 104) u116 116) 120),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z1002 52),Z5136,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1971 37),(R (R Z7200 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4148,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1332,Z6022,Z1332,Z1332⟩,⟨(R u108 Z2258 108),(R (R Z7447 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3155⟩,⟨⟨Z507,Z4488,Z507,Z507⟩,⟨Z1501,Z6360,Z1501,Z1501⟩,⟨Z2392,(R Z7774 u104 104),Z2392,Z2392⟩,Z3297⟩,⟨⟨Z703,(R Z4756 u8 8),Z703,Z703⟩,⟨(R Z1658 u80 80),Z6827,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2639,Z3569⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5215 u22 22) u86 86),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2076 57),Z7278,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4236,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1378 91),Z6196,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),(R (R Z7474 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3193⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨Z1536,Z6562,Z1536,Z1536⟩,Z2431,Z3323⟩,⟨⟨Z766,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u86 86),Z766,Z766⟩,⟨Z1761,Z7054,Z1761,Z1761⟩,(R u37 Z2703 37),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3992 u8 8) u22 22) u86 86),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1196 u85 85),(R (R Z5462 u22 22) u86 86),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2148,(R Z7354 u104 104),Z2148,Z2148⟩,(R u121 Z2981 121)⟩,⟨⟨Z352,(R (R Z4323 u22 22) u86 86),Z352,Z352⟩,⟨(R u27 Z1395 27),(R (R Z6294 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7522,Z2329,Z2329⟩,Z3209⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨(R u27 Z1570 27),Z6743,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2490 57),Z3384⟩,⟨⟨(R Z905 u22 22),(R Z4857 u8 8),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7092,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u120 Z2781 120),Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u120 Z1247 120),(R Z5712 u36 36),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u108 Z2198 108),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z455,Z4416,Z455,Z455⟩,⟨(R u91 Z1428 91),(R (R Z6325 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,(R Z7665 u104 104),Z2365,Z2365⟩,Z3262⟩,⟨⟨Z666,Z4684,Z666,Z666⟩,⟨Z1621,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1621,Z1621⟩,Z2577,Z3460⟩,⟨⟨Z936,(R Z4903 u8 8),Z936,Z936⟩,⟨(R u101 Z1899 101),Z7164,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2839 120),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5151 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z7238,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z185,Z4172,Z185,Z185⟩,⟨Z1350,(R (R Z6112 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u108 Z2262 108),(R (R Z7452 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3173⟩,⟨⟨Z511,(R Z4516 u36 36),Z511,Z511⟩,⟨Z1507,Z6380,Z1507,Z1507⟩,⟨Z2403,Z7794,Z2403,Z2403⟩,Z3303⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4765 u8 8),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6840 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2645 u116 116),Z3578⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1150 21),(R Z5376 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2102 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z317,(R (R Z4256 u22 22) u86 86),Z317,Z317⟩,⟨(R u91 Z1382 91),Z6213,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z7480 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4568 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1545,(R Z6612 u104 104),Z1545,Z1545⟩,Z2435,Z3341⟩,⟨⟨(R Z772 u80 80),(R (R Z4816 u8 8) u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1786 u36 36),(R (R Z7071 u16 16) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u101 Z2732 101),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u8 8) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R (R Z5476 u22 22) u86 86),Z1206,Z1206⟩,⟨(R u108 Z2156 108),(R (R Z7400 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R (R Z4336 u22 22) u86 86),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1400 27),(R (R Z6303 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2339,Z7529,Z2339,Z2339⟩,Z3232⟩,⟨⟨(R Z639 u5 5),Z4644,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1584 91),Z6759,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2529 121),Z3415⟩,⟨⟨Z911,(R (R Z4863 u8 8) u36 36),Z911,Z911⟩,⟨(R u37 Z1883 37),Z7118,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u120 Z2793 120),Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5780 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2205 108),(R (R Z7432 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z475,(R Z4432 u36 36),Z475,Z475⟩,⟨(R u21 Z1455 21),(R (R Z6330 u16 16) u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,Z7691,Z2371,Z2371⟩,Z3268⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1634,(R (R Z6791 u16 16) u80 80),Z1634,Z1634⟩,Z2587,Z3496⟩,⟨⟨(R u91 Z964 91),Z5082,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1904 101),Z7178,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2858,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1029,Z5176,Z1029,Z1029⟩,⟨(R u101 Z1999 101),Z7255,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z189,Z4192,Z189,Z189⟩,⟨Z1354,Z6133,Z1354,Z1354⟩,⟨(R u108 Z2266 108),(R (R Z7458 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3180⟩,⟨⟨(R u27 Z531 27),Z4528,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1516,Z6396,Z1516,Z1516⟩,⟨Z2414,(R Z7809 u104 104),Z2414,Z2414⟩,(R u120 Z3307 120)⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4777 u8 8),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1712,Z6855,Z1712,Z1712⟩,(R u52 Z2656 52),Z3602⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1164 21),(R (R Z5432 u22 22) u86 86),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,(R (R Z7301 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨Z331,Z4280,Z331,Z331⟩,⟨(R u91 Z1387 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),(R (R Z7487 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3201⟩,⟨⟨Z593,(R Z4588 u36 36),Z593,Z593⟩,⟨(R Z1550 u86 86),Z6655,(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2449,Z3359⟩,⟨⟨Z830,(R Z4831 u8 8),Z830,Z830⟩,⟨Z1813,(R (R Z7076 u16 16) u80 80),Z1813,Z1813⟩,(R Z2748 u85 85),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4024 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1233,(R (R Z5489 u22 22) u86 86),Z1233,Z1233⟩,⟨Z2160,(R (R Z7405 u16 16) u80 80),Z2160,Z2160⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z406,(R (R Z4352 u22 22) u86 86),Z406,Z406⟩,⟨(R u27 Z1404 27),(R (R Z6310 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R Z7544 u104 104),Z2348,Z2348⟩,Z3245⟩,⟨⟨(R Z644 u5 5),Z4662,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1591 91),(R Z6771 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2544 52),Z3434⟩,⟨⟨Z925,(R Z4876 u8 8),Z925,Z925⟩,⟨(R u101 Z1890 101),Z7131,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2827 u56 56),Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5962,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1483,(R (R Z6341 u16 16) u80 80),Z1483,Z1483⟩,⟨Z2378,(R Z7742 u104 104),Z2378,Z2378⟩,Z3276⟩,⟨⟨(R u6 Z679 6),Z4726,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1645,Z6801,Z1645,Z1645⟩,(R Z2591 u116 116),Z3524⟩,⟨⟨(R u91 Z973 91),(R (R Z5090 u22 22) u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z7190 u16 16) u80 80),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u120 Z2900 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u116 116),Z5184,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z7266 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2945 121)⟩,⟨⟨Z193,Z4220,Z193,Z193⟩,⟨Z1358,(R (R Z6173 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u108 Z2270 108),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3186⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1527,Z6469,Z1527,Z1527⟩,⟨Z2421,Z7840,Z2421,Z2421⟩,Z3317⟩,⟨⟨Z761,(R (R (R Z4799 u8 8) u22 22) u86 86),Z761,Z761⟩,⟨(R Z1737 u38 38),Z6881,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,(R (R Z5452 u22 22) u86 86),Z1184,Z1184⟩,⟨(R Z2141 u44 44),(R (R Z7306 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z347,Z4304,Z347,Z347⟩,⟨(R u91 Z1391 91),Z6249,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z7507,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3205⟩,⟨⟨(R u108 Z606 108),Z4604,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1558 27),Z6736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2464,Z3376⟩,⟨⟨(R Z878 u85 85),(R Z4847 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1846 108),(R (R Z7081 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3666⟩⟩,⟨⟨⟨Z88,(R Z4046 u8 8),Z88,Z88⟩,⟨(R u120 Z1237 120),(R (R Z5506 u22 22) u86 86),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2170,(R (R Z7410 u16 16) u80 80),Z2170,Z2170⟩,(R u52 Z3063 52)⟩,⟨⟨(R u65 Z441 65),Z4380,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1424 91),(R (R Z6316 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R Z7652 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3257⟩,⟨⟨Z654,Z4670,Z654,Z654⟩,⟨(R u91 Z1598 91),(R (R Z6781 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2554 52),Z3443⟩,⟨⟨(R Z932 u86 86),(R Z4887 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1894 101),Z7139,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u120 Z2833 120),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4131 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1324,(R (R Z5971 u16 16) u80 80),Z1324,Z1324⟩,⟨(R u108 Z2254 108),(R (R Z7442 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z497,Z4472,Z497,Z497⟩,⟨Z1496,(R (R Z6346 u16 16) u80 80),Z1496,Z1496⟩,⟨Z2382,Z7758,Z2382,Z2382⟩,Z3291⟩,⟨⟨(R u6 Z689 6),(R Z4751 u8 8),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1654,Z6820,Z1654,Z1654⟩,(R u52 Z2598 52),Z3547⟩,⟨⟨(R u91 Z982 91),Z5115,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u120 (R (R Z2911 u104 104) u116 116) 120),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1005 52),Z5141,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1972 37),Z7204,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4156,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1344,Z6028,Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R (R Z7448 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3158⟩,⟨⟨Z508,Z4504,Z508,Z508⟩,⟨Z1503,Z6362,Z1503,Z1503⟩,⟨Z2394,(R Z7775 u104 104),Z2394,Z2394⟩,(R u120 Z3298 120)⟩,⟨⟨Z704,(R Z4757 u8 8),Z704,Z704⟩,⟨Z1659,Z6829,Z1659,Z1659⟩,(R Z2641 u116 116),Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z5221 u22 22) u86 86),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),Z7282,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4244,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1379 91),Z6197,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),(R (R Z7476 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3194⟩,⟨⟨Z565,(R Z4556 u36 36),Z565,Z565⟩,⟨Z1538,(R Z6569 u104 104),Z1538,Z1538⟩,Z2432,Z3326⟩,⟨⟨Z768,(R (R (R Z4806 u8 8) u22 22) u86 86),Z768,Z768⟩,⟨Z1762,Z7059,Z1762,Z1762⟩,(R u37 (R u21 Z2710 21) 37),Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3998 u8 8),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1197 u85 85),(R (R Z5463 u22 22) u86 86),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2152,Z7368,Z2152,Z2152⟩,(R u121 Z2982 121)⟩,⟨⟨Z385,(R (R Z4324 u22 22) u86 86),Z385,Z385⟩,⟨(R u27 Z1397 27),(R (R Z6296 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2332,(R Z7523 u104 104),Z2332,Z2332⟩,Z3210⟩,⟨⟨Z621,Z4628,Z621,Z621⟩,⟨(R u27 Z1571 27),Z6745,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2516 121),Z3385⟩,⟨⟨(R Z906 u22 22),(R Z4858 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1879 37),Z7094,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2784,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1248 u86 86),(R Z5769 u36 36),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2200 108),(R (R Z7428 u16 16) u80 80),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z459,Z4420,Z459,Z459⟩,⟨(R u91 Z1429 91),(R (R Z6326 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2366,Z7673,Z2366,Z2366⟩,Z3264⟩,⟨⟨Z668,Z4688,Z668,Z668⟩,⟨(R Z1629 u16 16),(R (R Z6787 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2584,Z3489⟩,⟨⟨(R u27 Z941 27),Z4988,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z7165,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2840 120),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R Z5154 u36 36),Z1021,Z1021⟩,⟨(R u101 Z1996 101),Z7242,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z186,Z4180,Z186,Z186⟩,⟨Z1351,Z6116,Z1351,Z1351⟩,⟨(R u108 Z2263 108),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3174⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1510,Z6384,Z1510,Z1510⟩,⟨Z2404,(R Z7805 u104 104),Z2404,Z2404⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4766 u8 8),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6843,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2646,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1151 21),(R Z5377 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2106 121),(R (R Z7297 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4264,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z6224,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R Z7481 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3198⟩,⟨⟨(R Z589 u44 44),(R Z4572 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1547 u86 86),(R Z6624 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2437,Z3351⟩,⟨⟨(R Z773 u80 80),(R Z4826 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1787 u36 36),(R (R Z7072 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2734 101),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u8 8) u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z5481 u22 22) u86 86),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2157 108),(R (R Z7401 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R (R Z4340 u22 22) u86 86),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),(R (R Z6304 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,(R Z7531 u104 104),Z2341,Z2341⟩,Z3234⟩,⟨⟨(R Z640 u5 5),Z4648,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1585 91),Z6761,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2532 121),Z3417⟩,⟨⟨Z913,(R (R Z4865 u8 8) u36 36),Z913,Z913⟩,⟨(R u37 Z1885 37),Z7119,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2796,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5781 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,(R (R Z7433 u16 16) u80 80),Z2207,Z2207⟩,(R u57 Z3112 57)⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨Z1470,(R (R Z6332 u16 16) u80 80),Z1470,Z1470⟩,⟨Z2374,(R Z7733 u104 104),Z2374,Z2374⟩,Z3270⟩,⟨⟨(R u6 Z676 6),Z4708,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1636,(R (R Z6792 u16 16) u80 80),Z1636,Z1636⟩,(R Z2588 u116 116),Z3517⟩,⟨⟨(R u91 Z967 91),Z5083,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1936 101),Z7182,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u120 Z2887 120),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,Z5177,Z1032,Z1032⟩,⟨(R u101 Z2000 101),Z7256,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z190,(R (R Z4196 u22 22) u86 86),Z190,Z190⟩,⟨Z1355,Z6135,Z1355,Z1355⟩,⟨(R u108 Z2267 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3181⟩,⟨⟨(R u91 Z544 91),Z4532,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1519,Z6457,Z1519,Z1519⟩,⟨Z2416,(R Z7810 u104 104),Z2416,Z2416⟩,(R u120 Z3308 120)⟩,⟨⟨Z724,(R Z4783 u8 8),Z724,Z724⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6857 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u52 Z2662 52),Z3603⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,(R (R Z5438 u22 22) u86 86),Z1180,Z1180⟩,⟨Z2135,(R (R Z7302 u16 16) u80 80),Z2135,Z2135⟩,(R u121 Z2974 121)⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨(R u91 Z1388 91),(R (R Z6236 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7502,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3202⟩,⟨⟨(R u108 Z595 108),Z4592,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1551 u86 86),Z6731,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2458 u16 16) u44 44),Z3372⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4836 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1814,(R (R Z7077 u16 16) u80 80),Z1814,Z1814⟩,Z2753,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4038 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1234 120),(R (R Z5493 u22 22) u86 86),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2161,(R (R Z7406 u16 16) u80 80),Z2161,Z2161⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4360 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1421 91),(R (R Z6312 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z7560,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3246⟩,⟨⟨Z645,Z4664,Z645,Z645⟩,⟨(R u91 Z1592 91),Z6774,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2545 52),Z3437⟩,⟨⟨Z929,(R Z4882 u8 8),Z929,Z929⟩,⟨(R u101 Z1891 101),Z7132,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2829 u56 56),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5964,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),(R (R Z7438 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z491,Z4460,Z491,Z491⟩,⟨Z1489,(R (R Z6342 u16 16) u80 80),Z1489,Z1489⟩,⟨Z2379,(R Z7746 u104 104),Z2379,Z2379⟩,Z3277⟩,⟨⟨(R u6 Z680 6),Z4728,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1647,Z6803,Z1647,Z1647⟩,Z2592,Z3525⟩,⟨⟨(R u91 Z977 91),(R (R Z5091 u22 22) u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,(R (R Z7191 u16 16) u80 80),Z1958,Z1958⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u116 116),Z5190,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7267 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2946⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4224,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1365 27),(R (R Z6174 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2271 108),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3187⟩,⟨⟨(R u91 Z555 91),Z4546,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1529,Z6473,Z1529,Z1529⟩,⟨Z2427,Z7846,Z2427,Z2427⟩,Z3319⟩,⟨⟨Z763,(R (R (R Z4800 u8 8) u22 22) u86 86),Z763,Z763⟩,⟨Z1752,(R (R Z7038 u16 16) u80 80),Z1752,Z1752⟩,(R u52 (R Z2671 u36 36) 52),Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R (R Z5454 u22 22) u36 36) u86 86),Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z7343,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z348,Z4308,Z348,Z348⟩,⟨(R u91 Z1392 91),Z6257,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z7509,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3206⟩,⟨⟨(R u108 Z607 108),Z4612,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1560 27),Z6737,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2467 108),Z3378⟩,⟨⟨Z883,(R (R Z4849 u8 8) u36 36),Z883,Z883⟩,⟨Z1848,Z7083,Z1848,Z1848⟩,(R (R Z2778 u22 22) u38 38),Z3668⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4052,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1244,(R (R Z5507 u22 22) u86 86),Z1244,Z1244⟩,⟨(R Z2193 u44 44),(R (R Z7423 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u52 Z3070 52)⟩,⟨⟨(R u65 Z443 65),Z4388,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z7654,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨Z656,Z4671,Z656,Z656⟩,⟨Z1603,(R (R Z6782 u16 16) u80 80),Z1603,Z1603⟩,(R u52 Z2557 52),Z3446⟩,⟨⟨Z933,(R Z4888 u8 8),Z933,Z933⟩,⟨(R u101 Z1895 101),Z7143,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u120 Z2834 120),Z3742⟩⟩,⟨⟨⟨Z141,(R (R Z4132 u22 22) u86 86),Z141,Z141⟩,⟨Z1329,(R (R Z5972 u16 16) u80 80),Z1329,Z1329⟩,⟨(R u108 Z2255 108),(R (R Z7443 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z498,(R Z4476 u36 36),Z498,Z498⟩,⟨(R Z1498 u85 85),(R (R Z6348 u16 16) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2383,Z7762,Z2383,Z2383⟩,(R u120 Z3292 120)⟩,⟨⟨Z690,(R Z4752 u8 8),Z690,Z690⟩,⟨(R Z1655 u80 80),Z6823,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u52 Z2600 52),Z3550⟩,⟨⟨Z985,Z5116,Z985,Z985⟩,⟨(R u37 Z1962 37),(R (R Z7196 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2915 57),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z1008 52),Z5146,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1973 37),Z7205,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z183,Z4160,Z183,Z183⟩,⟨Z1345,(R (R Z6109 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u108 Z2260 108),(R (R Z7450 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3160⟩,⟨⟨Z509,Z4508,Z509,Z509⟩,⟨Z1504,Z6368,Z1504,Z1504⟩,⟨Z2395,Z7785,Z2395,Z2395⟩,(R u120 Z3299 120)⟩,⟨⟨Z707,(R Z4761 u8 8),Z707,Z707⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6833,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2642 u116 116),Z3572⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5316 u22 22) u86 86),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4248,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),(R Z6201 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z7477 u16 16) u80 80),Z2276,Z2276⟩,Z3195⟩,⟨⟨(R Z586 u16 16),(R Z4560 u36 36),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1539,(R Z6606 u104 104),Z1539,Z1539⟩,Z2433,Z3337⟩,⟨⟨Z770,(R (R (R Z4810 u8 8) u22 22) u86 86),Z770,Z770⟩,⟨Z1763,(R (R Z7068 u16 16) u80 80),Z1763,Z1763⟩,(R u37 (R u21 Z2716 21) 37),Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u85 85),(R (R (R Z5468 u22 22) u36 36) u86 86),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2154 108),(R Z7371 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2998⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4328 u22 22) u86 86),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u27 Z1398 27),(R (R Z6301 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2333,Z7525,Z2333,Z2333⟩,Z3211⟩,⟨⟨Z622,Z4632,Z622,Z622⟩,⟨(R u27 Z1572 27),(R (R Z6749 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2519 121),Z3388⟩,⟨⟨(R Z908 u22 22),(R (R Z4859 u8 8) u36 36),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1880 37),Z7108,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2790 120),Z3692⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,(R Z5774 u36 36),Z1254,Z1254⟩,⟨(R u108 Z2201 108),(R (R Z7429 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z471,Z4424,Z471,Z471⟩,⟨Z1446,(R (R Z6328 u16 16) u80 80),Z1446,Z1446⟩,⟨Z2367,Z7680,Z2367,Z2367⟩,Z3265⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R Z1631 u16 16),(R (R Z6788 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2585,Z3491⟩,⟨⟨(R u27 Z945 27),(R Z5078 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R (R Z7173 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 Z2841 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5172,Z1026,Z1026⟩,⟨(R u101 Z1997 101),(R Z7249 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z187,Z4184,Z187,Z187⟩,⟨Z1352,Z6129,Z1352,Z1352⟩,⟨(R u108 Z2264 108),(R (R Z7455 u16 16) u80 80),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3178⟩,⟨⟨(R u27 Z518 27),Z4524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1512,Z6392,Z1512,Z1512⟩,⟨Z2406,(R Z7806 u104 104),Z2406,Z2406⟩,(R u120 Z3305 120)⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4767 u8 8),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6846,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u52 Z2649 52),Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),(R Z5379 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4272,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),Z6227,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),(R (R Z7482 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3199⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4580 u36 36),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1548 u86 86),(R Z6628 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2438,Z3352⟩,⟨⟨(R Z774 u80 80),(R Z4827 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1788 u36 36),(R (R Z7073 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 Z2738 101),Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z5483 u22 22) u86 86),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2158 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4344 u22 22) u86 86),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u27 Z1402 27),(R (R Z6305 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R Z7540 u104 104),Z2342,Z2342⟩,Z3239⟩,⟨⟨(R Z642 u5 5),Z4652,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1586 91),(R (R Z6764 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2537,Z3432⟩,⟨⟨Z918,(R (R Z4866 u8 8) u36 36),Z918,Z918⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7122,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2804 u86 86),Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5829,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,(R (R Z7434 u16 16) u80 80),Z2214,Z2214⟩,(R u57 Z3118 57)⟩,⟨⟨Z480,Z4444,Z480,Z480⟩,⟨Z1476,(R (R Z6338 u16 16) u80 80),Z1476,Z1476⟩,⟨Z2376,Z7735,Z2376,Z2376⟩,Z3271⟩,⟨⟨Z677,Z4722,Z677,Z677⟩,⟨Z1641,Z6794,Z1641,Z1641⟩,(R Z2589 u116 116),Z3519⟩,⟨⟨(R u91 Z970 91),Z5085,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1937 101),Z7187,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u120 Z2889 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z5178,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7257 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2942 121)⟩,⟨⟨Z191,Z4204,Z191,Z191⟩,⟨Z1356,Z6168,Z1356,Z1356⟩,⟨(R u108 Z2268 108),(R (R Z7460 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3182⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1521 u22 22),Z6460,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2418,(R Z7817 u104 104),Z2418,Z2418⟩,(R u120 Z3310 120)⟩,⟨⟨Z739,(R (R (R Z4784 u8 8) u22 22) u86 86),Z739,Z739⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6862 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R u52 (R Z2668 u36 36) 52) u56 56),Z3613⟩⟩,⟨⟨⟨Z35,(R Z3974 u8 8),Z35,Z35⟩,⟨Z1182,(R (R Z5441 u22 22) u86 86),Z1182,Z1182⟩,⟨(R Z2138 u44 44),(R (R Z7304 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z335,Z4288,Z335,Z335⟩,⟨(R u91 Z1389 91),Z6237,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7503,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3203⟩,⟨⟨(R u108 Z600 108),Z4596,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1552 u86 86),(R (R Z6733 u16 16) u80 80),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R (R Z2460 u16 16) u44 44),Z3373⟩,⟨⟨(R u65 Z859 65),(R Z4838 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,(R (R Z7079 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2774 u38 38) u56 56),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R (R Z5500 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2163,(R (R Z7408 u16 16) u80 80),Z2163,Z2163⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4364 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1422 91),(R (R Z6313 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z7646,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨(R u91 Z1596 91),Z6776,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2548,Z3439⟩,⟨⟨(R Z930 u86 86),(R Z4883 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1892 101),Z7134,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2830 u56 56),Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5969 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z7439 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z492,Z4464,Z492,Z492⟩,⟨(R Z1494 u85 85),(R (R Z6344 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2380,(R Z7747 u104 104),Z2380,Z2380⟩,Z3280⟩,⟨⟨Z681,Z4732,Z681,Z681⟩,⟨Z1650,Z6805,Z1650,Z1650⟩,(R Z2593 u116 116),Z3545⟩,⟨⟨(R u91 Z979 91),(R (R (R Z5092 u22 22) u36 36) u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R (R Z7192 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u120 (R (R Z2908 u104 104) u116 116) 120),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5191,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7270 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4228,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1372 27),(R (R Z6176 u16 16) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2272 108),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3188⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1532,Z6536,Z1532,Z1532⟩,Z2429,Z3321⟩,⟨⟨Z764,(R (R (R Z4801 u8 8) u22 22) u86 86),Z764,Z764⟩,⟨Z1759,Z7044,Z1759,Z1759⟩,(R (R u52 (R Z2672 u36 36) 52) u56 56),Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3990 u8 8) u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,(R (R Z5459 u22 22) u86 86),Z1194,Z1194⟩,⟨(R u108 Z2145 108),Z7347,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z349,Z4312,Z349,Z349⟩,⟨(R u91 Z1393 91),(R Z6261 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z7512,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3207⟩,⟨⟨(R u108 Z611 108),Z4616,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1565 27),Z6738,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2473 108),Z3380⟩,⟨⟨Z898,(R Z4852 u8 8),Z898,Z898⟩,⟨(R u108 Z1853 108),Z7085,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 Z1245 120),(R (R Z5508 u22 22) u86 86),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2194 u44 44),(R (R Z7424 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u65 Z447 65),Z4396,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1426 91),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z7657,Z2356,Z2356⟩,Z3259⟩,⟨⟨Z660,Z4672,Z660,Z660⟩,⟨Z1606,(R (R Z6783 u16 16) u80 80),Z1606,Z1606⟩,Z2573,Z3447⟩,⟨⟨(R Z934 u86 86),(R Z4901 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1896 101),Z7160,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 Z2836 120),Z3743⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4140,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1330,Z5976,Z1330,Z1330⟩,⟨(R u108 Z2256 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z504,Z4480,Z504,Z504⟩,⟨(R Z1499 u85 85),Z6355,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2388,(R Z7771 u104 104),Z2388,Z2388⟩,Z3293⟩,⟨⟨(R u6 Z691 6),(R (R (R Z4753 u8 8) u22 22) u86 86),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1656 u80 80),Z6824,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2620,Z3563⟩,⟨⟨Z989,Z5125,Z989,Z989⟩,⟨(R u37 Z1969 37),(R (R Z7197 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2929 57),Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25998 ok25998)
