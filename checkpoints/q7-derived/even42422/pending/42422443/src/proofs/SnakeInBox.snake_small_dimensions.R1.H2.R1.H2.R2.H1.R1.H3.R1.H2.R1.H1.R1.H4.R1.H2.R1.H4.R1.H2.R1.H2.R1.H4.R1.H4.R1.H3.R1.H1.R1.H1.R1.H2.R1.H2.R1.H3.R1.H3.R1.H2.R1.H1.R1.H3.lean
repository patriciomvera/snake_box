import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 101716168319113) (lf 963877535526600768) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 6862999537914772619308) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723024) (lf 7305757411287486660628) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 110511187435657) (lf 878307490654584856) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030833297) (lf 1117015865977405536) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672278) (lf 130853897093134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 130853695766608) (lf 17114833147) (lf 17114833147))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 1135006071808557108) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 882802293115224072) (lf 8657838175) (lf 8657838175)) (lf 116061638510497148122693696)) (node (node (lf 158333969612824) (lf 900815592314437678) (lf 158333969612824) (lf 158333969612824)) (node (lf 139100905906333) (lf 963865988238589998) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175112361) (lf 1062930883167813646) (lf 16175112361) (lf 16175112361)) (lf 3408183))) (node (node (node (lf 1597579) (lf 10470162571) (lf 1597579) (lf 1597579)) (node (lf 4094009357) (lf 954873085252239432) (lf 4094009357) (lf 4094009357)) (node (lf 1679555) (lf 9298023803242437673012) (lf 1679555) (lf 1679555)) (node (lf 2023651) (lf 96767359057946) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 1144021517937393688) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 1080990367493259366) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 107764153450564) (lf 16711868617) (lf 16711868617)) (node (lf 8658067517) (lf 8781541999571487998020) (lf 8658067517) (lf 8658067517))) (node (node (lf 10330428896601853558792) (lf 837761898996252712) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124059) (lf 1144031962760986710) (lf 4094124059) (lf 4094124059)) (node (lf 8634112179769926238370) (lf 1071931485487497224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685)) (node (node (lf 55528894308389) (lf 1144009972192886830) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 1116994972639232058) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 1062939679260966926) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 109960827592776) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 963886881576763476) (lf 130304812884109) (lf 130304812884109)) (node (lf 909393) (lf 9298276037806919712880) (lf 909393) (lf 909393)) (node (lf 7852564533) (lf 7231970443788607258660) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 109964250284104) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1144050657881211000) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253129368) (lf 122057803939920) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 115457138711704186634747966) (lf 1071986461069115472) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043618172539944263818) (lf 1080956278874701864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 774706007795662878) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933)) (lf 3195163)) (node (node (lf 8412526040113556504708) (lf 1035935128759353396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1080980469271363668) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091565) (lf 103362683437070) (lf 139104396091565) (lf 139104396091565)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 138551552508028) (lf 11208302727) (lf 11208302727)) (node (lf 130854635823270) (lf 1026938375871692886) (lf 130854635823270) (lf 130854635823270)) (node (lf 8043744303020015894674) (lf 135800021008398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 90168544067620) (lf 974935) (lf 974935))) (node (node (lf 10182981044251920580612) (lf 138551552606332) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466535) (lf 1008893187614048286) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 738665108095483912) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 6375596059) (lf 1008900883859898412) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472891) (lf 783720903631814700) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 8781532961585907662860) (lf 16040911047) (lf 16040911047)) (lf 3408169)) (node (node (lf 1384489) (lf 1026922978950807610) (lf 1384489) (lf 1384489)) (node (lf 1459221260487139332) (lf 1135033560404557926) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 140203907735787) (lf 1071978764487606286) (lf 140203907735787) (lf 140203907735787)) (lf 3309933)))) (node (node (node (node (lf 1161947396767268868) (lf 3219847) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 12416589993) (lf 1026927930309902400) (lf 12416589993) (lf 12416589993)) (node (lf 44535120437257) (lf 7379535393577343860780) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177905) (lf 891794095449096212) (lf 16175177905) (lf 16175177905))) (node (node (lf 7379454313395251101828) (lf 963853892469833752) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607889) (lf 1144037463741677664) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 98416223453204) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 130853695914094) (lf 17114816747) (lf 17114816747))) (node (node (lf 5838725143) (lf 1080971123556745246) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 1135009370343440442) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 7305757404690416893960) (lf 8657838175) (lf 8657838175)) (lf 3260675)) (node (node (lf 158336117375000) (lf 1008901983371526190) (lf 158336117375000) (lf 158336117375000)) (node (lf 9298010295745849426076) (lf 1116988375569465390) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16712081609) (lf 846761396367736846) (lf 16712081609) (lf 16712081609)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 92368641548328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 1008916280780783688) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794243) (lf 9298239979323086733370) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 8781541976481743814682) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 107213659275304) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 1135033563021803622) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 12013928528) (lf 16711950549) (lf 16711950549)) (node (lf 139104664527037) (lf 999906878006476868) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268876937) (lf 900812293779554344) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 1144037460319125600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 55531981545509) (lf 96766418599948) (lf 55531981545509) (lf 55531981545509)) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 878307492533633076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1080969474155085888) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 107763951239182) (lf 1941613) (lf 1941613)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 117657408987222) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025420) (lf 1035944471856726100) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 909407) (lf 74772159815688) (lf 909407) (lf 909407)) (node (lf 16712114389) (lf 7305793448880598712356) (lf 16712114389) (lf 16712114389))) (node (node (lf 1812127763) (lf 117660831678550) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1143997877900525592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 135805524607056) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 1071986462277091436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914386186389) (lf 1134999474403246120) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 1080950782457413662) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (lf 3326235)) (node (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 106115624304816) (lf 1080981568782991446) (lf 106115624304816) (lf 106115624304816)) (node (lf 9298240007368016167084) (lf 1062957271447273486) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3514795))) (node (node (node (lf 891803995751907463) (lf 107212853936152) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 132503030849709) (lf 1117010368419266646) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433429) (lf 135802302988302) (lf 7852433429) (lf 7852433429)) (node (lf 2023639) (lf 103365905219644) (lf 2023639) (lf 2023639))) (node (node (lf 99516071190675) (lf 878294296917508126) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023615) (lf 837764098355052588) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 74772159512584) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 1080958477897957420) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 900814493943660588) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870067985174806694) (lf 999876089399083020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522857)) (node (node (lf 1333088032240467976) (lf 1080971125435793466) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8412670170696942895236) (lf 1135043456009207928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773485287) (lf 130850474541070) (lf 140203773485287) (lf 140203773485287)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 3959808045) (lf 1080971125838446656) (lf 3959808045) (lf 3959808045)) (node (lf 13490512069) (lf 7379562415175108132908) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 999880487445594132) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 1035911486507892760) (lf 1155211) (lf 1155211)) (node (lf 8855301943827497320592) (lf 1080989267981631588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 135800021450778) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846119099) (lf 891816085681651772) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1116998270368809024) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 8781532959386884407304) (lf 8657838161) (lf 8657838161)) (lf 3514795)) (node (node (lf 811043) (lf 1035923581135798318) (lf 811043) (lf 811043)) (node (lf 4362592303) (lf 864790094971142196) (lf 4362592303) (lf 4362592303)) (node (lf 1117024664420122824) (lf 1071941381091704846) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 95667176431662) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 1080973874818842696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925259) (lf 9371954905720602493000) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 84670985928730) (lf 8389599349) (lf 8389599349))) (node (node (lf 1215997190170861574) (lf 107214061928494) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93091568007182266614972436) (lf 1117024662070427760) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852185) (lf 107764152664132) (lf 16711852185) (lf 16711852185)) (node (lf 139105000063164) (lf 1062958370958999622) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1269787) (lf 963862688562855976) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1144046256412147824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13134604257418382426148) (lf 999876089398542348) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227925)) (node (node (lf 125905692598437) (lf 954870335466537012) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1008916278163537992) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 129754184122382) (lf 68726792429613) (lf 68726792429613)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 125353990381668) (lf 13221798021) (lf 13221798021)) (node (lf 4228243471) (lf 1117009265149542484) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756680) (lf 1112496869495832588) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980549813) (lf 8781532974780047196196) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 125357413072996) (lf 14161191059) (lf 14161191059)) (node (lf 417815) (lf 102265051545658) (lf 417815) (lf 417815)) (node (lf 8389402709) (lf 135805658841168) (lf 8389402709) (lf 8389402709)) (lf 1148555360443678910)) (node (node (lf 86321998758028) (lf 783720902490964012) (lf 86321998758028) (lf 86321998758028)) (node (lf 11658630518499585720364) (lf 774711505353801768) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9003074083391570215076) (lf 999895883695505420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293473)) (node (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 1026943870812586080) (lf 1630403) (lf 1630403)) (node (lf 9298240007367613317292) (lf 1062958370958917646) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3457381))) (node (node (node (lf 9740061028098481635332) (lf 774702708119928856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783057) (lf 1144031966183538774) (lf 106114751783057) (lf 106114751783057)) (node (lf 117112149942421) (lf 135802974158862) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583224) (lf 1062957276011003972) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 117110136316053) (lf 837756401438113822) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 1080958478233501740) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 74775380738056) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 122056462254230) (lf 1135001673426501676) (lf 122056462254230) (lf 122056462254230)) (node (lf 106115557138589) (lf 1026915283510263852) (lf 106115557138589) (lf 106115557138589)) (node (lf 16712081639) (lf 999876091680899084) (lf 16712081639) (lf 16712081639)) (lf 3309867)) (node (node (lf 92919941079177) (lf 1135014320964337722) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 9297933719155262193694) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788374702) (lf 738671708118220820) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3211649) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 1646789) (lf 9371846805035894243374) (lf 1646789) (lf 1646789)) (node (lf 2007267) (lf 7231862351899992031258) (lf 2007267) (lf 2007267))) (node (node (lf 147337511018500) (lf 1116999920173121560) (lf 147337511018500) (lf 147337511018500)) (node (lf 434227) (lf 1135032463510175844) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 98417297195044) (lf 14430150809) (lf 14430150809)) (node (lf 8389615677) (lf 1062952874743267388) (lf 8389615677) (lf 8389615677))) (node (node (lf 7895918115861830975622) (lf 783718703467708456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1008916277358231624) (lf 16711622809) (lf 16711622809)) (node (lf 1594330349893869602) (lf 8781541966586139164680) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 3326217)) (node (node (lf 1351717) (lf 1116988374428614702) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 954865386053599290) (lf 4228341791) (lf 4228341791)) (node (lf 1117024664419893416) (lf 882795691481792526) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 102264246198330) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1135017070347386952) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 9372081006510169096264) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 891809494249029668) (lf 8389566565) (lf 8389566565))) (node (node (lf 96766755176584) (lf 107214867234874) (lf 96766755176584) (lf 96766755176584)) (node (lf 134702591025301) (lf 1144046259834699888) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711753881) (lf 108863664291910) (lf 16711753881) (lf 16711753881)) (node (lf 70927023726687) (lf 8781713137456840015942) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 155035032051730) (lf 1026913083346157608) (lf 155035032051730) (lf 155035032051730)) (node (lf 1126004372998078618) (lf 8412490000317058220056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789605) (lf 8707529812508821061644) (lf 15369789605) (lf 15369789605)) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575999) (lf 963886878959517780) (lf 8657575999) (lf 8657575999)) (node (lf 1639378441399468076) (lf 103359462211598) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 131954482741360) (lf 2617319431) (lf 2617319431)) (node (lf 104465417232550) (lf 1144030866671910996) (lf 104465417232550) (lf 104465417232550)) (node (lf 14698586323) (lf 135799081926668) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 8781541981979301953572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220629) (lf 131954482839664) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 125354795728996) (lf 1515687) (lf 1515687)) (node (lf 23354900564) (lf 6051162634893771505672) (lf 23354900564) (lf 23354900564)) (lf 70927023841393)) (node (node (lf 103364630315148) (lf 864785695783780396) (lf 103364630315148) (lf 103364630315148)) (node (lf 11658900736126696718380) (lf 1008898685977493544) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 13208400238163494748198) (lf 846753704350023692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260709)) (node (node (lf 11745419399) (lf 954870335869190202) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 1144037461124431968) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523751535) (lf 129749620490254) (lf 8523751535) (lf 8523751535)) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 810731505138958360) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390276241) (lf 1035951072684589152) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470204565) (lf 16576544782) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 1062958375522631750) (lf 2056315) (lf 2056315))) (node (node (lf 7822230220957885309074) (lf 954849991749959710) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 864790094165835828) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 7305649318299359805448) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089857)) (node (node (lf 4362330137) (lf 810743599766863918) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472861) (lf 1144008873822109740) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711999657) (lf 96766955520014) (lf 16711999657) (lf 16711999657)) (lf 3424565)) (node (node (lf 11342766217) (lf 900827140743299136) (lf 11342766217) (lf 11342766217)) (node (lf 963880284776317062) (lf 7084360464600666636328) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 70926084202605) (lf 96766956011540) (lf 70926084202605) (lf 70926084202605)) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 1008911878976176192) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 7305793440084505690132) (lf 16175194349) (lf 16175194349))) (node (node (lf 110512261177481) (lf 900803497686532120) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751733905) (lf 1135030260728823904) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419007622332438) (lf 135805658841102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 11812208720) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 1026907585788018718) (lf 1677910035) (lf 1677910035)) (node (lf 8120639529) (lf 864793392700719162) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 891809492369981448) (lf 794719) (lf 794719)) (lf 116061638501487749844697152)) (node (node (lf 158336117096472) (lf 900827139535339566) (lf 158336117096472) (lf 158336117096472)) (node (lf 7084401006900703232156) (lf 1008901984512376878) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711983305) (lf 1071938082556772366) (lf 16711983305) (lf 16711983305)) (lf 3424567))) (node (node (node (lf 1335443) (lf 13087506576) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 963880280748900424) (lf 7315365933) (lf 7315365933)) (node (lf 1794253) (lf 9371846808334429126708) (lf 1794253) (lf 1794253)) (node (lf 2056419) (lf 846761400931418138) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 86871888715806) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532083) (lf 1117019160754192486) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 107763951657028) (lf 14430052505) (lf 14430052505)) (node (lf 8389500989) (lf 999906875724660804) (lf 8389500989) (lf 8389500989))) (node (node (lf 10268893333) (lf 878304193193394216) (lf 10268893333) (lf 10268893333)) (node (lf 8254890043) (lf 1080987065535823968) (lf 8254890043) (lf 8254890043)) (node (lf 1876069) (lf 74775381278728) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 55528894341157) (lf 1144021519413788718) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 1135009371148746810) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 1071946878649925646) (lf 16040943843) (lf 16040943843)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 109964250185800) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 1008922877850550356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 663567) (lf 74770213355528) (lf 663567) (lf 663567)) (node (lf 7852433461) (lf 7305757420083579682852) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 116558702665812) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1144052853146370172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867118911640) (lf 135804584968272) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634616894) (lf 129750962896976) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618171440365453450) (lf 1080971124227833896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 783713207050420254) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901)) (lf 3244315)) (node (node (lf 8412526040113757855876) (lf 1080962875944468532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118384) (lf 1117009266290393172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104127590573) (lf 891820483057057806) (lf 139104127590573) (lf 139104127590573)) (lf 3293533))) (node (node (node (lf 13355786375) (lf 139647641542782) (lf 13355786375) (lf 13355786375)) (node (lf 97318524526761) (lf 1080981567642140758) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 90163376324622) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8781713118765142343716) (lf 2040055) (lf 2040055))) (node (node (lf 10182981059645284720658) (lf 139648446849150) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466519) (lf 1144001176435408926) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 96766150164488) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 2080563215) (lf 1008913530458210348) (lf 2080563215) (lf 2080563215)) (node (lf 103916399665325) (lf 810742501396086828) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040911015) (lf 882782501369053196) (lf 16040911015) (lf 16040911015)) (lf 3424553)) (node (node (lf 22542605918217) (lf 1026927929907249210) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 1117024659453182064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735783) (lf 122054381387790) (lf 140203907735783) (lf 140203907735783)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 11879653513) (lf 1035933476740448320) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142154248) (lf 8855274919476792344620) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132507124990128) (lf 8191246162823429537812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7379454317793297612932) (lf 1008913529116033048) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7084346957107568115856) (lf 1035953267949748324) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967038151) (lf 135799618797588) (lf 14967038151) (lf 14967038151)) (node (lf 17114816731) (lf 7305793462074738245692) (lf 17114816731) (lf 17114816731))) (node (node (lf 84023517438318590189256710) (lf 1116979578335592478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 900825488254632000) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 7305793433487435923464) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 1135002774078980142) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16712081577) (lf 891797393312530446) (lf 16712081577) (lf 16712081577)) (lf 3359035))) (node (node (node (lf 872488965) (lf 107213659177000) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1026930679290298440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925315) (lf 9371900862525073948744) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 999883785980477466) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 94568470110252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 1144040758518464614) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101239449) (lf 11812208691) (lf 15101239449) (lf 15101239449)) (node (lf 139105000128748) (lf 8781713136357328388164) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12416393365) (lf 900827139132686376) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1080989264559079524) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328745918533) (lf 882782497342078988) (lf 64328745918533) (lf 64328745918533)) (lf 3391763)) (node (node (lf 99517413499043) (lf 900818890849321012) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 1116998271174115392) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 108863462883342) (lf 68727060930661) (lf 68727060930661)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 117660831580246) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 1035944475614822484) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778255) (lf 98415418146824) (lf 778255) (lf 778255)) (node (lf 16712114357) (lf 882795692287361060) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570256915) (lf 123155772432480) (lf 5570256915) (lf 5570256915)) (node (lf 9002857884217955877012) (lf 92369446895656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 130849266335795) (lf 14698569883) (lf 14698569883)) (lf 140204578824383)) (node (node (lf 103914386186381) (lf 1135014319756378152) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 1116979579476443166) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079493) (lf 738667313292935180) (lf 134706081079493) (lf 134706081079493)) (lf 3178785)) (node (node (lf 6912598055) (lf 1135006071473012788) (lf 6912598055) (lf 6912598055)) (node (lf 106115624272048) (lf 1117010365802020950) (lf 106115624272048) (lf 106115624272048)) (node (lf 8855504637150434525356) (lf 1071964470836232206) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309923))) (node (node (node (lf 1122313) (lf 711652313336627224) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 1135024763170685014) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308434414017740820) (lf 108856349188110) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 891820490170613828) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 783713205909569566) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 864785696119324716) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 999873890375286792) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590897)) (node (node (lf 122606218076311) (lf 1080971124496269356) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 954857689472204844) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175128805) (lf 1062926485121794060) (lf 16175128805) (lf 16175128805)) (lf 3162411)) (node (node (lf 10920724715757726105608) (lf 1116994971498381370) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172895966150788) (lf 1144050655263965304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 792723704303091732) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 163830319906850) (lf 1116998270033264704) (lf 163830319906850) (lf 163830319906850)) (node (lf 1646791) (lf 9298023798844391161900) (lf 1646791) (lf 1646791)) (node (lf 111830139851395718072385586) (lf 1062930883168305172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269899) (lf 1080947482781679640) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497287824) (lf 1117018061242564708) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 882803944261713956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034554964132026) (lf 999902477678149692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1135012668878323776) (lf 16711688377) (lf 16711688377)) (node (lf 1843422) (lf 891787498379329544) (lf 1843422) (lf 1843422)) (lf 3383707)) (node (node (lf 11208532131) (lf 1035935128356700206) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 1135006072613863476) (lf 4362592287) (lf 4362592287)) (node (lf 1117024664420122792) (lf 84670985486350) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 107214061830190) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1117002668079775816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053962173263921290) (lf 9371972920119112007752) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8121131109) (lf 8707863086577828479002) (lf 8121131109) (lf 8121131109))) (node (node (lf 97316510998665) (lf 98966516621364) (lf 97316510998665) (lf 97316510998665)) (node (lf 103916265447589) (lf 1135039056821846128) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950537) (lf 135802840023108) (lf 16711950537) (lf 16711950537)) (node (lf 1139548161054703804) (lf 1071965570347958342) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1270046982769172498) (lf 963877533915988008) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1126004373065261234) (lf 1135043455203901560) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13134604253569890156580) (lf 1071933684510212108) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277077)) (node (node (lf 125906229469349) (lf 963869285632622644) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 1117002669220626504) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441600868452) (lf 130853695766542) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408215))) (node (node (node (lf 1105927) (lf 125357412974692) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 1117009268907638868) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 891811141905858572) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 891802891542118436) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 126454307315814) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 109961632940104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 191323345518676) (lf 12013535312) (lf 191323345518676) (lf 191323345518676)) (lf 1148555360443547838)) (node (node (lf 103364630364308) (lf 878297596391964716) (lf 103364630364308) (lf 103364630364308)) (node (lf 11658900736126696767540) (lf 783718704608559144) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892455) (lf 1062946278478807052) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 15503532199) (lf 864793392365174842) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1080987066341130336) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1071965570347876366) (lf 1957999) (lf 1957999)) (lf 3359079))) (node (node (node (lf 9740205143286557491204) (lf 878296495538143256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 1026943869671735392) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416773) (lf 5369126926) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756623416) (lf 1071964475265761348) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 117110136348821) (lf 864777999202385950) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 1116987275252531244) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621479638) (lf 7305577260705321746440) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889525313)) (node (node (lf 122058542669978) (lf 1135014320024813612) (lf 122058542669978) (lf 122058542669978)) (node (lf 139101174472885) (lf 1080958479038808108) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175128777) (lf 8781713105571002810380) (lf 16175128777) (lf 16175128777)) (lf 3326251)) (node (node (lf 11342766245) (lf 1144016569262653498) (lf 11342766245) (lf 11342766245)) (node (lf 56629748359175) (lf 9371846796239801221150) (lf 56629748359175) (lf 56629748359175)) (node (lf 1144046262788341934) (lf 8191093040436098662420) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3309953) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 1144019867797536832) (lf 4094009381) (lf 4094009381)) (node (lf 13490495625) (lf 9298239972726016966702) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 8191093043734633545754) (lf 2007251) (lf 2007251))) (node (node (lf 17985536013) (lf 1134990678310223896) (lf 17985536013) (lf 17985536013)) (node (lf 483379) (lf 1144039659006836836) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 135800692539428) (lf 15101255881) (lf 15101255881)) (node (lf 8658067573) (lf 891820483728162884) (lf 8658067573) (lf 8658067573))) (node (node (lf 1253401) (lf 878297596123529256) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1080973871396290632) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 891787501600555016) (lf 15504023779) (lf 15504023779)) (lf 3178765)) (node (node (lf 55528088969251) (lf 1116999921649516590) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341883) (lf 1008908581582143546) (lf 8523341883) (lf 8523341883)) (node (lf 1117024664285675688) (lf 891802890870751246) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 107214867136570) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 1144024265844047944) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 9298167936022699835476) (lf 129756131000460) (lf 129756131000460)) (node (lf 8389566549) (lf 96768029753380) (lf 8389566549) (lf 8389566549))) (node (node (lf 11812348044) (lf 105563586388032) (lf 11812348044) (lf 11812348044)) (node (lf 103915996881045) (lf 1135043454868357240) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253227720) (lf 108859637760070) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023726655) (lf 1062971565098647632) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 102815008792731) (lf 1026927928699289640) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 9297933715856727310360) (lf 1548349) (lf 1548349)) (node (lf 130307497681093) (lf 8191048000041778364428) (lf 130307497681093) (lf 130307497681093)) (lf 3408153)) (node (node (lf 8412526040113757855906) (lf 1026919680415924276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575997) (lf 1008922875233304660) (lf 8657575997) (lf 8657575997)) (node (lf 13429788193594314358828) (lf 999902477677985806) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178845))) (node (node (node (lf 4764803079) (lf 136349106659448) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410598) (lf 1008923973604081750) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 1112518859728715788) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 999889283538616356) (lf 991351) (lf 991351))) (node (node (lf 29138736029715) (lf 136349911965816) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515671) (lf 136349912006776) (lf 1515671) (lf 1515671)) (node (lf 191323345518676) (lf 7231754255613330292744) (lf 191323345518676) (lf 191323345518676)) (lf 70927023841377)) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 1026913084487008296) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012120989734) (lf 7305793435686459179020) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309861)) (node (node (lf 15503581351) (lf 963872584167505978) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487163973) (lf 1117018062383415396) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 69826572574767) (lf 130849266335758) (lf 69826572574767) (lf 69826572574767)) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 878300893584719896) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030833321) (lf 1080987065200279648) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098995421161226388) (lf 122057803939854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523849851) (lf 1071965574777389126) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822230218758660702340) (lf 954870333990141982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 900818891184865332) (lf 4362543145) (lf 4362543145)) (node (lf 1144036915530088606) (lf 738665111048454152) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926620958785)) (node (node (lf 6509813785) (lf 878300895061114926) (lf 6509813785) (lf 6509813785)) (node (lf 103915996946589) (lf 837765198671986734) (lf 103915996946589) (lf 103915996946589)) (node (lf 15503794345) (lf 891794094777597966) (lf 15503794345) (lf 15503794345)) (lf 3473717)) (node (node (lf 101716705222821) (lf 954868683447631936) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035937878814244998) (lf 9371846801737359360040) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 70926084202577) (lf 999895884232376340) (lf 70926084202577) (lf 70926084202577)) (lf 3408249))))) (node (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (node (lf 11342749833) (lf 1008913531800387648) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 8707745989688981749780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 1135030264486920288) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104422856248573974) (lf 8590352398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 1062971569662165086) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 1008908580776837178) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 96766150705160) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 1297089473536049176) (lf 954870335063883822) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9298023808194401697964) (lf 1026916383021891630) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16711983273) (lf 81372450553870) (lf 16711983273) (lf 16711983273)) (lf 3473719))) (node (node (node (lf 1597587) (lf 86871083409438) (lf 1597587) (lf 1597587)) (node (lf 7315234829) (lf 963880284506996808) (lf 7315234829) (lf 7315234829)) (node (lf 1925325) (lf 9298023806540972556346) (lf 1925325) (lf 1925325)) (node (lf 2056403) (lf 891797393983979546) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 107212988186654) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 1117019164512288870) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 135802840809540) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419772) (lf 1062957271447371844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893321) (lf 864783496760524840) (lf 10268893321) (lf 10268893321)) (node (lf 4228341787) (lf 1117015862554853472) (lf 4228341787) (lf 4228341787)) (node (lf 59930162520133) (lf 999873892657643528) (lf 59930162520133) (lf 59930162520133)) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 837768496066019380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 1144016570403504186) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 90168543707150) (lf 16846282987) (lf 16846282987)) (lf 3490121))) (node (node (node (lf 13221568645) (lf 116557897359444) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965025444) (lf 1026937272601968724) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 909383) (lf 1112479277041090568) (lf 909383) (lf 909383)) (node (lf 16980582645) (lf 8707709969688055742500) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 116561320050772) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1144052856904466556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 129754385449040) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711701987074490430) (lf 130850474541136) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043618172539877081226) (lf 1116985075893731368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 963857192145567774) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 738667310071709708) (lf 16443547845) (lf 16443547845)) (lf 3277083)) (node (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 1135023664799907924) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104127393965) (lf 107757508788238) (lf 139104127393965) (lf 139104127393965)) (lf 3342685))) (node (node (node (lf 13355901063) (lf 139651064135806) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 1080981571400237142) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 11811577870) (lf 5704933445) (lf 5704933445)) (node (lf 2089207) (lf 1062939680603734052) (lf 2089207) (lf 2089207))) (node (node (lf 10182981059645083369476) (lf 139651064234110) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564839) (lf 783720902826508332) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 882780298318823432) (lf 69825364418591) (lf 69825364418591)) (lf 70927023743073)) (node (node (lf 4228112399) (lf 1026915282369413164) (lf 4228112399) (lf 4228112399)) (node (lf 103916399665309) (lf 837764099160358956) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 891789697402585100) (lf 15503777959) (lf 15503777959)) (lf 3457321)) (node (node (lf 10920724715757726105608) (lf 1035930178205564986) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 1135039057962696816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192058031) (lf 1071986461069115406) (lf 132507192058031) (lf 132507192058031)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 1035935129564659776) (lf 12416524425) (lf 12416524425)) (node (lf 1477224663142137864) (lf 9297996777246626889772) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 958563) (lf 8707754996888236507156) (lf 958563) (lf 958563))) (node (node (lf 7379454317793767399558) (lf 1026904287253135384) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855301943827497320616) (lf 1035953271707844708) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038103) (lf 1112497969947000858) (lf 14967038103) (lf 14967038103)) (node (lf 17114816699) (lf 8707746011679214305340) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893331) (lf 1116999920575774750) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 1008911879311720512) (lf 16711622837) (lf 16711622837)) (node (lf 794705) (lf 882780299124572168) (lf 794705) (lf 794705)) (lf 3416479)) (node (node (lf 303139) (lf 1026916381881040942) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 1144009973333737518) (lf 1564735) (lf 1564735)) (node (lf 16174882985) (lf 84667764260878) (lf 16174882985) (lf 16174882985)) (lf 3309885))) (node (node (node (lf 1409359877) (lf 94567664803884) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 1035937878545055816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925339) (lf 9371909869724328706120) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 1062934181703188506) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 107213927710764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 1144040762276560998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 11812208759) (lf 16711852233) (lf 16711852233)) (node (lf 1139548161054703804) (lf 1062957272789778500) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416393353) (lf 954855489308098600) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 1117024658647875696) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162274341) (lf 891789696731037708) (lf 59930162274341) (lf 59930162274341)) (lf 3490067)) (node (node (lf 125906229436579) (lf 900827139937992756) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1135012669683630144) (lf 17114325179) (lf 17114325179)) (node (lf 62129722662957) (lf 11811815438) (lf 62129722662957) (lf 62129722662957)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 123154967126112) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1080980468130512980) (lf 1433647) (lf 1433647)) (node (lf 909327) (lf 135798813491208) (lf 909327) (lf 909327)) (node (lf 16980549861) (lf 8191237164420267802660) (lf 16980549861) (lf 16980549861))) (node (node (lf 82814444134824463330082835) (lf 123158389817440) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466983) (lf 94568470151212) (lf 466983) (lf 466983)) (node (lf 16846119067) (lf 130853897093200) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 103914386137229) (lf 1144006673658003496) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 1134993977985957918) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497435301) (lf 882802293383659532) (lf 130307497435301) (lf 130307497435301)) (lf 3211553)) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 11342766243) (lf 11342766243)) (node (lf 106115490054320) (lf 1135024764311535702) (lf 106115490054320) (lf 106115490054320)) (node (lf 9298240007368015970476) (lf 108857020432398) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375461))) (node (node (node (lf 40134925950983) (lf 756688309610414104) (lf 40134925950983) (lf 40134925950983)) (node (lf 97318524493969) (lf 1135024766928781398) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 108863664209934) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623476) (lf 107763951337540) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 117108525703317) (lf 810734803673841694) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023575) (lf 900814493138354220) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 1062924286097997832) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 122608365592731) (lf 1116987274916986924) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 963864888726962220) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711999717) (lf 1071933684510752780) (lf 16711999717) (lf 16711999717)) (lf 3244331)) (node (node (lf 1333096278779019272) (lf 1116999922454822970) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1630279) (lf 1144052854287220860) (lf 1630279) (lf 1630279)) (node (lf 1144046262788374758) (lf 7231862348601457147924) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 163831125229612) (lf 1116999922857476160) (lf 163831125229612) (lf 163831125229612)) (node (lf 13490512009) (lf 9298059827641410191404) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 1071938082557263892) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 1080971123154092056) (lf 1155085) (lf 1155085)) (node (lf 8855301943827363070096) (lf 1117018065000661092) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101255893) (lf 1112496871106445348) (lf 15101255893) (lf 15101255893)) (node (lf 2072701) (lf 1071960072789819452) (lf 2072701) (lf 2072701))) (node (node (lf 10671546503) (lf 774711504212951080) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1144019868133081152) (lf 12416524441) (lf 12416524441)) (node (lf 1859683) (lf 8191246156226359771144) (lf 1859683) (lf 1859683)) (lf 3211529)) (node (node (lf 15235063971) (lf 1080959577409585198) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 864793393506025530) (lf 8523358271) (lf 8523358271)) (node (lf 1080990369708572840) (lf 96768029392910) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 98965711314996) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 1117002671837872200) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 9371981927318366765128) (lf 15906480325) (lf 15906480325)) (node (lf 8121131093) (lf 8781713113267584204826) (lf 8121131093) (lf 8121131093))) (node (node (lf 96766755176584) (lf 107214464581684) (lf 96766755176584) (lf 96766755176584)) (node (lf 103916265447573) (lf 1135039060579942512) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101141145) (lf 1112519962998456388) (lf 15101141145) (lf 15101141145)) (node (lf 139104597409980) (lf 108860241739846) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 155033153003538) (lf 1008898684836642856) (lf 155033153003538) (lf 155033153003538)) (node (lf 9224227824150620029082) (lf 1144050654458658936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676963) (lf 792714907673067532) (lf 15906676963) (lf 15906676963)) (lf 3326229)) (node (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1135017067730141256) (lf 1581121) (lf 1581121)) (node (lf 1639371844329701420) (lf 11812208654) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3473751))) (node (node (node (lf 1006706695) (lf 126453502009446) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 1135023667417153620) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 1112497969007476748) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 8191246171619522560036) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 126456924700774) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 116558702706772) (lf 1515699) (lf 1515699)) (node (lf 23354671188) (lf 16576938064) (lf 23354671188) (lf 23354671188)) (lf 1148553160883421374)) (node (node (lf 103364630364300) (lf 878300894926897196) (lf 103364630364300) (lf 103364630364300)) (node (lf 11658900736126696767532) (lf 837761900137103400) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 13208400242012121219142) (lf 7231970430594467725324) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178789)) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1117015863360159840) (lf 1859779) (lf 1859779)) (node (lf 69826572574823) (lf 108860241657870) (lf 69826572574823) (lf 69826572574823)) (lf 3408231))) (node (node (node (lf 9740205152082650513412) (lf 783709907374686232) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849681) (lf 1026943873429831776) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295802005) (lf 12013142030) (lf 14295802005) (lf 14295802005)) (node (lf 2040053) (lf 108863462965318) (lf 2040053) (lf 2040053))) (node (node (lf 6641530511650192507012) (lf 878307491057238046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 1135001673762045996) (lf 3825639465) (lf 3825639465)) (node (lf 1008928926708973726) (lf 693629114774667272) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889394241)) (node (node (lf 122058542669974) (lf 1144008872681259052) (lf 122058542669974) (lf 122058542669974)) (node (lf 106115557073053) (lf 1116987276057837612) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175128745) (lf 1062926486464200716) (lf 16175128745) (lf 16175128745)) (lf 3375413)) (node (node (lf 97318121824393) (lf 1144021520219095098) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 6862963506918730334248) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144045712696983726) (lf 8707601874500905631764) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539315)))) (node (node (node (node (lf 1204363) (lf 83572548526104) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 1144021520621748288) (lf 3020201997) (lf 3020201997)) (node (lf 13490495625) (lf 7084387492795500675124) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 882802294323183642) (lf 2007219) (lf 2007219))) (node (node (lf 147337511018500) (lf 1135014318682636312) (lf 147337511018500) (lf 147337511018500)) (node (lf 417827) (lf 1144039662764933220) (lf 417827) (lf 417827)) (node (lf 16711950551) (lf 135800692932644) (lf 16711950551) (lf 16711950551)) (node (lf 8658067565) (lf 8191246189211708604484) (lf 8658067565) (lf 8658067565))) (node (node (lf 1677910025) (lf 810740301231980584) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1144024266179592264) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 999873890375827464) (lf 15772459235) (lf 15772459235)) (lf 3195149)) (node (node (lf 29140078370853) (lf 1135002772938129454) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 1026922980091658298) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 90165322481678) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 105562781081664) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 1144024269602144328) (lf 130304812884133) (lf 130304812884133)) (node (lf 663623) (lf 9298239993616737894484) (lf 663623) (lf 663623)) (node (lf 8389566517) (lf 999895885306118180) (lf 8389566517) (lf 8389566517))) (node (node (lf 11812348040) (lf 107215269888064) (lf 11812348040) (lf 11812348040)) (node (lf 134702859460773) (lf 1135043458626453624) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008923978503880856) (lf 135802974240838) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023595583) (lf 1071978764487606352) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 6862900449933387776138) (lf 1035920282600914984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 9150395792063801491480) (lf 35738222026805) (lf 35738222026805)) (node (lf 125909316706469) (lf 792723703766220812) (lf 125909316706469) (lf 125909316706469)) (lf 3490073)) (node (node (lf 8412490009117514285188) (lf 1026927929504596020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705601592) (lf 1026937273742819412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091621) (lf 1062952873400696846) (lf 139104396091621) (lf 139104396091621)) (lf 3195229))) (node (node (node (lf 4764852231) (lf 136352529252472) (lf 4764852231) (lf 4764852231)) (node (lf 130853696299174) (lf 1008923977362178134) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698602707) (lf 81367283171342) (lf 14698602707) (lf 14698602707)) (node (lf 1040503) (lf 1062939679261327396) (lf 1040503) (lf 1040503))) (node (node (lf 46732801155093) (lf 136352529350776) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023609) (lf 138548935262332) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 2080595991) (lf 900827139401121836) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187757) (lf 1080956280015552552) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911075) (lf 882782498147827724) (lf 16040911075) (lf 16040911075)) (lf 3326245)) (node (node (lf 15503515783) (lf 1008908580441292858) (lf 15503515783) (lf 15503515783)) (node (lf 1459212463588810756) (lf 1135032460892930148) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7584210991) (lf 8590589966) (lf 7584210991) (lf 7584210991)) (lf 3244397))) (node (node (node (lf 110511187370117) (lf 837753102903230488) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751766673) (lf 1080987068958376032) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 135805524606990) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 108863463358534) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230220957683957892) (lf 963857191004717086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 1008905282241953844) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 6510092319) (lf 864786795295408174) (lf 6510092319) (lf 6510092319)) (node (lf 139100905971885) (lf 900815593455288366) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712081637) (lf 81369229328398) (lf 16712081637) (lf 16712081637)) (lf 3506485)) (node (node (lf 97318121808009) (lf 954870336271843392) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 6862972516317008347180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186193) (lf 1062946279015677972) (lf 70926084186193) (lf 70926084186193)) (lf 3424633))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 1026926277485690944) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 7084387488397454164012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 8781532965983954173972) (lf 16175194289) (lf 16175194289))) (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030800529) (lf 1144037459983581280) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038163) (lf 8590909454) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 122057602891870) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1080950781316562974) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 1080966174814896186) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 7231970428395444469768) (lf 6510338129) (lf 6510338129)) (lf 3252619)) (node (node (lf 158336117375006) (lf 963865987097739310) (lf 158336117375006) (lf 158336117375006)) (node (lf 9298023808194401632412) (lf 1035923582276649006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369576617) (lf 96767358222350) (lf 15369576617) (lf 15369576617)) (lf 3506487))) (node (node (node (lf 1597603) (lf 107212988088350) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 1008916277022687304) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679499) (lf 9371846811632964010042) (lf 1679499) (lf 1679499)) (node (lf 2056371) (lf 8191246166121964421146) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 92369446854696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 1135033559263707238) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 135802975027270) (lf 15101239497) (lf 15101239497)) (node (lf 139105067180221) (lf 1071964470836330564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 878307491728326696) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254873627) (lf 1135030261064368224) (lf 8254873627) (lf 8254873627)) (node (lf 59930162520101) (lf 738667307118739468) (lf 59930162520101) (lf 59930162520101)) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 864790093830291508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 1008911880117026880) (lf 17114341567) (lf 17114341567)) (node (lf 1126030764565946594) (lf 103365904662542) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 116561319952468) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1026937276360065108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 581647) (lf 891787497708085256) (lf 581647) (lf 581647)) (node (lf 16712114405) (lf 846766898489557028) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 117658214293590) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 774702708455473176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 129750358917200) (lf 16846151899) (lf 16846151899)) (node (lf 115457101795695841518534718) (lf 1071978765695696990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86322065875085) (lf 1116999921246863400) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 1008893188419354654) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 8191093036038052151308) (lf 16443547813) (lf 16443547813)) (lf 3293467)) (node (node (lf 3154452519) (lf 1116991672963498036) (lf 3154452519) (lf 3154452519)) (node (lf 106115624304824) (lf 1008923974744932438) (lf 106115624304824) (lf 106115624304824)) (node (lf 9298240007368016167116) (lf 999906875724562446) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 85772108652568) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526737) (lf 1117010364661170262) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704818709) (lf 103358119960590) (lf 5704818709) (lf 5704818709)) (node (lf 2023655) (lf 882808892869345340) (lf 2023655) (lf 2023655))) (node (node (lf 10182981059645284720644) (lf 756691608145297438) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564823) (lf 810742500590780460) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 891787497707782152) (lf 140202833862875) (lf 140202833862875)) (lf 70927023743041)) (node (node (lf 6375596047) (lf 1026927928967725100) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021045) (lf 864785696924631084) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143297191) (lf 8707754992490189996044) (lf 131407143297191) (lf 131407143297191)) (lf 3506473)) (node (node (lf 1333096278779019300) (lf 1080966174479351866) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8412634141899923931268) (lf 1144046257217454192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735727) (lf 129750962896910) (lf 140203907735727) (lf 140203907735727)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1080969473014235200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 9371783753541599313964) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 8781541973183208931348) (lf 958547) (lf 958547))) (node (node (lf 7379454317793767399556) (lf 1026927927625547800) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855234388183685070992) (lf 1080989264223535204) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430036119) (lf 98416626106394) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 882808889648119868) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671562903) (lf 1134993976845107230) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 1080969473349779520) (lf 12953526441) (lf 12953526441)) (node (lf 1056865) (lf 8191237149027105013768) (lf 1056865) (lf 1056865)) (lf 3482023)) (node (node (lf 319523) (lf 1026927929101942830) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 837768497206870068) (lf 4362592315) (lf 4362592315)) (node (lf 16711753897) (lf 1062934181702746126) (lf 16711753897) (lf 16711753897)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 107213927612460) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 1080973871060746312) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794187) (lf 9298167929425630068808) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 1071941381092147226) (lf 2007157) (lf 2007157))) (node (node (lf 3154370575) (lf 95667981738030) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 1117024658312331376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 1112497972765573188) (lf 14295834777) (lf 14295834777)) (node (lf 139105000128700) (lf 999907975236288582) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 828746454143238280) (lf 954870334661230632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610971) (lf 1135039057157390448) (lf 138001528610971) (lf 138001528610971)) (node (lf 13134604257418382426180) (lf 76971182768140) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178773)) (node (node (lf 99517413531813) (lf 954862086377865268) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 954873082634993736) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 122057602613262) (lf 68727060930605) (lf 68727060930605)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 123158389719136) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 1080980471888609364) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 1112479277309526028) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549845) (lf 8707745998485074772004) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 125354795688036) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 95667981778990) (lf 466967) (lf 466967)) (node (lf 1126021967331868826) (lf 130849870561360) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1148555360443678942)) (node (node (lf 846763051944411276) (lf 1144021519011135528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810925) (lf 1144001177240715294) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 891809492638416908) (lf 134705543946405) (lf 134705543946405)) (lf 3277089)) (node (node (lf 11745435815) (lf 1144013270727770164) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1144031963566293078) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 999907975236206606) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 878294296514854936) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030849705) (lf 1144031962425442390) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916693) (lf 108859637678094) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 999906881227702340) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190661) (lf 878300893987373086) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361316282518) (lf 1026915282704957484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 1071931485486956552) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 104464276209814) (lf 1116999921515298860) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115557138605) (lf 1008900885000749100) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023721) (lf 76974404534284) (lf 15504023721) (lf 15504023721)) (lf 3260715)) (node (node (lf 1333096278779002888) (lf 1135009370007896122) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 5839069255) (lf 6862963501421172195358) (lf 5839069255) (lf 5839069255)) (node (lf 1080995317913796782) (lf 7305649324896429572116) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 163831125213218) (lf 1135012668542779456) (lf 163831125213218) (lf 163831125213218)) (node (lf 13490512009) (lf 9371846803936382615596) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 8781713109969049321492) (lf 2056437) (lf 2056437))) (node (node (lf 17985282052) (lf 1116976279800709144) (lf 17985282052) (lf 17985282052)) (node (lf 1466419) (lf 1135032459752079460) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 891811143516471332) (lf 16711868629) (lf 16711868629)) (node (lf 8658067579) (lf 103362683600956) (lf 8658067579) (lf 8658067579))) (node (node (lf 14429708439) (lf 878296496611885096) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 963880281084444744) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 8707754990291166740488) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 1017911383462019235) (lf 1080971124630487086) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 900822190525055034) (lf 4228341807) (lf 4228341807)) (node (lf 1117019166727536808) (lf 846766893925957646) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 107214464483380) (lf 4630618117) (lf 4630618117)) (node (lf 130304812916909) (lf 1135017066589290568) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 9372026963314640552008) (lf 13758931085) (lf 13758931085)) (node (lf 8121131061) (lf 882802294994272292) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731932296) (lf 102265051504698) (lf 9731932296) (lf 9731932296)) (node (lf 101716973625493) (lf 1144046256076603504) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 108857020432435) (lf 16711950489) (lf 16711950489)) (node (lf 2089087) (lf 8707863110767084290118) (lf 2089087) (lf 2089087))) (node (node (lf 155035032076315) (lf 1008913530189774888) (lf 155035032076315) (lf 155035032076315)) (node (lf 1126003273486450842) (lf 6346391613663047041048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789637) (lf 666609716033650700) (lf 15369789637) (lf 15369789637)) (lf 3277079)) (node (node (lf 125906229436549) (lf 1008905281906409524) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592317) (lf 1144024266984898632) (lf 4362592317) (lf 4362592317)) (node (lf 1639378441600868396) (lf 891816085010481166) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490135))) (node (node (node (lf 1543577607) (lf 131951060148336) (lf 1543577607) (lf 1543577607)) (node (lf 131404458762415) (lf 1144030862913814612) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 98415686582284) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8707755005684329529380) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 131951865454704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 123155772473440) (lf 1564857) (lf 1564857)) (node (lf 23354900576) (lf 135804585246814) (lf 23354900576) (lf 23354900576)) (lf 70927023841401)) (node (node (lf 846763051944411276) (lf 878304193461829676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11658900734477227950124) (lf 954855490448949288) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 13208400242012121219110) (lf 7305757406889440149516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227941)) (node (node (lf 15503515811) (lf 900827140340645946) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1135030261869674592) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 122052099571726) (lf 62129856897071) (lf 62129856897071)) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 878297595049787416) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751766697) (lf 1035951068926492768) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416725) (lf 7986610190) (lf 16443416725) (lf 16443416725)) (node (lf 2039993) (lf 999907980739330118) (lf 2039993) (lf 2039993))) (node (node (lf 7822122132367603810436) (lf 900806796221415454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 837768496401563700) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479582) (lf 7231862342004387381256) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926621089889)) (node (node (lf 999903581552459926) (lf 1144021519279570988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472877) (lf 1135001674567352364) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711999689) (lf 738671705165299726) (lf 16711999689) (lf 16711999689)) (lf 3391797)) (node (node (lf 11879653543) (lf 900825487919087680) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789314) (lf 7379472340983537303592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974385) (lf 882802293920530452) (lf 1974385) (lf 1974385)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 107212585435160) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 954873081494143048) (lf 7315234853) (lf 7315234853)) (node (lf 1646729) (lf 9297996781644673400884) (lf 1646729) (lf 1646729)) (node (lf 2056439) (lf 999895884635029530) (lf 2056439) (lf 2056439))) (node (node (lf 95117487743109) (lf 1143997877564981272) (lf 95117487743109) (lf 95117487743109)) (node (lf 417811) (lf 1080990363735162982) (lf 417811) (lf 417811)) (node (lf 15101255833) (lf 107763951239219) (lf 15101255833) (lf 15101255833)) (node (lf 70926889492541) (lf 8707755023276515573828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677893641) (lf 878300894658461736) (lf 1677893641) (lf 1677893641)) (node (lf 4228358203) (lf 1008923973939626070) (lf 4228358203) (lf 4228358203)) (node (lf 15504007331) (lf 1062924286098538504) (lf 15504007331) (lf 15504007331)) (lf 3244301)) (node (node (lf 55528357437477) (lf 1135014320159031342) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 1080966175620202554) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 999889283538255886) (lf 15906726115) (lf 15906726115)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 107215269789760) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 963886877818667092) (lf 130303739076749) (lf 130303739076749)) (node (lf 778321) (lf 9298240000213807661152) (lf 778321) (lf 778321)) (node (lf 7852564565) (lf 1062946280089419812) (lf 7852564565) (lf 7852564565))) (node (node (lf 96766755176584) (lf 109961632899144) (lf 96766755176584) (lf 96766755176584)) (node (lf 134702859460757) (lf 1144050654123114616) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117010369560772760) (lf 1112518863621029958) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 115457138711704186634747998) (lf 122054381387856) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8043492070650799079562) (lf 1035935127954047016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 9371846792941266337816) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 6936714439023520940044) (lf 16443613413) (lf 16443613413)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 1035926879670681652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 1035944472997576788) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507057823917) (lf 1071960072789655566) (lf 132507057823917) (lf 132507057823917)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 138548129915004) (lf 10134560903) (lf 10134560903)) (node (lf 130854635831471) (lf 1026938372113596502) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430134419) (lf 84665818103822) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 1071946878650286116) (lf 974951) (lf 974951))) (node (node (lf 10182836929063844724740) (lf 138548935221372) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564851) (lf 963857191340261406) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 630578719991365640) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808625)) (node (node (lf 2080595983) (lf 954870334929666092) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187741) (lf 1134999475544096808) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007367) (lf 8707745985290935238668) (lf 15504007367) (lf 15504007367)) (lf 3375401)) (node (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259681832964) (lf 1080990364876013670) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 69826438291503) (lf 1062971565098647566) (lf 69826438291503) (lf 69826438291503)) (lf 3260781))) (node (node (node (lf 92919001391241) (lf 864774700667502616) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607917) (lf 1117015862219309152) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672326) (lf 130849266098190) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523833403) (lf 122057602613328) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230220957885309060) (lf 963877533244899358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 1080962876280012852) (lf 8120705081) (lf 8120705081)) (node (lf 6510338129) (lf 8707601867903835865096) (lf 6510338129) (lf 6510338129)) (lf 116061638510497148659695712)) (node (node (lf 6510092313) (lf 878307492130979886) (lf 6510092313) (lf 6510092313)) (node (lf 139100905971869) (lf 954858788983832622) (lf 139100905971869) (lf 139100905971869)) (node (lf 16175112393) (lf 999880487445102606) (lf 16175112393) (lf 16175112393)) (lf 3359031)) (node (node (lf 11879653541) (lf 963875882702389312) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 9297942734051098345516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723052) (lf 1071953478270435348) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p31496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2447a7476799ce094c68c450599ca094c688440b9106071c00a85890ae20fec213800d004215f41f38675085e007425284b1096e11847988f3b1ea20bec0f6875f0ece1c4c38887b10fa61e942058a5b1516291452f8a730cbe11541f8850508fd296e52d850b14ed296e32f85170ab20fc42888a5a9ea3282c50389ff1eb227ea79dc01507f6109c006802107ce0a240448f3a9e630084218801f0ae215f429085890cc63cc2441c1c7002a16242b883fb004210c400f857d0a42109c00683e70cea198c217801d1ea2220c25284b1096e11847ad8f31944e3d7c4fb82891e613d7e37a86e9146e28ec34086d11ebb0b7c3164f5b80d62a7c424884510aa21447acc3f107b23d5e75082531b853d56503819f12b1220e213800d00420f9c00f8883111a224451f85170cbe0a0414481bd10e221fc0cf82fb03ce1d7c38987d30ab2101c2028e4a9ea301ac048806f1e9f02dc4204f3385420b12284c50901223cca164c2a1059114264a081c7002a00342848f51096e3d3a7a8c09301223d447a9cf4702a2235a7a8ca7b0a163cf27a7c08b153e215a79ecd2104a633a254fc091016d14262598577097212b42508a7b153e224c5268a630cbe0c0422a810703da1d7c38987b10a12120279acf3d1e693d3600a800d083e3cdc0444f4b8d021aaa7a4c841147f01bc40e440d8d3a39c2205c40b081a28fc1f88a8b07b2292251fca5f07b228fa7a3c015001a3d16094808a9aa7087410f8d529dbb1a3476e4e3f842227aa69ece3f044a34f27a1c24706de06fa79ecf3d0ae23d1279fc41f01113cf679f8091002a003479e8f43084e008400a800d010a216c42a857d0b120f9c42883fb1082340c1f88849092e21141ec8d009e7b109c0108015001a3cdc42d857d0b12129425883e707f63cf279fc4270122008400a800d00d602e442d88290afa15c42c483e710a221541fd884100de207425284b11092211466ec3f107b239aa12fc09104be174c66e8f350c0617942f38f3f00d602e44148f4710b620742c4806f10813d1e048806b01722154431842f084e008400a800d1e8e0fec42d857d094a12c425b83e709e621044288849108a213426f83f107b23a727a3c09100d602e42c4885a9e7f3cfc7a2cf3710b53d0e05c8f41883e022a79fc091002a00342be85891e7e022c05c882910a2215432f80910172072476587d30e261d7c7a0830110393d0604880b903d606640cf824710593cfe00a83fb084e003401083e7094a12c479b8f3d8112210479dc85110aa212442283d91e730fc46854f37812202ea79ac091002a003479b8f350176022279ac0911e693cde048841f1e6b02e442b4cdd84be02443038aaf19ba3cce03580b710ad3cbe0cf81e699bb181c4a085d319ba28bc2bb858309722a7c54788930cbe07241808ecb03da1f4c409875e99bb181c4a085d319ba15b454f865f0392215c1388a0f05f607b43af87130fa6156c1f88a63093a129453d817f112533762008607002a00342ca85eb0ac22adc66e808b011212dc1388a7b1e571ba45074cdd956e3cac53d86e919b93cae54784270802003401083e7095212745268a6307b20fbc6854d0f844a16da12fc42f084e008400a800d04ba3cbc200825f0cce076c13083a307620ebc7998941155e283c55b89070ada3cac1f38a8f14f612dc254849d0116224c5268a6309f601bc1ec84e51a1d3cce13a857110b53cbe12e8f2f04ea216c798c58910813cbe12e8aaf145e198c2598a7b1e563376507827110ad097e12e825f19ba25045578a9f0392198c32f885704e2283c17d8f2b14f612dc254849d11262934531806f020e0fc422a81ed09061d7c796c8130f613cae37a86e915662adc1d88cdf8d021b4266ec2750afa216a12fc4010b2a165c13a826904e62154006801f037a100400a808904be20a266dc09119b6087466c4cdb99be336c2018cdc99b3024466c8cff844a33fa12fc1c90cbe109c200800d00420f9c428883d105a0bec0cf81e70ebe097c28b871310921f4c1f8855884bf125c2528845103a0f640378cf684bb0974172825e9e4f3c9c0704f298326077a793c79f0e671f9439942c385420b0a35ac6b50c2e1ac2792c2a30d0e0cda5fcc2ff05f22fe2791c2a306610f3632786b287930f3416b83c89a5737241128d2a9e430e9c3694f1f8122011c0544f1d89160fe278dc7dd0f3b1fdc3ce44858cc2121276dc04b1db50fee1e883fa9e330244025843701553c5e55f8a7f0dd2284a78ac23101550436087810d09ea10bc014476b900e1daa789c0990e0f1c7c383879d07bd3c4618383c69e1f1c84786c7e50f813c2e29683de8ee314b401e83de8e171c2c3b84f098b3a10ca783c03d07be06a43d0875b8f8e1d6a782c6850d5d3c0e262862c9e0313242194ee7806a3b9c04c4eff8416022277ec31107953bee40687ee9df30b4c3ba8ef790261dfa77ac1fd01113bce08f81829de31dac403871a9ddf08140444eed87661a047704727900e1c9a775c8070e7d3ba63f087c70e453b9e0d38ee58e3e1d5e3fb87569dc711542404ee18cca13b43694edf8cce074c1774edd875a0ce276dc43707cd3b6633285eb1daf076c2b44ed58a2e14c2769c0a102b13b46179829903460d241564ecf841207dc1774ecd85e60cf41de4ecb8a2e155a336c65b0cd92cf617982fd1679) (ReplayFast.packedGroup 6 0x12ac24f83e508c20fe44a848418122210479a89991e921b9c7a38a029e9302445438f47896e3d0669580b69e6b1bf43728a1a933320f437388629083210425b84b913323cc643186e5109926660498091153e3d1c0a888cb130f1b944714841812234ac05b8840926326244b0821113b92106049809110c61b6442f88210a130de40aa41e984be17dc21884270122261c1d381e9133234ac42085090172216c42686770cea160c37883c510be0ddc34088558b961aaa284c841133234ac0f4898704be2154048850890ab34ac1d385f7086210bc0488021003e007433b86750aee160c25684a10a42118442a86f1078e02dc79a8665085e024c49884f502de0b8c175862d0d92098244bc62705dd21064cc8d2b03d2261c12f88971082215604880b71099210669580910de2210434080b710bd210637886771a560e9c33285f70862024436986d11e8217bc42a844f108209c405c4855886217dc2f7801500423c747a48f4d04e20954177848d1e6221040378d1310aa0fc44244f4d8122007c00683c50172207442f884106e60ddc0378835037220b40ce8cfa9e930b84625825904e23d227a0c665074e1b4433b8d2b0bd61bc42fb809107960f1c05b8f35851e0ddc42f48979a5619942fb8a7f0982225c26185990b3628cc378865308ae146c227806f1576312c71fc6810c5934ae00a800d1e8126660f48987074e097c2fb8015001a0c447a68f35024a02241e583c704fa09c471f8d2b14fe1bc44cc4e3f8cca10c436986d50c4e3cf42f7499992da266455d83611c7d3d361d386650972128c53f890b0de21b4c3408aba9e6b261c54f81e9074e199412f885b094a242c3698681109a1bc442f490b885e024c010801f002a003427a810d02dd07a64c383a704be17dc0488021002a3cd425a8311096e12ac24f85990b360fe45338a510a363b644cc81c70a121984332809300d63d1c092816f121604240f4875f0e261ec477184dd0da61b543138f3d8ac60bba0f4c1ed03d20bd40cc89c71e7719541644f35802a00347a08987012202dc42d83a70cee12a41e38cd91db93cc604880b710393b7604880b7104133660498091003a00341b880fb02a1324e33283b10da61b54313825505dd28fe25b885a930f199412f8987076228fc52f8c930d021b4c66c8d2b885e024c00a800d083e022c09284a502de13d266cc091016e33640488ce5816e20f251fc98704be17dc0488015001a28fc6728675096e12cc04580b7052a20f43798d2a92630ec433286d30c4e24c2695c091016e2a2c42f4ce58762199412f85f70122284c3798abb0d021b442f585990b26107c32680b715160a5251fc091017628fa4c3c25f0bee261c1498ce5147f216c2138021002a003425b84a9093a3d3425983e507f2210451f8d051a06100c6804ce5907a336637e884c930f097c2fb8091002a003405b80bb083e022c146898714be19d45458c9399261bf43788a169927280c3798a8295171a0435582370d5d297e50986fd14fd261e12f85f7084e008400684b7095616642cd8a1307ca146c3798abb0d0219342e186ad045e15424c0c9991c7e25b24a8c64d0a36199c218801f001a09c413e85f10ad20b84172862d078e1a9c1b9893d83721542498c093003a00541d886d502e609543b3c11905dd14160ef82ee8817024c048801d001a03ec07b815506f60dc4146425f9e6a097c2188093012214142058607155e17bc2f886770aee15b42b1876712620a4c7a980b6926309f442b49298e221cf23b3ca8f084e003401083e7145e2504218801f002a25a4147828d0b9606f40cf83a70ece224c04589288ecf198c04884b1149a02dc1ec812519260bba282c015133224644ca86090afa15c42c483fb132220c414082890a0a0bec4be4505931a145c48c81c90cbe2604213800d00420f9c00f8015037a25440cf81e70ebe1c4c3e9855907e2261c252808b10ea01bc66d440b9e6a02442058aaf0a0a28cc20f8509816e216a0bbc4f102ed14164a28015001a100428283d70a1215ac1fd8aa312621d9c04580890cbe071c0498281051225b450982fb03da1d7c38987d3127a299c1f8855b0bbe2afc10889eb14b70a8c76e493d942619a424f8a7f1e2e1bd455d86810d9e13c40be890a926310242028dcd04a63aca284c505080218244a2801f002a00342cb8a930cce0f64528885b05020a240de896d033e14240458897125301bc66c4509942610bc24c84ab14fe3c5c37a8abb0d021b3c36883b309e914162008609084e008400a800d0a0a0fec2b583e712522a4c4a28091003e00340de896d033e34ac1298e508a0b1004304842700420034284850507ca14dc2a2846d10b60a04144896d142608444f5892d157e1b7455d86870d5524b615186650d1a18b2494c28110b514262008427004200341f3850581223d5c28282531ac23aac112885b050225b2282c401012200540068dc51a56101c4b6850505020222205cf35084e008400a800d0a1218242be85710b120f9c1fd840b127a24e44948a5b094a12c44988f591259296e4948091002a0034045876710520a0448a87a5110610146b282251d61220e0488d5d044a3a923d2c0910812101c6ad82251d3d1d9e79e850508061d9a205c0151e6a14242c4857107f6109c00680210afa0f9c441840b01163cf428287670806)) (q (ReplayFast.packedGroup 6 0x1c4c38887f90f6e19c43078480816b02d41ae4ce58cb63e52487c21112d10d760f4835d121e1bbc3758a0e921f2acc37c8a1686bb1ac41ae8ce51136285c0bc8fbf121d3d562f183b104c133960f486ef0c6224947aa809100d633927aac3030cb619c4400870f0eca3dc40f781c91eaa15ac5054f718606196c7c9435d83d20d7442f86ef107926763f5876486bb024414080ba816b07a4048835d016a25c437589691ea620b205ac3a703d202d44ce8f7103d20e9c05a899d1f3620c24cec0911f663d4c4ce4fb384e20f2c205c2d904b102d635881e91f9a093405a80930122129c05d8289081605447e440b5874e3e3c0f48091002a003404580b5051208447d94fcd874e3e3c7e5c21110713efe04984ed02e11d9e332801d002a1b44369825f1f7e13b43b34f8f81260a8c346833886bb3e3c1ba88671f1e0dd40f4835d1f93237c37588d686bb0dbc1ba835d074e3e6c13f88a7079625447e0c8b3060a196c14c8637115e22dc45181c7072e04147dec2d30efe1c4c7cac7f90ce13e3e1d381e91f7a3e3c4a486eb128209fc7ca4fbd8432226c37588931f0e3e564f7830707893e3e0f483a71f2a3c447c74fab820e041447e4f8f93de26740e38f8f020e04147e486eb14c605dc4834f9584ca096416c83c4933b2654375899c93df024413f89ef04913e3e1818f4f0cb6024c0488fb305360e5c169877f0e261fe40aa88d70606196c37589cb1f1b18dc3384f7190be1bac42b49ef8122007c006827f0b7e06fc12146b183d2024400f800d1ee227bc4b08a830d623d9c7de83a704fe3e341248243078a16fc18381be9f1b3d9c1ba88ca8d63258454186811f1a280c37c8a7b0b821ac47be88ca9f1b0ddc35a86af0ca23e547c74a8395062a1c36f8f9d1f9629ea4f7cf7103d21bdc37686e11f5624544f78fa51f8225d41bb8f8c922b252448a89411f970ddc7e2c5c10d6927be7d583a703d21bb47b8865b01260c0c7e289711f7a226c13f8f9b133a071c7e48fcb1f9a3f3c39c87130efe0b4c1cb89ef05460d741984fcf8126024409080d902a2237a7e6c093052e0a6414d8f6f13de0dbc1984fcb812201ac05c885e9f93041c0828a6b02ee243a7e2cfab03d21bdc7b8809301223f144b483771f6a055c46b4fc78c061aaa7e2cfab074e199434086d11ee207a47e286030d693f167be837711553eae0f486fb0dc21bdc7b88f6712b2283c50d85c10d021ac41c088ba9ee307a47b88f9d1f563f0e50d86fb150d3eae0f48f711ece1a04298893514063ea44db86510d5e0dfc46547fd8ffe1ff27d4c3491ed914c60f48f670432024c37b86fb141e249429889a71eda0cec1a18f2513a514c618186810cca196c21782a10ca21aac2d485bd1eaa281c31986710ff61c343e785310a2a145c3168a0b0bc61b443678f998766121c27a4f7183d23e647b98fab06763dc4541835b060e3ea2541cfc1150e1b5c5414fc18dda1b845614fa99f7a3ea437689ef1f3608444ce4f9b84e63e6a7d4c3a71f513efe00f80150bc6179c0ef4fa99f520f2a7decfbd14f61bb45594fbd8dd61bdc5414fb393de1bac4f34f9983d23eac19d837906e60d847cc8fbb1f663db44d24fbb91961b844714fb38cca0e9c34086d11eeb3db44db86f71eea270a7ccc1e91f560d8449a86f70dc225341d386811f313eae10c8fab0dee1bb43708fb31f6e238c1d38f9711bd3ee6144885e9f2f199435a86811f2d3ede049809102a93ed600e800d0d021abc327865101f53ece2188427156e2acc35a86811f63172c7d7c64d0d5d3eb653d86df150d3eae049809102aa232a7d4c28910993e9e14488629f4b1bdc3708ab704fe25d27bec37907023df27d1c92910050b2e15082ca9f4321b443c887d1f3f0d0c7b64f9d8dc21b8c5014f858c6e3e127cdc5e704b93e664908941129a199436885e71233084448c4f4f81260a8c7a74f978c061b427cac27d10993e4e0f686711f231d943f588009f1f024400f800d0486170c0df4f8d81222adc7c489749f170a8418382c69f1317041244f8790e209fc4494f85855e3e0e3bb8f818e1a1fec3384f7f86e60df47bec9590df625827bdc53903793de6108897c9eef3db44db4f758bce08444bc4f73926a1bb44a44f719eda3dbe4db86ed13953db6181865b053218dc0ce8f6b8ce20ab47b4cabb0ff53d9e7b38a830dde280a7b3c6ed0df6285a7b2c9610dda25c20b9c3a502dd05c60b882e702e5266633289989ec7024c0488f6182a2236a7afc6230d5505de1d981769eb719443574f598ca23d5e34086ae9ea70a2405d4f51874e0f2a7a7c3a106613d3632b83730d5d05de049811702ed3d2618386570542007c0068373058a1ad42de85c103793d1e3da87d78fd61f5a39dc80d0e751fb638987ed0c253d0679687389a571cec55dc80d0eed254616d82d7012605ba4a2c68d0da52106389877f05a51d8e3ff87628a0b204c3e9425f803e005436886d30bce178c246850483d3097c0f4894510822aec4a888288fd31fac3f44abb8cc612dc25289350dfa1bc4492894913330e9c340890b0da525460488f40908317dc0498091129a1b943738935124a12dc2548d2b105202d4138840b02a2229a0f4c25f0bee07a44208abf0dca1b9c36c8a7f14262aec42d842f084e0244010801d002a003405b80bb083e34ac2cc859b0622) (ReplayFast.packedGroup 6 0x21e6168801500420fe432d848111da26bc4d589b30212115433887f90ff61c4c38687b10f5a3b8c241846b09ca10141f883d9139e26fc4dd851b1db225e4307c1c71ee1120614c865b0126024433887fb0e1a0abe3bb82af067605520b9c49f0956196c049809102aa054419d80d901d604a454f82d102e626bc14c8f8482e70b4432d8635090219c43fc87130f6205cc16789b2890318d4168865b1f050b4618182f912390b3e14c82ae82e7137432d8ee3059e0b4431a865b0ce21fec3868777055e20d2080c0b5093e12ac0f4865b114e230c46383030c6a19c43fc87130f62040426e8ee3090204244514101816a12ac461849f118e11540f48635114e0c0c32d84b5117e19c43fc87130f62183c0b988df1f9204041f886d711a6238c33385e3074e1b52438c6650d021b3a436c2111341219e52b86e313f51cf640687fa8d6320343d6460f88aa196c0b983f111a6199c24088a302123b8c26e84e511c61a043678f210bc622ec37c88d68903024c0b8810f09da05bc47183a50dc622ea0b9c093090611fc08484dd02e2228a080c8df0dde22ea05ac1e9016a04040b984810dae237c049809102a11206049809102a2238a0b9c1e9016a04040b986b1003a003406c8481129a2b0c37786eb0c62286c55b860f0e7a03dc1b88fa707911cf6182865b094e125451d8a6f00de041c33886119f460482307c0930122007400680f5139e055419d83750bd73db44ba448183d202d408081730d62024c048801d001a1b7c37186d71566285c4a48481139603d40aa833b06ea3db44b84481803a003424080f706e23ee41e4448192920364182865b094e125451b8a6b00de041c09087390e7a1c4c38887b1100619c4307863309062a5c1f8856b154d05ce44d86d7113d040605a81e9003a00342f585090202227c36f889302e603d47a480f682e721ac43c886d02e60cec1bb887082e73d3c1e48fa11f0d04062f58509020201ac76e410183d20c142f586b1003a003424085090202036407a80f702420dcc1838495078e0e947d541018bd607a418284810a12024c43586110242040408281731145184635885eb03d2142405a88f112a20e941e3833b06ee219c30888b291e310bc45980dd11861254475c4fb0a2512060f483050cb61cf438888030902223631a8670890317ac2408509118521ae1508373060e194416344818e7a1c4440181e9060a17ac05a86b10cd6196c32784a7090217dc36f86710c6e166c4e782a106e60c1c16285430d69120628488e30a12125443584808a13024c048850890d73d2439e871110060c1432d8f8d1165120639e871110061ce438987b1060a196c0498a630ce2041c307848109ba13940b889068eff024c048877f02ae22ea3bfc0dd10d517ae05a86b103d2196c2f580d90fa6129c24a877f0df21b8c17f8ab7129a227c51d8a6f00de041c09087390e7a1c4c38887b1100619c4307863309062a6c1f8856b15551dfe50d887f0efe24923e9c0930122007400680f701f60dfc0aa477f860a196c04984a7092a27dc4ff806f020e048439c873d0e261c443d888030ce2183c24084dd09ca05c447945eb812602440a888bb052f024404981510dc6238a05ac1e90d6202d414b809301221f4c276877f0bd624944338155114d219e1bc88a68bd707a435880b5052e1f4c27684dd09d21dfc2f5888910ce3ed2444c093012221f60a888ba90cf21ac19d801d001a0aa47b680f5070225622f5c68110ce3eac43e85eb0c9e3d3435788ed06760de41bb861090cf024c048888902aa219a444c33b06e60ddc43c88719eda21c243ec6810122005400681050bd6193c2538f4d0d5e022c19d837906ee02dc41a86119eda22aa2f5c6810cca0e9c36885d31f1e0c0c00e800d11120de41b980f7116621f414c86370bd6184446948898d02196c049809102aa1abc31786710ff21c4c3d888c31dc6231a43ec091012605441b98fc08eff0ed437c877f02f2224a3e9c6810cca3c84369838d075a0ecc1d8877f10fa1f4c43f86f9112521f649286f912811f4e08283050fa6193435585c310ea1be44f3890f132921d64e9897d04222562435c8bb06fe269a3e9c65b10d61be44e9897d0fa6281a435c65b13ce265454787d38536071c3198fbc8eff23cc37c89068ecf16f435a435d8502091a14bc6811f7e0a5c1ae862f0c661aac2de8a07120605e4446435d852e3efc1ae876710d90d76340866506ba239c36784e907620eb41c682971f7e196c18187d30ce21fe4389877f10fa21ac43a8889038e0424169487d8d02199436784e91f7e3eac43e48e78d9a144a43ec30307620e347df865b0ce21fe4389877f05a6071c4be817911d51f4e14d89d311ce21f21aec2971f7e1a043328f8f0da21b4c2e985e30bce1374274835d060a3eac3b387d30536274c473c17911e11d9e492817911cd0a5e7df85f70d021a541d38f9b1f1e3e4c14b89151232248214bc6651e4213a47cd83a71f1e137436885e306ba3eac18285d30fa60a5c14c8767060e26923e9c65b0c2226444f281c7072e3ef2308c65b039219c43fc87130efe1ec43e982d30aae184424089db073223f24d2c65b12f226940e3839705363ef27cac8130ff13e4e31786330c6e1abc35583730b7a26ea1aec65b10da21ac43a887d11120c0c0e3839705360424169877f0f0e))) (q (q (ReplayFast.packedGroup 6 0x11541f8810707b2120c75087b10bf21c4c3e6852e820304040a78531002a02d4080814f04de198c322858f0af20fec0108431003e16142908427001a0f9c12f85ef0762073c12c81ff0416098c13685cb10ae21b43d289610dfa2562436c9f70dfa289a3d2ccdb0f4a220c4908405043e394a0a7c101016a053c2c288cb155e234c43648cb816a053c2c2810111a621b446548d3886219941d38cdf121e1c3e0e7826b04b1053e08080b5029e215c04882830175053e080814f084e10c41bb85cb001a0dcc00f81c106c20cec46989030e1e29fc4e38a93034616b42888e5c8e1f1bdc4ee89b714e60a6c31b870e924302446b5891d843a3972481c96d0dee2582469c0b5029e04041bc88d3016a0c3c04883cb01760e9c4c3884c91a715e43318431077e09ac14185ef19be3cc2465cabf0dca29fa3b3c2990c6e1d9a44dc3a507951d960e78258820302d42c5814f0b1a1d9432784c302020de44698285062a3d42387c1a30ecd040605a858b0202181c79b8902820302d42c6858b0eca193c44d861509860c54328814f0c5e185c2c0833b0126024400f800d0da20b941d6870f0536232c1c08151038204a41078287109a216c7be81010df6281c0d189a6820304043b3c65b05f23daa3b2c0210862007c05a85810aea14842c5876705ba0c3c3b2889a8ecf02d42c5876705d2199444d828507951d9e05a858b029e1d9c44d837911a52466107891585ca0f2a469cfbb11b51d9e0108431003e02d42c085750a421d963b2825f8d021b4412f8f5c8ecb1a047e3425f8d0210bc4388f990da107a61d885e7039e09820a7c0b503d2162c0a786511eae097a387c9eb13a61bec4ee425f91a607a605a814f05420c2432882c5036606bc21884270b961ad20a7c0931e4a02d4218842f084e008400f801d001a07a40a783170c8a163c2c5858507ca245412f870f14f6270c4f38a4d145e2a3c3b383d90eca25a41a181a31c811c3e38787650ece280c3738a86922b191433185790b161a0435685eb08c2121c478c6d310e221d61d885ee8ecb024413b8243078a0e9c12f470f801a109c01083e501263c94218801f0b96070435688f10d021b944ba8a9b147627cc4e78a57068616b41ec8e8c829f02d40a7826f061e21d43b28a7f0dca1c3c55f476590ea02d40a7826f061e007c006886d122a0e9c1e2827703821d9243ac0b5029e09bc187801f001a2abc43683a7078a09dc3b28919038109be1378a7b155e1bec507426f94be09bc37b8a028ecb053c0498f25016a21d448c891514fe1b943b28abe922b02d4218886d04de1bdc3328681122a280a48cc0b5086229ec55786fb10da283c3328681122b0c3c1d386d1078a09ac487c56f0bdd21d647888750dee1bec4878a0f061e0f141d3886c90eb109c21885cb13d6271c549896d10ea2aba487c8f104de1bdc4f38a0f12d209ac108899491e3109c21885cb13ba26dc53d8a7312c221d60d183430b5a3912137c6f90df629ea0a7c0931e4a02d446988f1029e09bc13d898110ea1bec498414f816a07a446988f1029e007c006890f05ca245416b820f0b0207020a7c14f119524560488f88921f3e5c46948cb919622ec37d88da9207216c42686fb1079053e0498091003a00340a7812901f523c618783a7050a0f12469c0b511360a141e4489b91a63c5a0f4c093012205540f4486d9f5a1bdc3708ab68a631d9c5018531150d1d9e79a8f2b156d097e048820503fe02e442688630dca215a0f4c64f03d23d5c12f4765955e297c187870f874e0f14141885a8bd719942c585790b0a14842e5862d05be0b8436885ef04c60962298c6e714f5097e05a88db0b16238c46586e511ad07a632786af0d023eea0b9c5ef0ade172a080c9b70df6269a05ac1e90e1e1bec05a81011f6e22ea080c25f03d2040405a88d30e1e1bec49286f7141e05cc4d385311efd05ce19d83030cb6024414c86371eda19c44ac87fb0b821c343bb82ad0332091c140883c816b07a438786e10dee097c08080b5062205cc4a08ab70cca0e9c3408f8f0da20f1c4f3833b06ee0dcc7ba896882e707a438786e104be040405a81730bd621ac07588e28bd71b844a68765139e0cec1bb85ea82ef196c31a8ee30ce23e543d84173862219944cc83a70d0205dc36883cb02e61814355476581263c94370831107920f1c1d383a313e621b47d2470f84be040405a81e9126a1c3c3b28a870dbe29ec478810103d202d412f89350e1e1d9454386df14f60c4400f800d054219441b983c9058a226c3b381bc91e324d44db88f11e9e27bc4ee8f9f12c123c619d83771eda25823b2c311074e0f1c19d837706e63ddc4b0470f83d2040449a830304be02d432d809111a6280c34086f914f623c4487867110021c3c3b281e70332240c4db8fa912c2170412382811099240e0cc82a10ca20c2c1628f7f033e240a487c62f0c66240e53985bd0d5523f60f382d31dee1d7a478c1c50392071c53b8f551311234e7ce8fc2913708647d28a8284bf07a4080825f10f3232c37688de84bf07a40808f671ee6024c048815506760dc41ba8f6f1eda3d920b9c665085e185c30e86d304be13d2080c0b503d2024c048810102e60542168c3ad1f1d05ce049817302e2127c25a84ab01b203ac16886350c6e26ba168c2d10cb621e448e8f81055f0a640498091055d) (ReplayFast.packedGroup 6 0x20c4128824f04a63a244108fbf02e2218c2f884dd09d61b144248811102a204c3ff87910f06054439e881d020e0b4c182830110b6162c414473d8126043c075816f106a0eac1d288391d9a20f2389c8090f350436010882501260432010c09300411c3e05d8824802b024c79b8015107a1afe1d283cb05b605ba00acf371b6a2084049817109ba32b4710842f002a218c2798395022e05bc1d583af107220c4193832104a6084435f8e69105a20441bd8813106a1e44766470d826a19ce775871a8a13025c1ee817d8e4a1e3c3d1410d875e0964175816e804338840af8db4802b024c010801f001a00540be817109e20ecc0b7810d109a05fc40e417d904a05f44264481904a05e440e44538252021a157c7ff0ef10a5e06e82ce82e7204c3c5414f8cb619ca080c3af04b100760b980b5003a04040a7842f0a120c3c14283cb074e0e9428984fb093622fa0a7c091016a007412f8173029e162c08082af09ba0a5c22989f71466287c37182ff147613a4511847d821205da229c093012212d43e9815110410a5e049809108a612d43e98151052d114e4fb8a3311ee1b8c7768a3a852f1f4c38988bb11463bb414b42af8a26040212fc287017505ce05a801d0b1605cc387885a82e702d400e817305fe0be412f8509050a0f241b988b284bf1c3c41e4173803a02d40b98509061e0a141e583c907460e841bb845282e704040b9849f0cd2053c04980910fa6054445d82970d0213a436988e710e105ce05a801d0e1e208405a8101003a053c2c58401097e1c3c04980910a1205540a8838106da048c15784811dda05bc43383af04be1b8c0b98f7913a5097e31a80910126054406c815506fe097c23e89ce855f0244049815101b205541bf88490e7a1b8c12f8845106a1fec31a870d055d1cf608480910126054406c815506fe196c4fd89a70c6a0abc38687b30ff63b8c272825e8e1f0a1c79b44818122024c0a880d902aa0dfc47988f911da1b8c31a825f08fb1cf41574453915e22dc10888aa84bf196c12f86810ce218bc31986350d5616f4522425f8cb6223452b414f8202144c0808495094e193c05a801d0122053c2e0825f03d20b4430480bb105a3f2c418425f816a007408084950b1610bc27d895104be0a14143883d10b61b8c431425f812202ec42d88630dc6226c41e414f884e00340108431002a0fe42c083e70b1610bc355868109f615d40a7860b0bea0ebc3b2414f850a09ec0ff820b029e05cc3d289f70dc628ca0b9c9590dc625b20a7c45314750076080801d029e283c0b984a909562abc44986e3156e3bb40bc890682e7024c048817302a205cc00e8101029e283c06c8a4d012602440aa87d306fe12dc4e18aaf05e6190c2404173803a235a0a7c50911ad007608080b50862109c0a7801d0952193c12f86650d020e9c35786ab0e1e337c1bb8172803b02d40a7830f0a1200741d383cb0506208200ec14f016a00742c2825f8a12097c46d44538f4a25d2137c2e7025d007605a814f0202142400e825f8dbe238a00ec43108a617b412f826f0e26163c24e84310bda142446788bf11c6007446344538a1215e446d425f896e12d42c8401d8042005423e83ff084e00341f58509003a10042c884b701ee21ac22983f10baa097a229c991137e292444885db01ba0f64703426f84d6097212fcea107b2230a0a7c14f020202d4218842700420054006825f11e63bb450d86df1426163c2bc84a9093a16144fb83f907ca282c2f689fb13fe281c1f885d507b23a8212fc14f020202d4218842f084e008400f801d002a00340ad826f1426163c2bc84a9093a16144fb83f907ca282c4fd89ff04be281c1f88a1b09f60f642728e9c84df053c08080b50dbe286c332868108a609ba3bbc70d0eee0b3a229c49513fe005401084a707f227dc255864f0d561abc2188427003a0034444846f08a621b42e5837d01e9114e2b785c30a8614d450589590c5a0fc43d8426f8d021994218842f084e008400e89fb08a627fc230810904de13740bb82f9134e194435786ab06fa172c15085eb8a6a18b2137c9fb08a627fc22a8021003a10bc23086350cb6024c04885eb04de15bc2bd8651140e27dc4d383d905f219c43fd870d0f5a11ac06c887c88a718d434086650cb6126c24f84e913ee21fc36988710bd60c1417385610ade19c42498a070ff6114c1ec870d0f5a11ac06c877e9107042422a84828a633da4167414f820202d437c8531029d21b62188427012602440aa86ab10af0e042e545318d02199421780930122008400e80150a6219342c2856f0b0e28cc55183fb0bd613a43558a670b86150c29a83f112da1ec4316846108de3d823d8c091192e087462945318a6212cc25384b50e271f4c7b145eb8d02199421888f08a6310c421784270042007c00e801504be15e451985311e3a1584438453195261a04298861b0c5e193c3288a51138e0f642f587118cca13a436982e7092517ae52880930122299c22a85eb0efa1c443d7846b01b23d822f5c09301223b444b688db07020552298c6810862109c35786ab0b960e0446d426f8d021994369887105be1574316425f8d02164432284a9093a11842f586aa829f1b9c37c8101016a10c42138021002a003455f858f0af212dc254849d0b0a0f9c51d83fb0bda2aac44f8a5714de2a6c32f85170c7e)) (q (ReplayFast.packedGroup 6 0x167430185ca93b7276c4f7c5a10b3e27ae23684730c59279e3d187258e4a025a4f2c6090a86172a4dbc04508ea26da4eec64f0d5d276e21a86090a82172a39fc73f0e79274e0248231014d269e01d89a6939f0bbc088c111022a00a239fc73f1035272e00b8086938f063410946298ca611ec3148550938715841fb49bf8552238a4dbc41b07c926ce0318028935f122c1fb49ab81ee19540da830b1e65269e2da8f1b1035269621b804b01511fd60ca87f492fb1f2c3ea48af84a6084a441c193005120a6019809c8a9f013c1f5453d8a7a153c316481b88ce0f82406c97d05dd021602181fd0109202e067813e900f00ac04b47ff8ac217ba3fac5390aba14823f9c20501151fc634683ad0665081e2b083fa83eb07d410382ee8e3300ac38c47ef806e3c4a093c041024d1fae33088828fcb197c41447d181223c523e4c65f1d95156632f85588ab7197c2ad45558cbe15522abc65f0aad11fe330847e8f2f1984771466f8cb619ba338c65b0ce1120e33084828d87197436146c58cba1b12363c65d0d8d1b0632e86c0855b0a6415642b185320ac23c7c2a3115d1da63cb87688f031ffc3c0472d8ffe1cb23b9c78f0ee51d763c7875c8e931e3c3a447358f1e1cd2066c7c901991ede3e487b68f5f1f243d747cf8fd61f423e5c80d0fdd1c2640687088f8f2034405478d901a1f3a28cc7c70a311e1e3e3881a8f0b1f1c3c6410b8fca042a382c8070e09184e3fa86128f071fcc30947818fe2184a28cc7cb0a310b4e3c382d28e6f1e14169472d8f060b4a395c78105a5042e39b810a819b1cb406647098e560332004c70900111c163828008902b01141f34811879e20423e9c09110290e7e1cf87d29343199466f46d3879e1b4a4ccc6651e4126561818bf88283024c0a0413d812604f20a1c09302850516049814487ff0f441ff43f787a20fda367c6650d9d264617f8b3c86730a8c19c433785460cda368c6650da104fe049813e88c30f4c23040ad812202b2053c091014d0f961e783e48dab199436a40d7854e035a163c2a1058d26263338ed68ad3199c2b449878c823b421fec3d107f90fe61e883f88a430f5429043e3879e0f8a1f5c3cf07d50fa61e783e887cf0f3c1f34197854a065a055c091015502a604880a8892719a42494981879e3b6a4bec2b701e9151629b85450c592096112882492f301340de4975806e08ac2968f1290c7017c43148fd844a0262431c06105dd1c664318073060223f2047c78f0e310236046800b011d25c635184d692db016c431496985a6184c77d87808387080c17741bb838600440dd4961823e2cda4acc8450b71083610682ee901303ec0a9478985a61e5c3c4474190121d023fec7fd0cd925462cd85990a3615a24a6c6450d59252602182050385251638a871d90121c724a0c3cf00a20f9a49ac69d1d1d24c65028a1d0dc228523e0c7c10fca1e7a492c68b05892486050883e921f1a84485c50f09ad0cd61518334920f0aa407d49038d4623c247cc549037d23de35185b691e7115c31648f18fbe16da3f7c7ef0c2523b609c88e7800e085a471c047028e033c07e48d3803206f2465c0190371231e390874f03111fde07287318fee1cc239fc73f100e1e62461c1cf04b50cce151833291771cfc403874a8ea71e3c3a948b78b4a168c31647ad879e011420d83e68e771cec3d648b38c32188c35948af8d0e0cca451c3d50c59227e28084d691270c3c1e248918ed61f6a446c6b515e91c963c787248e9f1f943a747bd90121ef23efc7df1e1a135a444c3cf086e012c2a483e690ff00ac41c487d8056026243cc6690cca13ea436c6690cca13ca433c4151e39218e01580748e1b20b4062870c8e8b1f943a2485f891613ca3f0c7db0fc2201c3e3873f0e46008241cc8390131216e23a80f690933ba404d4845903a1f0a41ec2a7054a00a241ccee90b6d20d62b0841107f520c63e284d48a1300dc2844127841a049c045482d8066025a414c1c91d952096019809d1dd216d240ec7c70fc1205621b80ac8da701441f445e18bc210ca198c665075a2512162c6650da506ae1518363058e0b14198804d0356033c0144811808a106c1f447d38cf6197436c85db0d811e9615080eb06160b1a3bfc18d1dcd1c5e2b181de8e1f0c4c1d383c48d7f1fdc38b448190f2236a217c8b7068e22aa1e1c3790791005608680151e6e007442f40158902024c04880bb109a005435f842f103a05ec3878951074a0f0c0b7837506be0bac416883904b20844418442f8efe0054240809101762134217849909a22112217c42f12160e9c279477f812605c43bf870e8d7f024405d8820802b120404880bb109a20f437a80148903024424087a50fa61dfc35f842f10220f2c1d384fb102a0f2404880bb1042125466c48158d7e10bc3e9877f10220f2c1d38813893e13ea408c10d061e02d23e9c6bf0e1d1ec61d3831307950ca614d83288d7f120404886bf0f4b02ec41e479b85b60b5c0b746bf81261afa240c091021a1b742408fbf0176218a240c4810e1d1e2e409881089030434377815b012202ec51f84808e1f0244387477f81261dfc70f815f1b5d1dfe049816102ce361a3bcc16902691d9617383ca8e7b031409a44eb82fa0262086c09101760052010c097000204d200acdb5195a32ac2188093012200844128015021a) (ReplayFast.packedGroup 6 0x9ee218842701220c240d7824304963ccc13d86550ca2171a809cf23066e0b5c30b8f32a023195c0798f8a82af024c0488156909b213c426802888a70104229405986ea0f2202bc05700b1403e1598203037140360a38f1ea0130124804500b885617d2804c23b0159401e175820e85870c2c16147778e5619043bb4ffd9ffa39c2802c0630111400e190821686a305e41a85001825202327ffc64b0f493ff6752860708823aaa746cd5f04423a32469c00b11a53fee0af81368e8f1d1c7fcc70b042d3fde19081389feb0aec0dc4f6188463d827f9c04507d10e6614d83990f113fc60e485598a2e15627f7c3770d693fb62a18439047e27ca785c03d1e161e84385881d0a5a063410f8f07042e16e4154831d0d2a0e227f5c03108120f727f4c03707b93f867f08e1489a71f042694fe78a861722392c4d70e4a1f1278ec3d1081e3c727f2c3d11e393f8e7ca809a9fc3110c6c14941882225027efc1090f2d0ff603383fc953f019454f4fdd886e0f927edc3b302893f6603f8315025d3f5e402867091270a0c4494fd580960faa02cc05910813f4e0ff81ba9fa3008c00880fa9f9f079c7e6cf910ce1092605082489f970a241e44fc9874a3efa7e3c3d1086525a628b89689f870a0c1e44fc18506166a7dfc311078d3eee144859a9f7319c43c687fa9f6f067c0d0835895eb002c57a426f862209bc1e34fb584fa0f227d9c04d01f6008c0df4fad82be04d2603c2270139300e5698ad507b22b625b3c64f0d552c1e27683b30da92bfe57f8b0f067a2c1a5b1cb6516c60cf45b34c019802304c602833d181930066008c07068a300a600c341069630027d4c0f11f513eae01b80988e0f00dc3834fa98cae0b227d3c05501613e9601d83dc8b572dcc5b885ab16ed3ba631b8ee889d700dc27583dc9f47110c6d54fa18cce19942f64f9f80aa01d27cec06507f53e6e02680f49f33218c04545b588a216d4200852307d10d5e1ab835505e60ac27cbc82d1f2b3c3c26a4ecb807e3b2a7c9c7c109b13e3e3a487c49f1b0f743e084d49f130ad407a4a83806e025a397c11f018a03843978eeb15053b2e21c8eca87f3105404584a507f134ae1588d2b02413e1e2be81bc8ba318cc33645c98b9210942e84f8580de3dc27c1c4e9133120f6264814083ab00a441e81d505dd1a16341868508652fe6027840f17f13e0620487ee9eff18dc3384f7d86e20f1a7bcc67b0d813dde1d885e713413dd61bf87a49ee716742e64f6f8d020b127b3cf67150d3dae11880ac9ed311845244f67887a110c6db47d180921f424bec97d0fc93d9615681e71ec726743bd4ed19da2202a7b0c42d0b953d760f38ed50f1a1d82193c02d064d3d5e264814710153d5621e8e8a9e9f198c2c94a498ba2172c3418a489e9b07fc1198294942f08740c68a169e9315044f9475d8eba1f8a3bfc21d0efd3d1602d8a37805628da0d3c18d034d3cd600b808a9e6313240ba4f2b8166274a790c59d0be126ae02589aa866b1a1c19a4f17802e03ea29dc4c7098a14ea78ac047086e2cf2789c4c708653c2601e852d07c1123e24783f89e03122c20989c29df7107c0464ef787c2118c65649ab819e238c4d587d2944f10745134b3d88322cf26c3c4751b0d29ce0a18a73027d219e03183d110cd205603188149de31a7428784da9dd30be43374ee78f3e1e8c399808f1dbb3b740704ecd8076016c7664ee38826081a76ec00300e5282e1e88a0a995703146554edb8d1a0eb43684ed7849a0ed4149471580aa00ec38a4ed18756050a766c4050e2b0c9c38a8713144700ec5114ecb81663a5611c80aa9d27168c4f5453b8a76152c3164e91805a015419387150e822a0a6c3c40f07c927be0eb851f032d205620b8206841b01141e78435102a0f9429d89ef1b0e27aa0fcc1f904193a3e096812505dd39a618582c69c431cd43e24e0787b228226dcc023018206fc15480de9b6b140c26a4d87899a10ca66fc0cf0285336e21981430d1e0cca66cc7150e3a201a248c0d109221182543ca871b7114de1f283e70a6e27aa656c0c1000e03f415481a8835b06b40144cab82c204d251bca37064d27de21a89f6949b29342194c978c9619dc7994087810e2cdc0454c53809e2fe621a8b3d88ea0f9245dc8bb03052a1e2238e910826112c749848b150e0fda59bc20b01752bd600c81be958721043af81ec957f22dc53b4ab78be215ac2fa4ab38256048c1774aaf844a085c778809a95570f447844aa780823d12551c043010e022c0fe80ba953f019c1774a87889a158474a4a8382be1cf253fc0c501c129ee243846094ef024c7804a7387561e3a4fbc54d13ed29be02a80728e0f1c1c04b4327823e01ca192c325064e25a2535c5610b29299e21c823f009202b2531c17d1035297e399872087fb15941fe4a27886a289a52bc0f50cae03da528c3a3078929362d08a498b3e18b2522c655059522be10e818d115d216e027885a92f310d44bc4a3f8b3a180c3ff4a3b804606f24bcc54d128103fe4bc82c681f303fc00780f88997132c3164a37928a025a4fbc59d046627da519c4670a1128be23380e0944f150440a4a2388ce0f7250bc705142d287e2a08a1b8832260250bc71b0139284e20883e68bd714fc2f54a0f87621b42505c4131e39280e3eb873693ff3bc410949fb8b3a27de30285ca93e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc03a811b03c23eca068c46f01a14166511846709a5415e243862c8d1f1a3c19b40d181a229ea3dcc3990f7141562318fb2a0930124824505381fa008c0e04cdf828e337a672c50519c93b5676a87c90a0a1f32828c37b037d1fce021841f0fe5413e3d0881d0b7519be7c8866ea09b10f4825c43f1ced412611d9044a08f110421e8eb8a08b053405350418642302281dc41f0b35080610081f105dd40e645b85f0a06b107c55350318292050a49cc41f127140b610f89c687b7118c1ed42b78086080415b4a2f8062047c0628a2ea04f069c3aec75d0b71404e2878eb49feb08ec15d814d07113c3e2b185989e0f08ec54d41c383e6070a15bc2b703713706067814701ed36d62338db49a4b13248094d198a1e0eec0c341ad836e06b2642c1bb10d60a5251dc00f147507ee0fd82b70375319e0ac901302a9319601b84d71e1e0272631c423085a173262fc0370642370262ec441087a346227fc4ff0a1634920bec17d1445310e3048fe6853b0a9c1518142827311047f0405d80ba086414d829d006e370202ec13900ba3192549c0cf0292013415d80fc8fef13342654367884610b42e7435388023f9209cc60900ba31cc02e8a931886102480d805d0272319c2e4869500ba0a6c14c8037012e1c8c642878506a504e602e813918be1fdc62e8a93188631cc204836700ba0a7414c85230a863c1c6314367819e052430482991ec217240a18367205a3fd48138ae6a05b025405b5027843a318a80fc6871eb54056009802703710ace15981baa027033c0a250118caa3cca7a7c6671e9d3fd62a18f4d03fe17241b981ba86a70eec1a94fdd860e40627eac3c105293ea63b6875703513c1e10e8f069f2f148c7c4c6950b913dfe15d81ba95270174549844118e52a4e6398a93102a10f46354d2b85ee34aa50bc035142d14de20c85368e7f00ec39f43f980c60fe24d5c9ab1c8d3df637590409eeb18cc338472f805a1cba7a6c6091e993bfe1838f7c93cb08cc4f240cd853e0332384c29f0e11206e01d881a937710e44dd4ef58736407a59ec04f16793b9617c8f7e94f7131453d4d87809e361a76ec37120213a661b990389d2f012c7ee4e47886e3f52711c30b1f5131fe3288f748feb168c3fa4a93952631fa07fc0ff0375370604c8ff90e4535d62ca859b07f215a26acc3a31f7d321e18383ca98930814046405d80ba11345494aa382563e2202ec4431892321c029805d040e32da339c129154504e65418673027131266ac8c8700aa110c6244d599ab2110c20a8cb682730a7c14d81389ab30174643c29f053a00dc643487590ea17b2665c0432061321e382871b15051fde01b829f053220b423387f6953701347fa4a63806e298c41647f78fee1c7a54bc4671e112a4e2218cca951f02cc503c4370fa11f4e02587d293c3047c06f49bb848202aa4c6c5031f2d25960218ef482fb05f441449399d1e022a467c045083a3bfa451c443150d2226074802891070f4c451483190623a5a428c23f0b9d20c62218dc08e6b1434204803108ce047c418808f0e6a3b72424c41911110f8e29183e2901f10d420787fd8a820f8a3cac04701591e4e21c80ac8f23033c09e476387a2019c441472d8c820b3a362c641068609e2086c63902190ef62708fde86d7195c0788e6882af03ac0ab42d18396175c3e4427b860619ba13cc1a3055904362d8867d068e1a9202bc7fd101d007e00f80b5003a2a5c02b810d1535015e00f80b500ae0c3c1d383cb003e02d402b828310a1015e00f801d152e02d450386f30dde015a086c6d90dae015e547858b1525007e086801f12ca024c0488057045e0554467414f909216e202bc01f12ca024402b833b049609e450390351376325c549827b13c20d0454b85c1029e2634133885084f7024c809414f8676007c4b2827b12720c0c2d48431084e024c54785c706d6053c4f0880106421fa480a8d9284f3007c13c896480af007c4b28057140e09e613e885080af015c1c783952075015e00f89650122015c4dd88cf06f635647238035031a3b9202bc01f12ca024c17983bd0f2205cc02b8e23119e0da41c089e1205a2a5a02bc2f3077a1e4c157801f12ca024c04880571ab2233c1c08a970c7a0b3c06c815080af0bcc1de87950fd21e443c581730f261d8c1578299003e2594428827904ce0a0449c898d151e071c36282d11b4a321c39680c9142e015c0f646c5805600d40f242d184a6112c3628a9b05a2278481385fe803f08642188427003e172c304810c803f0864048801f001a411c82281c1037a41246ba8221021a3a6442888cf04da0d944c6821113c1412600f800d043207040de8091044a088c0868d5920922a5c1bf88cea09316bc547828710a1411e10e821f1ae941160488e65044a352a81ac33d2069410e03781eca08318c4337503f838e079a81ec63d059d40ee4f082d1153540e618390378ca23cca81ac34b13c20dac54b503382e60ca2818c1fd037940be6ba821f1a9540b633e8328a0570ec436a5029875217c2545c6451515409e11280990e461c6c40e8eeb0b7219f431e8329059e02bc39e436b81260dac79250258f8e1fea772c0991dca06a2811c46307c140861758260a03f19fc3614cd98056015466c8074a03b0c2432a81b30591406e2918706a0330e941e35017861a0b1a80ac2530bfd) (ReplayFast.packedGroup 6 0x14295c52b0e0d305610e8e44982308746cb4975843a33ea43fc60708823792295c037012e1c847868523043205f430485c90d2a08746ce8da50a16135a03ac03719da37644b68075087e37440298a0b1bbd0abe068862c82fb08746d04005855e00140be887f150e08b42958815213a111c845452b855e21fc0be8a87045a14ac226907a8a5700dc0be8a87045a427c6ed45259e8e0ef2157c037044a05f443f8a87013a1c7c3ce83df0a4a14ac29183dd12ea30442e98005041630542238463006e0274391878501b2066463b8c730d461194157821502520aa47d94c15806e08940be887f150e027438f879d07ba0f7c292852b0e423c343918785000a304440a89750ba603640cc8cb719761a8c232890f055d304643f800512ea305460884471bb53046112803701321c8c40e817d10fe2a1c8588c10982b30546788eb2982b3054678c06320fd30562268dcc982311346ee4bf7874e17c258dc41f20011b2e17782550be20a4c36686cb133121fe112817d006e02643908f0d10fe00dc04c871d0f4e418441847ef80c640d2134cc9701f5095612a8cf083df0a9c83a417d92ea08bc00281fd0332089419d806b006e05f404c87ef0e3e148c39888d303763dfc154844304d2107c3f98bf716d2046c1b8837f06ca037c6088c151812031417d867d071e2c6c0f74269889a385440a90a082fb09a4112803701321c743d3817d1afa41846c25033877e0a32134c26912e9202e0a4880a90c70efc4314fe98cce198c2cc4975800a25d48198d9d088e11347f45033844a00dc04c871d0f4e25d48309005888636927f4d0851cbd3e0615082a5037133c612b82ee98df28cc6f8426983fe08941344c6b82be04ca58dd0330ebd2c2e150907090ff14344b84719831a085a18fc2bf056a058c1774269a0da3dfa0b1c6cd01a240e2099c321042e001c099400582c609a4674816502c609a46748095016e00144ba8cfb044a1fbc29181ff0e324012134c163012a02dc01b826900aa08944a2887d0fde046c391871f0a461e1435f879d00ea078418f887f146e111c8508f7f1fd22a1c15482151d6921fe0b18095016e00141348225063e00dc02a887d0e3e1afc03a81e10f3a1c8c3c2881d0fde148c4a2811b0e3228dc43f828f045e2a1c849869f042a42641548fe91c2921fe2fb9093082621fa38cc6070ac20a3c14985f30b2608bc2dbc3a706260f1a18fc03700aa21f438f86bf00ea07843f7852312ea428c84b4269806e42340ff82250fde13ac04c852308c61c8c38f87850d7e09a46e6805b146e35f47bf831e84d3089401b80990e4620743f78523211a07fc6ee841315da08bc543869f0b6e42642fb8a6b1bb5058e2218037044a026438e843d0f4e058c0c7d0611ba9058e112816303fe00dc04c871d0f4e063c8308cf0831f026438e87a70bee181c22885112135058e22089751b4610fc7808d9e800b09a4002816319d205962238d1282c70934585805512ea089443e871b0e3e1c9c35f84471f4e32ec65b816302ca1c640c789fe961700dc8468dcd03fe016c51b8d7d044a1fbc27580990a46118c391871f1efe1e1435f831f950e416c1548ddd042b1a7c1dd8358800b09a40028213888610f4673400584d2093401b844312ea08947c080990a461c8c38f843d0e161afc6cd8c6f18d607fc1098215000a063c51b80731af604747bf8719063e36da134d0b50826025405b8b1b215607fc11287ef15da148c1348265045e29ac5858a870776424a855c5a907ae0894576909704d2098c8554b1b9bba42340ff82250fde2bb4291826914d62c6c2fc8ddaa16f110467750b58826025405b8443044a2bb41348263163617f46784d23821e04ba68dcd1b1d6a10146914d1b8806102468d50b38cc615442c850b18d3e42627e7c3031f9d42be296905ca0ef41dc41450ad888e112c6898f011a3942a62b08ee3138629ac2cc84890a8e19dc45b90a8a157270c3348ee30ac229ac2cc86770cea154431585a3215321d454f509fa13e377241cc9ff10f91f9e3cf873301cd1e062a885968c0319547344357941626bc005806500ce199c0dc900f05420bba191c11b01cd0abe41c86010fce0abc1ab83230f0116ce2fc85b2a14f19942f950a58046004407e50618bfa4182851c60714d6111c729509f8bf2427a850c4471c11413e296904f0ee1427e34f8838a13b05f46be4cf199e2426c7c08523087a29ac6ea509b888237a2535c41314d542662fc85b6a12f25d484ac44d1cbd21fe43f8aed0d3e08bc543494590fa25145375093889a3b127bfc22f1efd42462258e5aa11f2a7c7f2508d92ea3672802c44d1a411fde3fb8144882f105c802508b82fa3822844c5470ca206ea843c59b0b32146c2a8490b8a5a16e228cc69d121506460c88518a0ab19d416084770cb13fa601b83df1fd2148c82a5085902a394a841c42d08c222da840c41f1ddd41fe09487f2a0fb0e841b0878ea0f705f470a50798cee0c6a83bc71f0f3a206a83ac2a101f541ce3268550a0e30c1c177506f8a46166a836c5230fdd3bbe0218eeea0d719dc2cc506988ee0b0407d4f8fa0c63e3c39e4e7b888210f473d5067944641963e0906388ce1352830c50b08a1417e33184c0a0bb0f7c78dcf1b0b713e6e08d80f89e0f053415d8f0700463e6a773c031023e288c2338ee6a0b7)) (q (ReplayFast.packedGroup 6 0x3dae08283991fad2e561568f6303d50ac617b80dd056125f632f851712f92d8e73382271c6d23b65f38be30dc22f4a2cfcb630b3e2e3c19f8b908b3f0d241a18b948a43167c290445f89ce10ca089c45f0226035a3b9c0491ed51d263a4877311d932c66368cb09fef0e9c47cc3a10d25014602881ff11f13f5611981ff0a8606ea7dbc4130ac21662509c43514253ece20c8978942715045094f49886a3d227cfced90b31320621a85410b8d252611e854312912c0e0a5829c95f32be4581834516251536025823f0a9926ce04889b298db110c6364c7b88ea3a5a636c441087e10f46408c7b1e0231b2798c18d162f00e458b4e57846a054a4d9c03f13650a9e11880491cad0a7616f82e305460a9c09e8f310539153615282a10a9a07027cdc41300d123e615282a111f13e26204805a9ed3118c3fe49b3854a0a9c1e889b29e9b2eb41a28b9483df010409481ee9e8f018c2294f4584821e4a79fc0f7061603f277dc2d905ca0f1a675cceb1a81239e775822311cd3b5e067832d20613afe32a862c9d2b140c75f43db8a460f6a011c04d045e07fc15d80fd00462a6a524c047149129be0ff8a6e9caf07fc7c04e45846a3c6250dc523143538562318e969b4b118c6d0c4191d2d365e27b849509f525164a2871e9a1f17e467dc69d1a1d33c606a8a7a93b7276c3fe446d863a051202ec4350a8218243fe846d00b91ff621a84190ff91cae2028f44818f10e474a4073843601ca061c0c1018e030c0a287cb0e56056c17d8301030133b606790308c031a7c30045b38d3a16ca675c2291aa9321618181e698ef1a8c26d4c07806a301a639c21f044a350262fc9550342259a60ac2ab01bd2c66116822b1c812c5e15581a895f708dc7ea4aed806a00cc6f64a49846a4112099c223026525b61058f3e928b1e741f047598e661d62457c50d20cd225e1058efa8f07404481b85c88f03051409f835f06d20a52384c6630cce185431087808a570894295469983421d9a30fc61f112d0ede11283b683ab0aec02681d4864f0154193460187760d52294cf31028511fe1bd80fa88cb1ccc19143b784423052191c1fd11a606ec04282a9064509a630081b883ab0f7c1ee852308c6414a0cdc35f02890596119816482fb07540ec82ee80b728cc02d41658c1207fc2a18c85188504e616c816480b704e402d8443088e11342258fe11c123c04708413980b603366be843f027210f46bf8f011af501d625b859a80b7016c03a817d0199059616b826080b701d402d817d006e025405b844303360264391870b02ca08cc67d88af215a34820b2caed082605920cdc4430c1200dc43e871f0d7e1e747cf83df04d208cc11b8a87076e066c35083ed888e3ad20cdc87d088e078439187851ca6066c7db8ed713fd0ede01b887d0e3e1e741ef85230d7e3e7c0f0841314d6166c64b8afb03424252134c03710fa1c7c3ce83df0a461afc7cf81e10e423c3438d8727128a18242e4828f0d2a09346768fa6823b1914357405b80ea05f402d80cd806e0264275871f08c61e741ef8523019a082c3048041083e04a481a859b002e006407d8c970466332a066c4eb08c600dc04c871f0f3a0f7c291820b0c1208dc2e48041025240d400b80fb06fe03da039c18d2005017611b85c90d52292202dc17d00ea182402e80d9006e025404c84eb0e461c7c23187850d7e1e741ef85230c7e02dc13483ed19d231dc6e6805b12da119403981e10602047423f8a87162e08cc6ce8529031a06840f18a1718be1c24066872b0f060edc34c8358962f148c0f0847f150e172414a8695076a0d647db82a920b6367223fc2370b922b341bc829487db00dc04c871f0f3a0f7c29187211e1a182421e850d09ae1a542e482371baa243c6db4269812a02dc01b80990e423c3438f86bf09d603641348ce9082611945768ad3046608dc0aa8d9d150e04c41f68c731bad0fb620983ed006e13742458a0b162e014c23f8073142e1ecc083870884d3025405b8b1904d2336678090b69633104c2868513163109a601b80990e3e1afc27584630826122c5058aed002e002c0298233046e01cc08d8269097d31ce6ee86a1113d25d621f8cea91cf3fdc19088e680eb01d44ba820b000a110c81a8063088e3ac2608c20b0fdd25d603a80051bb2110421e8de510ff20546e8407580ea05f40028c11000a00dc43e871f0d7e1e747cf83df03c2148c4ba887e9823110c68f4975800a181c451c443089a3b0243fc447088611347588a6b1d8101d60be80051bb200dc04e887f0e3e1e7435f8dd9006e0f7c291807503c211046f28a6b087a3742383c6a109b505f6110817c8d973e8436541fb9ec23da20bec1fb02fa228c1058041043225d43048c730a121c1c23185230b920dfc0948c1101f531ce10580410a12118c09480f71823005c81a497584160014221821d12ea3972295c21d1cad05f60fd8219000a082c0be8dbd1822150c469907e82fb082c002817d0a5629be2a18f7e82fb082c00287070a463dfc0be491d9f12135a0fdc095016e0864002891d150e29bc22181ff1b7a18242a18f4d051e07ec1d183c694df247454384431821247648e81ff12eb406c7bf491d812a02dc0028c73088624744ba8609043200dc38380970a123364291871f08c607842e486bf052a29bc1bc83731f3533b60bd84d698e7) (ReplayFast.packedGroup 6 0x9cc13f830b102e3ccc3178e99192e40445e7815721260dac25a8fc909463efc1d390a3173a2e5c84c854f09a22e6c1a38b6e8a9f2fa45bb8b8b085f067c7bd43f587ea0dac18588172022153c74c8c97179e10bc0ab84011f9212d42518fbf074e23b45a284f91ae2016c7544be7978e1bac36b8be697d71bb45f24bcb8dd63b1a294cd3b064214a46b8481783fe35641b58bcf0332205c1fa81290cd610bc05b8eac969708445c44817979e055c25c84b517aa128c5e58f1f0cde2fac26f909317420dac5e18fbf074a2d2c1de87b70a1e205c77a4f1f85ca3efa5e7c79113a703ac0a948d786164272217c42f0ee609f416180ef01591e4684983f501d63f243c843f582ae0c2c1fa48ab93a6029c07782c29043064c0de442f93a63c7c16143f5883e04ba1dbc4b502af0fd4144827d076e055c0489093085e208405b442f91ae22ac2188427085e17345e788de904304a443543f5876e055c41043b7a1260fd413f8273076e1e941448acd15a208445674f7b838e3f3a756cacb15aa2b3c56d8ceb838e321418186351f992da633189658cce165a1dbc3f50ca219544b280ef04fe0a2407580a706d60fa416090930c120eda4b2c28504fe0a2418582c311a625940974b198b622b721dbcb69159a2c641db8b9d07b22e5a58ccffd163233aa5cbcb6b17320d1c5e243f587ea19543258fc107ea19541b58ead058603bc1f480eb0c96194430a82a10b3609dc76785c9014e0e9c601883096d32e5c1db8b689d5b0fd432a864b05823ab47ec859a9d5b07fc2cd8599036a427c1474b1f96522c7c2728ae09ac708445d243f586160b1c09483f49763150c2cd43f5a15a3efc1d183a705ca0ba41858f3321260fd45d8859b036a378a5eccb5116c22dd40e38f9090631ad44188bc7126b1a8449a8688978f2f945f486df17d920c635a88311d5a2f1c6b148ed91da3b1c37886d917b13b1e5f486f717ad2ec684987a51f7e0c2c16382e905ca0e9c1d190ad07ea3f240748f3306d6129425b8b45214613e45d882331bc702dc1474bb18d6a0e8c1d382e90542378c84185f0975f2ebc5da84d11761378e7bd8de3089a3b1a7bdc6a10a1e2f5a1fac30b058e03a407787a51e660dac150877314ce08c42108423084a1ad42f883f5094a42840ca8f7a87eb3ccc150859b0b322544444853907ea4282857c50f1b2942b618581ff1e652e5e5da8b97068e2da2855c3a50279428e27c8b451b7510be21788de91d70f9421188ea80d30fdc03450a188c21a4c316466f8cca0e9c58541e5860619bc0f2509f8746199c0ed8b0a827b04f40b7509d81d604ba84dc811025d35561118d54a1332d545af834716a1186e163861b01ad14a65cd8ba10dc22e9209ec52902792e765ee8b9d068e2dc20eec1d703b9425e1a383b683bb07740e8509584523a263518e88a1270e847df4f91990a18c47c8866c979f16bc3444bc7845a1a8c5bb4b4f845a1a8c0a74b45968a2d1c5e384e517b12d1e27184e1179d2d165a38b4509be2d3a846cadd15ae134456a4ed582120c0c0bb45d78bae3b52845cb6f16ee13445b54889835a40420e8c0ef111107360e881cca10b1f1c318867d200f087c3524315862a3f6403f90069c2b100470a4f1381223c4a6d3cda7150d41d62f3825a9b4f110c6d34feb9b6a1f143a98182913f1a7444f4f8d847e06f27a3c8751edd365646388069af306bc7be41cd839a00a24ddcdad20ea14344dd84d50f7e1e747f58ce32116288c6bc8205163526ee6ca803d20ea36b428689bb1af23e3420084090806338c7a38daa937736b44dd8da70a1a1cd467190851446422e2018dab10ce20546d784491b6542163cf8f0d210a136a4ddd0751b5a422c6d88795137635e401f873519c5422e6ca8f090f3e3c347788e7ca0eb02f483a8daca10b1a8473e507b888236ca83ac4411b66205421e8daaa0e317f473e506b86f21ad2834c02f00e1386672083211c3122460c685b91122085a744c03d215d188e30b86230aa11e560a687949d0f0b9416b820e949b1d243f1453b879e14ec5264e838e921f1273ece871cfa10f47414e879d0641a474384411e023a22834c43f1d053c4e0259037086e3c4a82ac6771f313a3e046808900c23a3a789c3cf1e2614da81bc42520d5116622d845902851e5621c82410f293cbe0e38f2e9efb0c2481b4d53874a05d269fc1af192d30761a78347183934f66a98d3c983f0cfc1a68349183d0ede34483b7043e34fa283c1610a0d3b462a390549b7b013483449ab828e26aa6dcc0cf1da10ac632182b0892313142484aed806e2bb2621c2331885336e1818f7c998b31b46624cad8126336a192c29b064932ae0008cac9177003c6dc468991762a1a229c6890865105620a84529177110c6de45079956141c08f88ba99f717f467d45b59fc61c8c38e8463103a1e9c2da4dbb9b762a1a624c41f189141b60af8b468f830f7c3e084d6a0d7169429b4dbb888636ea82dc8350016284a829c87504b141462b08aab208b17b443a8924a073081c2b087ff00ca09b483582549397003c4e550319c3a39bc0b48da8a03741440de4a0f8bce283a7afc64d1ebe1542801c00f002e022276bc019002202224a2c037128a02724f3c03713ce0f824f5c4cd1dad146e28d89ea907b319c41e50018992024c7e3420d812608327ebc14d1e3d))) (q (q (ReplayFast.packedGroup 6 0xaec1b3807d01de0fa40fa852a8ac7422c0cf89ea8a570c2c086836b00f20aec361836700fa074405d83bf05122c2c2ca85630aca35cc2228d6686d701f408680ef07d201e41b381d106de0dc41b980a706d6300c6af8b1915990dae03c837115b107d662d8c4f0a5a31420eec10d00fa01e41df828305122c2c0ee8594821b07d403c837106de2b340fa807906e204341b98add0b622b62086c1f506ce01f40e8807906de0dc41ad83730616046c154812f21362e5c1fc8d5f1a720dac01d8467177a039c086873109fa1efc83143f9807e029a0fac07906e20dbc0fa837300fa422c25b852a86d7357c69c846716d507d61b5830b025e01ec7ec807d03a201e41b783710c1e12dc0fa84a507f20e941d384f9168a3a12307c36b061604bc035909b1fb201f40e880790a560dc41ad83730b2e166c84f8ffd0c1e2bb45d7452b861604bc7ec807906de0dc4185852b0b35186e40982c287f3198c3258bb316150dae185812f00f6426c7ec807d00f20dbc1b8835b06e60dac25b81f5094a0fe4845861b0b62222230dcbdd06160f2c1d185ad0c3615c45e28bb5179a33745f0461b9852084460d436b861604bc035909b1fb201f40e8807906de0dc41ad83730b2e166c84f82891ea214ac336860f0c3616c45eb8be917da2d7c370819f06d5183e5ad8bdb17ba2e14318860e8cdb0dbc1b88373211514ae1448f5100f60f2c1d280bb1026108c056436780fa01e41b78371061614ac33688ab06ce3f64097806b0b2e427c5ba8b7116a22d84319860e86cf19b403c830b05760d9c361c07f050624621b3c07d00f219b4295830b05420d9c03c88ab0a560dbc1b8835b06e60c2c5ba8b7116ee2d945a886330cfa0c0c3388f510ff22de43c586d707361b0c2248f78915719b4295807d03a201e418588ab057602544638d3c95db0f6408648ab80fa14ac33681d10616046c1548fd9213608944558fbb1bf922ae01988ab08ce3ff42cd4ae3806622aa463c2a106cf0efc14483668cdb01f40e8807906de0dc41b983b50616046c5ab84fd159a231c09780ef05760fa456e8ad9180619b42d880351c9d231e03c836f16ae13f403e83b502363fcc0948ae315da19b646380968ba31fec338410d978a2e645e1866d021a40942e849ef83fa2452295c07906e20dcc25b908d00fa27bc25284b70cc6074403c836f06e20dcc185812f05762e741df828305122c2c2ca83fd0ac6422c295888913d611140cf82251cc52e7603c89ef061604bc15d84b7012a07441b7837106e634f484549ef80fa2e740fac64b0cc601e41b7830b05420efc0fa8b0b13de2bba5d9c82105912e76325866300fa074403c836f06e20dcc18584b7094a04a41648043172e01fc410866f16160e9427c8b45211608947424b978c9601e41b78aef861604a457182c880fb12e403c837106e612d48468aef00fa12d40408079061604bc1448283077e0dbc1b88b9d012202b42108b971e9e2c2a5cec07906e60dc4444836f211627ac0cf830b025e0aec0e883b502362e745858bb3179e143c7324bcf838a067c2d685b1188218cc7e74bb39766365467f4bb3a05e352434e85ad187d2e7664e8c45215e313a5cbc1dd0b252d5e03c8b4b86e22c861b9908c95df01e41b9837115dd2c7e0568d3c80fb0c2c077807d025d2bbe25a841f017a42324f5cb5f16b213445ab44cb99da27ac265436786ce166a56fcb4b174127be03d882102520b2245fc52d15dd0d9e76f859083e307c441041d180f20dc41b789ef03a200fc3c941d180f20dcc1b7837113de0d9c45f41978576065c0e848bf8b92182405d841f15c6388c846436780f20dcc1b788bf0cde0d9c56f83a510252b8e102891591a63bba0abc6630cd2055c66b891515b52b7e185807906e60dbc2e48609079527be185812f01e201e41b9836f06ce22fc337837115be0f2c4f783a5211a204e409851295bf01e41b7837315a922fe03c837306de22fc56ac6090b91297e2818fea93df02fc3ca812e922b2b5c3768adc91db108421585ce87d710d41f548bf86162452455c82d14be039a089c141022522265ee8bbd09a22f42213c42708420732418c4310856073200fc8d1003e00a240bc8bf118200a23c8cad50c6a2b6a336cbbb0dda2f0a30dc6330c7e2f0a30cc6350c762fa22a7c303038e07aa294c3031e5d0fd65438d07080e3a2a1dbcbe9169a2d7c5e68ed517890dae1b58bb317862f6c5f48b7507b216c4738436b8cda0c0c40087fb133a1f1c0f581c7170a2dec5c5810d16c101e603c83c88587108c27b4157963e055c57184df15bd055e27084e3164101e618581570f220fd421384210a9e12e403c88890c363c7c40b83f502ae2f3c03c84b90842109c1b583b7050a0b0c0cc8eac85870c2c1618f3303a218640cb43b7979e0edc84987910a9e42ac0ab84a30cde428c5a2881707ea108c27a84b908020c2c4768277115607fc294878300b6106441848ed8cde0fd421285f10f22153c0ab8421084e0c2c03c8889097223b428f859291db0c2c0e880290586010c097451f8a3e104c2b4481787ea1084213830b0f22153c03c888902ae12e425184250846424c1b582a105060a24040812f016e074421c85930cce075c28f89ef0cde0b0435a90a08c3709cc135909f0b2501e678f815700f23e6a2a7c30b01d2186a1fac3f5050a) (ReplayFast.packedGroup 6 0xdbc1b8835b06e607d407480d503ca2e2c318819683cb03a40f280d483eb2f645bb41e583ea08443188ba282270ba41d2814108f6133429e4081861601e40c282bb00ea06dc02b807b06de0dc41ad81e501220fe40568f2b010201dc2108423079612ec0d683a5022507961858079030a066422c805700f607dc04084bb0cd207941df80ba83cb0e7c035837107962c2c14481c503ca2f545dd8b5919d62e0a0f2c36f06e20d6c074837106e60dbc1ad844f032e09ec0f281f516a109ee37b8bea83ef061403a81b708b2015c03d82a103ee0e8c20f84bb0cd23a3a0fbc079030a066422c806b00ae01ec1b8837303ed065e1b8837317162d4c2ff819683eb08445d181f516a9035606a8b6e83ef2b3c5658add0f222b6c56b81f5838e065e37681e4830b01d418581291e7503a656f8b7480d31a4c441405780ea015c80e812900ea015c18581b3123207dc185805700f201d40d98919077e4074077849f06b612d40748069095619543378b0b0c4215440b788ea81d307c4289406980f20dcc1b7830b00ea015c2c08c63203a03a40778795096a13f41da811b054201a4212842703ea144c3378b0b1dbe127c09489af0bda061427d406980f20dcc1b7807500ae160480e80e901de12d42e6843108561474418856f093e04a40348196830b056c13d81850e9a1c744038c5d189909ee62a843d18b107c62648cec83030f3c21085cd0aa1015e1cb805700f20dc403d830b073e2b6a02bc07b00f20dc418583970aca07c4255835b06e60cec227818116be2d545ae86eb00ae0daa0c0c07906e60dc403d84ab089e0c2c1cb856503e20d6c0c08ba317ca0edc5f38bed04f60ff43fc43b787460f2c24f8539192613741db4181860601e41b9837100f612ac227830b07460f2c2b2909f06de0d6c19d82a103021994337849f0a72324c12a81c509ba1b4433c85150dd62f045e4847d16911456181833b04f620043fd899d0f8e401c0f341818606113c5f3827b030220043fd899d0f8e0dac5ef81c9210a079a1cbc07906e20e5c5a98515096a2df228ac4ab00f20dc45bf807b17120dcc5c586310ac61fec3e386b1100226743fc8f2d0606196c1ad8b7b0cfa0a6c03a865506760c2c2ff8f7103ce01ac0cc812f093e03645c084550fda11ac28a83d7080a15443f585a916861a9429c86d7171917fe1b98371171607140e4866f170e2e3433386d716160efc73e439783e212ac03d807906de0dc41ad837306160e5a227c6190c622f121cbc39704222b421cbc39707960e9c73e85ff0cda1b5c6b1439786760efc144844f072e19b61088ba28c1f1fe42b14397872e17fe1088ba0872f0e5c1088b54872f0e5c66d444f97c62f945ae844f0ac60e5e31888010ff61fa43e38211173e1bac2d781810d4a17fc33c85d30da107c603d807906de0dc41ad837306162dd45bb8b6516a2196c1818acd073e2d84307828916e607c41cb87f88c1f2ddc5ba83cb074e2de436b8e7c873f0e8c13883ca872f1e2c14d839f072e071c5bc8841093e14e45b68109168115961d182730795158e18186708a7313b46a9452b89da144a22cc07502524072227c6350c6230f21fec67f07361e2c10886c11716175484f8be086d719f42d786a50c3218c45e141f196ea336c5bb418196ca2e7c5d18ba517322e842d7867b0c32015c352407b896e01ea03ec7950fa6154203dc07906e60dc403d80f1211a01e41b9837100f603c403a84b9175e0dbc845835b00fa12940948663017a0efc1388b0b0ada0ff406a818103e20fc45df84d117c107c65dc84d11799060606a844f202503565cd8211170501f62be81d080f701d403c836f06e20d6c1b9830b1e7640740db84b1096e12940978b4b00ee01ec79b8f510302299c3e980ad0842108c21281ad09e61a4c25b830b1ea2129479d86550cc6148c08d82a9054214e431683cb01aa0e945a2807d03ba37ea0c0c30b00f201d479d901d096212dc252812f169601dc03d8f5106e206047a88f3b07960e942a484f9168a39ba0c0c075203a0c2c79d812f00f212c425b84a5169601dc03d837102360aa429183b5030234d40eec03b1036119c3f341d197822f4c2688be48303148c01b8a830e3e1c843ce874f07c206240c0815b168e13e42338dfa80f7198c1df8271161615b4794407580ea12c403a80f11c4601e41b7830b00f60efc097810d03fa12bc4b28b0a80f701d4078830b025e01e41b7807500f6195c2578aee821b010c0f8407b821a01e41b7807501e23f64711830b025e01ec41084ab0932118c08d889b0cde0dc415484f903a22d145718d5083a313e45a28dfa821b01e41b7807501e23f64711830b025e01ec410866f147612ac24c865708c607441b8835b06e61f4c056847b084642ac22c84fb00fa39f44dd850f20da2d1470f407d9cfa40c42068b4c80eb04341b58075025202f203ac07906de0dc408680ef00ea02b4210809106d601f41f482bb03a20a0c38481dc86cf057c5a641f5874a0e9c409407586d601f4086807905760dc41b9830b0d8601d40fa888880eb0c2c08680ef06d601e415d86c300fa0fa41b3836f06e20dcc03a8d410ac607d625b81290b360a2405f407586ce01e408682bb00fa0dac18586c303ea14ac05d828900e914ae296836f06e20dcc84585b11a96143c61783d9187507d60e88079021a)) (q (ReplayFast.packedGroup 6 0x308c1718bb6877b0ef425b8c31062612c41e38c2b176e13441bc8c38877b14945fd82f5096e30c41d183a5074230645f98c27038e12c425287e9185630b41de86610f7114962c58c37096e30c418984b10b0a15e42528c2b186630d461685250f960f2a292c3a3074a30645f9852505a11fa60828109167e1294616426182760eac13047e786fa35e23e7cfb516391f2e1418b1c8f8f0e8c1d08c19182e084461347c185f607240d086411ec9178654f83fe884f198416987b70909035e0378708814b0bdc81e409f85120e9c7da866501de0f2c16c830f1ea60244120809f014a182c06b84270bc1139e1ee8fa5007a37bc2238d76884f139c21340d785123ed47a98241013e029406b841f01791e9621e8e6a8bc3178400d89390179035e144860b01220e9c1e5830f1dfa1e9406b85e10036022c05e47a585120e9c1e583131dfa13023c8c8a9116a068446847098c8206845ca470795761b0e3fd8ee48d83197c0e580768bdb0c1c1b783c483b717b40ed85f087230e440e382fb15851ac62ce86030bd912f626184bd0cea415a352c50f0e0d069e01e81a68cfb0bdc501466f8cd2417a336c3ad067118ae3018f728c4b19a433383f68c3318147b945ff85b60b5c0ba447f88fe03da2b3c14d2011153629d85cc8a9712dc045453d896627e229dc6a70d52220a29cc651058d13be21c8047028e403427780bc8a3b052c11a87d28a2b17342e586950a461f0227cc1cb0bbe1f22278c20b163513be11c8792899f132409f44cd83fa27bc76b808d037219543d2449986262f1a1f1c46307c5117622e84ef099d124618781cf041d12061ba83c688b7152420c86d287f7019c2b383fa87d702cc1f5408591a606ec4e9808488b30aa40ee4457844623da1f5cf191cae269202bc435009e0fac2488056889f1a9c31643b785320e4c77c83b688630e841b083c6884f0e9c4924141878e40641d08140882f18d422a87ca87fb0ebc4e743b78c7a0d2c15640ff861a192c07f8c96872f115406e846a86d70dfc7ad435786e23f7219ac64b202d0c8e325830d05910b8e07583710c9639a2153c1a30c7e0ac429987cf0ef50a960838120853b041c22a80dd09063d04090426186da0cd20f2c523064507461058416836f110c2208d32822f101402d40d581aa31b466282e105be06dc1308c750896111c08b41b798ea111c2268cb9147e333206ac5a903ea014406a80ef0c5618746368c4b036e2a1c0e88c57000a101465c82a703ca08bc2a88c990a5a2cac14e8ccd0bf2334a0f2cc6d036e2a1c0e880d518ae001420081f51896101465c82a70b52014431586270c3a0b7c16a82a505c60a840f2855103fe06e454d835719a60b140058c89025e3304103811f15921ae466641e585423f4c64c81e5117d0a9e0fa80b683a331b40db8a870b520144315861d054e154464c852d043e035411a81f503a205345b841d198960b541718c89025e047c59c41b798da06dc1538c99045207d462581d1199a3a24202829d19710a9e15380d4836f07d46368c4b01aa315c002840519720a740db8ccc853b3c0414e8c7480a307d4028436788c620420facc6d18ea112c6608867088e32e2028c0d518da014464c81f5189600ac10e80990e423c340fa8051193208741b38cc50ffa118c7f1850f19a50d9e28c8cd2853b112c660427b831a087441c41f598da315c0fa8cb9088e31d20fac1f504f62c0c543821b044632642a68cc484f731d44d98c4b086e323c0fb8d87191107de7488e150e5d07d602589b3086e189c30e82a3054207d405587d304f62a1c0fb854d1f021acc1418c0084f731d462582df05aa0b8c0a5814d191e05bc644812f02be25820fbcc990fa6012c0fb8a13198907de54386270c3a0a8c15085a90d461acc6068c0506420aac6478147191107d6313861d05be0b8c118823504721acc0fa80a1150e31d4662829d0d46323c0b7836683eb189c30e86b3086e0a8c1508a87193233143518b0116120aac1908c89201a323a0f2cc990456315a0e8cc6d036f113463a40ef98da31d422680ef035b31b466641978b821b5c50c418590ca055e371885c822f32e47808cc081e32c0419e8b0881df181c06acc6d195101ee27883b3022e0b14312849280f320d40058411138610942d283e507ce115c2a24077873a041442040578a9614ea00ac01500ee02f403c801500ee0c2c09782bb00f603bc13880f100ae0dbc1b8835b06e6422c06a850d043a398203dc077051201e402b807b06e20dcc0f240ef80ee0a2403c8015061604bc15d80f101de015c03d836f06e20d6c1b98157032e07445e58bd482af422c13881571ade143406a41578f2603a410f90051cc103a676184431bcd035e2778924811317bc3684081964a2c9c36b8b2880ef01e41b88015061604bc0788057164101d61128d4c802b01e40c28075036e116402b837106b60dcc1508081093212bc00a8089200642ac03080630cde13e45a28077077e055c74740779cee111c6d74015861601e40c282bb010212bc03a845900ae01ec32a807701ae044c0d6801506e20dcc46f88a711b606641df82891fd22c2c0e280e91f21044e1e983cf08f503a62408197119a06b206bc35b073e0aec0cc806b0caa0dc41b982a108b6035c08983cb051203a40f2c19717aa2f2c5e9419784f62fa43788be281d3) (q (ReplayFast.packedGroup 6 0x20ec41b833d1ccd2d8e10283cf07a217042c680b9107e20bc41d884307eb0cfc1fa4b57840a150c215842110a22cfe2e3858b01722cfa360c70307921b045ab8b5f06ea1c0c1e788f716c239cc6d4825311612d8621584210c0617bc2b785c696bf10ac21085cd0b0223b25abc6c1061e1c0c5ab8b5b07892d760778ca50a752d6e1e78b53079e32925acc42b0842162c2c285ca96af1c0c17482df11512d5605c885910ba1b7c4324923842220ea360c703079e009c00986c1124617042de8917127606f474c891f034638da491cb55129e248c38183cf12862d5c1d18f211236176c7394b578e060f2a5aac9230d821c0c1e78665074e0f145a9cca10a75248e360870305ba0b54454c53b07911b0638183ed07aa0f444a58b530c0622a44a386d70dda253c49b83a70da22c1c34688e912460a6c7a882d905e20c44183856910de247c49f8ee50ff21b0412d891a91530fb43818b530c0610ac21083cf0ae215f4189893f0b9e22a4528870f1236253c2ef8e7291530dd44544b539296250c37586d9128e1ec44a74b4b96a22d2c4a54b5192860c3c5084b4d8dde1bd454046c38f1a1b0a461c3b111852d2e3758946839f252c36e894e8113073c0444b498cca2d1e34088828beb10ac31a830f0aca17d25a2c0dd1bd92d0e5b18d4c967f218442e86ef107d2ce651a8a390dae28f2595c46b12fd2c2e585894a964316140dc4b1d932e266c375899e963309f44b04b0996122aa2585c9270dde251a584caa50dde28324a6c9f9146a1bbc51c470387da10ac21083cf13ca1824381894d196215324a6c42b084208dc2e683cf0cc6199464a8a03129a274e4e78ab915621b8c508494d846e10841e7801306f202b410e8c508e0718241f6842b079e1c0c16e82e90cc619946598fa1196a17ec55c8ab10dc60f1c5084703879e32c4304842b084227941f68703129a392c5438d5d04723b2c2e585cd1a1a143c10d89d312c6160c2c284b712ba245c037887295bb09f442c494d879e1c0c1e883ed129a08e421e8d5a95970fb47ad8c9715171a044e7494d879e32c4304842b084227941e985cb0b9a17ac343894d151625ac4f4833f0686284474c89c4951710ac21086090b9a0f4c2e585eb0d0227941e780130bf62a2c2f886b10ada274c4e782710156086c6a04a8b8856108430485cd0b9627941e783d11ac239447508ecb043634444e984070b062572381c703129b2a1c1e783d11ea91c0e1e7842b084227943818e4b085610844f283cf07a210f47244703879e0fb42108cb108562b742878227006a18244f2870313a60eec4a649d3885610841e985cb14061a042f5494d81321c843a787230f0a1a5404a85c306b20d540c382a9063a056c4e94703879e0fb42108cb108562b742878695044e00d404a860913ca19ac64b864511061a1c340809d0e461c843c287870e9e2b2c5458703129a170c4e9815b030d2b76304842b0842279456e85cc960310ac21483131fee0f1a576c9bb156a2ac43778a1095bb02541f68add15da2c04581c0b712c22162580c3ed0026009458084a9096e11fa580c6a115df143c5424aed80362b7e105903495a32b445408a850dd629f256ec09502b21a844704adb91c2236456cc6eb11b92b465688ab50dee2af2568c6f10dda2ac2567ca2914721bc45184acd947a28e436c8a3095170fb419e895713d21b9c37c89f5151627b2565c69507da25541ac89c50dce1be44e88a8b13912b263408ac3939e2ae43718ab0940725dc4b586df12dd273e4e786e70df22b024f7c9ef0dce1bcc56249ef95721b7455a49eb80de22524e9c429079e00940a28c67117222f470c82770f21273e50e86df1429270e037889c937726cc50c86eb142926ce37c86f31579259637c8a8092c321743758860929b0fb42148977115a256c36f8c6720320c4c4b749218cae11ea48cc013004a11dc15f80fa826f0c8409b48f7861e1f1a043c0130036021a46dcdd508863ad20e9c1d30ad10fb646d8ddd07a20fb2063c421002602ac05480c700b123ae49088bc8e5f119c39748df9c0e27f246dc3d1088610f46ea48c78f7a135a45fc8bf067e0d044b948bf92b60d1c50c48ab9156256c1a189a891570cfc19e8954914f25cc108899e911320e44ab834f13e120e61a1834512e520d6210801301560dd40544831804e004c2a18f8c8a9b10ac21082370a991d9610f902685b70b6c3b247ed9e9a0cf41a58ba28fab119c269881a8f9f3e4c40d447f81f611fc64b47b98822270a39dc68112991b1606e80a48d071a041bc89dc8c6b0c3c1428f508baf1a1c359446b933e1bbc4cd43bd8c6a19c21b0c3011ee90a9622a82a50e7611aa168c2d10f9e0dd45db42d1877a2cfc1898c170f721a0c2c585850af230dc6198c350f8e306416885d70faa30e455d837306c2308c61382f70d891f1e1d1826b0795175e31c85ad0396175c0d187c68d072c741de8b3f17f60c0418986830f72305c1cf8c190fda30e43f487c78f8e308a3f4c63d033a1fa415647ed86f22eda3f4cf63207d1f1e108835b184d1ee63e383c68d071f2c58e827d182e0cec189867520320f1c1d08c27176e0d1c1a18c39184621ac3dc86828f970cec1e4468386760f240aa86b50d5e10e411c868313ca305c74c834318451ee60a38f0518cd14961b88f8a892309ac24843bd877a) (ReplayFast.packedGroup 6 0x1c3c10c85c114221f3471b81bf10620aa47ad8d4d0d02065c1ac83350f0a41fc391887d1a011f360cc81a1159626a2387ca0903c20f3c0138013037a256c0cf8e368bdb317c0ce819f13790e161e7870319423294454432d879e1c0c6528ca10012150c71b832d0a76170c733821b0792256a196c3cf0e06328465283d30bd60f447358009039e0fb4196838514320fcc2be856b1cda285458484070c6214fe0e48f7087e728641f68aed142215b43788a0d077328141f8849d14010e1638181cf03c20f3c20083d11cd610ac2148013003639b42038d0101160c4477e8f5111f10cb61e787030a8638dc29f8009039e0fb41ea83d302160e1451c832d0afa16fc59c895d125a06744eb89ad068e0c1c164821d1cce1e546a6432d87da0024381810b070a10ac21080270026006c01285cd14622b34196870f06ea205a1c2c3cf0e060f4c29f83ed085610841ea85830afe17341968ab1156a1b5c55c83a7125a17b44f489c5068a399c1ba88d8865b1c0c1f6805915b22382085c9f90216160c57642a382162bb42c18a30821715fc2be894c80730f3c1e884451cd500261e7870307a239ac151842b084200242e38603088a39ca004c3ed079e1c0c1dc83bb1cce328c6528c9f07a239ac65082a3039e0bec1da81e100260f4c00d85430bd638dc3e6857f0afa15ac736894d1612101c0e483f107e634040f68385011640d43af832d023637dc4208e1d018a00e40ae818d021600223e6c703079e0a8c1da81cf03c20fb4009801b15da160c3e6808b1a0220ec37989eb146120ee4e18a388f9b0fb415183b515da12dc3c6c50f14fa1bcc54243858a7e150c009801b0afe16fc0458385070e0c2c07582c88d831b0456286e915091b0637a86dd15110fd637a86fb15790a9e5a68abd0df62a12151c70316b61c0c1e78e6707760fb2121c0270026150c0df41cf8e060fb40e782a3054e090a166cd3f16b10a9e33183cf16da0f3c658853a84870a8c0e782430b520fb4215842107aa0f4416682a71eee3b641d885cb0b2616447b787e709ba0fd417f86fb0df229f477684e91212299408481770a5f129c52743f589ba2a545588aa513921bf428b8641150214bc77684e90f9a24345348f2d094e3f7c52942a7859a0a8c0e782430d821c0c2d483ed07aa0f3c1e889cf0f1a03bc30185c1131220ec4a38a9512de2a94560858d0a2e1ba451a8a81126614ec45583f114d2127c24a889914a60a9c4e48f5b1efa1a1c10283f513d924ce1e783d10cd232bc1f88a6890770bfc3718a9d155a18cc28b8fb90a5d1e3621584210b9620ec55842cd8546073c36083ed0b7a2b0c0e783cf07a619943408cb10bd50a8e0e782430d821c0c1f6842b08420f3c1e9892705462d6416686651eee1a042e58ca10bd50b3650a85a9139e287450886e10b7a16342ba8a05141227e450686330a2e14bc3e6878d0a0a1fec16648c3860a3dd2166c6330ce20b34182855911020fc424f8a0085471b0449381cf07da0f3c1e885c114220a8c4e78a1d0b1e15e437289f90d62283450285d5093a3a841f88a0085471b040e789270fce26a42e18a090c82090c2d483d5079e0f443328ed90d02283428b852f0f1a1fec7728a150c8a32c444141cf84861b042d483ed039e2d7c1518aed0c0616042c68575129a2c244618a15032e282450c878f205618e428b86ed11ea13742978a050f9a13a47968a0107e2042424248c387da1b040e782a313762d7c461883b11d72b0436e8abc91871c0c12181cf07da1b041518aed0c06230a455c3cf07a239aa0e7c2430d8216a41f683d507a2249c4a58b0b039e1bcc37a8ed9128624dc49f86030b1215f4583902b125624ec47484dd09d218e428b89330a5e0fc408487cd1e5a1212121c6c10e060fb41e78243124e246c475894b0de622aa475c3ed0e061b04121892711d6198c1e7864512ae250c373894f19422d1a4abc3ed0e061b04121892711d6198c1e7802701de17042de853b122e03fc7338349123d23ae48d8927079e251c37c88ab9286180c1294197942a273c50e8197142120ee37786e3158a170455c42438d820fb4121883b12fe22ac1518b2a91570fb445589a30cca10ac29d82df01de26844cb85ef0df215e44cd48ab8dce1b8c4cb858b133520ee12186c10e060fb41e7883b11d622ac3318b5291d71c0c1e7866516a522ae1e789cf1156284450e80ef0c0615d429d8a0d0bbe32d2455c3cf139e22ac3718b5d156122ae1e78b5d157121461d989a090771c0c1e78b6104a51e3e1f68a19142a1b5c3768a1d160e2812121c6c10e060fb41e7824316c20a8c1298b2a854710ac210858b0b0a171a129ce7304a636a2121c3ed0e061b041e7824305461fc43c7868705d2220c32289cf10a20eec508897f143a180c2ba8e730bbe2832121c83b1efa0fb438186c104860f3c4758e6711560eec4ea48eb8e060fb442883bb11d521461e78e6684870f3c1218b4316b22d7c4ad896f1efa1b8c4bb87f112ae22ac733483b8d821c0c41d854310a208141f6842b08422cfc3f882a307da009c009878f0d0e0ba44418f5b0c8a07042e08b5490a310ac2108027002608fc428901f038120ee10286c10e060fb42108013107608fc05e80aa96af262c10889de90772d5c1028543085610845b185cb1af220ea5b6c3bb1ccd20ee1e780b9107e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac43be87af093a0e5c536499787da1bf42c58ab4854b0dec0d783351ffe252c06c80f3113a0bec52a863f054a05fc54242a5913a12cc24e883b054a29b240cc5f900120f3c013801312e620644cb8a99037a162c0ff8ab50b5a39c24cbc19907da0f541e985850ada191c2be894b155227bc55a82fb0392197c49686fd03ce27c4542875f05360e3c25b849d108222740838a6c903317e44b9871700120f541e788a5103223c63238550914b0f3c64b8323029a1a7a40cc5f9153225cc49989cc8bf31c5c00483ed079e009c00983d30d6a19141bf8381114a231c0e088190dce17e454889bd14ea259c2c584b70d3e24ec447814d033a11ec6f680dd148d17e6373837f0702009c0098645118e07041e783d111e227142c5891f0bda17e2478c6e706fe0e0401380130c8a231c0e0892311e224ce1e783d1034617e2491c3cf1ffa393c0d1896a90331c5c00486b506fe0e0401380130c8a231c0e086ab0d020f3c4bb89d110322a742d68932918f0f541e785510b0a405240cc66b07da1bfc4638818914b143c1f6471784a600241f688bd0e2e237445286f50dd2238447286451e95229612988bd00120fb41e788a512462382452c8a5116a1c5c46e88cd096e009400984a901ee0cd432583230842402412988bd00120fb41e780271e960df447288ad0dce01d446c81ff1f0d2296466871711ba094c45e800907da0f3c00983d3004a0aa4452886901ea265c47086b50c8a11ec3558f4b118a1a1c47280dd07061b9c702821911e1265e12988bd00120fb41e789238de62364464c69d1ff9229638b84b711b91c5e12988bd00120fb417f86ef0df61b8c47088cd11ca3d2c776864f114a231428984dd09d211f446445fb95622ae436b8ab48bcb1b8455844078c92044a1c2c6f1119901d603a8e7084d712a407b4253870a0024129826b080e2b744b583cf0bca0a0c0ff88350d3d17964b583cf07a2250c2f289c3138a06742fcce49087a392a2f2c37111b1101e1358253070a002421083cf0026101c4b585f9132e17940558283128617ec18383c7074208444f445fb92d60f3c4e189c5033a393c1118e408bf30e14135825304e22162203c26b04a60e1456e426b8bf6094c1c2800907da10ac1e78cb10bf23e844f587030e2e0c4c32283c711060ddc1bc8681138617542f88f5f04d609c420347178bf60e141f68009079e17e44f5870304a6009c009801b004a1c5c19d837706f2270c7af88b5115a237400f88a983461d9a38bc0090d6a17ea381c3731e2117ee2fd8307070a0fb400483cf0bf227ac1e3837110461084183838513d60f1c1b8801306de02b42158fa10542094c013801b073e0a0c38b8939016d1a7e63987028bf717ec4918253070a0fb41e788a90bfa1a7c1ba897f043e392c4e1c1ff20291a7e1f688a90bfa17ec1298a870d3e273455e86df158a258413e87f1111122a61f685fb04a62c641c283ed001217ec129897f138622a24f5c42b139f0e8c5fb49c3879e009c0098209078206e4344821b1c9d22a600483cf04a60fb42fc83850bf625fc215892311522c742f88211074e0f1c1af89ed0dd627c2454c27112c1101e45484068bf7248c189866300120fb42158429079e32c428789c30a2619d44418b0106be1a4c36485f98bf617f42fc8ea68bf73a942fd8eaa9387094c1f680270026006c0128a850db22a241d383c709020d7c4b189df0422262c138884c9267068c727492392660fb449188e10de212dc466493380120fb41e78013004a03d449188e1116a21a437888cd0952231406e869d1c09248e1c28adb07d917562108013015209f40564253870a0fb41e485d500b20ddc12983cb06262b6a129c42b079e0e8c1d385f104a6265c4d186d9133d17561c2842b07aa0f3c1e8892307960b941d183a70be2094c2b489971346264c2ea8e7292470f2400480270026403c499842100260de40568d3d124525fe32c897292670fb41da838506260c3c5a5830707920cec00489c3079e103232cc96f0dd625aa1c2c00907da10841e780131ffa24cc1c288f905120f2419d897f015a0de41af83710cb20c3c34e894b138725cc4ddc9cd1eda2af24c4c963126e262c4dc87e91509196614480ef07da10ac21485651ea20f2c196869305d20e94441860b0a262adc6cb865892ff0e1447c8289079224cc1f6805906ee027c47288dd0dae23824abc09f1045248e1bc88ac870b0024491838500b202ec4114385870a02ec4174923879e3ff413f828904e60a1441788330bca31cc80a835b124524ce00483cf1ffa009c009858b126623e44ab827f1f0e22a24abc93311f20c4c2b2858b0ae215f400483cf1ffa009c00983c91ea2402c03a82531e86254a499c3130aca15c400482891ea2402c30548f98842004c41a80ab04fe0f221c2c3cf070922ae47088dd0dda2332454cc73105d205e1888f508f9b13b4198470f8026009407a84ab01f91c0e6af821d1c9d179674682251aa9101e80a83cf1abe393c2f6821d122d0e1603a8ffc865b0cb41c28a890dae2a121c2c6e10dda2b12196cabd15821b6c54041cf879e0f447248e4b080e33da0cbc9c513921b7c4e8403987aa0f442f2898880130f3c381842b065a108400485c70c0600e47394009865a0f3c3818ca5194200240e781e107da009c009801b0d2a14ec73383851412) (ReplayFast.packedGroup 6 0x14ae4c2892f1496221c52089d90723197c037810707210fd6259858b07ea28c2082ca3d153a0f6452c407b87da1bd41e886c10f1a262c03d8a5d0b160fb43c6893705f6071c2b8857d0b1229e453a8a2908d60fc4258855911161f643b49042803f09741f686f5003e1e344c589010b1624dc1f6878d0d820f541e985710b1229e4514865f08d612c4324888b125a041403789df07230a6c1c8401f84ba14ac2c5825d095214ac00f857d096600242b88533148e263c4828a2b12762a3424e82fb038e2984084845507e2120c25b87b5111e16c64ce90428a6718e42d8853307b216ea299c92b130614cc51645bb930a24bc525853385f6071c0cf8f5c8a5709741f686f3121212dc0bc8894875b12cc518401f84ba002401380130036009425983ad118215f400f83d9095223121d6c25d096614ac2c583ac8a5725742dd8842875b12a400483ad108e0f642be8852875b12cc00483ad05020ede2be84a912ce0f644af43ad8026006c2a580bc85e724141ec88fa84bf28b42ba892a84bb0fb437783b511ba2bb415382530a562434299825d13da1a3419883ad141e13a43688b2b14d2178c0848b090396097c4b785bb10b9097e1da8253075a1a3457686ef0fe20ce41b2814b13920bcc1db885d033a097c585425d87da1bbc1f6869f0c820fb41da8aed10ba09d412e4641876a1904576469f84a60ed457685e70c832cac42e85bb042225ba2ddc281014202ea299c3ed15da0f541e8865f0cc22c2453485e30ad213a417286d48a570fb4129852b054d11fe1d98ee088d700241f6878d148615f4206c3d914e90fd600485850b160fbe54883d9149d0ee63608a1d14321b6c502437b82ba28743728a1084d7004c01284b704d50d76191900906690ca6387847a82e705cc4984143885200940a187cd027d094e47586ef0dc62b120f4c6650d0203bc441415d82ba1bf43738a88839f009c0098b21038106be0d7896514f906be37e86fb156105ce0b98a890dc62a020b9c6fb0dd22b020aecab90dd229f203aca750df62a52004c71704a600241f68027002601d40ae8a190d6a0dfc1c081730372070432685810b0a1aac5458a1082e7094c0ae8a1900121ad41c0895b06fe26a41e78f5f126628220aec3cf07da00240ae8329039e24d41298173054a28240f489270342067c0d741e98b1615e42c78a11141a27e437883b8835f256c1bd89a882bb0fb400483cf0d2a094c0d783ed00120f3c0ae89350363009c009857d0b16406a0aec3ed0012073c1298a110de2281424e8a0109660fbc4fc40758e2e00241f683cf00ea24d40ae837b03d206c4117840c83d305741e783ed00121bbc34a825315da1034140885c83630f3c1f680090652073c37a86f3054a06c453e8a91138a127453281a103d2250a194c69d1c9d07a6259857914620fc455041cf879e0f4434e8e9e836b0fc424e8a6082bb0fb4379800902ba05cc0da858b054a25ac54888a50b62248c4e241b580120a941e781b1128625ac54885b1033e393a0d8c00907da0f3c464417387da1a541298009079e06ba0aec3cf07da002449a86f50de61a5412980270026057480d82a302e606be4648aec82e7009c00983cf00360f447c3856d128629f455084b7093a22543f98a6500de3ce20aec3cf07da00240ff840c80eb1c5c129800907da009c00981b500ea1ad41bf838102ba05cc0e0864d0b022b24355417380121ad41c083ed079e05cc34f896f0df225ac12f882e82e7002435a838107da108400980ab029a05cc4b786fb0dc61be44b1897712d63d2c28982870c9e13a418a858d097d05ce1e783d102e6087c74f84471b9105ce1e7817282bb01d438b80090d6a0e04013837f067606d41f683cf002606e47af815d035e009c00981b9123e24cc49d41af879e17b40b9ce4b088636620aec96f12aa245c17f86e30df218dc2f6897712d60ab47bb877b12a6267481f4075836a1c5c129800907da0f3c4d983f515da3ff40e7807502ba0e5c10c83cf004e004c5b6901b0a461f7c2dd415d83322af457681af036215d44e68a99161218dc28b86c30a6501d61f68abd0dc62b1400483cf04a62bb47fe897302ba07a423581ff00ea088c1088e6713e2052c52d415d92e606641f68abd0dc62b1433282ff0cb6094c57680ef07ea2a141ea802700260f4c4a581bd03721954441892d0ad619e44f88b0905360e3c45f81c903ce1d7c0b9884106520844595815d0bce2c1c48841cf87da2af43718ac500120f3c1298aed1ffa0fd4542842100260d744b9869f0156144c276891108fe0a1c059894b0bf2073c0bc894d096a22722fcc3d5079e06740cf89cd153219542a8447f843e38da1aec3ed04a62bb4004886101420d721cbc28110c106d638b85f9103206d41cb837b192d0e5e0da83ed079e004c01283d1139a0e5c2c585790b1e2ad45548a390dfa2a1425b84a9093a227423f8a5514da03741f88e02872f273400482a5153219044a581a1072e0fb425b8aee872f0f3c1e9889d072e125c324847b14da036408384ad107634aa1cbc89d079e004c0128a5508fe2d12152c3d5079e23c20dac3ed07aa0f3c00983d300360a940da85850c8e27344a5857d0b0627bc55a892d0dfa27c4542833d096e20ec0458d07045e3402152c199004e004c54c82a5139a06fc3208997150a12a452a84b7113a)) (q (ReplayFast.packedGroup 6 0x6d435b801f14320e44183832d0a7e10a40128513093613ec1d2901906b604f22adc3ed036a1adc0f385fb003e28642ab82da8a7f14fc52a801f14320e441f681b50d6e079c2fd80ef00122ce41ec8a990caa11ac77f88e08a7f06d400f8a1907da1adc0f385fb0a7e155e14488608a7f1adc1f681b503ce17ec077801f14320e4432b8c8708d710ac21482e9074201a21dcc3a51b2d0e460da8abd003e28641f686b703ce17ec4e682f907220c3c2ba8aa90b022a647ba87f90a0a13e43e3899e8723252c1c88a55036a273400f8a1907da1adc0f385fb065a0ee4253894b1532068455e863705f2165c7ba803910021fec4cf899d157614a4156897310c20cec7da43b9872229540da8abd139a18dc17c829907da1adc0f385fb065a15ac2bf8aa91672072432e84ab092a19c444e8a6d0ff2041c1f8850510821aec2ad4391836a2af44e6863705f2007c50c83ed0d6e079c2fd832d00120ee455486710ff21414235894b039214fc2bf8b390722101441d88610ab60c441cf85df133d14fe4a58abd05f218dc33887fb15762a642cb81a1096a0ac444e446b87da06d435b81e70bf600242c0858d15320f6459c43b9836a0fb435b81e70bf600242b58a9907b215cc51c4391836a2af431b853e83cf1b7c36c8abc836b1adc1f68391036a079c25483b9072e11ac4e68009093a12cc25b8a6d147222741ec82f7153216142b6894b07ea2aa21cbc4a905420e5a235c3ed0db206d40f384a9077200244e2849d096612dc5328a31112a0fbc17b85850ada250c55083f580de0fc414e43b994aa1b6452741e783ce1b6436d8a7c83cf2ad43728a84836b16242be81b515321adc00484290026006c1e88a3907b229541dc85710b1612c424b8a851552252c045883b14da13cc26f83f11a2906d62be80ef07221adc1f686db03ce29d42548397096e15f44de84b3145612a45238013003600941e8888f01f603742b8858b151a022c49d806f036a33ca0f3c58907da1b6c35b865d0852004c00d83d103ce0e4c1dc8a430962125c445858b14ba13cc2b889370116041c53c806f06020fc40e48ff1188e34543ec86bd0f110ee607783910d6e12a41cb84b7095226c41dc81a107e90ee6254849d148215f41dc83f58b1624ba1dcc887004e004c00d83d103c201bc0df808b19f20fc42b88a4a872728a42548a2083cf0fb436d80ef07220c4c35b800908c60f6451485710b1628b44958397135a079c24e8a2483cf068417a81c900120f6431c867b08aa0e4c3b481e6872f198c21584290026009425b864b11061a4c1d0835b1dfe03dc19a43938a2e19743ec861309f20a6414d8983135a275c139835b14a10e4635b801f00120fb450c83b90db212a450889fd05f715f42598a0904a70f644fc401f80120fb41da801f0d6e1b741dc825313de12cc254857d036328e40bfca5507b22a6200fc01f158a0fb40bf83b5157a0bfc0d88a990c660bec672825c85f7007c56283ed02fe0a9c1da8abd05fe06c454c82fb129a126c53686330cb62c1c76d891113e20e4c14d81091f7a0fb457682a30b1a2c2a17dcabd00120fb41ec8a551eea1fe440285051e5a097458389111db627c417d849514d90bee32d810907320b1e1f683d507a207142b48b0903960fc4595848509ba40aa12ecaed0ba6179c2f18b2b161207b60e587c8836307b41f683b502fe007c5628aed0ad62c241538abd05fe06c412e8b0b054625341d885e7141e1b54583868d09ba13a448889f114da0e4c14d83f10212109a0f6c3ed076a05fc00f8ac515da15ac5848abd05fe06c412e8b0b054625340048b2b05f625cc1c881ed072e174c16343978ed220143af85050aae1834338439187a210242028861050239d217dc2ff07a20bec0f6903f081210140cc85f90c1239d217dc2ff0ed2201433883d507a618bc108892d13e10b1e2df83970c150a8e57681c9038e2c2401c8b2a84bb0fb42c08aec836305fc1f683b50afe2bb20bfc01f158a0fb41ea83d302fe1614323856d0afa252c4968aa90f1a0bec0e489f10cbe127425b829b071e29b444e810710821d7c0f684b3107505fe00f800907da2a640bf81b10f1905fe00f8a99001205fc54281b1896628e41ec84a914a905fe00f8a990012162451c83d914aa12c40bf889c80f719240d8401f87da0f541e886f504ba007c03d88cd0d821e3476c8a0f0afa29e430b868d14ea162c4ef893706820bec0e48589145211ac258888b00de1c244dc81b1861a03cc16381b1059101ee00f825d001212a403d82a3096600e4082849d0762179c5078b070daa19e434684dd096e162c1c882f3072615644978a4b110e29041fa89d88ab30f6449d8a8d111e29844f183f585f607241d6c10707e20a6c2134391925628845158885144a275c51682fb039218ec083866108aa0a6c1c78968854701ec1f686f300120fbc1d6407b87da1bcc1da83d507a61614323856d096e15f44f78a4f12862254550849d125a0bec32f81c914ca27a422a810705360e3c16987b709060fc4151401f84ba0fb43798009003e01ec25483f5072227bc259857d02090e461f686f3001210ac24e87cd160e11fc33c84b709660e442b6857d0bdd0e462e98391146224ac5108a2b144a275c2f1863b08aa0a6c299c97d14590e461f785e30a560f644c7893b151a223c530839113c5) (ReplayFast.packedGroup 6 0x22c05e83c9067606d4183885d1056214c34c883683cf01ec18382f104fe0a2413983c10fe220ac4178833106e22243f441b58aca3d4413f828910ba20ac429882f106618c4217406980f604f4004831300d212a40da857d096604147a8828901d506d603484a900f60c4c331813d001206d458083c705be0e9c4418647096604120dac069096606d20e7c5ed1276247c0d18916836b01a4254807b027a00240da839705a2041452c89d10b0a15b424e84b7129e2ab453888a105ea0fd20dac33b00d212a403d83130cc600241d38f5101aa15340f381eb0baa20d40508eff073e073c15281b483d701ec03483131ea2198c00480d50a9a079c12e84a9016e07ac13280eb00f60e9c32388c71dfe208a0f5c66301aa1534147822f054a03aa0dac1eb04b60f644ae8983125606d44d6425d8026006c2a5425b931e24ec4b381b5137907ae497898512be06d44d841e7895200242c2828301d7214c42183d9108d01a603d8313027a0fb401380130036009403481e71ea203ac141825a81d7097420383ed00d201ec09e81e706260e9c1e38f510cc6002406a854d01d609742588649053a07ac1ea833b002600941e880f50902231c2ca850f1db2222c17b8988853b0f4c1ea8649125a0f441b7811305b60aec15285951db2143c5ab425d87da01a40758acf00f60c4c09e81e71ea2198c1d383c7001203542a6802704ba0a9411785851536073c3238525070a236212ec00907da0fbc3788253881a290a075c4b900f60c4c25683ed027a01a40f383a7078e009c009802501d607ac1b8836f0b1e160c07b81bd064507ae4dc86f1138903ae154807b06260fb409e806903ce3d4433183a7078e002406a854d0026009407d80eb1486222c06e869d119a120416d81cf054a37d40d18a7481d71bc42688a4e80d301ec09e806901d62a2416884ad09a22962075c3131ea20a242c4884280d301ec189840101d607ac2be80ef0cc601ec09e8009085610a408289d10c920e4403441eb80f60fb40138013003600947a882890a1e2132075c40100f60c4c2b2857d027a0024075846307b204144c783a71ea218d41e3827f12760cec0da896681d7100403d83130aca15f409e800901d612c40828985074e3d4431a83c704fe24bc19d895f036b0bd43f440eb80f60c4c2b280ef0cc604f40da858b110603ac58088a110ee21bc19d8f5105ea1fa413f8872836b10042be80ef0cc600241ea86170c92041425e899881d70bdc03d83130aca15f40778663027a162c441857116020cec0da80eb153a263c7a887e904fe259a0dac94f1ea2042e144882a81d70bdc037870901af071c0e4899280f704f400f800907da0f541e98a1d00f626a4075810b140a1bc4508857d0ae20e6c5048a0d11020bdc0da83d913fa1924496858b13aa249c1a281c901ad06d600f80eb021628144fc84ad09a227f2085c0eb003e01ec4d4853d003e042c24e8a01095227f400483d9141216141f98927096e0bd4440806f0539042e25489fd05f60022075c3ed003e28543768a050a26007c1f68a150dda281403d89a905f218f414c813d143a137427484ed140223d4084810b13aa0d140758881036a2534129879703d5094e00f8a1505f21ecc55d829703d7129c4fe41b5803e285414c82f9021627540da87b710063b920dac01f142a042432d83ed15da04f450e848507e228347b585e3058d042e084801f142a196c1f68aed027a28741ea83d30d1a24b476d8a0f0ba6178c5958b09073a072c39b82d30fae1edc3e487971412194c4fe40eb803e04f450e83ed142a1bb450284e9140213b447a810909ba01ec4d482f9095605dc4fe407b803e01ec50a863107da1bb450288bd003e28541f6813d143a06d44fe80eb129a126c500810b0c2e195423f8a0911ea042425a8881060a0ef40bb87f909ba141412e86ce821728544a6849b1402196c57682a10cca0f541e98883125a19e44ea829b021616342b98a0916162c2428b8303082e1742075c01f036a03ac4fe41b5879e0f4c079892081d7007c50a83ed15da0a8409e8a1d0cca00241ea83d307b2282432a8581110624b458589d50546158c400899d036a2204075830b059206647e741b587da2bb42c08b0b0546007c50a83030cb60f3c0378f6b03d623d40cc878f0c06188a03dc01f00120fb40da807b14221bc450284a9093a12dc25989fd140222044fc83d908aa041c50485850ada0fcc4938a0d09060c040e485b10f6901ee004857d0b1201ec504825313f90e6e2be8a09001212c44fe83d9097227e216dc9630de225aa12dc8590de221320f3cab90de22a220dac01f117904f600f83ed0d6e06d40f385fb027a1b5c50a855707da1b5c29f825b07920d7c46e425b87da1b5c29f83c904b60dd446e425b87da1b5c4f6853f05b627241a2839b0c7a0a6433d865d07a60f444b7860d13360e8c01c8565154a0b64178830f0622156c12d894711321dd42e981c90f161b1c42084dd020e124c534460d87da1b5c4b785bb842227b22adc2f1061e0ab40ce89468aaf06d400f83ed027a1b5c50a86b703ce17ec077802700260e444f6855706e23bfc1e4846b04fe0a24142865512de23e447681bd212d155e1f686d711b914fe144885c87230c1c1d0835b078d04f61f681b50d6e079c2fd801f14320e4409e83710aae0f2209ec55b07da))) (q (q (ReplayFast.packedGroup 6 0x3ce079811284ef031c13b883f068e213a0d7c1af140a285437b8a1084ef01dc322834d109d057613b815d14090dd6328883686bf0a845a488e4869f031c41f434d818e20fc03b86fd0dd221640f4c1e910c90d1e37d885c867303d423d40c7818e208a196c32d0dca1b7c540432d8bca29f216dc6451691031e03b8013004a0de419683ed20d60b6c063830b1dfe3efc1e380fb06261a0c432885d0dbe182442c432d878601da185c37908520e841d28c6681db03b4185431f8dca0fb2185c64f02250bee3278b4885e3101468e42db80ee0de483580c702b10b66215842106e621ac74c826b0792279483542d391de11f44da42d18dbe1bdc54442c9801215f425980ea858f27a436f89f4855b10142018d0485470f541e982a11d7d074e1ea83d103a50a7e18282fd14290a761e783d11c7638e42018e36803f007c0348a18827b01a409e8ac4852f16bc2d68a98850b1384538427f833217e213bc4fd06f509ce32388c684cb0bdc14b425d869a307212dc3811f89091e2a4894083af075c28f420d808e37020f6c0d5196107ae1d389a080d31a5403440c3853e030a0f3c2a1063d077e303903882c70ba40b141c7844631aa0dacfe92151042e3b588e681af106c10640a59fd2254203dc02d13c101de430806980f60fb4034807715a2029414480d6814b029403d83ed00d201dc568832d0c6a3d4418383c906760bc416c83a720ea042c4a3896f13361fa44e4410b8dda262206bc0270026006c012885d0dda2132052c07b07da01a403b8ad104fe01644554077814a01ec09e807701ae0f24085835f11c9042e09e807b00ee029406b810b13ea06d41d1840b0ac906d64bb82111345042e02c88e480ef01dc052806900f6042c0da805912ad06d603d80a500d201dc085825d079207ac0da89ed12de08444cd41b580f601a403b80a5021609747a883070c6a0bc4318807b07920cec03b80a50ae615fc33888ed04b61fe43fd860b0a0a2aec2e981b5127e07b448d41b58bda1f9415689c0821718d413f828904e621744158833105e15fc3188f7b033e214a06bc28910c90296034807b027a0fb405283a702161bac06b89c51dfe2b6a06bc10b00ee0fb437580d7096a225206bc10b00ee0fb409e8069014a1bac03d83a701ae0f1c19d87070369035e085807707da01a437580d700f60c4418383c1112a271477287fb157606d41a7897f1f6a21620dac6c50a5d042e1f6806902162c740ef806910ba0fb4034810b163a2ac409e80a500f610ac21081e6821701a403d810b04e22172085c06915620fb4085806b017a2582085c06900f60fb409e80a5074e0f2c18389c90c7a0f441ea8ed9154a007c1878b4b03920bc41e4833b172a06740e3407780d201ec09e83ed07aa0f4403b80a5074e042c0da83cb061e077c7cf899a83bf01a403d83ed027a02941d383cb060e272400f830f16960bc41e4833b0fd2071e4bf805911b906d60348077021601ec1f684210026071c4a3828304ee02ac0da41c780d201dc0858ab107da04f4052807b085610840f081c7163a077c0f3c27d0cb217342d781e70b7607ae1d3868d06720d7c0a141e78fe21a241a389ec83bf01a442e41c787aa0f447cf410b80f60fb409e806900ee02941d3801f07aa0f4431886eb1462035c08583c70676071c4a1830303be3e7c58e41df87da216413e86590fd208444e2839113d1071e03d83ed027a01a405283a7003e18c43758a3101ae042c1e38283106a06d61058b0282170f541e8831116a222547c281c703922c7476c8aa081af0fb4375807b027a01a405283a7003e0f241e5833b060e2d444e28f6d12fe0dd456d40a595821bac55c407780d201ec09e800901de01dc18782850c6a15d43e383cb15822ab44d183a5074211ac32d86310396244c4fa8581020a195c4e882f91ed607aa03bc06900f606d40f3856b01ae251c49f810b0c62196c1e783d31ea20f2412e82f106220c1c19d891b10de247c0e582990ce21fe43fd8077157623a4052829708fe0364497861708f5035e06b8a350606210c144809f1ea20f2412e895d060e0cec4c187e91359035e2b583a70cca03bc00480270036091c188849f0aca3d440ef828905de043c42e86310956035c1328f2d0c1d09967b884051096209c3f58846848f15ac1328899060201bc29f856b154a07247a883c904ba0c1c19d899b139218f43f48b9512de066404f85bf11f2091a132c631060609940e3829d1ea20f247c2833b060e21ec3f48873013e207a14ec2891f0a207a132c63104ca09cc43b899303923e12132cf5107920c1c19d825d12f63db44a98375116109767a882d9074e41d20f3c1b500d201ec09e83ed15822ce44a781e713a209744d1827307920cec7b6897706ea239212ec13d036a0fb40348b39129e079c4e88ac1060618c403d81c704ba0c4413283cb078e09fc19d87e912ed0996181865b074a0e8448989f5093e29c42b181090732201212ec94f038e09720f3c13d00d22b0431880ef00f610ac2148307072219542b286931346220c0e382ed002a09720dac06900f604f400483ed036a2b040828b39129e18c40f385651346071c255825d9f0a22820f5c4ab1141079e54e8ac1129e0c4418388a113a2230c03781a11002165c4ce80390a9e268a0dac06900f606d40f38013003601ec03481b50622) (ReplayFast.packedGroup 6 0x9e40c083ec84f3193c332868104060f3c1e986830651080e1ea83d3071d06064e286f7137105e608480c702ef035417d41138d02042403a803901aa0bec1f788df074e0fb437b82531f0601dc15484bf1f7e3bf419d83770506073c3b3410982ae01d40898279003e01dc1d38069157a0be415189f102123ed44498973107205e2084c069074e0aa42158421067601642e68177133211fc084891082ef0f3c3119015040607fc1e5410985f210ac1ea84dd09d229b4084876702ee066452a865303010a8e03483d507a61a3449683310f9a3e0c32984dd122229b423e8a5480b301a403b827d00b2238213cc07503472b441f6411380d2273400f8307074e1994151868d13e201d41ea83d107da044c76c8b1d078e0dbc108897e82270c1c03b83cb0506166203ac07701de01d41448069022609dc55e81a3139a0c1c7a841a380ee0a241d38efd00d203bc13b889d07aa0f4c31b8ee50ff62aec0d1892d0ca629543f8833b04c9068e03b809f00d225cc444863502f33db44a5411380ea01a403b8289074e3bf404f8039085610840bc85cf12e6227455e8a99060a230c1ec86330ff6295455d8113139a1f2c13c411380ee027c034897305120e9c2108013060e3b7432b83c5015a34f415d811282f301dc03a8289074e3bf404f80ef00722d2417d862f0ca2031c83e82a702f20f641cc839512ce3b9418280dd068614c20bcc9b1148e257c0d183430ecd01d6077803900ea007c5a482fb04ee3bb432882f3018e237c16d81791362291c462825b1152257a0bcc03905b60bfc328862f00ee0f641ca86710ece05e43fd819907322aec167825f01b2096c0e7828706290b6e328830307b226c41a482db12bd0c0e1ca834912ce0b6e12d825e854f27641ec89e284bf23141ec88d080eb03bc03a8277003d01d603a803901de28241ec825f13f901d6077803907da0a9c5a482fb0c9a01d41ec8a430df6294a13bc64d1691097e17d801e839703bc16d403984be03bc0e5803904ee0c0c16dc2db003d0c0e01c81cb13f228a41bd8a3484ef27e45148a3d0dd20fb212fc1cb13f200e451483851461072e01c8a2904ee097c18183a71dfa0c5c51880d503950c5e0778b490c9e1914261430384be09dc01c8a29004e28f418180ef07da1b8451a86630b1615f418b83731f8a03fa18bc421004e004c0df83c906f20ddc29d8b1f12b90c0e51e803914520c7c51842d9815a02ea12fc27700ee09c413e898312ba41f410889d683972d241f686450dee28d201cc0391462072c51a825f147a0b2636f83ec84bf00e4518825f039628d403b83ed0df227e4141830f1ea1072e0e58a3d00d203ac51c41cb84be15e4516865f062e00e4518807700d228e425b888507da161424e86e7145628944fc8107050623dc16c83cb130626b41c681cb09f20a6433e425f84be09de0348a3884bf097c51a8039146213f403b842b0026009425b888507da12a41c980eb147a1b9c4fc831305b20e7c21889ad01f617c44c189d701ba176c6ff821104fa2572075c64501d5097e01c866b0b3600e451883ed00d21b7c51c8a3d02af1934075c0d5169100e60ab892b04be28d4181807707da01a451c80eb145618cc3388801133a09dc01c85c10c16165c2f18a3d0dc627e414dc3771f6900e651a892b1456257429489830072165a13bc07704ea0a044c18f2f12b9097e495807701de13f41ea801307a6006c33184b70afa12741c98069011628ac512863f14721154322862d0d0e275c0f489f904be09d414089830422257212fc0691472198c07783d507a61914316868713ae097c2e0853b12ba0cfc6d3425f80d228e433180ef07aa0f4c322862d0d0e275c14d86790afa28ac30585d30ae214ca0f4c0770842004c14483c9017e0de40c2c3770159055e0ab858b1469055e2ba8077050e03bc0348a3901d628ac0ab89f9061e0f242fa83cb0c160ba429d41578c6601a451c83ed03c2097c03b828701de0bfc3718671147a1fe43fd8f771692141455d89830ca2072c4d687c9130e174c4ae85c10c1503ae03b80ef084219342de834707da2d2451e86e313f20a2483580bb20120f22063c15714a501de063827703d203ac42380c701de01dc3278b49069e06141f641e989520b220abca3507b22a52075c46300120dd413b81e9096e055c07541e986ea09dc1cd849d03d2055c231834f00120fb4429810507b21b8c51a41e984ee01dc1e983d10d021c420abc34f07da055c06380770c9a07a21cdc37508c6031c13b82c9097d0e6644283d9111d0dd61a78277096612d41ba82fd05fe22621bac07706ea0e64326885287330d3c06383ed07321b8c2bf8a948733031c0778077169215fc54e43958c9a19444de43758c7e0d3c063807706ea0e5406e88691132096c33888730ff62aec4c3439586ea036429180c700ee009c00983951392194446e825b06fe14e4165830903790e561f6834f0dc601dc4328823106e1a041b54375818e03bc03b839510ba0e641ba8b4887330fb41a786e310c90e5642e863f069e0fb433887fb15760eec39640c787da09dc0638077107e21641ca86f91dda217441384b702f2207a1cbc8570e1d0e561f680c7107e21643738864871f0a84328862c823b1a0408e43858dfa0fb21bdc6fb07d909de13b83ec869b0e541c789f4868f0f541e785bd0aa1)) (q (ReplayFast.packedGroup 6 0x2841f68013003603742c5808b00ea0fb403780dd0b1615c403f40dd84be01d203fc06f004e021c0898013037a00e403a86450142198c03b83d507a61654077862d0d0e01fc46f8105069a0edc24e851309ba1564523892f0a56067c13a829c80ff01d4322806f004e021c0898013037a0f4401c8077085212a4079849709e6073c0f480bd0c0e11240e9406f810e044c05083ed00ea00e4009801b0b0a15f42b6808b00fe03ac0ae84a90cee0fb40ae849d00dd01fe331837f00fe035429d406f88520fb40ae851309f6098426e86450cc6004c01286af0d6a189c08480fb02a605ac0b682ef038a04844408a0113fa26a4493895b020e0374321819d00de34aa090c34d02421b9c4a189e914ca2a8444a83010759048655689d1114229c44a7829905ea041c1f88426822701d403b83811f6a048408985c30d6904861c083ed095227743408fc502b9044e03b83811f6a01d432283ed01aa2d2412d8284814301a41f6808700ea00e418c84b10142044c09084b7094a05fc2e185c10422094c46f86fd07dd05fe03b813d003e09f43d8412180ea00e4322864702fd044e05080750856108408986450c8e173a089c121014201d418c8087007210ac21084b7094a044c108c0d508520f441bc8b49078e40641e484f3061609e476581e983d2100c2048d1483d30bc4757412180ea12c41f68087003e191425b80d5169204142be815c814301d404381e9014209ac108812084d701d425880690cc600e41ea83d301aa0b8c31682730c8a05fa108c07501d6007a050c66300ee0f541e980a1017609f406a801f0c8a18b20f4c075096201a4043803900ee189c30b81211692007c0bf87b105c609f4139412180ea12dc25883ed010e01dc09e8c7f020a15f4139807f1f6a0572082c13d07da00e403b810504a61b9437483ef11be0de47e54087842201d4090808704d607a403fc2a504e608bc03f425f82ba12a414241e980ea191401c81e904bd0a1601c88df07de1b9c082426b82421ad4108c07502421914043866300720f54013801307a60f4406a862d0a76084413586870b1616f42e081bf0b3e073c54384031c8509ae1f68075024219145a4821111b222f437388e48423198c32283d507a618b4343853b00ee0c4c1cf8fb5115a22c410888b8824301d43318077024204f400f83a706261ec406a82890a9a0f1a0f4c3cf00260f4c01284b1067104860438075007201dc1ea83d300d204f400f83a706261ec41e3827d04e60e240bf86491259021e03a807707aa0f4c186864b00d2021c09e801f125a1ec41cf89f104fa229a043c075010e01dc08480bd0cc60a841ea83d30c9618b434083ed0d6a0dcc1be812104d622f446686e911c90486009864b07da009c191835f03fe3e1c45e86e711b10426150866300ee10ac210853b192e0b3441889e5017d021e03a866305420f541e9864b0c5a00e4084812103d21a041b983ed010e12dc258815d0afa097a0f4c06911c1048608480750c960c3400d8f330ce60cd2089c5cf0afa1732084c013084202b403a801b0212022c69f87e706de007a084c42100ea04a41ae40c782963d1203fc077084202ec05e900904760814084407580fe01d403b83d5079e0fb409e864d018e274c06a811305060c3c1e583c905d214ec05e82050aa1044e03a80c701aa01fc1f6807713a604f421583d11fd2044c1e48271156e3bec05241138c9a0f541e7802700260ddc1b9853b1279031e03f8075027a19341f685bd068e160435a80c701da096c084c37f202903b647288dd0dc622f2063c6b51fde0dcc80a407f80ea044c076807502260fb44e980ef018e0f3c084864f07a611ec1e8807f092a10a41ea851309f604842cb86670c5a1a1c0c286070c1215a435a82eb05ca132c0b74185817a01da090c9d300ee0a1c05e411380fe042403a842b03d2166c08988f70be103661968ac105a22ae203fc07501b201fc076c17307d901fe08480c700ee1084009812101da01fc2cd8127851202ec0c283c88243031c084864f07a60f3c23d81090026006c04582051d32082c01283c301e903660358285018e0424327803900ea10a41e783d3003611ec24a84ab01b2049c553820b054e15d41f6812107960ee4289412185920a8c560889914d22a9414f810707e2145c09087390a0a3cb42aa86b909090a8e31982ff0dc619c453882a311410b2650a8a011102041c182861111850a9e00d8109018e0f3c32783d308f6049c03a80770856044c2f8839f13a60fb2142c0c7021201d454a828507d90a8e401810712520482142ca9d0c9e01dc21483cf07a6006c37186e10dbe282453a8a9103d2144c144847b024e226c6cb427984f22a24142891284f309e448084df11fd09e627184e514b9074e72f84031cb1042603a813c818f01d409e8039021201d408280c700ee108400981d311be0a241e4837906ee0b620e9c6e307d9044e2cd81d30b210426063803900ea041416483ee80eb042403a81130b3601dc00f8279074e0a0c1e54279803e0c3c2cd41f983f210142018d1e83f3345c2048eb0830307e42cd4113821201d4332842b08420f3c1e9868104060604089864f16ce1abc1cb847a82270fb4089810900ea00e41f786f9018d060608983b500ea05e60d783ec822719943408203021201d401c8179022626f44d483d91362) (ReplayFast.packedGroup 6 0x1d7479840878f7e1cc401340839e8e1ac203fc667214d01de11c8f4880eb299c21c823913ca07fc62185430b420dac0dd4069898601a4260406f83fe234a034c65311e5016600480cf008e337c09f8db902ea17fc087811514ae06ac07a4039855a39d42048d02804f039c00080e2803f0c240d99010800b0f64002401b80120ec40be40138012249422982c480130024009801b003d009622084431b7d006e034801b0026009455e84ad00710096009801b0cd601d4012858d095e252c44e857f15320d84400899d0ae62aa40e480271dba2382013c01312962a644e681a1190900963358027003612a4253807480370ed4009801b074e01bc03f802500b20f2c1e483ed00d225cc183830f16960cec4dd40278026068a012c07f002601dc141827104fa009c0348025157901fe009801b00d21ec42db807f097200e203fc07704fa25cc0138283129609fc138899f14aa2274180903f0ec22aec15889cd06e22382037c01b002601dc04f828900d201bc2be8589036101be03480130856108403a8abd0b1a15fc2e7860b0bce0092013c07708561084144827d0b9900964a58a55133e25cc13f8cea803704f4009c039003601bc009807f07d9004e041807706f200947e58012804b020c1bc8fc300ed004e041837907920354041837900ee01bc00d8039080210a421080270026009413e907d07da036433186450626128425684b9083e160c80c84f303f606f407f814504f2021c67e8d9f01f6386c7488df2810f06640838e99039d020e041806f00360fb447288cd0dca2362041c0390b1201bc00d80770842004c1f6812702e501fe0ae858902e501be01c801b00de01fc01284b50026129c07b886b0966022203fc01b07da00e403b84b300de10a424d851309f60d5c4e9837f0d6a107c30480bc80df00e425a801b00ee10a4009802500de021c25984a7093603ec05083ed0a2613ec130807f06760de44e980830b1a15cc2bf81cf017a09d405f89c913da2b044cd8947152a29a455282990c8619fc2ef845512f902fe3b389a90dc6274203fc26107da0f4403b86b5017a18247b3819714060d0c16389ec80df00e425a801b00de01fc34384a7118a22d445e88690c8603ac1328abb0ff612cc46e80ed1dd101fe06a806f003601fc044c0ed07d9020e52c8a530dc627f203fc6630c8a220a037c03900ee1084009829b015a022200dc039080201dc210802700260f443328681040601fc05f801b20d6035405682770176070414181cf00b6350c2238d26803701fc00d833b0d69006e0418681017e1994101806f0036050c082401b80de01fc340808316ce3bb43328203007210a4012836d028a006c06e406f87da01fc340806f0cca080c3568689150e193439d80ee81bb004c0128151096a03ea00dc08307da00e424d8eed09fa01bc05f807f0cca1a0410184010842004c00d8025015a144c35a8f4b083e19d425a8185029a187432681191fa6037436680f30212044c2968a9515221be450441139a3e3b9c70940f387a2411c077c5fd15222ac44e2852d0ecd03763328ecf0da20a3418d8254810700e406e858f00ee020c0378185050605e206ec07f0d02037407983ed067602fc3328681040603ba083c3d5079e41ca037c07f0d6a01bc05f86650d02080c01c858d07da162419d80ef8a1e258c4dc89371eda2a02037c0bf0cca1a0410180390b1a15fc0e783ed202a03bc17d88830b1217dc35b84010d2a13f4776849b01e60cec03783790a2612d448c84dd0212041c4c88995142904268338df0820f0f4422887a70f561c4c3c386ff09ce1d9c169406f89fa0fb435b84210026009405680fd028601bc22887ab0f0e1c041da81058cda0e0a079c07f0d6902fe03f86650d02080c01c840100ee009c00980bf0b1a15cc2bf8281037e091403b828101e6027c10c86950cca1a0410185f701de0bec19d88d5020e009400980fd004e06fc2338104820f26c44fe8a470f8224ba082cdfd209e37aa079c07707020922075c33d117102fe03f8681017e037632286aa817f00e420f818507da01fc03b827d0d6a0e0405f407f807210ac210807f0c12035413b85cb047201dc044c41f016d01fe01c80770856108403f857b0106161c2c6858f0b9603cc04484b501d5022633283ed0d02080c009802501f60374044830f017f236446e86f911790226044823f017e01da044c42b041e3a1c04440f3807201fc2c6842b0842161c2e5821900ee020c200846305f613ac16a82e118da315c11f820e80ff05dc01c842900fe12e425184b501d6180c438885109e903ae1f68817035d01fe0ab807f0cca1a0410181cf004a004c07d879101bb01dc050c3811da501fe01286650d02080c00980fb048600e4200869507da38ec03f8dea810f107c01c407f88ce288c28584d280df31bc6a2403980ea00e403b842b0842004c00d83d1010e01a4050806f027a007c0bf87b1074e0c4c4b9828305120f1c04585cd156a0dc40fc8273052d01be050808700ea01dc214801300360094037831306f240641e4907d028a0a0c045807f0d6a004c0128109101101fe0378077010e0de41e48289050601d41e883d506260f1c172839f0856191406a8b490be215a42ca8113007212a40798497042209ca037c087022601d4322842b084201bc03f86810396215203fc06f00ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3d243ca843f04bd0986124800c81b70034130820701b6043c7d142078872167404880f3033e181411c820684c3043c06d821084bf382c39a8e9c83b3024421c8aab0b3a28fc30181d88493024421c8aab0b3a180c2b0904482071fc4814833281b7180c08180db001a024421c8aab0b3a28fc0ecc561049207640e542498ac21ac41ff868b08b9081e2e58faf18c5040e3018102834b011c0a38792820700342ce809108722aac264905081b70034048859d0c0a10e411c8aab18c604247d8400d81b600340878e531b3a3c0484840db801a043c1038e75021e00341038d650c0602646898cbb196e3734124823706760154017818d043a21f4391871b0e3e27fc3ad87050d7e0934128824f01b607846f140db843a0634017877f034a41a406d82f702061dda124c10f1aca2a1c0878d131b9a089c60387210e9e1c6c77587230f0a015450b80c1021e112c09b8eaf1c4a13240e78eb4840f180c2ce856110ea28fc12f8207001a315c301859d0ac221d47d0823e840f09240068099040e180c2ce856110ea28fc12fc25900ce3b8a103ca3f049a416c103840100b609ec686420783da180c2ce856110ea3e841038f9d153e3b3c0ef8afa849300341248dad08963c0473f4249801a2a1c11386030b3a158443a86b11f4228fc04c81ed0fe2092420982070b3219dc54f4249841209b413184910f062b9c574833d15d5073e3508d190776056c2368354801b02640e7800d08863382006c1cf001a10fc0878d431e02351a006c1cf021e092471c81cf021e09243028d9b1f123924006844b1ca909260e78249087e416c7808e4c8493073c7c4843f1e0238f20e7c1cf0132092412dc44319c5073e0e7825b147e093413d425b839e092421f82539e023542124c1cf0b3a18147d08c6d0ffe15847718413049108fe7718065047d092612b8f9d047f2a7c76786771f6d0036636800c839f026408780e7039e3e8c02d84090886339a0e7c099021e039c21f8c6d047e043c636859d0c0a092440387211e1a073c221800d1b85073e0e78e9c849331b468a800d1a1508fe7358e770c06003208cc4431b85039e2218d2c8133205404c406380c6105204cc10f047e394c04c810f1d9639d204cc10f1b9a289c74d803d1aca08742258eaf01321c8478682491d6a143c73a8a27021e3a6c65e8cb90c06039c11b81191c1109260878d6508963abc5138e9b01321c84786874f0e363bac3918785150e04dc71284c91d6a143c35083bb0d4a34640c4835506b2118c233815b02360c741548e0918ce03e211fc10f047e3b2c7d1423f821e08fc122c4431b3508fe0878443047e043c6d5423f9a5a08745138dc31f561c8478687230eb6063420f86030416092411b850d0232091411f8d7a849334b410e8a271b8636dc6ea85110d42319211fc0410252055c11f42458a46247208cc4670232298a11fc035128a06a423189068433419440d4211887e110c6e74165847a0aca093c6550b35043e0b28fed087a111c6ce810f03da059421e80771b8a3b2c6748405007a10e411c8619012218144fd864d0b3a14d40938dd70a0614520b2c43d0422043c11f821903da29bc0b280b7035f107c0d74219888e08fc087823313ee181421e85431fce3f540ff88d3211208643f990351cd108fe21e823f042104667cb84da81cf1814105841f01ce40d4094805f023209541388243856a41e211fc10f047e08dc7a4843d088e08641058dc51b3a377401b805b1506143c10e818d0e463f8c3ad846308ce0f646be81a9206a04a402082a91e2d08fe11f843d042108fe21e8a87088e367460387211e1a2a1c4878ddc8433371408b8ce88423111c69741ed80a207b2107c19f0bd627ca101c6f7175507ee287869709ad074e23b82b901f5073e64086951ed21362087c447021d073623386031ee627cc34a85230f9d043e21e8dac8027043c00941cba0a617ba0d7c2050c062ec43fa854316d2010c11e894901d6234c51d8f61057a1a9c045862d094a12c4230413d8a86234a008c5a1035d00362a0843508320f9c008800d0ffa11cc2ce813d024e32020e4c6f303110716351888c838302cc3e8413782be04da0d9c235029a1f4a0d8c19f0d5d065e0cb8d9e835f131c07941ab8a460aa47e941a3883e3a3a011c14d0045067e26385a501e5008e0ff802283370bb4174816f10f1065e84a8dba830b148c1b341818252033c0a4885a82ef088c0bb417f816608d40a583f882fb02cc2784179902613da003c007162d05de351804b086e3a5c1f384630a46256463b41738a3a052c05e89a4820f051c0678db9020d057659e8e1682af003c79a41278212049a0a8c7850ea1050e1558026827b157429041279f423c0c0794121888636a208cc59d01a23c842f786c90d9a15742f5862d0cea0602088c41b0252272c42d40098012044208ac00907f9044e00481cc821f002422f410980121a12083c009195904160048abe81ff002453b40f3801210ca014c009005103be0fe8043210213c444b801904d2234a076c4c90336133a075c23d1fcd039e30282370416225c57d828f024a0952071c20501762c6a06ec019056d0366291808984360222042c1fd010902fe1558f19043210dc105841d0f5a023474b85230236118c7988759004d028621b89b707d5008e7bf83db0045027e34883368113) (ReplayFast.packedGroup 6 0x57421e804b0896091c1108e28848f091c5098e34848f00347808e3282bb36440068d8e82a3054428e843d02ba05dc1238eb909de383a123c437001a32fc70689ab08f211c422581051d6d057602584370312284c0ae42419bca13bc6c1423d886e00346c38d8082a3054421e81770896088450f8eb88443003465f8f131d6d05de6e9800d1ba1054628e804b086e143408f81891426091c3448e6304360aac0a88ec8804b07b4012850d02ee088c48185fd0886364a0bbc43d02ee38a46468d8b08963c4c71341778886012c6308d911b1208d481b80b91e3100960bb8024820f13240834025887e110c21e851d086e07b40128c691b6e36ec03c900083133c040c441778a1a10640bb4211881e05da0edc44103b5083e2118cde8313081c209862482a31a841dd818902a20d62103c6070ac23b8c11f801704ae0a6c43a85f3085a3f6a102c3211d05076e10181db087a3c0408c4203887e110c6e341f39416122c264801709f63b6c0a241df83fe020a0edc4431b95076601e8ef682f7031401d821910361cfc0bd8f26839b1a8c0e5cf931e11070e1d083a51a4906d6264883c83633e545414101887e04020d7c443087e34c207cc2bf01f105961c1826a82b300ac392411d8bde083c79e410f88c6116a086c0510a82017420c86670cc61642081d0631c4228ba080c44108863782078c221039d00e621f8449001a112c6ed401389120fda006c013001a00e41e486030b3a273c2a18165079503ae347825e81c7199410340d3887a084205cc41303bd02d602184cc80fb053403e4083882606d203bc21f112100e6009800d18863f541b981cd0e05004e0098fb3001900761088eaf08963732009c00d0a86180c00982052076003408782870532004c0d78039023a1fc47f6801d01c6056419a82608073003408782870532004c0d782050086150c358857700723b5c04681bf02520cd201cc00d1fda02ec00ec10f050e0a64009800d0a86081411988d3021a180c7a7804300ee24e2009c0390106043c143800d1fda076405c80b51cfa034c364860301d609944ee82990b3a3e8436681c303e60a240e5857b01e2171400e848d002612ea078caeb15e21be457940d38c061ac42bc8258816b020c01c800d1fda076405c810f050e180c0cc859d016a1b3436480eb0fe2236c132801d0d5e3d6c84485c50026034c13840eb8d92180c2ce8fa1001a1fd47f6810f050e0a6408e87f101d619d415740eb866a03c45438e8b1a12102414b40b5801a3fb40ec80b90c0602d412c8e7c816b020c3018f210b3a076c01c800d03b2150c120810101d6171c32281b1016a39f2075c4230586127414040d3850a09fc57f408381a600347f681d90072369c04180b90c0639f412c83310d023d6c57f827f0a260a12069c00d1fda076404180b90c06099473e4083801a3fb40ec80390c06020c05c811d1cfa144c13b8274810719dc0068fed03b202e401c86030b3a020c6d3851304ee098a041c26904be0b9c08140398c06003411e87f50a86043c1438299050616747d08f611fda0764041848705020a7407581c301a629ec2318d4f1cd600e428440eb8c06150c11e80eb037628ec2cd837f14f6129c1018e7c853b1674301800d03b20a740f9857903950a76301800d0a8608f43fa810f050e0a64141808301d63fb40ec80b9037628ec1bf8a7b095a2b4c01c8e6a8107180c0068fed03b202e40418e7d0a2609dc14240838c06003407580830af20a72041c6030b3a020a14ec603001a150c11e80eb03760dfc289827715ad07660068fed0466180c0ff81d885370cc41d485f2853331b465c42979aae3a2c5198e008513369c1108d4e850f0a1c78086030b3a158404142878c0616740068543188615840e581f314d50a165868b250df22c8a13bc50f04ed0a0e2ce8fa10b921aa42274281841e1b3427d426584ca0a0437986f916650a0658886eb16250596187816484e309c45918b2d0df62c3a138c27104ff1bf437b8b1084f70fec13cc62504e509de2868e94840709dc1018be30df62ea2101c6fd040509de5ea8bd30df22e9a13acb0d16461b9c5944273953e123c1774271964a1d9c57e426b8b3e2a1a134c7f10481096612c82690df21b9c59a4269965a1b8c5984265965e2cb43778b0e84c72c145868341164d040e081868d065e076c30f426184ba369a12fc7f120523c8a12ec7ed171e2e4c1a08b9081f311dc07c4259961e2c4436f8b148493083c7d087f7065e040a120c1db04b217c2078caf901e20d041a58af6841f0ecc1d785f0840f193c71f41d9816e0a520e6c60504ae3d6479040db891613ea04cc099180209746108343184901de302825700ed02661da8c1f180101de79083a70519003604c810f01b632e4006843900ee1e541208e0913e618ac7a4820f1d6a148c34a8e9b1d5e14043ea4077821e036c04c8e750132036c087800d087208e403b81d9034a3a6c0e68e0883b3036c04c810f1c4a37345438e5304360c840068439047218641038f251d5e05c40b38bee81b700342b086030b3a21d47d080db03b2024421c8aab0992092206dc1ed047d0266636800d01b6090404c820f8872167404880f3098a180c7d0820e8133003406d82410f2a10e404c810f04be13fc1308cf31e9227cc3158d0b0a461a543ea425f84c2003406d8241021e)) (q (ReplayFast.packedGroup 6 0x1a205fc0b3017d08fe303823e82c70b7c0b14167908a16ca0a1c1430585001e1138c070e461c7c3ad873102860f8c0038035182905960b38262802300440b242d18022333a167c011198d0b360088ec08593004462642c780223242162c01119910b0e0088a86858300446b642bd802235aa15cc01119810ade0088d6e856b004466a42b380223342158c01119850abe0088c78855b004468f42a780223972152c0111d610a8e0088eba85430044709429f802239b214ec0111d010a6e0088d688533004468e429780223a6a14ac0111d450a260088dc4850f00447084285802234da141c01119150a060088df884ff0044753427b80223af213ac0111a4109ce0088ec484e3004473f426b80223632134c0111c5909960088e2e84c700447154261802238c212dc01119e909660088e2484a70044759424580223aba120c0111c11084e0088d12840b00447294203802235920fac0111ce907460088cbc839b004472d41af802235120cdc0111cbd05de0088c9a825b00446ed41258022375a08cc0111b3904060088c7481cf00446e640d3802233a2031c0111a5d00de0088dd8804b00446ee40159b5a004601280950882110c00a800d0b5204040088dcb006e10f404b81770e42219c7868de11b6a360c3f78b3700c500962208443002a00340088d331d9636ca00ac011087a00542218dd110ce10fc6ef401b82ce297a00ac015003600442218213006e23f4391881d087a33ec6ea401b82320044433801a802b0054012801501ce0044059803f03a2034a08ac1db0529039e00a81ae8103119c0e6401b8202080a00ac0e7002207d40408091007e02cc10281fd0fa208c42118c49210203bc092812d002e0064030817f0372066c00a828b022a006c30d4205840a004404080b3007e0744278850d048214b41228403088608646bd4245802202cc28684f10ee21e7c78684430a32418c6c24241848222bc201824482f7119c0bd4241887a37ba102c011010202cc01f81d10233040421e8118810300444338080827b0b9c81041018022081421e813d0202003440a8e78827b0044109820504820894838813c84931ef428c4241848210f4102904b040a329c6368f130201090621e8d4f040b04040068011040a110c21e887e8427205408042058022040440a8443040a10f4112813d0bfa3752106c15f0305081600881f502020814059841b008a082c30388cf112e3fa4030805f025a40dc3654205802207d408080790101077e0598e4482031104080843d0886374a0edc3c110c504060ed8100827b143409e41db90ce004209ec011008a16d404d40118886076c008813c83b7004421e8ce7002233620ebcfe500ce002c00b862503e205241958aa304e5065e7fc87a0831f088c5bb415d849a0ed4148413d888625d2053cf9709b101660238091028e4034053842300b1004600880250022039e0ed843d08863c046d54025888610fc6d740238cce185431086630aa2164a004c1d7001100460088443004610f42e98177001a10fc7808dde8047110c00880250046039c21f87351afd039e2048f01087a22bc6bd402388860044073802503da008c06980230c0e04f40ef843f1b3d04f62048199087e08140cb4023887a00c42048f010a1a04f46cd80d100461e743d4818e80471fd40ff823118e2181c02383dd07be008c23185231b6e06ec51d882102420b046c588b704922acc106413d887a10240cc82051b3642546db401181ce00942218101087a10242208dd3027a37944578d8304821e540ae8dbf012210e40088239082601746d183370436410209ec409115e360c28682131b46094c3d3813c84a71ef43898971004636fa109c409115e360c28687710f3e3c344b88dbf040b08d40a68f0a827b41846f440e7804a102402d81af027a10f478080e6836f093410e818d13fe3eaa09ec0250812016c0db4081887a039a02ec23303fe04f45054025804a096c012808104261e94102843d001a353c73c802b00b9084e01280811cf5081621e8ca703da3c4c826412184460812040c081004a0482040c02504a6084c0258437012207b405e84110f723a5c3128495092e40dc29b850d1f8e042434580811cf9094e01281da8427076c00682130056110c6d8805d80ba39f2109cd290896094a0edc44320f5009601281db0425008638e87410041076e0ed802504b1097e207827a84b307b42208079088633ba11ec15f0e1900962208024821b18240864211a06e0fa42f886c90a89009601281da80bb142c34e8724804b00941088443087a07b40bb823d1a663794403871f0e62320c5fc840f1b0625e408f8da3101e017423181431b7d08f621e815102ed08462218025042234cc015823c8423009421e81511a5a14340158210840b08144b8423d8a1a1c9434e8de884231c9434e8dd482a307b403cc40f0c4a181c2b0807910ea08fa012c1ed004a05441088443087a05dc11e8de517f2360a108c1f704b2141c21e800d1bbe374463e822082a3009422181510a1a10f46e982591b0606cc1088dbe84b310f46e9850d005a047c2078e9708c6091e26a8e2114fd05461238437087a054459e8d7a848f07b40a88507087a373c6388f1282a307b40a84221881e3a5c4c08437012226bc0cf851a82a3012c20886070ac2189411f903710e900960f6802502a2) (ReplayFast.packedGroup 6 0x4c0c08867088e090441682250e423c3446d869d1de206140a7404b80260074006804d00b2024421b819f00be0b0c59e8437009602440a980a90fa61dcc13e82cb05b209741e68da080bf004c0508051003a006c02f82830442068a02fc0130832004c02f86250441017e00981af03ee0b1c789405980260144223807904050136009801d00b2017c0b98013086e041c264800d00fe0b14164828310f221b40ad84fd009a0ad203fc01300a23c4a035c0cf08ea013c264809300a207c40a4880b07563cfc42d80fd02d60954559835b06c6044c145405f810e007202cc013003a219c20d805918f60b8202cc01300a2007402c843703be2a3c02f82c3050602fc0bb405980b2007202fc41b008a024c07f83e5033e3a4a02cc86705c1013677982490e99008e2918b4e803b112c00e801302a209c200dc437036602f47eb401380463c0400d80231e02004c0268059012a02dc0b881650431004e0118413001a016404a8013004610ec31283fb00be13242459001135e3f942f4800b00ca13ec0b680d501a2033c08282ef1566074a02fc023050a189406a8206809b2054011c0230c0e03ba011c00d01de0a5c02c805b002602540268401003a017c0fc8023058608b405b824b0389008e02c805b002602540268401003a017c0fc81ed0046082421d807f0992052440580ff1b7205ac2d18ecf1dbe1854859402380b2016c0098095009a100400e805f03f203440f68023087601fc2648149020a36e403586751e1e2aca03fc447040a0964115852d0356057c3f085b880d703440a480f90209017e06881ed008204a410581570046017c21d807f00d6055203fca5701ea325c843405f841640d402f80230252076c03f824304a901fe81a805f00c2008c09481570082079c07d847702c64154843404d852e00740ff81ed00b2004c02d84011fd201fc161804d03f208b47d587230e361c8438587851dd61d3c05c8405038e096406784c9039e346a05cceeb00b2004c06881ed012a071c05c825a809b07fc7f480d10fea04a4278907f02ae017c6de862d116e1b242f8825704ce013200ec447003901fe0ff81ed012a0aec1178f7f1536148c00c819320fe02dc147825715663f44034c46313cd016602c81c900350166006805900fe01a2071cf0103e9037615f80fc817310ec08a8104809b04a40268201154e03747cc407f80b202e4093807f1e020b4a03fc07f00263c0406a844704b2038c0a682c30d46098c0a682c31e02074412c860701220344118823f01d6067c190822301462ba2071cf01088e096430380d501c60b0c351824504c70814296817c848b0b0c12c823101d603de190822316c9038e780815f0c0e011c0688235015a109446d850f0a321eec3e287271dd61d4c7d381351ff6060c0c3824d01820c7408d83b50be217bc07b83870aba038a11fc2310fea07fc31690891da101fe03f801282832acc406407f9e020b4c3038f010992337c7ab816b019e051c06a844703a201fc16186a311b61ad428783bb17ae2eb43e68499028107a63a487e30b71073628788da82fb0c8403b412780b202e40098f0102fa06ba03fc607008e08d455180ad04aa01fa08ac47715261ad476840b980b2021e78082e080d7041423b8675024e03ea02cc00d010e08fc035801301720164018806b0586112c151811504c609dc0904115858603543038147019e06240f48115212a148c11181cd04621dcc2d5842314e502e6009806b089602e402cc013017a0a1c02c8164817305340238a49046a035415880ad084a02e42238244850f02f402c8171043108fe043823f050b112c138423f853205f400942198a2609dc570408788960a6a009c00d0026021c0e4cf01052d021e009801b88960a52009c01b010e004c1508f0100d607e438a401b8036004c78081a28037021c00d80131e02072439581f483933c0402d8405023e20b43918721103a1d3c78688db03820f6477841c1844a20942dc86f10391006e00d801300d33c04077401b8026021c00d846700d63c04223811f0e2a01a410281cb03573c0434e8d1a80d33c04233823111b6143c77887bf0e6208640d5802680373c0476682028027004c22582868027021c035801b05723b9c20081e9002609c200dc01b010d004e2b08f9d00261894303823f05ae21d4289812f0b4a168c45b867500d2164200dc11f0035021e04382df035f111c109408785be0a5c16f80870347111c1204087810e0b7c169882d0e423c3416a84671de1021e04382df01dd05e6296817a81df111c0fa408781de06bc0bc82a1054e119c16280b3007e07b4303820b112e068c08d8257051e08d416180e90556021c3524179816600fc0f686070416107c4b6889700463a3c12b8293051e0e9c0ed8fef1f920b0c35181c1139e10b40bc41c18a2609dc59341af857a0a140d7852d10361e7c78684671de20ada077c1ed05be0b8405981c10462109407741158d46088c82e40ef83fa181c84080ef1f420452170c44704050b7e40a8f010533112c14c42db9fc20b0c040819a85b31a3c04f80f280ff109403f4297888e0a5a16ac44711b504561178114841b057c010874d041905960af816485a7111c15242cb948a0b2c32b8e46836b056c18e81b4823b14b42d9407f80fe0472103cf01040d07ce78081f283cf01fc0f340698cde))) (q (q (ReplayFast.packedGroup 6 0x1a8c1118023015e1ad459d8bf102d604ec69188d706220262011c091007a028c079804d1676008c5ff404d916601e201ecae5158e008e09c813d025d004e11880491e561f4c13a827f023e3b9c766840104a63f9400c81ff037206f4154852303b900260078001058213240248091056606b47ab80cf028e36e40b5844704a61d8c0a04007801e01fc007806b001e057c0038fe10e7a1d0c398813100020b0413a804f145e09fa003c00f00020b0400380490262024415981ad088e112c129827b10ce004c18e83210586412415d8567029a08ec7fa80bd08460e0c1df81eb0012036a009c00f089609ec02a8ffb1dd61eec28c827280131e6c245801302de00242f04007801e001c010807e800f003c0cd8fe1004609ec0b4800704fe3e3c2808272800f003c00082c1000e003c7f080c50336008c13d87791dd61eec0284023801e3f840988001058201540af873d0e861e7454b804d00d6013a010c02300423c540264021801e066c01e80550a5a008c023821f00ce09940af805f0586053403d876d004201a203dc14d001e09940af819b043e14b415981ad205a093414e82351e162dc45a084010f36111c12989af211e15ac2b7903280d31db43b787570e8a32ac09a406780aa003c0cd821f031a00f429680230992019466f88e3063a0aa47d4821680cb0154007819b043e0634264802308c6019423a8cdf04fe0c740cb8f0880cb118c02a800f0336087c2d480231fc2015c0a5805904fe072c29689a7053a1a542fb82350c5216aa02cc00f0a3a0a7202bc00f1fc2066c16182db0d46022450d804c80ab015400788a280ab016402a8023001e3b2c226827f04ea0194202805704a5019600780231d9609d411c87151fc206943ca82650586057c1908ffb1dd61d2c68c827280af003c0118ecb04ea01740cd805704ca017c16187950e5e3f8202fc18d04360c843a38ffa80af10047f2800b1d9609d402e819b0c12019403382b303da08e40d281f3018e3f840b682c3023e0bbc76782ab0cee41bc0ee4055943e008a027c2751fc207dc1324023801e000422682c0803f08a448540138c4a423a003ca1f05990006226800f00be003c011804d1506004c166804f0e423c34391881d00020b0c11686a309b20f642dc4001801e004c166807b0826001c7f081ad03ae00041324013801e004c13a8023009a2a0c390874f0e361c9c04a80b7035a001c7f0807b0826015c304801f046e075c13982650a1e057c0c3815d1f4d007e007807b0046013454187230e363bac02a819b1416005c390874f0f0a0b0c1138137003e099202bc00f05390156007805d0539013e02d829c8047001c007802304ca3f84223825317f20b34000c00104e5008e00780071fc211d402782b3035a01ec049844704a6015c20781d7059a0fa401182c28027001c007844d1fc2004c608800f089a017a00fc4c9039e09ca009c01f07ae004c02a404580d203ea00fc29f089609c404a80bb000e0a04022841b025211d408889b701a202344e581ef102203ec21184250b0a007c1b2837f098612fc33484e90d261512043c149101636e42ff817505d609e203dc44d001e01fa03cc1090b4d001e007844d000e09fc14e882d0e423c342338a630a4609cc352850f1de20b0c26d82cd0d2a08dc56a4059801e0152003c44d000e016400781ad056609d411e80d704c9001e007800700ab113414e400780aa0164007844d023e10d451b840112f2066c003810d0585016600788a3089a003c11e826500f209d4225827b099220b438f86bf023e00cc02a8071064e10043908f0d0e9e1cc4391870b05a2089402c846308d2021c29186d30336271c0f1818d0342149c1398251155e01ec0fd831d0185021e007882d023e1c843a78723103a07041394059801e20b43908f0d00b101e6007807900ff112c13d4079801e01ae433805f888e094a02ccef104e5014644f8272809b004c13f404b8f321eec05383e080431e74811401d8a4611640dc400f888e0074071800f0096004c00e800d009a0b3c134815f088e008438682a50e521d34150840f1e3a219c4d7804f08ea014c156855307d202c440385230e461c6c39080e9049e06447758f0d0a1e3eb47fd84d7041a061c06580c90d360bf4192404d8096003c02c8447009a0004009805100f2236a026c25b009a201a02cc01d0096003c433844704b2236c000c50f0d3a146439287bb00023bac7d6404d8e423c3428c8260801f012c009801d001a132400782c300b2111c02682ad054a201c78e87230e42005c3c2874f01e203a2026c01d001e0b0c0258095045a026c39187210f0a1d3c02682b5088e004c028805e80b3007400782c3009602540068867088e0a94116809b0e461c843c2874f11b6013630081b51a31003e025801d09920254009800d009a02dc00782ad058a0154015880700d61c7c39082a101d21afc3a7811f146e143c0c180710802056c0f08447054a3c7424589af002e13ec2f18780801f004c0288447001e0b74174825f03a1003e223801300a201ac02c882d001e1c842318f0d1de2017e10388da80b3081c120400f8026111c41687230e160164780800f08b60934816820480b320b4390874f009a056c7808213039a3bca007ccf100a210643038059001e084202cc4c9028a04fc076836905210136006886705a6) (ReplayFast.packedGroup 6 0xc8402140118586282c00b84c9039e0052001c003007d003e08f8d948013045c014400380520024012800300ea00da001c0050012009400184ef087208e43ca8091167a0114304800f000a008c0178043058606341908073043611143b6876b006a1d5c02582d9082606a41ec8c08801f00140048025000613bc02187950586003c0ce83210e921f144878014801f00240128005000613bc0218795058610e459e8045001e004429181a70eaa1dac039401180120094002800309de010c3ca82c3087208e402380ab0c121724792832118162fd42ee826d17f9003e10d82c2800700240128239087207b400089db000500260048037005207fc0048037001e00a400882c30d4608c42d48013028e010c00c90890d66175c34082230642303c2ec804c8033003c00480370052004416186a30026051c021823104460c842248121088a303401e84fd006a027c3f8885e80270b0c11887730846063c16185a92112175c66f80f7008500460048037005208c400781ed00020aec0a681ff1efe3c1c54d85470256048c0c98195214a0bbc23783bf0c5a0044343838a801f00a40048037109200140118041001200dc08f823100920114224803d03fe009c00c801d11a5002600780410012011454b87a1103a047400a400f801201140148005004607b40238013058608d40a680ad08463c2c2008405006a003c0048045000a008c00982c3005208d40a680471e16101401a821f080214b40cc8b71003e00ec4d78fe50abe005c06e807c8077010c01e817102c22d0200fc1990b5211dc2a8855f089226bc01e40138012011400280230d46007c3ee87570452004c23187db0a5a00bc0c6810b035226fc021400988323a5c231804f00120052007c1d7010d002e2028034800701140288059000a010401080230076047c0018033100e26343958ae314c61c7c01e80350552148c35f8a0b00a601c40f081a115ea00da001c041089200f4001803700520014011800f058608d40a580ad0016009e7668ee706a600d2007c0050046047c15580270e621efc35280148007112401e80050046000c291802904623b347738035080201bc7f24003800a008c08f881b03ba1e7c3d182a90e66023c0078003005201240028023023e00ec1188ecd1dce01c401a840103c2232c7f240598082011402c8005006a3b34011405980a200fc02bc1ed031200a2028c04300a20156002802280a3011401880210082047c123850f00290136526845680030004157404580020a22021c00104d5010600080cc807f0004096403d8002049201bc001023100d600080e6806700040314025800200da00ac001004900160008005002900a60008014800b00040028037144e00040148025007a018c144805b07b2143c0d84029800200f4031828900b6100400280370c12082c0148119001a0abc0808033019a01040948adf0fde055c03080a5008a325c11b81db036e0a32019c001007a018c1449077000200a408c803d043a018a014c0010512000400280370466010c0fe800d007a018c304854300b6332c4698821080206546ba400580aa00040028723007a026c0314005800200d408c81fd0f0a01540288523000a234c57a822f05520b0c10a8024800b000400280350232013402a80510a4600f403180cd10521c84786871f0e621c2c0fe80290316085c0198027055206ec11782c3068a1362002c00100aa0144291803d00c6118c0028811051100ce00080350232010c0fe803d00c6046c01f808a8053000401a8119009a01540288523007a018c06688290e3e1cc438d8eeb00661e14385804303fa332c0df822f05520b0c02b8029012609ac062832102660d4406f4057800200f4031804d019a0154414871f0e6201442918033006a046402181fd018222ec072811b0116106c0104055800200f4112806280a3000440e8050809b000440e8035023207f401e8063044a01341618f7f0a4601462dc869d00490136000881d007a018c01a811903fa08943c286a30b72148c012821505522bd483f4035800200f4031822b006a02743908f0d0a32009201fc40100b6015201ec0011d9600dc01e8119007e0b0c028804d212a015620d8288809b000401e81191d9600dc01f82c301660132028c001007a04647658037007e0b0c0598401009b0134066804f00021a8c0be807704d60c74107900c809f0004291852d13020a22026c001007a04647658037007e0b0c00086a301020a2406c8980807f000401e81191d9600dc0598a4903be05fc066828902f209aa01ec001016600fc0fe8a071e5608c4144803d0802245476b808d016a148c0dc811b14920aa40ee80cc807b000479580b3140e0a24118803d1492052c066802104d6288c01d817b0f3e148c232403d80023cac05982311d9600dc16186a3007a03340a3826b010a088c190852303d100f60008ecb006e0b0c35180b3140e0a241188a230076119c3d0879f103a1ccc11181e50b71008e00080d2801f00b40074021800203342338288802714b478d8f08801f047c070400982ce3bc2003c7570f3a0762000c44d001e01fc00780090336001c13280010582015401080651fc2087c02b814b00b209fc2338b6b046a0a72004c00f000e099400082c1088e112c129827b10ce015426482750b520a7411880091fc2004c08f814b0586)) (q (ReplayFast.packedGroup 4 0x3401281ed0476412405e85190f7e1e740ea84050c0e07fc041803480170024000850f000a000c00680250d3a0154020800f006e00440218173008a015c00590588023015408f802d0a1e040c123810f0089003e02a8041023e00b400480010a1e0014001800d004a1a74007817300863694123400f800a000c0068025008a00840e540098a1e0014001800d004a1a7400880548003143c0028003001a015416186b5077600a400480010082003c019400185860eec0028003001a1ad4012869d00aa0024020811f0026000410a82ab006e08c459d826f182500060028003001a00940f680010f0a1f0c778889f00423c4c01e4013801a088c01240098a1e0014001800d004a1a7402a800900230564019400985860eec287800500060034012869d008e002402180cf028e2f5c5d685130992070c66f8fbf072203d2004c0050006003409080248007008c01f80030066002440380330e46207468780148013009401c80250022008c00180330056025c38f8731001201147d9841918a61ff401b804108c600a408f810d0285004601e80350046000c01f80b7002200dc02e8028802300cc01580970e461c2c008821d138e00a430482370bba2bc2008c0330056025c391870b0586089c38c80330586089c01580970e421d3c39187850022) (q (ReplayFast.packedGroup 1 0x4004800b008e006c0a680450062003c01b852d043e06343b2905d0b7201b43ed87dd000e1c12007c055000a0024000800b00360114018814d0006) (ReplayFast.packedGroup 0 0xa800500060034012869d00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31496 : (runProg 6 (evenMask 217) (s31496,get4 s31496 0) p31496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h24 h38 h39 h46 h52 h71 h80 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1029,Z4524,Z1029,Z1029⟩,⟨Z1818,Z5431,Z1818,Z1818⟩,⟨(R (R Z2884 u24 24) u52 52),Z7239,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z185,Z4080,Z185,Z185⟩,⟨Z1243,Z4664,Z1243,Z1243⟩,⟨(R Z2193 u44 44),(R Z6162 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z7665 u24 24) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨(R u27 Z1402 27),(R Z4836 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2438 46),(R Z6819 u24 24),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3288⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4382,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1546,(R Z5107 u14 14),Z1546,Z1546⟩,⟨(R u116 Z2686 116),(R Z7050 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u8 8) u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1103 21),Z4556,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1890 101),Z5606,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2936 121),(R (R Z7342 u24 24) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z287,Z4120,Z287,Z287⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4696,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R Z6454 u24 24),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u46 Z3174 46),Z7739,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z589 u44 44),Z4266,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1455 21),(R Z4882 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2537,(R Z6861 u104 104),Z2537,Z2537⟩,Z3376⟩,⟨⟨Z898,Z4418,Z898,Z898⟩,⟨(R u91 Z1580 91),(R Z5135 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R Z7092 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,Z4592,Z1141,Z1141⟩,⟨(R u39 (R u37 Z1961 37) 39),Z5869,(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u57 Z2955 57),Z7512,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z406,(R Z4152 u14 14),Z406,Z406⟩,⟨Z1353,Z4728,Z1353,Z1353⟩,⟨(R u108 Z2274 108),(R Z6610 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3233,(R Z7815 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z668,Z4298,Z668,Z668⟩,⟨Z1504,(R Z5058 u14 14),Z1504,Z1504⟩,⟨(R u116 Z2579 116),Z6949,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3443⟩,⟨⟨Z934,Z4452,Z934,Z934⟩,⟨Z1643,(R Z5161 u14 14),Z1643,Z1643⟩,⟨Z2794,(R (R Z7127 u71 71) u128 128),Z2794,Z2794⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4044 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4628,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2112,(R Z6108 u71 71),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7545 u104 104) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4184 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1384 91),(R Z4777 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z6734 u71 71),Z2389,Z2389⟩,Z3270⟩,⟨⟨(R u16 Z728 16),Z4342,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1530,(R Z5088 u14 14),Z1530,Z1530⟩,⟨(R u116 Z2626 116),Z6999,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3509⟩,⟨⟨Z989,Z4490,Z989,Z989⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z5185 u14 14),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2834,(R Z7165 u71 71),Z2834,Z2834⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3868,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u116 Z1033 116),Z4532,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨(R u116 Z2898 116),(R Z7257 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z190,Z4090,Z190,Z190⟩,⟨Z1247,Z4672,Z1247,Z1247⟩,⟨(R u108 Z2198 108),(R Z6202 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),(R (R Z7687 u24 24) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4240,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),(R Z4847 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2445 16),Z6830,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3323⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4394,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1551,(R Z5112 u14 14),Z1551,Z1551⟩,⟨(R u116 Z2690 116),(R Z7057 u71 71),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z4564,Z1113,Z1113⟩,⟨(R u101 Z1898 101),Z5703,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),Z7368,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z295,(R Z4128 u14 14),Z295,Z295⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z6462 u24 24) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3202,(R Z7762 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u108 Z606 108),Z4274,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,(R Z4888 u8 8),Z1470,Z1470⟩,⟨Z2551,(R (R Z6889 u24 24) u71 71),Z2551,Z2551⟩,Z3384⟩,⟨⟨Z908,Z4428,Z908,Z908⟩,⟨(R u91 Z1590 91),(R Z5144 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R (R Z7108 u24 24) u71 71),Z2753,Z2753⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u85 85),Z4602,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u39 (R u37 Z1972 37) 39),(R Z5997 u104 104),(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u121 Z2975 121),Z7522,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4160 u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1357,(R Z4750 u8 8),Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R Z6620 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,(R Z7852 u128 128),Z3251,Z3251⟩⟩,⟨⟨Z703,Z4306,Z703,Z703⟩,⟨Z1511,(R Z5069 u14 14),Z1511,Z1511⟩,⟨(R u116 Z2583 116),Z6956,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3449⟩,⟨⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5168 u14 14),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2801,(R Z7134 u71 71),Z2801,Z2801⟩,Z3763⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4052 u14 14),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1231,Z4640,Z1231,Z1231⟩,⟨(R u46 Z2136 46),(R Z6128 u71 71),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7642 u24 24) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z488,Z4192,Z488,Z488⟩,⟨(R u91 Z1389 91),(R Z4801 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R (R Z6740 u71 71) u104 104),Z2414,Z2414⟩,Z3274⟩,⟨⟨Z739,Z4354,Z739,Z739⟩,⟨Z1534,(R Z5092 u14 14),Z1534,Z1534⟩,⟨Z2646,(R Z7011 u104 104),Z2646,Z2646⟩,Z3515⟩,⟨⟨(R (R Z1012 u24 24) u52 52),Z4500,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1762,(R Z5190 u14 14),Z1762,Z1762⟩,⟨Z2843,(R (R Z7172 u71 71) u128 128),Z2843,Z2843⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z4540,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1847 116),Z5454,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2926 57),(R Z7267 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4102,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1251,Z4680,Z1251,Z1251⟩,⟨Z2207,(R Z6264 u104 104),Z2207,Z2207⟩,⟨(R u121 Z3150 121),(R Z7697 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4248,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z4856 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2455 16),Z6846,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3337⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4402,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1558 27),(R Z5116 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2694 116),(R Z7066 u71 71),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z4576,Z1133,Z1133⟩,⟨(R u101 Z1903 101),Z5773,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4136 u14 14),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1331,Z4712,Z1331,Z1331⟩,⟨(R u108 Z2265 108),(R Z6538 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7773 u104 104),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z618,Z4282,Z618,Z618⟩,⟨(R Z1494 u85 85),(R Z4900 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2563 u52 52),(R Z6896 u71 71),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3415⟩,⟨⟨Z922,Z4436,Z922,Z922⟩,⟨(R u91 Z1597 91),(R Z5150 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R (R Z7115 u24 24) u71 71),Z2771,Z2771⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1162 21),Z4610,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6064,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7529,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4168 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1369 27),(R (R Z4756 u8 8) u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 Z2341 46),(R Z6624 u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4314,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1521 u14 14),(R Z5073 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2592,(R Z6977 u24 24),Z2592,Z2592⟩,Z3473⟩,⟨⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5172 u14 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2805,(R Z7142 u71 71),Z2805,Z2805⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4062,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1235,Z4648,Z1235,Z1235⟩,⟨Z2152,(R Z6136 u71 71),Z2152,Z2152⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7649 u24 24),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z501,Z4206,Z501,Z501⟩,⟨Z1394,(R Z4809 u8 8),Z1394,Z1394⟩,⟨Z2427,(R (R Z6747 u71 71) u128 128),Z2427,Z2427⟩,Z3278⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4362,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1538,(R Z5096 u14 14),Z1538,Z1538⟩,⟨(R u116 Z2678 116),(R Z7030 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3524⟩,⟨⟨Z1018,Z4508,Z1018,Z1018⟩,⟨Z1773,Z5220,Z1773,Z1773⟩,⟨(R Z2856 u103 103),(R Z7207 u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5550,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2932 121),Z7310,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4112,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4688,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6370 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u46 Z3168 46),(R Z7731 u128 128),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z560,Z4258,Z560,Z560⟩,⟨(R u91 Z1430 91),(R Z4861 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2511 u33 33) u53 53),Z6854,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3359⟩,⟨⟨Z883,Z4410,Z883,Z883⟩,⟨(R u27 Z1565 27),(R Z5129 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2698 116),(R Z7085 u71 71),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,Z4584,Z1137,Z1137⟩,⟨(R u101 Z1941 101),Z5788,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),(R Z7503 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4144 u14 14),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1349,Z4720,Z1349,Z1349⟩,⟨(R u108 Z2269 108),(R Z6570 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3219,Z7794,Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4290,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R Z1499 u85 85),Z4960,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2571 116),Z6914,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3432⟩,⟨⟨Z930,Z4444,Z930,Z930⟩,⟨(R u16 Z1616 16),(R Z5157 u14 14),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2778 u38 38) u53 53),(R (R Z7120 u71 71) u104 104),(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4036 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4620,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2096 121),(R Z6072 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,Z7537,Z2998,Z2998⟩⟩,⟨⟨Z459,(R Z4176 u14 14),Z459,Z459⟩,⟨(R u91 Z1380 91),(R (R Z4762 u8 8) u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6717,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,Z3266⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4326,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1526 u14 14),(R Z5081 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2618 u52 52),(R Z6991 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3493⟩,⟨⟨(R u91 Z979 91),Z4480,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,(R Z5177 u14 14),Z1726,Z1726⟩,⟨(R u39 Z2814 39),(R (R Z7149 u71 71) u104 104),(R u39 Z2814 39),(R u39 Z2814 39)⟩,Z3792⟩⟩,⟨⟨⟨Z176,Z4070,Z176,Z176⟩,⟨Z1239,Z4656,Z1239,Z1239⟩,⟨Z2163,(R (R Z6140 u71 71) u104 104),Z2163,Z2163⟩,⟨Z3105,(R Z7657 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z508,Z4218,Z508,Z508⟩,⟨(R u27 Z1398 27),(R Z4827 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u103 103),Z6797,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3282⟩,⟨⟨(R u16 Z783 16),Z4370,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1542,(R Z5101 u14 14),Z1542,Z1542⟩,⟨(R u116 Z2682 116),(R (R Z7041 u24 24) u71 71),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3566⟩,⟨⟨(R u116 Z1025 116),Z4516,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1813 u103 103),Z5341,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2861,(R (R Z7230 u24 24) u104 104),Z2861,Z2861⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1030 116),Z4526,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨(R u116 Z2886 116),Z7248,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z186,Z4082,Z186,Z186⟩,⟨Z1244,Z4666,Z1244,Z1244⟩,⟨(R Z2194 u44 44),(R Z6164 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3136 121),(R (R (R Z7666 u24 24) u104 104) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4230,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1403 27),(R Z4838 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z6820 u24 24),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3290⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4384,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1547,(R Z5108 u14 14),Z1547,Z1547⟩,⟨(R u116 Z2687 116),(R Z7051 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u8 8) u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1104 21),Z4558,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1891 101),Z5616,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2939 121),(R Z7352 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z288,(R Z4122 u14 14),Z288,Z288⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4698,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6455 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u46 Z3178 46),(R Z7743 u104 104),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u108 Z595 108),Z4268,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1456 21),(R Z4885 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2541,(R (R Z6862 u104 104) u128 128),Z2541,Z2541⟩,Z3378⟩,⟨⟨Z901,Z4420,Z901,Z901⟩,⟨(R u91 Z1584 91),(R Z5136 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),(R Z7093 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u85 85),Z4596,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u39 (R u37 Z1962 37) 39),(R Z5957 u71 71),(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u57 Z2956 57),Z7513,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4154 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z4730,Z1354,Z1354⟩,⟨(R u108 Z2275 108),(R Z6612 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3234,(R (R Z7816 u104 104) u128 128),Z3234,Z3234⟩⟩,⟨⟨Z669,Z4300,Z669,Z669⟩,⟨Z1505,(R Z5059 u14 14),Z1505,Z1505⟩,⟨(R u116 Z2580 116),Z6950,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3445⟩,⟨⟨Z935,Z4454,Z935,Z935⟩,⟨(R Z1653 u80 80),(R Z5162 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2797,(R Z7128 u71 71),Z2797,Z2797⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4046 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1228,Z4634,Z1228,Z1228⟩,⟨Z2117,(R Z6113 u71 71),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7564,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4186 u14 14),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1385 91),(R Z4783 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z6736 u24 24) u71 71),Z2392,Z2392⟩,Z3271⟩,⟨⟨(R u16 Z729 16),Z4344,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1531,(R Z5089 u14 14),Z1531,Z1531⟩,⟨(R u116 Z2627 116),(R Z7000 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3510⟩,⟨⟨Z992,Z4492,Z992,Z992⟩,⟨Z1759,(R Z5187 u14 14),Z1759,Z1759⟩,⟨Z2837,(R (R Z7166 u71 71) u128 128),Z2837,Z2837⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1034 116),Z4534,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5450,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7260,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z191,Z4096,Z191,Z191⟩,⟨Z1248,Z4674,Z1248,Z1248⟩,⟨(R u108 Z2201 108),(R Z6204 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3143 121),Z7688,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z534,Z4242,Z534,Z534⟩,⟨(R u91 Z1423 91),(R Z4849 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2449 46),Z6839,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3326⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨Z1552,(R Z5113 u14 14),Z1552,Z1552⟩,⟨(R u116 Z2691 116),(R Z7059 u71 71),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z4568,Z1114,Z1114⟩,⟨(R u101 Z1899 101),Z5760,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R Z7372 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z296,(R Z4130 u14 14),Z296,Z296⟩,⟨Z1324,Z4706,Z1324,Z1324⟩,⟨(R u108 Z2262 108),(R (R Z6489 u24 24) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7766,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u108 Z607 108),Z4276,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1476,(R Z4890 u8 8),Z1476,Z1476⟩,⟨Z2558,(R Z6891 u71 71),Z2558,Z2558⟩,Z3403⟩,⟨⟨Z914,Z4430,Z914,Z914⟩,⟨(R u91 Z1591 91),(R Z5145 u14 14),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,(R (R Z7109 u24 24) u71 71),Z2764,Z2764⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1146 u85 85),Z4604,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u39 (R u37 Z1973 37) 39),(R Z5998 u104 104),(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2976 121),(R Z7523 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4162 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1358,(R (R Z4752 u8 8) u14 14),Z1358,Z1358⟩,⟨(R u101 Z2320 101),(R Z6621 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3252⟩,⟨⟨Z705,Z4308,Z705,Z705⟩,⟨Z1513,(R Z5070 u14 14),Z1513,Z1513⟩,⟨Z2584,(R Z6958 u128 128),Z2584,Z2584⟩,Z3469⟩,⟨⟨(R u27 Z954 27),Z4462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5169 u14 14),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2802,(R Z7135 u71 71),Z2802,Z2802⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,⟨Z1232,Z4642,Z1232,Z1232⟩,⟨(R Z2141 u44 44),(R Z6133 u71 71),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3052,(R Z7643 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z497,Z4198,Z497,Z497⟩,⟨(R u91 Z1390 91),(R Z4802 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R Z6743 u71 71),Z2415,Z2415⟩,Z3275⟩,⟨⟨Z763,Z4356,Z763,Z763⟩,⟨Z1535,(R Z5093 u14 14),Z1535,Z1535⟩,⟨(R u116 Z2674 116),(R Z7013 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3517⟩,⟨⟨(R Z1013 u52 52),Z4502,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1763,(R Z5191 u14 14),Z1763,Z1763⟩,⟨Z2850,(R Z7203 u24 24),Z2850,Z2850⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4542,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5462,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2929 57),(R Z7269 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4106,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1252,Z4682,Z1252,Z1252⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨Z3155,(R Z7707 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z554 91),Z4252,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z4857 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R Z6848 u104 104),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z4404,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z5125 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2695 116),(R (R Z7067 u71 71) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z4578,Z1134,Z1134⟩,⟨(R (R u101 Z1904 101) u103 103),Z5778,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2948 57),Z7389,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z391,(R Z4138 u14 14),Z391,Z391⟩,⟨Z1344,Z4714,Z1344,Z1344⟩,⟨(R u108 Z2266 108),(R Z6540 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3209 u110 110),(R Z7774 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4284,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R Z1495 u85 85),(R Z4901 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2565 u52 52),(R Z6899 u71 71),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3417⟩,⟨⟨Z924,Z4438,Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z5154 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2774 u38 38) u53 53),(R (R Z7116 u24 24) u71 71),(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R Z4028 u8 8),Z88,Z88⟩,⟨(R u21 Z1164 21),Z4612,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2064,Z6066,Z2064,Z2064⟩,⟨(R u121 Z2980 121),(R Z7531 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4170 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),(R (R Z4758 u8 8) u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z6626 u104 104) u128 128),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4316,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1523 u14 14),(R Z5074 u14 14),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2594,(R Z6979 u24 24),Z2594,Z2594⟩,Z3475⟩,⟨⟨(R u91 Z971 91),Z4470,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5174 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R Z7143 u71 71),Z2806,Z2806⟩,Z3784⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4064,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1236,Z4650,Z1236,Z1236⟩,⟨(R u108 Z2157 108),(R (R Z6137 u71 71) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7650 u24 24),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z504,Z4210,Z504,Z504⟩,⟨(R u27 Z1395 27),(R Z4810 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2429 u103 103),Z6755,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3279⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4364,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1539,(R Z5098 u14 14),Z1539,Z1539⟩,⟨(R u116 Z2679 116),Z7034,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3525⟩,⟨⟨(R u116 Z1019 116),Z4510,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1775,Z5276,Z1775,Z1775⟩,⟨(R Z2857 u103 103),Z7210,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1100 21),Z4550,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z1859 108),Z5582,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2933 121),Z7315,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4114,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4690,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),(R Z6372 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u46 Z3170 46),(R Z7733 u104 104),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z565,Z4260,Z565,Z565⟩,⟨Z1446,(R Z4864 u8 8),Z1446,Z1446⟩,⟨(R u121 Z2516 121),(R Z6855 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3372⟩,⟨⟨Z887,Z4412,Z887,Z887⟩,⟨(R u27 Z1566 27),(R Z5131 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2699 116),(R Z7086 u71 71),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,Z4586,Z1138,Z1138⟩,⟨(R (R Z1957 u104 104) u110 110),Z5800,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u57 Z2952 57),(R (R Z7504 u24 24) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4146 u14 14),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1350,Z4722,Z1350,Z1350⟩,⟨(R u108 Z2270 108),(R Z6571 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3220,(R Z7809 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z647,Z4292,Z647,Z647⟩,⟨Z1500,Z4964,Z1500,Z1500⟩,⟨Z2573,Z6927,Z2573,Z2573⟩,Z3433⟩,⟨⟨Z931,Z4446,Z931,Z931⟩,⟨(R u16 Z1622 16),(R Z5158 u14 14),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2779 u38 38),(R Z7123 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u85 85),Z4622,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6092,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7541 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z462,(R Z4178 u14 14),Z462,Z462⟩,⟨(R u91 Z1381 91),(R (R Z4765 u8 8) u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6721,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,Z3267⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1527,(R Z5082 u14 14),Z1527,Z1527⟩,⟨(R Z2619 u52 52),Z6992,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3495⟩,⟨⟨(R u91 Z980 91),Z4482,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z5180 u14 14),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2815,(R (R Z7150 u71 71) u104 104),Z2815,Z2815⟩,Z3810⟩⟩,⟨⟨⟨Z178,Z4072,Z178,Z178⟩,⟨Z1240,Z4658,Z1240,Z1240⟩,⟨(R Z2168 u110 110),(R Z6150 u71 71),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3106 57),(R Z7658 u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨(R u27 Z1399 27),(R Z4828 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2434 u103 103),(R Z6798 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3283⟩,⟨⟨(R u16 Z784 16),Z4372,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1543,(R Z5103 u14 14),Z1543,Z1543⟩,⟨(R u116 Z2683 116),(R Z7044 u71 71),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3568⟩,⟨⟨Z1026,Z4518,Z1026,Z1026⟩,⟨(R Z1814 u103 103),Z5381,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2867,(R Z7233 u24 24),Z2867,Z2867⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1031 116),Z4528,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2889,Z7254,Z2889,Z2889⟩⟩,⟨⟨Z188,Z4084,Z188,Z188⟩,⟨Z1245,Z4668,Z1245,Z1245⟩,⟨(R Z2195 u44 44),(R (R Z6165 u71 71) u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7679 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z4842 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,(R (R Z6821 u24 24) u104 104),Z2443,Z2443⟩,Z3317⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4388,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1548,(R Z5109 u14 14),Z1548,Z1548⟩,⟨(R u116 Z2688 116),(R (R Z7052 u71 71) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1105 21),Z4560,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1892 101),Z5661,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2940 121),(R Z7362 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z289,(R Z4124 u14 14),Z289,Z289⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4700,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R Z6456 u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3180,(R Z7745 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u108 Z600 108),Z4270,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1461 21),(R Z4886 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2547,(R Z6877 u128 128),Z2547,Z2547⟩,Z3380⟩,⟨⟨Z904,Z4422,Z904,Z904⟩,⟨(R u91 Z1585 91),(R Z5137 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),(R (R Z7094 u71 71) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u85 85),Z4598,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u39 (R u37 Z1970 37) 39),Z5976,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u121 Z2973 121),Z7519,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4156 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z4732,Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R Z6618 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3236,(R (R Z7817 u104 104) u128 128),Z3236,Z3236⟩⟩,⟨⟨Z670,Z4302,Z670,Z670⟩,⟨Z1507,(R Z5065 u14 14),Z1507,Z1507⟩,⟨(R u116 Z2581 116),(R Z6951 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3446⟩,⟨⟨Z936,Z4456,Z936,Z936⟩,⟨(R Z1654 u128 128),(R Z5163 u14 14),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2799,(R (R Z7129 u71 71) u104 104),Z2799,Z2799⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z4636,Z1229,Z1229⟩,⟨(R u46 Z2122 46),(R (R Z6121 u24 24) u71 71),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7565 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4188 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1387 91),(R Z4799 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R Z6738 u71 71),Z2401,Z2401⟩,Z3272⟩,⟨⟨(R u16 Z732 16),Z4346,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1532,(R Z5090 u14 14),Z1532,Z1532⟩,⟨(R u116 Z2630 116),(R Z7001 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3512⟩,⟨⟨(R Z1010 u24 24),Z4494,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1760,(R Z5188 u14 14),Z1760,Z1760⟩,⟨Z2839,(R Z7170 u71 71),Z2839,Z2839⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1035 116),Z4536,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5452,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2916 57),Z7262,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z192,Z4098,Z192,Z192⟩,⟨Z1249,Z4676,Z1249,Z1249⟩,⟨(R u108 Z2203 108),Z6260,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3144 121),Z7694,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4244,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1424 91),(R Z4852 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R Z6840 u104 104),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,Z3331⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4398,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,(R Z5114 u14 14),Z1553,Z1553⟩,⟨(R u116 Z2692 116),(R (R Z7060 u71 71) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,Z4572,Z1115,Z1115⟩,⟨(R u101 Z1901 101),Z5767,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R Z7374 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z298,(R Z4132 u14 14),Z298,Z298⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨(R u108 Z2263 108),(R (R Z6491 u24 24) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3206 u128 128),(R Z7767 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4278,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1483,(R Z4898 u8 8),Z1483,Z1483⟩,⟨Z2560,(R Z6892 u71 71),Z2560,Z2560⟩,Z3408⟩,⟨⟨Z918,Z4432,Z918,Z918⟩,⟨(R u91 Z1592 91),(R Z5146 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2766,(R (R (R Z7110 u24 24) u71 71) u104 104),Z2766,Z2766⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z4606,Z1148,Z1148⟩,⟨(R u39 (R u37 Z1974 37) 39),(R Z6000 u104 104),(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R u121 Z2977 121),Z7526,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z429,(R Z4164 u14 14),Z429,Z429⟩,⟨(R u27 Z1364 27),(R (R Z4753 u8 8) u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2322 101),(R Z6622 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨Z714,Z4310,Z714,Z714⟩,⟨Z1515,(R Z5071 u14 14),Z1515,Z1515⟩,⟨Z2586,(R Z6972 u24 24),Z2586,Z2586⟩,Z3470⟩,⟨⟨(R u91 Z964 91),Z4464,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5170 u14 14),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2803,(R (R Z7137 u71 71) u104 104),Z2803,Z2803⟩,Z3775⟩⟩,⟨⟨⟨Z151,Z4058,Z151,Z151⟩,⟨Z1233,Z4644,Z1233,Z1233⟩,⟨(R u108 Z2145 108),(R Z6134 u71 71),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7644 u24 24) u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z498,Z4202,Z498,Z498⟩,⟨(R u91 Z1392 91),(R Z4803 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z6745 u71 71),Z2418,Z2418⟩,Z3276⟩,⟨⟨Z766,Z4358,Z766,Z766⟩,⟨Z1536,(R Z5094 u14 14),Z1536,Z1536⟩,⟨(R u116 Z2675 116),(R Z7014 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3521⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4504,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1765,(R Z5192 u14 14),Z1765,Z1765⟩,⟨(R Z2853 u103 103),Z7205,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4544,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u108 Z1853 108),Z5471,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2930 121),(R Z7270 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,⟨Z1253,Z4684,Z1253,Z1253⟩,⟨(R u108 Z2250 108),Z6364,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3158,(R Z7710 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z555 91),Z4254,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z4858 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2488,Z6851,Z2488,Z2488⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z4406,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),(R Z5127 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2696 116),(R (R Z7083 u24 24) u71 71),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,Z4580,Z1135,Z1135⟩,⟨(R u101 Z1937 101),Z5782,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2949 57),Z7395,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4140 u14 14),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1345,Z4716,Z1345,Z1345⟩,⟨(R u108 Z2267 108),Z6564,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7775 u104 104) u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z4286,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1496,(R Z4902 u8 8),Z1496,Z1496⟩,⟨(R u116 Z2568 116),(R Z6905 u24 24),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3420⟩,⟨⟨Z927,Z4440,Z927,Z927⟩,⟨Z1606,(R Z5155 u14 14),Z1606,Z1606⟩,⟨(R (R Z2776 u38 38) u53 53),(R (R (R Z7117 u24 24) u71 71) u128 128),(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4030 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,Z4616,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z6068,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),Z7534,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4172 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R (R Z4759 u8 8) u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R (R Z6628 u104 104) u128 128),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4320,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1524 u14 14),(R Z5076 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R Z2615 u52 52),Z6982,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3488⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5175 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2811,(R (R Z7144 u71 71) u128 128),Z2811,Z2811⟩,Z3786⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4066,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1237,Z4652,Z1237,Z1237⟩,⟨(R u108 Z2158 108),(R (R Z6138 u71 71) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7652 u24 24) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z506,Z4212,Z506,Z506⟩,⟨(R u27 Z1396 27),(R Z4811 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2430 u103 103),(R Z6771 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3280⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4366,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1540,(R Z5099 u14 14),Z1540,Z1540⟩,⟨(R u116 Z2680 116),(R Z7035 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3563⟩,⟨⟨Z1021,Z4512,Z1021,Z1021⟩,⟨Z1811,Z5315,Z1811,Z1811⟩,⟨(R Z2858 u103 103),Z7212,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3974 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1101 21),Z4552,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 Z1860 116),Z5587,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2934 121),(R Z7333 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z4116,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4692,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6400 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u46 Z3172 46),Z7736,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u16 Z570 16),Z4262,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1447,(R Z4867 u8 8),Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R Z6858 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3373⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨(R u27 Z1570 27),(R Z5132 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2729 101),(R (R Z7087 u71 71) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z4588,Z1139,Z1139⟩,⟨(R u39 (R u37 Z1959 37) 39),Z5812,(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u57 Z2953 57),(R Z7507 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4148 u14 14),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1351,Z4724,Z1351,Z1351⟩,⟨(R u108 Z2271 108),(R Z6572 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3221,(R Z7810 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z665,Z4294,Z665,Z665⟩,⟨Z1501,Z4988,Z1501,Z1501⟩,⟨Z2577,(R Z6947 u24 24),Z2577,Z2577⟩,Z3437⟩,⟨⟨Z932,Z4448,Z932,Z932⟩,⟨(R Z1628 u24 24),(R Z5159 u14 14),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2790,(R Z7125 u71 71),Z2790,Z2790⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4040 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4624,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),(R Z6101 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z475,(R Z4180 u14 14),Z475,Z475⟩,⟨(R u91 Z1382 91),(R (R Z4766 u8 8) u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6722,Z2382,Z2382⟩,Z3268⟩,⟨⟨(R u16 Z725 16),Z4332,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1528,(R Z5084 u14 14),Z1528,Z1528⟩,⟨(R u116 Z2621 116),(R Z6993 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3496⟩,⟨⟨(R u91 Z982 91),Z4486,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z5181 u14 14),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u39 Z2816 39),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u39 Z2816 39),(R u39 Z2816 39)⟩,Z3813⟩⟩,⟨⟨⟨Z182,Z4074,Z182,Z182⟩,⟨Z1241,Z4660,Z1241,Z1241⟩,⟨Z2170,(R Z6160 u71 71),Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R (R Z7659 u24 24) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z510,Z4222,Z510,Z510⟩,⟨(R u27 Z1400 27),(R Z4831 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,Z3284⟩,⟨⟨(R u16 Z787 16),Z4378,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1544,(R Z5105 u14 14),Z1544,Z1544⟩,⟨(R u116 Z2684 116),(R (R Z7045 u71 71) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3569⟩,⟨⟨Z1027,Z4520,Z1027,Z1027⟩,⟨Z1815,Z5419,Z1815,Z1815⟩,⟨Z2873,(R Z7235 u24 24),Z2873,Z2873⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z4530,Z1032,Z1032⟩,⟨Z1825,Z5443,Z1825,Z1825⟩,⟨(R u116 Z2892 116),Z7255,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨Z1246,Z4670,Z1246,Z1246⟩,⟨(R u108 Z2197 108),(R (R Z6167 u71 71) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R (R Z7681 u24 24) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4238,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R Z4845 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2444 16),Z6829,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3322⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4390,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1550,(R Z5110 u14 14),Z1550,Z1550⟩,⟨(R u116 Z2689 116),(R (R Z7056 u24 24) u71 71),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,Z4562,Z1112,Z1112⟩,⟨(R u101 Z1893 101),Z5671,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2941 121),Z7365,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z294,(R Z4126 u14 14),Z294,Z294⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4702,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R Z6460 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3193,(R Z7746 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z605,Z4272,Z605,Z605⟩,⟨(R u21 Z1467 21),(R Z4887 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2548,(R Z6887 u71 71),Z2548,Z2548⟩,Z3382⟩,⟨⟨Z906,Z4426,Z906,Z906⟩,⟨(R u91 Z1586 91),(R Z5141 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2748 u85 85),(R (R Z7107 u24 24) u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4016 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u85 85),Z4600,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u39 (R u37 Z1971 37) 39),Z5993,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u121 Z2974 121),(R Z7521 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4158 u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R Z4736 u8 8),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R Z6619 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3237,(R Z7848 u128 128),Z3237,Z3237⟩⟩,⟨⟨Z702,Z4304,Z702,Z702⟩,⟨Z1509,(R Z5066 u14 14),Z1509,Z1509⟩,⟨(R u116 Z2582 116),Z6954,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3447⟩,⟨⟨(R u27 Z941 27),Z4458,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5165 u14 14),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2800,(R Z7132 u71 71),Z2800,Z2800⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4050 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1230,Z4638,Z1230,Z1230⟩,⟨(R u46 Z2135 46),(R Z6125 u71 71),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7633 u24 24),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z485 u14 14),Z4190,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1388 91),(R Z4800 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R Z6739 u71 71),Z2411,Z2411⟩,Z3273⟩,⟨⟨(R u16 Z733 16),Z4348,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1533,(R Z5091 u14 14),Z1533,Z1533⟩,⟨Z2639,Z7006,Z2639,Z2639⟩,Z3514⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4498,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1761,(R Z5189 u14 14),Z1761,Z1761⟩,⟨Z2841,(R (R Z7171 u71 71) u128 128),Z2841,Z2841⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z4538,Z1036,Z1036⟩,⟨(R u108 Z1846 108),Z5453,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2917 57),Z7263,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1250,Z4678,Z1250,Z1250⟩,⟨(R u108 Z2205 108),(R Z6262 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3149 121),(R Z7696 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4246,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),(R Z4855 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R u16 Z2451 16) 46),Z6843,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3335⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4400,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),(R Z5115 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2693 116),(R Z7065 u71 71),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,Z4574,Z1132,Z1132⟩,⟨(R u101 Z1902 101),Z5772,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R Z7375 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u39 Z320 39),(R Z4134 u14 14),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1330,Z4710,Z1330,Z1330⟩,⟨(R u108 Z2264 108),Z6536,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7771 u104 104),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4280,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1489,(R Z4899 u8 8),Z1489,Z1489⟩,⟨(R Z2562 u52 52),(R (R Z6893 u71 71) u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3412⟩,⟨⟨Z920,Z4434,Z920,Z920⟩,⟨(R u91 Z1596 91),(R Z5148 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2768,(R (R Z7113 u24 24) u71 71),Z2768,Z2768⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1160 21),Z4608,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z6048,Z2028,Z2028⟩,⟨(R u121 Z2978 121),Z7528,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4166 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),(R (R Z4754 u8 8) u14 14),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2325 u110 110),(R Z6623 u104 104),(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z718 u80 80),Z4312,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1518,(R Z5072 u14 14),Z1518,Z1518⟩,⟨Z2587,(R Z6973 u24 24),Z2587,Z2587⟩,Z3472⟩,⟨⟨(R u91 Z967 91),Z4466,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5171 u14 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R Z7140 u71 71),Z2804,Z2804⟩,Z3776⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,⟨Z1234,Z4646,Z1234,Z1234⟩,⟨(R u108 Z2147 108),(R Z6135 u71 71),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3074 u52 52),(R Z7647 u24 24),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z499,Z4204,Z499,Z499⟩,⟨(R u91 Z1393 91),(R Z4807 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R Z6746 u71 71),Z2420,Z2420⟩,Z3277⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4360,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1537,(R Z5095 u14 14),Z1537,Z1537⟩,⟨(R u116 Z2677 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3522⟩,⟨⟨(R (R Z1015 u24 24) u52 52),Z4506,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u39 Z1770 39),Z5210,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2855 u103 103),Z7206,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4546,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z5472,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2931 121),Z7290,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4110,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1254,Z4686,Z1254,Z1254⟩,⟨(R u108 Z2252 108),Z6366,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u46 Z3161 46),(R (R Z7711 u104 104) u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u91 Z557 91),Z4256,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z4860 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),Z6853,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨(R Z878 u85 85),Z4408,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),(R Z5128 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2697 116),(R Z7084 u71 71),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4000 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,Z4582,Z1136,Z1136⟩,⟨(R u101 Z1938 101),Z5785,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2950 57),(R Z7502 u24 24),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z4142 u14 14),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1347,Z4718,Z1347,Z1347⟩,⟨(R u108 Z2268 108),(R Z6569 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4288,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R Z1498 u85 85),Z4922,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2570 116),(R Z6909 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3427⟩,⟨⟨Z929,Z4442,Z929,Z929⟩,⟨(R u16 Z1609 16),(R Z5156 u14 14),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R (R Z2777 u38 38) u53 53),(R Z7119 u71 71),(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4034 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1183,Z4618,Z1183,Z1183⟩,⟨(R u121 Z2093 121),(R Z6070 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7536,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z455,(R Z4174 u14 14),Z455,Z455⟩,⟨(R u91 Z1379 91),(R (R Z4761 u8 8) u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R Z6688 u128 128),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,Z3265⟩,⟨⟨(R Z722 u110 110),Z4324,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1525 u14 14),(R Z5079 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2616 u52 52),Z6983,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3491⟩,⟨⟨(R u91 Z977 91),Z4476,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,(R Z5176 u14 14),Z1712,Z1712⟩,⟨Z2813,(R (R Z7147 u71 71) u104 104),Z2813,Z2813⟩,Z3789⟩⟩,⟨⟨⟨Z172,Z4068,Z172,Z172⟩,⟨Z1238,Z4654,Z1238,Z1238⟩,⟨(R u108 Z2159 108),(R (R Z6139 u71 71) u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7655 u24 24),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z507,Z4214,Z507,Z507⟩,⟨(R u27 Z1397 27),(R Z4826 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2432 u103 103),Z6796,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3281⟩,⟨⟨(R Z776 u71 71),Z4368,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1541,(R Z5100 u14 14),Z1541,Z1541⟩,⟨(R u116 Z2681 116),(R Z7039 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3564⟩,⟨⟨(R u116 Z1022 116),Z4514,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1812 u103 103),Z5317,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2859,(R Z7228 u24 24),Z2859,Z2859⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3976 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1102 21),Z4554,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5596,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2935 121),(R Z7338 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z285,Z4118,Z285,Z285⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4694,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2256 108),(R Z6453 u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3173,Z7738,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z576 16),Z4264,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u21 Z1449 21),(R Z4876 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u121 Z2529 121),(R Z6860 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩,⟨⟨Z896,Z4416,Z896,Z896⟩,⟨(R u27 Z1571 27),(R Z5134 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),(R Z7090 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z4590,Z1140,Z1140⟩,⟨(R u39 (R u37 Z1960 37) 39),Z5848,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u57 Z2954 57),(R Z7509 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4150 u14 14),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1352,Z4726,Z1352,Z1352⟩,⟨(R u108 Z2273 108),Z6592,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3232,(R (R Z7811 u104 104) u128 128),Z3232,Z3232⟩⟩,⟨⟨Z666,Z4296,Z666,Z666⟩,⟨Z1502,Z5020,Z1502,Z1502⟩,⟨(R u116 Z2578 116),Z6948,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3441⟩,⟨⟨Z933,Z4450,Z933,Z933⟩,⟨Z1634,(R Z5160 u14 14),Z1634,Z1634⟩,⟨Z2792,(R Z7126 u71 71),Z2792,Z2792⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4626,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2106 121),(R Z6105 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4182 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1383 91),(R Z4776 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R Z6723 u104 104),Z2388,Z2388⟩,Z3269⟩,⟨⟨(R u16 Z726 16),Z4336,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1529,(R Z5086 u14 14),Z1529,Z1529⟩,⟨(R u116 Z2623 116),Z6998,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3508⟩,⟨⟨Z985,Z4488,Z985,Z985⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z5183 u14 14),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2824,(R Z7164 u71 71),Z2824,Z2824⟩,Z3814⟩⟩,⟨⟨⟨Z184,Z4078,Z184,Z184⟩,⟨Z1242,Z4662,Z1242,Z1242⟩,⟨(R Z2191 u44 44),(R Z6161 u71 71),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z7662 u24 24) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z511,Z4224,Z511,Z511⟩,⟨(R u27 Z1401 27),(R Z4834 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2437 46),Z6803,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3285⟩,⟨⟨(R u16 Z796 16),Z4380,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1545,(R Z5106 u14 14),Z1545,Z1545⟩,⟨(R u116 Z2685 116),(R Z7048 u71 71),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3572⟩,⟨⟨(R u116 Z1028 116),Z4522,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1817 u103 103),Z5429,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7236 u24 24),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31496 ok31496)
