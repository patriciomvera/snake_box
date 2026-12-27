import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s18798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108863664783430) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 936838893184614432) (lf 15503515783) (lf 15503515783)) (lf 1080978823225868432) (lf 3522881)) (node (node (lf 7379454313395251101828) (lf 891820490371940420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716973625493) (lf 6913040483) (lf 13087408224)) (node (node (lf 99516071190675) (lf 693632417336082446) (lf 99516071190675) (lf 99516071190675)) (lf 4228243487) (lf 9372026984762366017710) (lf 1144021520219095098)) (node (node (lf 12684861589) (lf 846764700405596174) (lf 12684861589) (lf 12684861589)) (lf 14027399367) (lf 2072827) (lf 8412426952121298173980))) (node (node (node (lf 1597603) (lf 806229005626982420) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 107763952025668) (lf 101716168319113) (lf 101716168319113)) (lf 14295802005) (lf 3211601)) (node (node (lf 87420906365063) (lf 936825697434468360) (lf 87420906365063) (lf 87420906365063)) (lf 1466535) (lf 1892455) (lf 900805696709787676)) (node (node (lf 10671546503) (lf 1071938084570775572) (lf 10671546503) (lf 10671546503)) (lf 106115691323553) (lf 16174948529) (lf 116561319559252)) (node (node (lf 720663361889681550) (lf 7305793436785970806798) (lf 720663361889681550) (lf 720663361889681550)) (lf 1794253) (lf 17114734785) (lf 8855220868584682405918))) (node (node (node (lf 1105927) (lf 891811142845382682) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 130854501613678) (lf 131404458762415) (lf 131404458762415)) (lf 14228717720) (lf 3178861)) (node (node (lf 97317584773263) (lf 738675010411118600) (lf 97317584773263) (lf 97317584773263)) (lf 3825541145) (lf 16175128745) (lf 107212987695134)) (node (node (lf 10805780617) (lf 11812503692) (lf 10805780617) (lf 10805780617)) (lf 1630403) (lf 8389566549) (lf 1080989267981631588)) (node (node (lf 88521223381137) (lf 891809493175287828) (lf 88521223381137) (lf 88521223381137)) (lf 1679557) (lf 3162383) (lf 103366106611720))) (node (node (node (lf 1122313) (lf 108863664980038) (lf 1122313) (lf 1122313)) (lf 1080969475564880040) (lf 138553096503452) (lf 3539321)) (node (node (lf 7674638256168252850312) (lf 936838891574001672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106115557187765) (lf 925797) (lf 1035935128356700206)) (node (node (lf 1286173) (lf 936856484028481604) (lf 1286173) (lf 1286173)) (lf 98530627489893313900199942) (lf 2023639) (lf 756690508969213980)) (node (node (lf 1026919682362613922) (lf 891802896508174362) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14027448463) (lf 3277089) (lf 98417029251104)))) (node (node (node (node (lf 1106053) (lf 135803645821008) (lf 1106053) (lf 1106053)) (node (lf 162730472685576) (lf 891809493980594208) (lf 162730472685576) (lf 162730472685576)) (lf 14430134419) (lf 3227973)) (node (node (lf 1155211) (lf 1112519962998456388) (lf 1155211) (lf 1155211)) (lf 9002857885867424759972) (lf 15504007331) (lf 13087408248)) (node (node (lf 117110136348821) (lf 103363623616526) (lf 117110136348821) (lf 117110136348821)) (lf 12953575583) (lf 1974385) (lf 1026927930309902400)) (node (node (lf 18144022454287) (lf 103365100027918) (lf 18144022454287) (lf 18144022454287)) (lf 14027399365) (lf 16980549821) (lf 7822176177757792567324))) (node (node (node (lf 4630585349) (lf 103366106710036) (lf 4630585349) (lf 4630585349)) (node (lf 11879653513) (lf 107764757332036) (lf 11879653513) (lf 11879653513)) (lf 1761367) (lf 3342673)) (node (node (lf 6420178585566483398790) (lf 792711608869699592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 2023615) (lf 13208400238163494748198) (lf 107212853477404)) (node (node (lf 18143619751945) (lf 103364428922906) (lf 18143619751945) (lf 18143619751945)) (lf 106115557105825) (lf 2007251) (lf 1026938375871692886)) (node (node (lf 855771350710796430) (lf 7674539170375017906196) (lf 855771350710796430) (lf 855771350710796430)) (lf 1794255) (lf 17047716032) (lf 900812290893873192))) (node (node (node (lf 4764803079) (lf 98418103156768) (lf 4764803079) (lf 4764803079)) (node (lf 855780697969049742) (lf 936857585956028486) (lf 855780697969049742) (lf 855780697969049742)) (lf 745499) (lf 3457393)) (node (node (lf 114908697043081) (lf 7305604282303086018568) (lf 114908697043081) (lf 114908697043081)) (lf 12416622761) (lf 15369576617) (lf 1144021518340046878)) (node (node (lf 1269787) (lf 114360216289360) (lf 1269787) (lf 1269787)) (lf 55531042054213) (lf 16980549861) (lf 126456924405862)) (node (node (lf 725166411895472272) (lf 936852086518841364) (lf 725166411895472272) (lf 725166411895472272)) (lf 5436465223) (lf 3326223) (lf 1112497968739041288))) (node (node (node (lf 9740205152082650513412) (lf 135802840809540) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1466419) (lf 6510305311) (lf 3416479)) (node (node (lf 14161191059) (lf 891809492369981448) (lf 14161191059) (lf 14161191059)) (lf 139101174472885) (lf 1957999) (lf 1144021519413788718)) (node (node (lf 10805813403) (lf 1071971069919608912) (lf 10805813403) (lf 10805813403)) (lf 7896134315035445444742) (lf 2056315) (lf 837756401773658142)) (node (node (lf 1026919682362613892) (lf 936845489851727898) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1712209) (lf 3424553) (lf 16577233036)))) (node (node (node (node (lf 1597573) (lf 135805659086958) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 891816091050360864) (lf 97318121824421) (lf 97318121824421)) (lf 64327135043605) (lf 3227975)) (node (node (lf 7526974222789667537028) (lf 666609719791747080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 466983) (lf 7852564549) (lf 900827138058944536)) (node (node (lf 7822230220957683957892) (lf 1071934786035892238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226783) (lf 16175194321) (lf 963880284506996808)) (node (node (lf 88521357615255) (lf 103365905334286) (lf 88521357615255) (lf 88521357615255)) (lf 1712329) (lf 69827243663423) (lf 9298113862040845713436))) (node (node (node (lf 11074084997) (lf 1071955127537877012) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 891820489365307460) (lf 3154436111) (lf 3154436111)) (lf 14430150857) (lf 3490133)) (node (node (lf 7600842271574514024582) (lf 8781289765007005958152) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 9076653869361316282518) (lf 16040911015) (lf 878294296917508126)) (node (node (lf 10268893333) (lf 1071941383105658906) (lf 10268893333) (lf 10268893333)) (lf 12953526449) (lf 2056403) (lf 125357412614240)) (node (node (lf 53330676293663) (lf 8781370836397368541204) (lf 53330676293663) (lf 53330676293663)) (lf 1925315) (lf 3326211) (lf 12013928567))) (node (node (node (lf 11208302727) (lf 891811143248035872) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783081) (lf 1071964476071067716) (lf 106114751783081) (lf 106114751783081)) (lf 2056411) (lf 3506547)) (node (node (lf 97317584773257) (lf 846764700002942984) (lf 97317584773257) (lf 97317584773257)) (lf 12416524441) (lf 1080990369708572840) (lf 900827139132686376)) (node (node (lf 102815008792731) (lf 108863463456838) (lf 102815008792731) (lf 102815008792731)) (lf 97926681115941660810297348) (lf 16443547829) (lf 131954482544752)) (node (node (lf 1335331) (lf 738678310154010650) (lf 1335331) (lf 1335331)) (lf 647239) (lf 3375385) (lf 78074721230862))) (node (node (node (lf 92918464454791) (lf 135803646115920) (lf 92918464454791) (lf 92918464454791)) (lf 1482931) (lf 8523571287) (lf 85771571781660)) (node (node (lf 1220629) (lf 891816089439748104) (lf 1220629) (lf 1220629)) (lf 9298023808194401697948) (lf 69826438291503) (lf 1080971125033140276)) (node (node (lf 10537361549) (lf 846758103335731214) (lf 10537361549) (lf 10537361549)) (lf 1646665) (lf 16980599019) (lf 1080973871396290632)) (node (node (lf 6912598055) (lf 7305793443383040573466) (lf 6912598055) (lf 6912598055)) (lf 1513271053890756686) (lf 3473717) (lf 16577331340)))) (node (node (node (node (lf 1204363) (lf 98418103009294) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 7674728328156437577760) (lf 11342766217) (lf 11342766217)) (lf 14295916693) (lf 3244363)) (node (node (lf 1171471) (lf 96766419599368) (lf 1171471) (lf 1171471)) (lf 1564857) (lf 16443547813) (lf 756690508633669660)) (node (node (lf 10671562903) (lf 103364026269716) (lf 10671562903) (lf 10671562903)) (lf 175926223028256) (lf 132507191877809) (lf 1080973874818842696)) (node (node (lf 105014166282383) (lf 1071953477867782158) (lf 105014166282383) (lf 105014166282383)) (lf 745551) (lf 17114718399) (lf 85769960816668))) (node (node (node (lf 13221601413) (lf 98418103107610) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 1071965573972082758) (lf 61027123585039) (lf 61027123585039)) (lf 14363033800) (lf 3490145)) (node (node (lf 114908697059469) (lf 7231790284410349322248) (lf 114908697059469) (lf 114908697059469)) (lf 8120639541) (lf 16175128805) (lf 878307491057238046)) (node (node (lf 10805780629) (lf 882793497290637344) (lf 10805780629) (lf 10805780629)) (lf 1597507) (lf 8389599349) (lf 13087211616)) (node (node (lf 10625756967207516209176) (lf 936838892379308052) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 8634058124478226382986) (lf 3178761) (lf 135799082385416))) (node (node (node (lf 13355835527) (lf 12013928612) (lf 13355835527) (lf 13355835527)) (node (lf 106114751733905) (lf 8781541999571487998020) (lf 106114751733905) (lf 106114751733905)) (lf 16980287645) (lf 3424633)) (node (node (lf 6493974569610265067656) (lf 8781370829800298774536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 855787295844221082) (lf 16040943843) (lf 1135014319756378152)) (node (node (lf 8043492070650799079562) (lf 108864268763206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8412670172895966150788) (lf 974951) (lf 139651063988344)) (node (node (lf 125906229436579) (lf 7674566195271317061658) (lf 125906229436579) (lf 125906229436579)) (lf 647183) (lf 3244315) (lf 135799619289108))) (node (node (node (lf 110511187435657) (lf 107764757454916) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 12913153246644708950046) (lf 107213659177000)) (node (node (lf 46732801187861) (lf 8781532959386884407304) (lf 46732801187861) (lf 46732801187861)) (lf 4362592303) (lf 132507192058031) (lf 878307492936286266)) (node (node (lf 10805813389) (lf 792718206342217742) (lf 10805813389) (lf 10805813389)) (lf 44535120437257) (lf 16846119099) (lf 131951059927136)) (node (node (lf 15503532199) (lf 96768030408736) (lf 15503532199) (lf 15503532199)) (lf 941365585509941392) (lf 3375425) (lf 16577429644))))) (node (node (node (node (node (lf 155655) (lf 108861047365702) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1071946882005975072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167571) (lf 3547567)) (node (node (lf 7379454317793297612932) (lf 1112497972765573188) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103915996881045) (lf 15504023779) (lf 125357412974692)) (node (node (lf 99516339658901) (lf 720654015100354574) (lf 99516339658901) (lf 99516339658901)) (lf 8523341871) (lf 8855513644349823500462) (lf 900827140743299136)) (node (node (lf 12684861581) (lf 7231844330904412749838) (lf 12684861581) (lf 12684861581)) (lf 1646791) (lf 16980598973) (lf 8855148809891132719132))) (node (node (node (lf 7158066364012550996100) (lf 90169886007316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 108863463653446) (lf 12416524453) (lf 12416524453)) (lf 16443416725) (lf 3244369)) (node (node (lf 113809185431687) (lf 1071933686255829000) (lf 113809185431687) (lf 113809185431687)) (lf 1466519) (lf 61029808365639) (lf 900827138327379996)) (node (node (lf 14429708439) (lf 720660612170121242) (lf 14429708439) (lf 14429708439)) (lf 12953575601) (lf 111830139851395718072385586) (lf 1080980471888609364)) (node (node (lf 855771900802187414) (lf 8781587005880947834894) (lf 855771900802187414) (lf 855771900802187414)) (lf 1925325) (lf 16980517057) (lf 9371729702649489375262))) (node (node (node (lf 1006706695) (lf 1071955127940530202) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 891820490170613828) (lf 131403519221903) (lf 131403519221903)) (lf 1794139) (lf 3195245)) (node (node (lf 114910844559503) (lf 792718205939564552) (lf 114910844559503) (lf 114910844559503)) (lf 8120639529) (lf 15503794345) (lf 1026927928028200990)) (node (node (lf 12416458905) (lf 12617810060) (lf 12416458905) (lf 12416458905)) (lf 1728707) (lf 8389566517) (lf 125357412778084)) (node (node (lf 106113677893785) (lf 936845489449074708) (lf 106113677893785) (lf 106113677893785)) (lf 13758931085) (lf 3211535) (lf 882803942382665736))) (node (node (node (lf 40134926082057) (lf 114361223118928) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026295952) (lf 1135026967093543068) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 1071946880395362312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139101174472891) (lf 1024113) (lf 1080971124630487086)) (node (node (lf 18143888236565) (lf 1071964472849842244) (lf 18143888236565) (lf 18143888236565)) (lf 98531217785703672605851654) (lf 206716307161204) (lf 783712106733486108)) (node (node (lf 1026913085091496068) (lf 103365905432602) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16040714439) (lf 3326241) (lf 87970326437920)))) (node (node (node (node (lf 1138821) (lf 130851279847475) (lf 1138821) (lf 1138821)) (node (lf 1333096278779019272) (lf 936845490254381088) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 8043744303020015894674) (lf 3342661)) (node (node (lf 1171595) (lf 936857586157355078) (lf 1171595) (lf 1171595)) (lf 9002857885867424759956) (lf 8634112179769926238370) (lf 138551552508028)) (node (node (lf 7822122132367603810436) (lf 882783601685987342) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114341567) (lf 7584211025) (lf 107215269593152)) (node (node (lf 2214846491) (lf 882795696448110606) (lf 2214846491) (lf 2214846491)) (lf 14027399365) (lf 2072765) (lf 7895963154052764991516))) (node (node (node (lf 4630683653) (lf 891811142442729492) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 108864268959814) (lf 12416524425) (lf 12416524425)) (lf 14430134471) (lf 3375445)) (node (node (lf 7600770206283894702214) (lf 846754804398145544) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1368215) (lf 16040911075) (lf 1035935127148740636)) (node (node (lf 31337759285257) (lf 882790198755754010) (lf 31337759285257) (lf 31337759285257)) (lf 12953559217) (lf 2007219) (lf 1080981571400237142)) (node (node (lf 1318945) (lf 792721505279803412) (lf 1318945) (lf 1318945)) (lf 1925327) (lf 17047617728) (lf 8855337967672552390696))) (node (node (node (lf 4764852231) (lf 103366106808352) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410598) (lf 1071965574777389126) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6107586587) (lf 3482023)) (node (node (lf 97317584773261) (lf 7674539163777948139528) (lf 97317584773261) (lf 97317584773261)) (lf 12416622745) (lf 16174882985) (lf 878297596123529256)) (node (node (lf 50031738724379) (lf 130852890706030) (lf 50031738724379) (lf 50031738724379)) (lf 11953940565910847266882) (lf 16980549845) (lf 1135033563021803622)) (node (node (lf 864779649745649816) (lf 7305793440084505690132) (lf 864779649745649816) (lf 864779649745649816)) (lf 663631) (lf 3178773) (lf 936847137911209992))) (node (node (node (lf 9740205152083657170950) (lf 108863665078342) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 434227) (lf 8523620439) (lf 3359103)) (node (node (lf 10403111059) (lf 936845488643768328) (lf 10403111059) (lf 10403111059)) (lf 139101174472861) (lf 69826572574823) (lf 900827139937992756)) (node (node (lf 86322065875085) (lf 5682263785514463297550) (lf 86322065875085) (lf 86322065875085)) (lf 8486430125394151096454) (lf 8523849851) (lf 86871083057182)) (node (node (lf 1368103) (lf 1071953478673088538) (lf 1368103) (lf 1368103)) (lf 62128917192777) (lf 3457321) (lf 11812306995)))) (node (node (node (node (lf 1204359) (lf 693632411363393550) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 936852087324147744) (lf 92919941079177) (lf 92919941079177)) (lf 1531287650685304852) (lf 3342663)) (node (node (lf 918813498284261508) (lf 693631317556019208) (lf 918813498284261508) (lf 918813498284261508)) (lf 516135) (lf 15369789637) (lf 107212585041944)) (node (node (lf 7822230220957885309060) (lf 720657313635237908) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 17114325167) (lf 16175194289) (lf 109964249792584)) (node (node (lf 88521357615247) (lf 882802293517877262) (lf 88521357615247) (lf 88521357615247)) (lf 14027399305) (lf 14093884496544902529086) (lf 963856088607408156))) (node (node (node (lf 13221568645) (lf 720660606197432346) (lf 13221568645) (lf 13221568645)) (node (lf 4228243471) (lf 936856485639094340) (lf 4228243471) (lf 4228243471)) (lf 14430150809) (lf 3162463)) (node (node (lf 79724190736521) (lf 738671711876186120) (lf 79724190736521) (lf 79724190736521)) (lf 1515577) (lf 15503777959) (lf 878300893987373086)) (node (node (lf 88520954929289) (lf 90170692042784) (lf 88520954929289) (lf 88520954929289)) (lf 12953526433) (lf 2056371) (lf 126456924258400)) (node (node (lf 53330676293661) (lf 96768030310420) (lf 53330676293661) (lf 53330676293661)) (lf 1925339) (lf 3514795) (lf 76974941167624))) (node (node (node (lf 13355786375) (lf 891800695136108576) (lf 13355786375) (lf 13355786375)) (node (lf 97318524493969) (lf 936857586761334854) (lf 97318524493969) (lf 97318524493969)) (lf 1794203) (lf 3252619)) (node (node (lf 114909770817673) (lf 7231844327605877866504) (lf 114909770817673) (lf 114909770817673)) (lf 864792845361676440) (lf 126459139653800) (lf 107213658783784)) (node (node (lf 102815008776339) (lf 114361021595728) (lf 102815008776339) (lf 102815008776339)) (lf 8412670172896167502018) (lf 16443416757) (lf 1135039060579942512)) (node (node (lf 11208532131) (lf 792721505682456602) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 3490073) (lf 98415821291534))) (node (node (node (lf 92919001325703) (lf 130853695766579) (lf 92919001325703) (lf 92919001325703)) (lf 1532083) (lf 6107619359) (lf 86871083409438)) (node (node (lf 46730922074131) (lf 936852085713534984) (lf 46730922074131) (lf 46730922074131)) (lf 1135012671898730652) (lf 13503584177088541540430) (lf 107214464286772)) (node (node (lf 12684861595) (lf 7231790287708884205582) (lf 12684861595) (lf 12684861595)) (lf 44535120453701) (lf 16980598971) (lf 109960827437128)) (node (node (lf 11342766243) (lf 7674728324857902694426) (lf 11342766243) (lf 11342766243)) (lf 1513271053890756680) (lf 3359031) (lf 12617613363)))) (node (node (node (node (lf 1597579) (lf 135801498353678) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 8781532972581023940640) (lf 101716705222821) (lf 101716705222821)) (lf 1745093) (lf 3260747)) (node (node (lf 1216014782356905990) (lf 103363489366024) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1515687) (lf 15369543845) (lf 878294296783290396)) (node (node (lf 14429659287) (lf 882786900220870676) (lf 14429659287) (lf 14429659287)) (lf 1441187619047669792) (lf 1974481) (lf 109964249989192)) (node (node (lf 87421577519247) (lf 882808890587643918) (lf 87421577519247) (lf 87421577519247)) (lf 181425459019842) (lf 1148555360443678910) (lf 1144000075715575836))) (node (node (node (lf 11074183301) (lf 96767358984218) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 107764757430340) (lf 97318524477583) (lf 97318524477583)) (lf 117661972889752) (lf 3514795)) (node (node (lf 88520417992841) (lf 7305577260705321746440) (lf 88520417992841) (lf 88520417992841)) (lf 4362543145) (lf 15504023753) (lf 900827138461597726)) (node (node (lf 10268876937) (lf 891800696545394720) (lf 10268876937) (lf 10268876937)) (lf 565315) (lf 8121131109) (lf 138551552344160)) (node (node (lf 88521357598865) (lf 1071946881200668692) (lf 88521357598865) (lf 88521357598865)) (lf 14027432133) (lf 3211529) (lf 1112470480947937288))) (node (node (node (lf 13355901063) (lf 12617932964) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 138553096569036) (lf 3449251)) (node (node (lf 7674566190327676371080) (lf 96768030212104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1126004373065261234) (lf 16846282987) (lf 1144021519011135528)) (node (node (lf 8043618172539944263818) (lf 114361826902096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1630279) (lf 974935) (lf 711652313672171544)) (node (node (lf 125906229469349) (lf 96768030359578) (lf 125906229469349) (lf 125906229469349)) (lf 7449731087) (lf 3277083) (lf 98416626597914))) (node (node (node (lf 110512261177481) (lf 135802840907844) (lf 110512261177481) (lf 110512261177481)) (lf 1387172460663054386) (lf 12913288354633530064926) (lf 107214061830190)) (node (node (lf 83417800140907063963435012) (lf 7674737322161552801800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362592287) (lf 140203907735727) (lf 900827140340645946)) (node (node (lf 12684894365) (lf 7231817309306648477710) (lf 12684894365) (lf 12684894365)) (lf 13490512069) (lf 9372081034554964132026) (lf 6198817663272125448220)) (node (node (lf 15503515811) (lf 103365100175392) (lf 15503515811) (lf 15503515811)) (lf 8855378520966094717072) (lf 3408193) (lf 107764153155652))))) (node (node (node (node (node (lf 548883) (lf 135802974732358) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 103365905481760) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 3178821)) (node (node (lf 7379454317793767399558) (lf 936856486645727300) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 134702859460773) (lf 15369789603) (lf 126456924602470)) (node (node (lf 99516071190661) (lf 90169484083214) (lf 99516071190661) (lf 99516071190661)) (lf 12953575611) (lf 9372026984762365821102) (lf 954870336271843392)) (node (node (lf 6936696433977169445004) (lf 7305631307199385174030) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13490512009) (lf 16980598973) (lf 711654511084814364))) (node (node (node (lf 1089541) (lf 98417297752084) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 114361021792336) (lf 11342749833) (lf 11342749833)) (lf 16443416773) (lf 3260753)) (node (node (lf 96217938927759) (lf 5682236760618164142088) (lf 96217938927759) (lf 96217938927759)) (lf 1564839) (lf 61029808136231) (lf 954848892238331932)) (node (node (lf 14429642887) (lf 90170289389594) (lf 14429642887) (lf 14429642887)) (lf 106115557171361) (lf 2023669) (lf 116561319755860)) (node (node (lf 855771900802187406) (lf 738675011216424980) (lf 855771900802187406) (lf 855771900802187406)) (lf 1679499) (lf 17047716080) (lf 900806793335734302))) (node (node (node (lf 1543577607) (lf 98417297850400) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 936856486444400708) (lf 131403384938639) (lf 131403384938639)) (lf 745555) (lf 3285391)) (node (node (lf 88520417976457) (lf 846761401468010504) (lf 88520417976457) (lf 88520417976457)) (lf 8120639513) (lf 16175112393) (lf 1080950779504255006)) (node (node (lf 12416393353) (lf 107763146522692) (lf 12416393353) (lf 12416393353)) (lf 1859779) (lf 7852564565) (lf 1135032463510175844)) (node (node (lf 106113677893777) (lf 882808890990297108) (lf 106113677893777) (lf 106113677893777)) (lf 1679501) (lf 3244303) (lf 1112496869227397128))) (node (node (node (lf 9740061028098481635332) (lf 12617932976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1080969475564880016) (lf 138552693850268) (lf 3219847)) (node (node (lf 1812111379) (lf 103365905285128) (lf 1812111379) (lf 1812111379)) (lf 139100906021045) (lf 1024101) (lf 107214061633582)) (node (node (lf 88521223397525) (lf 936857583540109382) (lf 88521223397525) (lf 88521223397525)) (lf 127008023060679) (lf 1693419988264583224) (lf 954848892573876252)) (node (node (lf 8412526037914533249156) (lf 882802294323183642) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13893165199) (lf 3375401) (lf 135800424595488)))) (node (node (node (node (lf 1204357) (lf 130853897338990) (lf 1204357) (lf 1204357)) (node (lf 1333096278779019272) (lf 1071953479075741728) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1744981) (lf 3162439)) (node (node (lf 1269899) (lf 1112503470458011718) (lf 1269899) (lf 1269899)) (lf 9002839869819446395028) (lf 1876069) (lf 139651064135806)) (node (node (lf 7822230220957885309074) (lf 891790800940744718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325087) (lf 202317723713616) (lf 1135014321366990912)) (node (node (lf 2214846479) (lf 936838891976654862) (lf 2214846479) (lf 2214846479)) (lf 1646789) (lf 16980549821) (lf 756690505747988508))) (node (node (node (lf 9463472261) (lf 936830091722645524) (lf 9463472261) (lf 9463472261)) (node (lf 483375) (lf 114361827098704) (lf 483375) (lf 483375)) (lf 14430036119) (lf 3391829)) (node (node (lf 7600842263877932630150) (lf 7231763262812585050120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 2023591) (lf 15504007367) (lf 85771236081692)) (node (node (lf 31338296188937) (lf 891797398010511386) (lf 31338296188937) (lf 31338296188937)) (lf 12953559201) (lf 2056439) (lf 117660831383638)) (node (node (lf 35736342749209) (lf 846764700808249364) (lf 35736342749209) (lf 35736342749209)) (lf 1695883) (lf 16913400000) (lf 1080956277062631464))) (node (node (node (lf 9597689991) (lf 1112496870838009888) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 891820490975920196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8255135771) (lf 3359091)) (node (node (lf 114909770817677) (lf 738678308946051080) (lf 114909770817677) (lf 114909770817677)) (lf 12953526441) (lf 131956832239816) (lf 878304193193394216)) (node (node (lf 10404368998033204142098) (lf 12617908364) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11953868501719538221060) (lf 16980549813) (lf 1144040762276560998)) (node (node (lf 864779649745649808) (lf 7674728321559367811092) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449747535) (lf 3195157) (lf 1112503466297262088))) (node (node (node (lf 9740205152083657170948) (lf 135802975027270) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 417827) (lf 6510272543) (lf 3383707)) (node (node (lf 14161240211) (lf 1071953477465128968) (lf 14161240211) (lf 14161240211)) (lf 139100905971869) (lf 62129856897071) (lf 963877534721294388)) (node (node (lf 103914386186389) (lf 738671712278839310) (lf 103914386186389) (lf 103914386186389)) (lf 8486466154191170060422) (lf 8389615675) (lf 1080959577745129518)) (node (node (lf 3154452519) (lf 891816090647707674) (lf 3154452519) (lf 3154452519)) (lf 1513262256791076936) (lf 3522857) (lf 12013928588)))) (node (node (node (node (lf 1335431) (lf 693632415926796302) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1071960076145508384) (lf 11342766245) (lf 11342766245)) (lf 1745107) (lf 3162443)) (node (node (lf 918820095555379338) (lf 720652915320291336) (lf 918820095555379338) (lf 918820095555379338)) (lf 93696104730989123072213014) (lf 15369789605) (lf 107212585238552)) (node (node (lf 2080579607) (lf 90169886736404) (lf 2080579607) (lf 2080579607)) (lf 17114325151) (lf 16175194321) (lf 1026930679290298440)) (node (node (lf 105014166282395) (lf 891809492772634638) (lf 105014166282395) (lf 105014166282395)) (lf 14027399305) (lf 17114816751) (lf 963856090218020892))) (node (node (node (lf 10000375941) (lf 720660610760835098) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 1071964474460454980) (lf 7449468943) (lf 7449468943)) (lf 14430052505) (lf 3211615)) (node (node (lf 88520417992845) (lf 792714907404632072) (lf 88520417992845) (lf 88520417992845)) (lf 4362543157) (lf 131407143526599) (lf 837756396606275614)) (node (node (lf 10805780631) (lf 96767761809440) (lf 10805780631) (lf 10805780631)) (lf 12953460897) (lf 1859763) (lf 131948912312387)) (node (node (lf 53330676293657) (lf 103365100077076) (lf 53330676293657) (lf 53330676293657)) (lf 1794187) (lf 3547567) (lf 98415687041032))) (node (node (node (lf 10134610055) (lf 1112497970349654048) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783057) (lf 1071971073140834384) (lf 106114751783057) (lf 106114751783057)) (lf 14698569883) (lf 3375481)) (node (node (lf 114910844559497) (lf 7305631303900850290696) (lf 114910844559497) (lf 114910844559497)) (lf 1531963) (lf 131956832010408) (lf 1080971124227833896)) (node (node (lf 120409073901723) (lf 130853696012398) (lf 120409073901723) (lf 120409073901723)) (lf 7822338331541218279556) (lf 991351) (lf 1144046259834699888)) (node (node (lf 15235063971) (lf 846764701210902554) (lf 15235063971) (lf 15235063971)) (lf 5302181903) (lf 3162395) (lf 135799216635918))) (node (node (node (lf 110511187370119) (lf 130853897633902) (lf 110511187370119) (lf 110511187370119)) (lf 1466531) (lf 8523571231) (lf 86871082819614)) (node (node (lf 29139004497941) (lf 7305793433487435923464) (lf 29139004497941) (lf 29139004497941)) (lf 1135012671898681500) (lf 13503521126143398363182) (lf 1135014320561684532)) (node (node (lf 10805813397) (lf 5903651735997144842254) (lf 10805813397) (lf 10805813397)) (lf 40136939708425) (lf 17114816699) (lf 117657408634966)) (node (node (lf 11745435815) (lf 8781532969282489057306) (lf 11745435815) (lf 11745435815)) (lf 132505178546321) (lf 3408183) (lf 12617932940)))) (node (node (node (node (lf 1335443) (lf 1112496869630050318) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 7674737335355692335136) (lf 97318121808009) (lf 97318121808009)) (lf 2007253) (lf 3342667)) (node (node (lf 1216014783430647814) (lf 882782501905924104) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1515671) (lf 134705543946405) (lf 783712106397941788)) (node (node (lf 10671546515) (lf 891794099475628052) (lf 10671546515) (lf 10671546515)) (lf 175926222979104) (lf 1974449) (lf 1135017070347386952)) (node (node (lf 105014032031887) (lf 891816089842401294) (lf 105014032031887) (lf 105014032031887)) (lf 1695949) (lf 17114833137) (lf 1144000075715772444))) (node (node (node (lf 13221666949) (lf 135801498451994) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 108864269058118) (lf 131403519221927) (lf 131403519221927)) (lf 14363033752) (lf 3359079)) (node (node (lf 97316511015049) (lf 7674512142180183867400) (lf 97316511015049) (lf 97316511015049)) (lf 4362543129) (lf 15504023721) (lf 963877533244899358)) (node (node (lf 12416393365) (lf 936836692819181600) (lf 12416393365) (lf 12416393365)) (lf 581699) (lf 8121131093) (lf 139651063988320)) (node (node (lf 106113677910169) (lf 103365905383444) (lf 106113677910169) (lf 106113677910169)) (lf 1712333) (lf 3227913) (lf 806229004821676040))) (node (node (node (lf 13356032135) (lf 107764153352260) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 119860996178076) (lf 3473785)) (node (node (lf 7674638247921714299016) (lf 103365099978760) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9224227824150620029082) (lf 137454927306978) (lf 900827139535339566)) (node (node (lf 8043618171440365453450) (lf 130854501318766) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 56630687899719) (lf 2089207) (lf 83572548173848)) (node (node (lf 125906229436549) (lf 103365100126234) (lf 125906229436549) (lf 125906229436549)) (lf 14027448519) (lf 3326235) (lf 135800021942298))) (node (node (node (lf 6198790635083801870468) (lf 114361827221584) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363716797751741530132) (lf 6510223393) (lf 117660831580246)) (node (node (lf 83418980732527781374738436) (lf 8781541966586139164680) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8523358271) (lf 140203773452463) (lf 107214866743354)) (node (node (lf 103914386137229) (lf 738678309348704270) (lf 103914386137229) (lf 103914386137229)) (lf 13490512069) (lf 2072701) (lf 7895918118056491204636)) (node (node (lf 11745419399) (lf 882795697656070176) (lf 11745419399) (lf 11745419399)) (lf 1080978823360118928) (lf 3440961) (lf 135802840514628))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 114361222922320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 162731479343142) (lf 882802294725836832) (lf 162731479343142) (lf 162731479343142)) (lf 14295916691) (lf 3195205)) (node (node (lf 7379454317793767399556) (lf 1112503470323793988) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 6936804533563976614036) (lf 15772475619) (lf 131954482741360)) (node (node (lf 117110136316053) (lf 96766553849870) (lf 117110136316053) (lf 117110136316053)) (lf 12953575599) (lf 9372026984762097385646) (lf 107215269396544)) (node (node (lf 1302559) (lf 96768030261262) (lf 1302559) (lf 1302559)) (lf 13490512009) (lf 2072821) (lf 9371657643955939688476))) (node (node (node (lf 1409359877) (lf 98418103058452) (lf 1409359877) (lf 1409359877)) (node (lf 12416589993) (lf 130853696209006) (lf 12416589993) (lf 12416589993)) (lf 14295802005) (lf 3293521)) (node (node (lf 96217938911367) (lf 738668413341253640) (lf 96217938911367) (lf 96217938911367)) (lf 1564823) (lf 13208400242012121219110) (lf 954870333855924252)) (node (node (lf 1253401) (lf 96767359156250) (lf 1253401) (lf 1253401)) (lf 12953559225) (lf 2056437) (lf 117660831187030)) (node (node (lf 855771900802154638) (lf 792718206744870932) (lf 855771900802154638) (lf 855771900802154638)) (lf 1695939) (lf 139654890127552) (lf 1080950779504492574))) (node (node (node (lf 2617319431) (lf 135800693194784) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 1071964475265761348) (lf 131404458745999) (lf 131404458745999)) (lf 1007707) (lf 3309935)) (node (node (lf 97316510998665) (lf 7231817306008113594376) (lf 97316510998665) (lf 97316510998665)) (lf 12953526453) (lf 16175112361) (lf 107212987891742)) (node (node (lf 6789122479188201341064) (lf 108862658150470) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1613893) (lf 7852564533) (lf 1080990367493259366)) (node (node (lf 106113677861009) (lf 891816090245054484) (lf 106113677861009) (lf 106113677861009)) (lf 1695823) (lf 3260687) (lf 891811141637423112))) (node (node (node (lf 9740205143286557491204) (lf 107764153450564) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8855301943827497287824) (lf 6510305367) (lf 3391869)) (node (node (lf 10403094675) (lf 882802293115224072) (lf 10403094675) (lf 10403094675)) (lf 106115557138589) (lf 200119438671972) (lf 1135014320159031342)) (node (node (lf 88521223397517) (lf 1071965572361470022) (lf 88521223397517) (lf 88521223397517)) (lf 8486466157489772093634) (lf 206716307161144) (lf 85771571626012)) (node (node (lf 1026919682161262724) (lf 891809493577941018) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 16040714383) (lf 3408169) (lf 12013830284)))) (node (node (node (node (lf 1335429) (lf 130851279921262) (lf 1335429) (lf 1335429)) (node (lf 162731479343112) (lf 882808891795603488) (lf 162731479343112) (lf 162731479343112)) (lf 46734814781461) (lf 3211591)) (node (node (lf 702640716170477700) (lf 639588122027474952) (lf 702640716170477700) (lf 702640716170477700)) (lf 516153) (lf 6778806341) (lf 878288798956634136)) (node (node (lf 7822230218758660702340) (lf 936826797214531598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325179) (lf 1974511) (lf 1144021520621748288)) (node (node (lf 2080595983) (lf 1071946880798015502) (lf 2080595983) (lf 2080595983)) (lf 13490495625) (lf 2089087) (lf 954848890963263516))) (node (node (node (lf 10000343173) (lf 1112503467102568468) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 130854501515374) (lf 1433647) (lf 1433647)) (lf 1108003719927611542) (lf 3473749)) (node (node (lf 7600842271574581174410) (lf 7305550239107557474312) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 2023575) (lf 16040911047) (lf 107212853674012)) (node (node (lf 10330428900450345598996) (lf 936833394284298266) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288670369) (lf 2056419) (lf 1144031966183538774)) (node (node (lf 53328528793625) (lf 7674566191972782178324) (lf 53328528793625) (lf 53328528793625)) (lf 1794243) (lf 3195139) (lf 92367030583336))) (node (node (node (lf 10134560903) (lf 891800691847618592) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 936856487249707076) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1794259) (lf 3391859)) (node (node (lf 114910844559501) (lf 792721504474497032) (lf 114910844559501) (lf 114910844559501)) (lf 12953526425) (lf 131956832239784) (lf 878307491728326696)) (node (node (lf 10404369013426501148690) (lf 107763951829060) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11953940559313576148996) (lf 16443547861) (lf 131950724448368)) (node (node (lf 864779649611399312) (lf 7674737328758622568468) (lf 864779649611399312) (lf 864779649611399312)) (lf 5436465167) (lf 3227925) (lf 1071955126732570632))) (node (node (node (lf 84122371432583) (lf 114361223217232) (lf 84122371432583) (lf 84122371432583)) (lf 417811) (lf 8523620383) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 882808890184990728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864795044787683484) (lf 69826572574767) (lf 107214464090164)) (node (node (lf 10537361557) (lf 792714907807285262) (lf 10537361557) (lf 10537361557)) (lf 8486466157489704943750) (lf 17114833147) (lf 109960827240520)) (node (node (lf 6912548903) (lf 936852086921494554) (lf 6912548903) (lf 6912548903)) (lf 1513271052884099144) (lf 3391797) (lf 11812307063)))) (node (node (node (node (lf 1597575) (lf 98417297702926) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 7305793446681575456800) (lf 11879653543) (lf 11879653543)) (lf 14295916741) (lf 3195211)) (node (node (lf 918820095354028164) (lf 90169349832712) (lf 918820095354028164) (lf 918820095354028164)) (lf 1515699) (lf 16443547845) (lf 711654507528044572)) (node (node (lf 5838675991) (lf 96766956503060) (lf 5838675991) (lf 5838675991)) (lf 175926223028280) (lf 16175194289) (lf 1035937878545055816)) (node (node (lf 88521357582479) (lf 936845489046421518) (lf 88521357582479) (lf 88521357582479)) (lf 1646729) (lf 17114816703) (lf 9371909845535072895004))) (node (node (node (lf 11074117765) (lf 96767358427162) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 936857585150722118) (lf 61026049777679) (lf 61026049777679)) (lf 14295834777) (lf 3318163)) (node (node (lf 97316511015053) (lf 846758102933078024) (lf 97316511015053) (lf 97316511015053)) (lf 3825639465) (lf 9076870067985174806694) (lf 878304192522305566)) (node (node (lf 10268893321) (lf 103364831576096) (lf 10268893321) (lf 10268893321)) (lf 7121298999747529801888) (lf 9224480056518695862450) (lf 131954482479200)) (node (node (lf 10625756950164884652056) (lf 882795696850763796) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1925259) (lf 3383707) (lf 76974941724680))) (node (node (node (lf 11208351879) (lf 1071955128343183392) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 7674737355146901635140) (lf 132504104607919) (lf 132504104607919)) (lf 16846119067) (lf 3408249)) (node (node (lf 114910844690577) (lf 7674566185375712411656) (lf 114910844690577) (lf 114910844690577)) (lf 138001394393243) (lf 131956697792680) (lf 107213658980392)) (node (node (lf 6862900449933387776138) (lf 107764757135428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8412634141899923931268) (lf 1040503) (lf 138551552344184)) (node (node (lf 99517145063587) (lf 7231844337501482516506) (lf 99517145063587) (lf 99517145063587)) (lf 909391) (lf 3195163) (lf 98416223944724))) (node (node (node (lf 92919001391241) (lf 135805659381870) (lf 92919001391241) (lf 92919001391241)) (lf 1466515) (lf 8523538463) (lf 107212988088350)) (node (node (lf 46732801155093) (lf 7674728314962298044424) (lf 46732801155093) (lf 46732801155093)) (lf 4362592315) (lf 13503584177088541343790) (lf 1144021519816441908)) (node (node (lf 103914654638221) (lf 738675010813771790) (lf 103914654638221) (lf 103914654638221)) (lf 44535120453641) (lf 16846250171) (lf 126453501706336)) (node (node (lf 11342766215) (lf 7674737332057157451802) (lf 11342766215) (lf 11342766215)) (lf 1080978823360118984) (lf 3350935) (lf 12617613431)))) (node (node (node (node (lf 1597587) (lf 1112503466699915278) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 8781541979780278698016) (lf 11879653541) (lf 11879653541)) (lf 1745045) (lf 3178833)) (node (node (lf 1216014783430770703) (lf 891789701160681480) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564851) (lf 1099004218327990436) (lf 878297595318222876)) (node (node (lf 14429642899) (lf 936830095749414932) (lf 14429642899) (lf 14429642899)) (lf 12953575613) (lf 16174948529) (lf 1144024269602144328)) (node (node (lf 7010483411371519295630) (lf 936852086116188174) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1679555) (lf 17114833089) (lf 8486285987109820284958))) (node (node (node (lf 13221798021) (lf 882803943590625306) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155279) (lf 114361827197008) (lf 105015240155279) (lf 105015240155279)) (lf 14362935448) (lf 3424615)) (node (node (lf 114908697059465) (lf 5903651732698609958920) (lf 114908697059465) (lf 114908697059465)) (lf 8120705081) (lf 16175128777) (lf 86867861594142)) (node (node (lf 101715631349897) (lf 1071944681640542240) (lf 101715631349897) (lf 101715631349897)) (lf 1614019) (lf 8121131061) (lf 1035953271707844708)) (node (node (lf 106113677910161) (lf 882802293920530452) (lf 106113677910161) (lf 106113677910161)) (lf 14027432077) (lf 3326217) (lf 98418102960136))) (node (node (node (lf 7305658333200028598407) (lf 135802840711236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864788446912512144) (lf 138553096568988) (lf 3506553)) (node (node (lf 7674638256168252850316) (lf 882795696045457416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1126004372998078618) (lf 8389533797) (lf 107214061436974)) (node (node (lf 8043618172539877081226) (lf 891820487754694724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98531217821735768226848834) (lf 2023655) (lf 711654512695427100)) (node (node (lf 810740302977712260) (lf 882795697253416986) (lf 810740302977712260) (lf 810740302977712260)) (lf 16040730831) (lf 3178785) (lf 87970325880864))) (node (node (node (lf 7379382255801213173892) (lf 135803646214224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916265447589) (lf 193520556703776) (lf 9664815200)) (node (node (lf 86321931657363) (lf 666610819571810318) (lf 86321931657363) (lf 86321931657363)) (lf 8523341883) (lf 9372026984762366017742) (lf 107214866939962)) (node (node (lf 10537312397) (lf 792721504877150222) (lf 10537312397) (lf 10537312397)) (lf 14027399367) (lf 208915598884980) (lf 711654509474201628)) (node (node (lf 15503581351) (lf 891802896910827552) (lf 15503581351) (lf 15503581351)) (lf 1080978823360086160) (lf 3506497) (lf 108861046964275))))))
set_option maxRecDepth 524288 in
private def p18798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4619d835086970cec1a5434f86760d3a2aac5550ac90d8e2ab859286bf0cf41af427b867a0d8a135c26b04f50d8619e83608c630bdc52d416582ca2b8a301c27315ed17de1f18ad28bdb180c2f645b18bee16c22eec5f70bb917262fb85c88beb19942fa40078cca001a30dc63b0c61173633485cc8c3319a433346118ca618422d7c6630b5d185e33186328a471944291439b8c360e6a30ac619073517d630b839a8b5f18541cd42958bea0a52003c5af000d16c62d8800694df0f545374a8f811a2a3a0adc08d02b5055e046815682bb02340ae415f811a057a1b7c34106dd0d9e1a083668153022c0544a5f8116297a058c08b01610b7e13982de8b3715742cd4159811a0562205c343081502560448094812f022404b408f8112023a1aac33f06a903be13b80ee851709c41454a5d8abe297225bc55f096d0db61a0836c86d30d041b4448b868a122a1a9c33f06a50d6619f835886af0cfc1ab40af811602ba055c08b01551006045840081270224049409181120242217c561085d109619f842496370f9c58d4ad1867e2b42540c0891501127630385ba884b00fc1e08425093a0d6258bc451162d2cde1a0837b15a12bb61e08aec966b063c04d4ae381162b8a056c0c101162a4c09c841f065e07245678057047602b4599c39d07521172598c0c10116064c54781cd002603ac190832f0152191e11d82b08c6f18dc3234b2f8926125c29b4b2d81a22c7e1cb8b1e965700ec0f14b29809e2ca2592c0c516492ca602882b095bb022406583c515b92c9e1608a7295130f0404480cb15112a6654c8206964b02241e28179005a0242591c0670b7f17dc2df4b2186ee0fba58fc141010f08a4042c0850012021a58ec33f0782106c01f835483d3088c15841e183d2003c0f04b1b8116015c12280ac9633066c1584b17889e14da58ac39700fd08ae11582b08baf19942eb4423884614da589c4d709aa120c25b4abf867e0f041c78033157d2c4619f803f06ad2b8e0c98ae2961f0e541ff4b0d95ee118216ec273061a0b7232dc41f08b518fe32d863e8c9f101429b45cd8c9e148a036c48d0942133a035c6650b990006036800100d52c2e1c883fe9613146c1dd838907ed2ace28d8ab28b9f194c2e74b0783ea092a16dc27305b52c1628d83f695ff0f14044817915fd17562ea86630bbd2c0e28785a4960301340598a7c95ff02d404a4afd809a00b4059808095f7114c23045e38bee178a57cc4db09b214da575c08b15d52a1e0668a8695ef15cc16d4af5868a14da579c2cf066d2bc6140810e87330e6456143fd877a0ff228ac515077a2aca577c0b9150d2bb620d845c8c8b143c2ca85048bc319142f04aeb815e02c402680e295d3022402680b301552b9e19f83c30072126c1ab4ae5811a2b8e0738a8e95c3022c02680bb01552b7e1e2808b016a2b760bc809095b7144c2814ad982f6073a2edc6450bb5162620f818108bd160e2c185890a6d2b5e28785ac95ab09dc13a802295a712bc1be836a95a300f41e0842706a92b3e0cb81990561129e0f784a6959b09c408182cb05152b2e28a83fc8b83170433185b88c3b18741cd4ac78c0e1882335c1c508c116f632985bc8c97192c33546438cca190a339c1ab0ce6146c1d28089075a022c1fb83fd07260362339cac70356023404581a10ce52b262fc866d8cda19aa339c1ab0112022c3394ac7811a022c0c5818d12f119ce06f8672958b11240c7814c958703940a64ac18b86181e3328606957f106c1aa4abd8a220fda55dc6110ca6171255cc13b00fd03de07b827c8acf15542b3400b8032002c09c810a956f0c1c0fa825104912ad61d683a515670e441fb460184d614fc3004ab1882a14da300c5550572180227dc31309f607d41274aaf8626140a539c207052a29cc2f2427d84d609f2316c6690c592ab649d893906e624f2555c27105d20b1c2a6828a8c9719b432a45eb8c9617aa32fc5fd0cb3196c32c45b38b66197a16cc08d04e60b6232ec5eb0c961972326c271058e0a2a300c56504f617bc32b41a5883e04420d0c1a1054e06922dac5b50c010b6618282d88b6f16dc32685228bdf19a42f745f38b6e17cc14a45e98cb617a231ec66d0c7919263258648955314cc1584aa78aa20a32552c3971547050404145d386e61f1a2d9c5b30ba52a86470837311bd2a7e139855d0aea14da54ac55909022a52144c27105110a36138828c953b04ec0414a9b872e02022e8c63d0cda174254cc63d0cda179254bc8a1113a0dcc44f4a9586ba12a2549c13902ea073a548c1d304052a3e2298158951b09cc16d852d05610a1e1388286951709cc16c4a8982f200e40484a87806e2992542c5990b552a0e198832305611826329860895030f1401a817f01210dae1a0836a94ff022401c83c30125298613b811d14c129f604580ac94f7022c05580ad010201fc091831105a22982532c08914c929e61f083fa94ef0f7c28883fa94eb08a4040460d8cc61832539c66d0be529c610e808094df012c04e4a6d844a0202535c6630b8104ce09982b094d3198c2ea4a678bae19942e14a65877e024a200c3e101590ffe1ff839d0801298e2a0857e8c7318ec31c4a618abe07e41584a5f87ce02c227ec55d09fa29760ff84b6844f10bc08d8440842f089c10b82b094b70ad418b44a78902129a2b1c5550ac5) (ReplayFast.packedGroup 6 0x117410381690bca24a422685b695af00a431985090a162b5c3038bb895af012401485bb0b86183c0338361024e10a43fc87f5126e257419a8b6515ae10f448484591712072a5ddc3b308b92ee6270834e938b2eec5df8371026e2ee41c68a4d147601241e48bcb16f2271454080b7133611f45be8bab07d92de60138b7897970f245e4c5bd178f188c5e2416b82d62cfa5e2c47d07d92f0e5d483ec9783114c0ae4bbf97720e34507857914752ef60a18135056115e6065857896ab2d542dc41d183a2001a5ddc38d11dd2ee61c68956976f11b41b04bb196aa187a5d5c5c90c5127b604980b7012e26740b08baf02e227b25d4c5bf0c512e663088622972f18145358a52971b004c0414b7f853a0a640d3495b878a025a09bc95b078a04da5a6c41f08b92b062e4861c8bbb00a41ea837516422b041a7413792b6177409b8161012e256a58ac0b715012ba609d8b1494ab0f4c2fa413792b60f1409b4a5380960f5404d49ef885a0da24e4c397010904de4ad8137133f00d40bf809690ff0e345c6487d871a2b422e7c421175504de4ad887d10fe173c01689c906e2267c02680b3010201fc09b8219149e0e744cf895b0b9e21fc43e804d005a27241b880b3010201fc09b8219149e02445cc817113dd293e57483111601267e4ad83c5133d28fe0ae8b7f02b127264ad85cf005a21f452a8a531392267c0598a13870a18ee1f2805306d618ec1b449c9878a256a4cfc9c9133d08ae029822a9393256c2e7802d02e202440638a3e933f267c4e48ba9149e0cec5a68a1313de0f645cb4a5592b6173c0168a551762267c0598bb3878a05c40484bb192b60f144ad804b14aa27245d48a4f00562d34509817108a62df42e1860717652e7615c855494df08d45374a5593de29545cccba9149e0cec4e48b4d14260f1c5cbcba108920e6a52ac5cf14aa267c4ad8ae9016601340168b9702322c525cbc95b15d22c0418880b3009a00b443e887f072e08640404a55939227bc5a68a13145b06241ea804b0136170c2eb8ba08ae315c41dc48f3973a2a3a2e7c95b0b9e177601b8a2c8ae3118422e854b0ae214da2ecc3830cc5173e5d8895b078a173c4f7817112b6024405b8a3e8b9f2ec45db805913922d3450980e50bba2e842ec85bd0b9e23cc1b886628bbb27245a68a131752293c19d8a55174217745cc48f39752293c4e4802b169a284c479812901fa10440338047172d2ede5298b4d14262ea452788f306ea2724024802b16f216ec30385d712b60f145d089ef02e2114c5d9c45d081a0d325d8c8f317620034004899f07b2267c5db8a5312b60f140218b4d142627240948ba9149e00ac43e887f176627bc0b88453151e05740c3830d164217142de806706e2117423081a7082a10742b9842d0a6e12b41b64bb780862d3450989c91752293c015895b07aa0dd45d78b7913de16e40b88a6b151e061c5904bb192b60f14479899f07b22ecc5d889ee976b0c340ae4bb3969a284c4e480e503122c84562c5c30bae2b125d8c95b0eef05c404b47758ede1dd41ae8776961b02dc586439980860e625d7c02700862de42dd85b90bae29ac1cc4bad88362eae1bd83549753256c5d3c0390786106c1c6835484570e1c3314219843208aa5d2c145026e0ac2323c0ab0c8e29f25d1c2cb05152e86072814c8c8f0c443234a718062013405e8a70973f05bc073815c973b06742bbc3b902ba15dc16d4b9b83b2008a5ccc3d7089218725cbc12901f6000415b826b0be22e562f58206829b062c224814c972700ec53d4af1827a2bc25c8c24715d52c6602a80570561186e0ce8b188897112c22684130a47186c2914b8f83de2a642534b8d88420d522eac5d5036d2e2e0218b7c9713061c04d45c796fa06dc2f085c6953b00bc54e4a7b82de29ea02ec05d05612e1e5358b7d87b22df21ccc1890732026a5c2c0e7005e107c09d810a9707012c1ea8b7c813f08d404f4b8188c605745bfc30d0c052df60c6809a96f7010c0334b798252019a331c3e30cc52dde01b809696eb0f640c7809e96e7075c0114ae181760f9c58d8acf15c12cee1f38b3a96e309ec11784a10a052dbe2fa863496db12b42664b3587b22cd25b5c1d5095a122a5b4c01d03c52cae595828a822709ec55d8a6e821b044c006810c96cf050c0e74b6581822bdc1218b1b0332065c5678217065e099a5b1c21f04c52c8e591861296c30f9c5744b5f8b5a16ac2b7859a96bb0c3c2ba859a96b702ac02a82b08737176c1cd449d893a0d32099c13f02652d6601a811096af0f142bcc17901290b762bc82dc82430474090802296ab29ac04d4b4d92b605e41e28b4d01292d4e1e28039012d2d462578366969f014c0114b4d819628fa5a5c5c301392d2624e834e968f05040424b45878600e404844ab83aa12aa5a1c39708812d0619a851704cd2cfe0738158967b0f0401e842706b12cee060824314f92ce61f184af0a052c86021809a961b090c05744ab892a12ac2454af78182090c1f380ae95c7010c59a4ad388e616ba565c3e500b202c253dc0e70215296e11280828cd315d418782da8ccf063c5628003013519961c1836a8cc712bc1b5465380b217da328c3e500b202aa322c273161918ee0268a7a844f1584113463387922c822c9c3df1595159626d8644894f156425344a98ab212a21a6c33b0699)) (q (ReplayFast.packedGroup 6 0x31141f74b2b96560782622cac7069d305e1cb84d6976f03545874b8582de2e12574c3dd181902b60568bb717dd2abe0178ae88b632abc27f4321806231120cac19506420732137c03b182d09b61e7833b04de09b4021837900520fbc2d8862895cb05bc5724c6380922f82630c3c906ee302a5ccc3bd17310fe61de83f8813f0f3c535809e94eb2e94041438f80660e3c53a45db9702176c5d04c5f8202008a5e2c0590bb12e061e58bc487f70e441fd4af586862bd2479c00d002223ca0b5c3c502fe039c2298b8102d52e860b18ba098bb02dc4f64b11879a142c1f7438b8716126c5884c5b86fa001a62cc45302d22bb25d6c0cd16ad2b5e1e08bac85bb0f1456b415582aa0b72516c3751459315e01c841b181131561c48ad098a70f6404d45c78a3e0ffa283c04d017a27b2280c18d0b8d0eae28383ab0a0131462a9810717451a060818680989f0b0c2b34c4d8bfa19642b3457f8ada15fa13ec54304f9312e1638c498a9a0a22623c119033d311610e81e28bf317e4336836291e3162c230428587aa0a12084c55302121932340c08d0112061408183b5074a0b2c0bd828b11e2154c22d467f8d0219fc0114a6581922992621c41f08752ae60178ab89883107c2204c3f83062dda61ec405085d30ee0168c39878a024a61bc587185130d602c8022986703945624ae387b22b8a618c03502fe256a617c3bf012d30b60ce80e70aed30ae23e83f29853160429b4c1980920ddc60c8632850f0b2c1434c278c4e18dc2794c2580a60202611c00d012d30861d8802296ab2d5403349ed848627b260fc3d318153076029836a98370f3c02183ef18332ea40344401809a1002532c02d14c92b661948ad883230f140b88bf682b303ac0c88158982f0a0c0ef466380b2198a60ac3cb07e112a60f78481890212a256dc3e704862b6a609c3cd0a160fc2588c3bb16212dc61e683ee850b012c535860d16e202720eac1e303c20754142853698230efc067844c949f00a41bc834c83eb2c0452781f4981f0e3420d8352981b0ef41fb43f987ba0dfc1fc4c0b809209ea02ec05b00b930261e1835495af05c456b42d180ee0b440a34c0787ba10ba602c4291807049c21e4c0180860f3c5e1cbc300cd089e113843886c30f4c1b04bff843e07825fec2070cba15524cfc27d0bde267a5fdc4030825267e32b899e8b83010c1e78b210b822f825fcc05907ca0da25a8c3e316a12fde016809097eb0de41f64bf38076043c00e81e497e30f545164bef879e0fb21a9c3c106a52fb60c0810c97d70f140c1809697d3010c5aa8068834b09c413b81a48b27035c2c94be780b21992178c27304e20bc25f2c5870b592f8e5a48066851b041c1464be186f200a40334b5984e209dc5ac4bdf8b16117a178c17b065a162c1784bdd82c2117a333ca6914d60f6433345db8bb618925edc0430096227a5ecc11f004512d625a836e851b154c1464bd78b0e153c22f4bd580560d325e9c3ef00560e625cec53f17392f461cb843e979f0f241f74bcd8abe157427f4bcb808601a25e4c05b06d52f1e594808286cb10bc1b28440957b0f7c55e4bbf879a16ba232c04b04f5117e22f83a108c92ed6188824a975f058c5d741f580fe02040fa8ba497330f841fc4b95830602525b2c169151d28b602583608b9701241b04399958e0d3207ec12902c6039407e85cb14d629a41cc4a1180121dda4f6c3e714f927561238199015d271e1b983ec938b0cfc1e083b8935b0f140bc845c933f14fc2aa456b80b20f9453e45418ad60d8a07bc541057a03da48cc2ed159923c62a68acc8ff30f3c1f78bab013918be06780948c5b063c2248ac10135179e5cc8632800f04dc4e2800711e2226c472857911a2237401b844d012e02dc0b0817102fe22ac4628a2d116d02b6025809a800f02b41e58371000e28f42f38a2b006e27b404b817f138d179e51e85791421113601b8092800f0dc4003844d0c122f1a226c04900520d3c1a68545178a187c311860d0b7a09ec1b08b7900ce01a42018413025a07bc0e8cb950c5d001e024833b06e2001c502817903a200a41a6840d08ba110c014834f067617d43fc86210a1618ca003c33b06e211344cf8006889b01241b881d18c0a1824306862306c203ce22683ec800f0124014834f03a2188430f86230c1a16f413d836100ce01a42ac848103de0b041a68403069e151419d85f5040e179c3168413088e03cc2e6826d000d07463198029069a10341a7848d00920cec28587f90bea110c22e817902e226b44fd89d5006e087c07281d103c51fe602485bb0c1e019c034827b05822e3a056c0ad07960dc44ac80490fee1fcc014833b17922de403380691232049c20f87f90c0e0d3c1a68545178a187c306827b06c2120420184130c5618f42db84a7088e29523fcc60f06c217c6214843c8bd717ac2f845d1976a2cfa056c94d079602b44ac412b8a262d92056c3710256107c078804900520cec3fc87f5126e05d4056845d1212110c2298929031e026c2e185c50c0e29542de8611069e019c034827b06c2045c160812f0ba2129a598c169166104ae1b8812b12312ee624684a1040a133a5c4c16915af114c22e444d88ce16ba095c04900520cec56b86210c3e188c30385f50c1a16f43f987f7126e0d3c1a6844304f6019c034848f09221034207812b03de) (ReplayFast.packedGroup 6 0xcec30f8c79193e274a0f0cb8102d60f1c01480370676188430f862300d6181c2de834f091a327c0f08c3118f2269a0f0c3c503c10f1e19d88cf11da142c1e68c2b0c3e31e44618ca111b505ae0b58bc5078e27e461f8a0487e7129c0f7812d15310f1e1e58b810c42187c1e386070c1a185c2148a4f0b96103423e847905ba279a1e3c6210c0e293c20686230b7a187c1e5833b05ba10f40938c6318f2279a0b5cbc5119e236c5c088e907920cec31086070c3e31e4461816b116a32745ea42b3879a0a06310861f0c46181c30685bd149e172c631840d180909e65278c63081a300a0f0c1290002081401b809703c2058413c80028497172c6028c628447107c22f8c8b08b907a613c81e0822f100c2918bfa80db044400e81e6802b1fc44a08145113200a449a8571067600541e383e507ce25444aa804908fa2e0428583f30c3e188c63c840d0b7a249c5bc8917182a253200ac145113200a449a87ef0fd6038c2b8833b002a255428583cd07de1884313861f0c46181c31b860d0b7a293c1a7840d091a123c08b804100ae01645f0806916f225440938205122e302c0368bf309ee0a041178a7515d5045e1e683ef0c4e18dc3f787eb14fa08bc27a84f7094201b4332895080db00a41e683ef0c42181c1a78a4f0a8a188c2de861f0c1a30642e58c63094a100c08b812d040e17942f985910b6d00560a280e31636226449a87ed0ae2088c004801500aa01644a8806d15d6091c0f48b810052092c3104223963602ac03685d912a101b627483c9056614245c080290676188430f86070c1a29d41a78c0b044601b2159c3c900520cec60c86330c42187c303860d14ea0d3c60582b3171d0abe1f28be68497181c1a7848d03c505160a28c2704962d84059819105520abc0d1424b855a0aa4125802d016632545804c278fe205160a28953192e2892557c0b3009a2aba5b7c44916de11e252dc031072e296a0a2cc270289325e1cb822515f9321e075802298eb09c413a81e49877276c6478c2a984f02cc61d4bed872e2bf20fac39703e905f60be808e976b188c5c042218442084c1584145828a25025c8c397153929d63f6861b176905160a28951079224d42b88a750a1625545c88b8094eb08940268397153a245c015814512a20f242b8833b18ea1884313861f0c0e18dc306834f091a2e4453a89549723187c11283970fda0cec1f38b91176b31e4493416d82da057253ac4d3094211c61af84f308e22efa3d2c39714e9054e63d861e823b04740a945898b1616220a2c04d01160d040a280b3005a2b54509414592820f941a08c87028a0e140fa44758246068a1a5c40d0695051611589550ae20cec1e689350a1630ac30f8c79124e11f41a08c8700620f940268387044a0dac04184a109660514613861b0f4a11d45df47cd85062fb22b8c571176a320c3e4c7c90f9a0dd444647c986f20dcc3e44c8387ca320a5dac57110e215842af8371009a0db41b9886c9587058c56148618a162b1a2b8c57110de0dc41bc83730f7e2ed44008afd044a21825dac04d01160d0456a802d0fd915c62b88bb5192e328a0b5c41f187e05aa654cc3f026d329e00983c502e22a3c0508090994b186c5724ca391d60dd45244c91992216042c38ab105b9328601b8c9f878a1dda64ec40d05b9325e1b88c9d016600b464b4c9d976a254a0b9c17317bd326e5df861e83d308540f44bb586e60de42b88bb511d132662298462976b2ed4059802d06e2325e0fa8c95873a024a647cc790c3d2ed61b9857112a12e460268031010608940268b91048a2a462588a90972305145d2861b172115c62b88c8f192a2ed223cc18b089211e21cdc44907362e8264ac3e506e201641b584ad078a04dc2c581831911324e229815a976b0f941b8805906d612cc33180e31769323e2b8837107ca07d44a94571991e0de41f2837100b20dac25984ad06d2198c1a0833b01162ed407188ed119e142c1e6842b158e188430f85f518f6110c46183c502e215c2648c3c502e232225dac651176a15aa647c37107ca07d402c836b09661284331833b12aa250449a850b079a00c4112808308fa05141f886270c3e18dc63d84f5124e08bc6474153861a054c0d141f5809a02cc01681f4991f186c5754c8d9912322e2c38b169913118422f841d162d30b62298c2c973f114c5cf4c87811601340188ad4815f08fc057830904c92e6e0ee8b9a96d300345b44c8584e209d40f346478182016432881970c8d320e2af856100b20dba640c0c1047e06640544c7f8abe0dba63ec3d30b9531166228b80919722f45d088ca98f70f2c63cc4490b5d03ee09382050001000e0948b79000603ea636c21b18d931de13b827302b931d61b983ee98e7180c0ae4bcf86e62f3a638c22100f92bee0b98afa982b039c0b6803b05060442563c47d18290fce1a68ac707e530b60458ae502de30b2637c0110042077a636c27f03c131ae2a8828896b72b3c5ad4c698ac2048c1584c678abe133a625c28303c118b61ec862c94230f145084a2d87aa28b207ec02701f911961ea8464896b0f8c25a4b95878a2e5243fc03d10fd18be1df862e93ab0f9c4ea4b0d87ce2c322e7c03d0b9d30fe1e28c3e880302fc200410985ce0422604c2e91895299e01c8c08851b0b2c14649198a9a2462255c4d90955053e533814e98cb))) (q (q (ReplayFast.packedGroup 6 0xcc5ca809506e60ddc5f1837706e60f145f68b4501221f143e18823001a114c547815d033a0b6c2978c9097db05c45d3882387a60cf41cd88c6812b2c8c0198823012a22ca5f1cba71171025614c8b23104602dc1e28033012a0f4c19e81710736230254dc1710129208e14c8b9916462a6c05b83c5104602524d2c48d040a30da411cb110c3e183463084a307a6142c313863714da188405b8171104629fc4db48238c0e0cf40148a4f069e26944118491089617d254dca9b17310b3e0248377059d2ee61b88c56976b10345334b99853202dc5ca813696470a64238c0b705670f142264299856600cc450891f004e012449e812905322dc44b0837508e212345f145c781da32ea238c29905662dc44b0803311420dd449e821f0066228448f8129004e012461b84a11646307a159c5c7053200cc15988910056087c1b98b110c42189c30f86070c6e0d3c2468471094230da238c60d0a160f4c19e84708567171c1b982b31621171e14c85c700662bf444e45c797320a641bb8afd0b8e246a5ccc29916e224e257ec21f0a3a2bf25b8c49b181d2bf624d838d09ad0a6614c894900660dcc44b891512662a6e02482ce94e314740a242cf859e2de24e4c04906e6188430f86230c0e18342de834f18c22ee403442cf8b7a2ed214cc94502370e3427480330836147422084390236051c14c82cf16bd23ce28e85ac8b8f01244b0850b16f22ea45b8438f960a1692079c3c501162ecc229817111e502f61c88b988153147407940878586081a019cc8b017a01341c78033010e2fb43fe40338152022c02685c7067e00cc56a45c7810e2172283c39b125502a628e80bd04520e5c0548084810f322c283808715362fb44a54087810e0dc41148afc810f171c1b88a710fce1fa405e89c90ad632640434a9b965a171c5f68a9b1916252254dcc2b017a01341148a9a9857009401889330a1630ac3108607192e0d3a5f6c22917d902a60548ba5047633023eec7dd0fb60ac2665c03118e533261eb839a998f0e5c26a49c992920dcc4a3423f84522722054c04d017a08fc054830904cd33161c98b988b8f0e5405e85c69987162c57d4aa98a5a2aa2660c22904c532fe6388b12997b010c5bc4cbb882a102a108c21b04220ac25a6c3bd08a62d324e3c3c9138d32e628f8bb6996f0f745594cb587221102659c3350b5932c6535860d193932be1ec8b54995b0e4420f8cab96663032654c38706d1328e034840d093932862468c16993b2fc42368a52993308ec11f8ba4992b123464a410f84ee043a64bc48d0452325628e8c1699170e5c5384c7384e209d40ef4c718abe13520a2c32b028901b61a7834d091a103401d8283030201b2620c51f15d30e0457447f187221fc261dc0c303d129d610b826283d30e4453a416584e20592001c129000207a400142f586560bd261bc51d099d309e54185aa9523015c5484c25891a30161c18c038a3a135a5fec32b04c12fee1618bfc97e7086431b86271621097e194825e97470f642d7458d8aa22e8a2c2c5850b1a2c5c29b841508562ccc205801306d12d560218b5497cf15741d54bdf99362c425eac00d18e52c2e28f8b0a968f034410e8b46979315742d54b8f839e04640e64aff8a3a0f8c2578b8f17922bfc10b4b8f8a3a2c025b2c56f0626166a1ccc39907dd164e1de859296c30e1c6124b0595e2152426b4b01895e135257fc2410b320eaa578c4d709aa120c24f4aeb8a3a2b8606b8b0a956310745584a9980b20da253ac51b07fd29b62ab855909e51fc628d84d68cb70ef432d47ef877a2c123f5c16f193107a610281e8839706045ef413d827a072a3e6c3970265199609d8a5a821b107c086464b82d2324a30ac383027231022c8c41f08bd0b8e18282e30c0515c609c841f0ae1148e01d8af089eb0f4463c410f84e2043a1b2c4470b5d0b4e229815e8503152424f427f8ace192c1b1424b84fe0b4a10cc3cd09e9079609d8c408397107c1b240fb888203ec26b4197865a05120b2c2c7056104fe2148438826700c453640f3891a135a03ec3d718f1005600a8aff00fa254a05dc40d149d01f600a8aff002a01f41b8837906e61fc43f6889912a2013405d83e506d619442598199032e0864099808480fb005403e83cb027e142c4aa8bc512a20f2c19d81650c0a1824306862301e6172a0b2c50b12aa2f144a883cb0fda1fc45278941081a12ac0b28927032605a45b2845f01da30da0b2c33b089231e430a85b90c22092a09fc13f12aa0a044a8805906760fbc31086270c3e181c31b8c7909ee293c49384a1081a13d41178522827f04fc5e28950827f00a419d83ef1832188430f8623040a31e430385bd1282249c527834f18c6064c0b2816916ca1034246812708be072c006801d1556079203ec015113204fc4aa850b002a22641e583ef0fda1fc419d861f18f2249c4a0816900f904fe05d804d0fda1fc4570813f128115c60ba810a85030a041f74523832605a459980b089ef0f9433244a78c0e183452785cb081a17c21e3c127070611020f0c33b0be905162c585ac827f00c409f8c7080fb00c405d804d0282072403e8199032e088200ac015028a32a4512416b883e1f320a2c953002b05142b88015079605ac1e381e113f20cec5c086210c0e289c2858c3b193a293a0f0c16b03c22834285803707de) (ReplayFast.packedGroup 6 0x174e1c18b008b9f022c13a8277068230d22e3c141087d16fe217843e8b2f05045a142ef80660052139c27304e20bba0abc27304ee059c0ab403d82d200f2169c27504e20b4a177c32905dd14b65f8846d07d9109e151842e884300a44e442d38936079a033c377104500be1bb8b78800b0014033802f09e50696044833f00722b52017c02f0fa6052c40b41498842299a087c27304ee0b4a017c149005e08641e281a51042043c2dc84270f7a031c225c02d0125109e10c804302522de45f0837118ae20fa087c219079e29ac0c6808914a62c84420810f0f790526017829f054609cc13b852d0fb5043e016826e805f0a7c1518149033e043c017414b806e112a087c1890a6a14ac1398271021e2e540c18c3f18622d4c177849f04ba052c0b1882482971e042708782821f0f1408780c7089a216a087c189079e165c3e080431642170c2e285bd021e052c0bf882902522ebc5f0837118ae21e20a5c7c10086062434b862c821f058c0a588290bea043c19d842710f1165e0c482730d6a1f04021862c805f00bc3fa458f8c3e304a017c29f054605240cf8189079e0fa4139858f005e036c3da86750ed22c840a58ac0805f058c01787d68b1f165c14f82a30292067c0c483e90ebe163c06d4597853e0a8c0a4819f03120fa414b81810fae163c06d87b5028e04a43ad458f89321f9a2c4c18d0fa5150e0d381568a5b114c0d3815e8a472e1c30f44f38fc213cc4ad81831095069601a817f034913de01c8ad6893308746654067800a019c24c808b07d209d413b87e1016e27b442b809510a20d0401184f3806e211224cc0670fc2019c00283e900b2214404a8857048602dc2898b63108911ee23d87c306ee220223dc3790ba5019e00283e9053e0a8c23d81a3093202dc5868651150213cc0c5884300ce2102279c65109ee00cc14b82a3028e1d6c09484f289330a7c15181a307d212644008067101a145c0a287f489330fa45658243093113de01987cf00ce1f1a279c83100ce20aa23dc005006609cc13b8b9f08a600f40af816102e2061c23d837100660fa43da83771002198c24cc003101911ee23e87d70f6a04a40db85e10c4a2e02137c27504ee0d045a7421982e200f2017c41f005d043e0bf8b58805f00bc09d810e827b150c2bf400590ca212423e87ed030600f441c800502c6209c20f8b58807b114c63b400590920a7c15188390346062c3bf4003807a11ec0018095027a257c2858ac70c3e18843218427167a0f0424684e70afa1fac4968bdd000904f6019889f0a162b1c31086070c3e0cec527807d128e10344968c1512b100f6001847b027a11f402c83e506fa0dac2508a990682022c01e8ad51906142c1e68c130c42189c3218637043213cc117858f1596048c25984ad007a142c2e78421167a10ac1d083a3091a125c25c84bd09ce14dc2be857b04c20474186816503460544088413d800611ec137803308fa0f3444e833b0f6a01641f28c8309ee0e0c2598a99085210b42158b6f027a224a137c00308f62184313863700b20f94641850b079a13dc1c184a109662a64279842d0b1e09bc3fd858884df142c313863700b213dc2508219045e2b2c1f28383153210b4310860719060cec1bc8029069e12340a9826f02de114c0ce8c77042e300a137c7db0706320c274826f124911ee04a896500062cdc23d414d8bbe06da002ca6900fa00140a6416d81ce0b5c0b6447b8006258419d805907ca320c27b838309662a641eb8429085a11ec24c892e88f7201c0c584490bea18d42cb847a89330f941c18a99085610b402c84f70966201c641813d827a32921a5c03f15ad046e2a885368007046c04a80030066227c01987b5190613a424c889680070d2c04a852312be142c1e6837900520fbc48e89470c42181c527834f081a1234001816300d725640b9892c8007142c1e683ef0c4616f4310806b0005148e29689450ff6148a2cbc58f0b131474613452d8a160f341bc802907de1884303834f091a14b40be89148a5b00a41bc850b079a0fbc31086070c4616f40948001040a30941a745239906148a1a5c949012a0d2c4b2452389d212661c1826f80b20f941b584ad096609bc54c43d38856171a1a5c38300b20f941b584ad09662a6464184e9100e09be216842b043e14745418c03093216ac5af85970a6d05f610f8c04812b025458a8067012a09bc0c0817d126509be49b8067812a2c54033419b891a0d2a033c09500ce066c01988968337066c019889a80db06040b5406780ce2c5404a406780da02540338957033625120b5c03b043e0a0c0b542118752118a0cdc18102fb0a0c01d841f043e05ae088801d04dd01b643e809480cf02540cd8067016e00d40be40678336025403383d3067a01b430285af08861622036ca4f081a072a033c09503362524014837500da182c2df802906ea0124033812702d5066e04a8b15012a04dc4a1837501e2066c108444b843e31ca108c02906ea0cf458886210fe61fdc494860714aa293c225834e833700a45728b9f03360c3413982db0a5a149c1088b9f04e6039c622841f0a46123465281d31655112e248848f089519161e2817117322eca14cc00d0c89025604a8b2317c60a625ccc00d17312f8e05b8b9513f52e66229864582ba2a3c1868644904701243198ba916f102565cc8299016e)) (q (ReplayFast.packedGroup 6 0x39c03c82630d5e1ab421a87950f3204e408081d3029a015c16d846d0f0906163c7878903e61e42081c6a50d5a1a642d7869c80f31d8413181c302060b640c28287078a01e422642d985960b623b1cb77050e041404b476181ce2e7c340c26305960cd43b042ad8a3a0ab218cc1d303c50ab616583190ec631ac2a8828b0ece0ab4080868102c2098c6288c31166619245e683350efa2e6c03a839107060f4402f477d873e0ebc22e476784e20b2c18c876318d612542a88b1705160404131816118a210d422f840b18511d962108b8086330584628821f0632117a3b1cc6705960584628827108be15346248b2b03a62a0a3b0c397028d1a061da83a502c2314422e426384c631441d28681076a11723a7c7610eca1d8c3b385af83da16ba333c09511a9197649f8095127517462af84d284c7147413185510a4a09c426b8323042d098e165828b02720b2c14485d1043e13541e182628ba30b2c144821f18a22b342e88cab0516095461880db18a22b343248b3318e20b2c1458101051209c426b84d5092a2c5c22e839f0312047402c83f90a0a2c4a2e8c2cb02760a2a231cc4f0cba021a16dc30905b50fe62ae830b02c90f0e183855f03fe05921bfc74f0ea22e6a16dc543033d0b660e18103028d0556145852901dd04760fd811c81cf0b2c18280e706fe0a2208ec2010299039e18282d905960f0c07382db1552055400b811c83e7021c29c83f882ab0b64165830505b60f0c07385270516180c0aa81f318a205341cf84628b5f14f45fd43f98cba158a1e8c7e5000620421e1c37f1599039e1e1830501ce2cfc54540e787520ebc07343c7878e0f443c984770f350f46237846d0f2d0f1e3bf877d08d61e1a1e1c2cb060a0a2c1bfc52705b507de523850b1489047618281f3037a069c08e833700ae00cc011803b028d07ce0e98a8c83132e6c635414d820a317a05cc1f703e501fe1b88bb4800f25340038a0506fe2d5a003c37f000e28ec03f8a3d01721e8c4a6819113c62a044de813707920cf41cd40b9929a0dfc03f8a3d017223941e8833d150206444de839b13c502e605c800780fe0f0455f814d0712001a0a6cc57129901fe03f8a3b08360dec533894c80ff0534472838500fd05361bf83f9104a0dfc1fc813706f2253454089bd025200a43f5407f86fe0fe409b8053157226f423e894d005a06442e8807f13c6264409381630312199c0a6414982920f0c1c48c5a86ff25341e38a3b0072209c1e38a3b129a315c1ad894d06fe0f14003837f026e253406280b3140a205c4c843c7929a0f1c0598991018a28141bf81370b5e28f43bbc373104116be4a683c7018a0dfc09b8a0508fa00b41e5833b078a08ac5208c130c3e31e43bb43c786fe04dc1e5894d11ca1e8c1bc8029147a20a450280b5132216bc16e89e3031e0f1c5aa45af90522814472894d016a2644021837f026e0f2c19d840d149e18143048a6b0c46026c5fa84690b5d20a61bf894d035609cc070437f929a03340648a0511ca1d7c05cca3b06fe02e2073c3a101cd209e56b8a3c8eef1ddc4f147fb87522aca1bfc3750eb628f205ec18d195d02e64a683bf005202e451e8391157a29041bf80bd13210dfe1e88b8b031a17145aa8611024e04a463e87fb137902e64a68029017226441ec818d16aa049c09489bd083e0dfc22040b981720fe23d1c8e5129a04dc1ba802900920cf43d1852d104b00544c847a3869a103416e89e3002a18b44c847a1991e2e023c1c049025211f43c1411380960f54089452d879e18143048a6b0c1a188c2968a5283e707cc0114485890a008a3cfc0b714fd19be23888dc8c930e8c5dd43dd86820f722bbc2350f461e7c27587a087bb0f741dc450d89de0d8c28686490cdd039e54582db01ce115c2bb482394a62eac4e3463b816618ea288c51115d1163e5df858e9043012c291453180921e0a042c085010201445d24247848e297a297c1ed040d0c762978531085e0aac25b431985923122147c31d051e0c6240bc04b16fa29ac30f83711701148e2918b808f8f2df45d58ac68bab062c2ea41958c16065231dc5cf1425085610a8a9089eb0cf427a4625990618922e8c5cf0c7509ce05c87c682ef05dc139445581ce17421e9c45507a516460ba8590901b00246534577811a15da0eacc7503a91fee2148c428fef1f6c09b41938326030432847f38b86183c64e47ef879e010c5d88bf48fd70f3c0c68b548227141427f822f0942044a3edc0cf03d117565d0847d02c604a42ea47cf86662d9a099c05302651f1e05b80148f870fbc5d48b7a8f830cd447940af93da01541218513015e29d23dec38315fd1e0e1e4837717850a161ba82848ed312bc3b48b388f030f7c559476984a613521c0c381157902f605c80bc8ebf0e2462b40eb80b603ac1b48123151d1d6e1ee83810fdd1ad655d8bf08d2f18345f8467592be012c4854663830e2e5a192c325039d02fe05f8cc482db115c0b6464781660642321ca9302ea043460485908c6b058409485008bd703041218b4084d7005406e420b84d617ac105431194fa0c4405542218062078c16482211652321a312c3e50c8d182e0658b94823f102408f80ee832b05c422983c515ba032c230819517a9179e0218c528bc3001444245df8bce31821b5c05907ca0daa086c1750272043207dc38301f5) (ReplayFast.packedGroup 6 0x2b0a09dc0c314f10476080805f100e03f607783fe80bf1e7c27b81a505420a8c02f80c714fd01fe5d7807f01f904060028a8901a7001417887f48177012c051c33d0c5901ce0b08aec807f2164069807310320054433803f05a501ce42c815b01760a84151813b0132017c069886f0f7e21ac1bb804901461ec4077826904ea09dc08e810110ce00a43f681570a1621d4142860500e504061698858817704ec3df80d310de216405d83790696219a05dc7ed068204ec3df80a301a621bc002885901de0a8414f8089006e2b542e78041103209240ab850b10ea12bc28183b30202170c303834b135a02ec433410181a621bc1e7813b0f7e0404002415781a621bc40c83cf02761efc00283ef0c3e29ac080cae3013620e40c38156814704ec3df80d310de216407782a1053e028c43583e507c6206443a824d0086142c080876d0ff203741b8837915ce219a051c7bf075a0e9c069886f10b203bc1bb8165002a0f9c4338875007e142c56a80a3071a1dc20b2c35b075a0e9c42c82a10546017c56a815b806e1fb209dc859044a332a069c85901de14d429982a1053e0a8c09d87bf0062034c424867304de056c1f083df034e206443a859b049a12dc0c6857682b7056c1de80ef07f5056e09d87bf01921fb2069c13b0f7e034c0778b0e827b03bc574413b8fda0efc09e838110b204ec0308037027a0efc43382a104ea0a8c13b839114ee09cc02f811d10b204ec433886b06ea0f7c01b802901de0a8414f827504e2206412483d50a061284605860f0c0e0d3c24681e6827b216401b808900c204ec43382a1053e0a8c09e886b06ea056c126810100be2b541c886dc82b72bbc42c413d90ea0efc42c8037011204ec433833b0a6a14cc1a085cf15aa2064080804107b613741ee84430bea2d2a09dc38b10b103be28e88590fda00dc07784c718e5041e1f2805917f212fc1b7410190ea08d440c40ef806e3212076c3791835029e5ce86570c3204f2042c5f700120df45a883a309b60d541ab8405165d01be1bc802900860f3c27083ef0ff2047c0378c1a80e70ddc02183cf069e13841f787f9023e3064037c61f03da0b0453582070136179402bc301022a17ca028c379023d004e009805705ce0ba4165845f020e0402009c14100ae0b9c0288013074a0ed44784051873e0ebc478401380260b2c02b813b050601cc0ee81d903120c7c19582e705c20ba401181d903b61544138849b092a1f341cb805100de31c4073808508020bbc4a7408581da14dc22b815a80df12e428d816501c61ff2028c3c309aa146c06f80a508be105464980ee80270b2c02b813b050601cc0ee81db03120c7c17382e105d209c4009805100de013459483f9014e150c2b08085078d0626081805682b7069c0ad408588be10dc040808500a206220e1c39f08c104160ee81d90aa209c45cd811d020a06f209dc073059604ec553416584e205945948202837b15ec57a41898fba1f940b187d8830b0cfc24f415d8a7a158a0aac3cf06f22d520a6c309034d038e07182ef01bd047e1e787c2823b0edc6104105876a0ebc0114103805a2faa039c05705ce0ba4165845f020e01cc080c32d028d01ce02b82e705d2117c146803100e6084c18c407380ae0cb402b82e705d2117c1468031020e105421b8101076a0ebc229845101de01cc081410180ae0b9c174845f0596041c21b8415083610cc1fc828d05c209c4230839d074a0e7c1d183bd0af604040ae815b002600745b48309034e0da4190822105a2298400a88871106213423e8774820300c402b80ef0202040e2e881d482030e7c1d28073806201cc5b940e7823e03bc203843881731a84351802281430b0c297408b826e23bc1bb8a4c80f30e74108405780ae001a03ac07709a5015e045876102020e7c1d282cb00ae062403a8079050e041408e80b9186d01e603a808b0ec2040402b839f074a074c19a80a080eb098c21a80e700f21d840808075014e0ab434c40a18596053401182870062051a03ac08b0ec2015c1ce807514fa02c40e380a080eb022c1cf83a505961d8408080570312095c12883c3099d015e131843500f21d84156807500ae0fe41e381bd01430c240d1407581160e8c1ce8075060e095c0fe8155179a093a03ac07900ea040c1568c510e9d01d6131843501ce01e43b081010142029c03a81c718a20ab408181d70596051c1c1805f03d6070c1e3859f030a14f45fd878d0f1611b43bd40a1855a01e4131843500ae028434c41d782060b2c1388c6b051214945418201186d055618381fd02c9040e03c8c51043e302422f4101859604040aa40a7837a0b6a045c51d011630242d282cb051214941388a830646149c6358217186e12c42cd408b80f20ab462882d90116087c2d7408b82061a0409c80e7020201e416d808b014e0b2c138814d0312075c0e98a830a3a319a081c0a70d02098c21a82d9020201e41568c51043e16bc3388103029a074c34c467184aa095c1e184cf0ce22e6a053c21f0d0204e41318435020201e415680e70d3607f41fc83c7014e0b6a34dcc51055a01e40738681027604e4131843502021d8c3a7869b01420b6a34dc39101b6015c34cc3f9078d16be34d86a70b5e14f41e18bfb03de1aaa2d7c69f0d3616bc35342d98d0201e41568263086a1e643ca81c307f211ac3ce41c3855a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2426386d703de08341bc847e80af1c4c02b870301ea1c6c15f82710172313414740b98e061c6c15f80210022005c00f81b3036202e435d83150ace19842da835d0df615d411042718b521c7c38980ef068a0d0c20085610b061474003422d86860d0411340f580ae16ac07a80570b5903d606180570e061c6c5e4834506860a1c2c1854d0dd6102c5ce86610b6a18c202bc4070b3e101c2d1822d080e07cc1cf80210022005c1d3801f07ee1c6c0f6805704e20a5c14f86eb038e0cdc15c8691035606fc0e286bb0172045407a41ed83e60e7c00882eb065a028604b80e280af101c38f87130e320e9c1cf83f7045a07cc1a280110686005c02b82e303da31c42c18015049e0284041833301c10b8e1a2834109d213ac52e871683db0b341d8834506860e9c0508583179a21da050c30703e60cdc0df846f0d75015e203871f0e320e9c1cf83f70aae08b41d88345067e0d0c36e850509de21dc4398583002a266402b8205035e1334246854902ae127c11288ec80af1c6c0f983410da232fc0f682c305360a9419b81c7014206fc34885e500ae1aea116c40703e6095436e82e3045a1bea203c71d080e16842718718881719a437d44078e261c7c200871f0e2611bc0eb86ba880311ac38843db8e4a1c6c1a4874283e707cc2c3858b067e0f6c061887885fb1bdc23586ec85ef0bf417b870087f70d140c243f98d8611dc39443db8042007c00880170cfe07cc14383da87bb19842b343c38a960a1a07cc0f90d510d9e1e183670ea90f0e27784f10e8d0ede39887390dde14ec1db43a586ea0f0a0f9c68b074a19e434482c303e6159a1edc68d08de19dc23581d70cf90e2600a899883e71954336838903e50f5e00a894e878f142c4aa43c386e623aa1d6c53f076d0e961d683a50d150b661a2833f05b1046e1a2834304e2046a1ddc01503ed06be1a28341035d0ede15c899e858b1d642358738857b0b1415e870a876b0cfc1a0899b06e6267218dc2bf063617f432c85550a7214ec3a241d786860d040eb43b3867e0d045128a2306e628821d6c4c70d16139434142a18542138c2708744874b138c3434389868a0d0414981ed03de0e2433d86850d1a2974274854087130d141a081ed03de19ec27e8684870304640a6436988da1cba1b3c4ed0e990d9627586e086bb0bdc18b4303860614320dec30b03790d5e0bd88f086970aec2974325806619ba122c49516d5085612282148643144c3b4431987423232001c1ab00050c161eb8364843308646484301867a295201ec03d16610bc600a80e085d30ba439042a9831e01ba0dec3b1075e0aa418281bc85d30d2439842df8e820d2439140f98dde03e439042db86ba1d1a16cc551093d0b4e10f8c6e85970e7c0088096855b281c4f28163137d0a461cf801105210a863a084e50ea50a4604b81c50125083e1a2834109f22972104c20f0522082214cc011002e2a92143c55d0ade2bd20fcc11d0bc106b60d686c1036a1ae20d7c1f9096d06b60d781ad0e0d09de02b85e5040d09d60298ca884df11f4134cc13013f027c30f426380120034215840b07520da212bc3450909094608e84f2849f0c1c12a81c7838e2bca126c2e70c9908860a882de84270be418b421183de0832105cb190161080e2a3820a82df05bc5a641fd8ac210fa0e5c41f0395075e091842e83ab2d6c5de832483a715842af8366834b2bb42278451165e303a0aac4a1055d052658b841715f2271203fc07f03aa27ea03fc7f700fe27740e9898902aa031c46e81a5136a2374021814903ae28a203fc1d31312077409b8155018e01fc46e41dd82e2114c1e280cf05322eca0ebc3790a4505560e9898903aa27ec54089b503ae27740c88171176623745a2800d004a04a40aa8a2883af2a044da81d3131207544fd83cf03ae28a40ecc33b0735075e0ea89fb034a2afc46e41a583a606944c441d583a626245448b251452237419d8043032a18b44ee41d3816e074c5ab89fa83a730ec09b80330cde02dc0d581d313ba20340798c5d07ca28bc04a8a2a83a702dc54085d5136901fe03f8a29186226d40948027034a27740b88c9f0c5e003409b8155951e061c0aa41a582c6044203fcc31136a00e43cf8c9f131201fc4ee418982de114c5728455034d05de15d8316829f063c5718449029d05965628ae2822330cc57140e981d200ec0c0828308320442037c06f13a5056e18881a282af00a45a48bca829703640f4412f87761e02037c9d1124601bc45f80c7056501be491806f174e275a037c06f13a102be1f380ae80df248c037847112e901be09789d9029620cc41a806e82970f3c021837900520cec1a786050c1229ac311809b17de11a45d1412f93a230444914091806e024207ac0f5025e16cc5ce4125824a2f6209ec0b7089904ee1148b6081fb0dd460540c381a600fc06180cf01f9030e069813d023a00fc3f081010f6a09c440080c30fa616243f385dd091a2ffa061c0d3007e030c06980fd872203f4069411d81a600fc0778ae0821f0f6c30e40d381a6201c0698863029600fa069c005007e034c0a5817710b504060808b2d007d040601f800502021264431410181de2eda02fc10100be201c1c4810100be201c1dd80ef05420a7c14b82a302761f4c56887d7023a035406b87b50fc2069c5c58589021e170c3ee85d70892) (ReplayFast.packedGroup 6 0x7cc06d80c50022032c05a801f0efa15c403a801b068210c420683710b0203e40818105069a21b4296881a820b0d04446881f069a198c1074103805200ac3dd40f9868a2ac410c82a3053e06a410740db80ae07cc06d833504d5036e03a85ab014b07cc28e826a81430e5c06d407580ea16742cf8be480eb030c1434063868a0cfc1404057872e006e0f9839f0022005c03a80630a3a006c263851b014a015c04180f91232028207cc06300ea131c14c405780c601d428e801b068a152428d80ef00ae0d0c1a081da814b018c03a851d003615242638c6f07f5006e1cf83a7156601d400d817700220ebc1cf8345067e00840ef80f9093d006e0bb8075014a015c0f980110036005c00f834105b2067c08287c901060a6454e80e3020616320cfc07505b2154403180ef014a07cc00b85a9037a0b8416381c7066e296c0cf417780c6131c03a4063814a16941d881eb00ea15240f68c6f09aa018c0d880a5002e0e9c1a082110a0a06cc1458b9102ed08461cf83a7156600540ff8249060e16aa0f6c1eb067e2c120f5c1eb00ea02941a2833f050216920f5c063014a08940bbc5ab03e60e7c1d383f7002a09ac14880e0810f0a7c0de4063818601d4052834506860d04109821103da154463884d50a6e15a403185a704c215cc52e84e903d60b0c1ee85b50bda021c110829302ee1c3a110c2c3010e0a4c13f41eb8eb21c2c17b8363159205da031c075042207b42a880c3068a0d0c052821318e214dc2b482d909aa015c0f983b10022005c1d3801f0682095428284b7055607ac009808308c60dfc3ac86e50d2a13bc181806306e623f2108c0a500ea084c0618057068a0d0c10886d70db61b542a88c7109aa14dc11084e30db108862b486d503e615cc366822104aa1b4c36583eb0605088617f8345068209843678a5d057e13a42fc8316842707cc1a2833f04b2169c2a4821f093d084619f80210022077c58281b483db029419f8021002208140ef838e836302940d885a48237046c3ab41b58db2138c36a41b1814a16ac1cf83a706560fdc0f6407580ea146c1d38075073e0fda03ac22d014a015c1a28343068206c42a58075036a16ac07781db8f9230a203ac1db00ea07ca101c54b068a0d0c61441db845a06c42a58345068630a40f980ef09ae01dc1518343068216fa03ac55f00ea07f20dac0a5036207cc1d883a70b46135c07b825903b506c6052822d03e60d141a085a50b5209742878015042206c403081b5086601dc2698381096e0aac0f580130426088410183f884431bbc23786b28407080c369846f0d61080e15b820284271d6430086f6841f083c39e83690d91083e10786c108d61af2107c46f08ee1c9a0dac0a50b5208440da80a50b5207cc2d2825d0422083c18f8006842307cc1d7839f0cd5083e05285a903e6169412e82cd075e038c19b81830385076e00a8ab70a0906d600880170106300c0d8c2f103e5067e148826a82a3158421c40f789ae06bc26640a582a2029407b82a082a303dc052855d00ae0e7c1a28343074e0fdc0a883c30b060b7c17483eb026d05461d380a5073e0fdc07b8057067e0d0c1a082a309ae10bc0a880050b8e11ea0a8c05703e60d0444583750f9601dc21f40f781ee030c106411b89c61d4207bc0f7023618043ab411b814a046c27187368237029408d87510c0203da08dc0a5074e0e7c1fb805707d604dc2d6832b065a07cc0088beb01c503de052815101ee138c37840f7874e02941cf81b107ee15740f980110236165407b82c70aa20d0414481db033e32fc18e82ab002610fa0d9c29b059232fa0d8c0a50b590546052855d068a0d043ab86f5023605443868595057e067c27e81af0dce1b64109865f189d067e2a88345030a076c26a4151814a1d4c02b81f3073e00441d3873b07ee0fac09b80f786560cb417380a0814b168405240f5875e070a052c0ef075e0e7c1a28343014a1c2c07a820d0e1a14e42b186570c3203dc54f80f98a9e116a07bc70d0a7215fc37c40f5814a015c38483490e0a03bc1e184e50e1902e60eb843e814b015c1a28343017206ac2ce80f50e721cec15f8539014a1cc42aa83490cc21c842da835d0dfa2a7c2a986010ddd029639c859d0e7614e415f80ef0aba07cc0d985550e42195c33085ef0b6a0d7437e8575061e046c377827d01ee0c5c10980f90d260bec36f86c1014a054462340f5817206ac2ae81f3068a06c40da80f50d8e1a5418a81190a3a146c00a80e30432067a07ac0b9036a06c40d582bf0ace19842da822d01ea083c18a851d0a3600540d38119087d083e15f835d0d6e143c5ae40f583ae10cc34740b981de015c05c8739057e03d40d987210a7a155433085b5051d08362a4828683671ce415f834506860f0c2a7873b153e14e437e85550cbe0d7207ac739057e03bc39883490a761c841e1831b0aaa0a4c17d82f90caa1b0436f863d03ae083c3938a950e6502e62ce80b905760afc15e82b50dae1d5c34a86f301ea1bfc2b6828f0bf618645318725051a076c272874281eb15741a283430aea2a7c08d855307b502e614780570bfa18fc32c85e90ace02e402b8743068a0d0407a8749098213f436b834b0dc903d60d98375095203d20d9c21101eb1b5c0f9825b0a36005427d86e503e212041d28225076502e62fe86590ace17fc31c85e90972)) (q (ReplayFast.packedGroup 6 0x10845fa80a1120614b41a7848d099e1284630860f0c2617d42e4846914a5028628984ab043e085412183e70aca09843f2800506460cc4541820b18d20464558843c813724cc011c091004600dc64f806f078a113405b8c3f0042012419e862d1301008e048802100920ddc00289fd0052026c2858a03004625f419e852d069a103431682dd00dd008e423802281370f2401483770bbe306463284a11349024649a8091174e281a048c9f9006e0f1403083e9002a0bc44bf8a8101222ecc4d5808780de0584088406386ee018c319407b805224e2010c9ff004224ea00dc441003610fa010cb71142e00a41bc8a0910a6213c03d8a1f16220084031898480f72dc450b8a09006e0cec42a8005004626140218075993e18b4037406380860f3c30f862314d616f404e809b17962dec1198231022a2c9a011c0b7015d008627483e90cba0fa404a80b7056627fa00fc0330cce236200dc54f0c9d005e1d28a4906f223a2009c01103f608040114011802e004c26580210022007c05c401780ea004c00b84c909861d1c270873e802f01d4009801b03e60ec41cf833f004200441d380db0976021c3a384e30e96083403184ff03be01ec00b80a504aa0282052c0db00ea004c25d874709c602943a5401787620e9c27f801b067e005c52840db8022008405c40c58086148a052c087041a16aa050cab303ed01d60098021002201d405280a1054102e60f1801b067e28a4008801b067e2fac4a240a580ea128405284cf017200840088c8503ce087c03d80068173006c1a2833f06862174514885f0b05029603a801300420044050c4cb0a3a078c00d833f144101d6050807480f7006c1cf8345067e00441a1858305da025c3fe407580f60814043801f0942006c1d88345067e0d0c1d387510236083427f80750eb1028603d81ef08c5021e1a2833f002214ac639849e80f7007c00984c9036a1284009801b07620d1419f801106860e9c2628063099231cc36a820d09fe1b6c03ac4eb1112160c528401f898a004e009851d0026006c28d807b07d2021c00980750a3a007a03ac0a100e9021e009834100360cfc28e8a43002601d428d801b010e0cfc28e8a4500261424563861f14d62e0c05c80130a122b1c30f80ef00360e7c1a2833f06720d0c05287fd0b062bec63d892a81730ebc1cf80a5014f060c47840a5803607cc19f895701660ed2043c0130a3601d404380a188fa1c4a043c0870025022e1bb8a96810f147400d807b867e291203ac07500f6004c07783430682021c2b0842f026a022c1018440811715841d7839f06ae004c0778345191205e400d833f12ad021e00980ef03e60e7c1a2820f0aba167421f81c1191101ee0f981bb017101d619f801b00261474503401f80360cfc1a088e7148a0ddc521401786ce1b8c1b383650dd1004e11680130e32005c2a5854f0e3a137c38a4017803e01d403d801715e9007e1cf83a707ed005e20f858100261c741d781c3068a0d0c38d85ad0b4a093454f86eb014e1bea009c41d0682006c19f8087073e0e9c5598a57110201ec57a80a1002610fc19f801b0682285c0f983af0686005c1d3801f03ae10bc14e82a708fa1a4c36081ad031a062c4d089f10162057c16b8255066d004e19f808700360d040508a17110201ec57a839f074e2acc52b81f30026022c0d78a5908fa1cdc39984ed1486094c36f40a180360d0419f8087110201ec10180a4810f0e7c1d3808707ee006c19f80a10026178414c80f88027135c2a7834100f60d14010801115ea022c65f82ab054a2d7c00981df030902861cf83a7010e0fdc0f9807701f210cc03d8345014203dc558808b83e60d141a183a70b2a022c06240a180360d1419f854f093e12f457a821f0142036c0fb408b8aca160c12785aa810f10741cf83a707ee03d407c843f00f62bd42c0807b073e0e9c1fb80f915ea0d042d680f1010e0c7404584d481f3006c19f834108f62212045c1f304b2006c19f8017074e0d040eb8b07011602c419680e081eb0d1419f801717a2296c20e849f00f60d0c1a080f701e210bc151820281e30d0c1a080c5084e2bd206dc3b1074e165425e84fe818b165458140a583e603d40e285ac81430b6c395407b867e006c2ae85a50b1621ea03ac01b067e07e200dc01b00e9015e1e4842107d9014601480508037015c00d81f307ea0e5c052851d00f60ebc1cf817908c101d602b85ad00ea028400d81f30b420974218807b037e083a050c057054201d400d80a10212153c1a280210022061426481de81430ebc02b81c280f707cc1cf83a71566040a03ac057075e0e7c22d405780ae0e4400d405780ea01ec2d580c500ae02940bc80da80f701ec2d180a080f703140f981c5003601ec12c82f0814303140f981c50036040c0f98075018a07141a2833f014209cc0788549093e31bc6188aaa81e30ec41d381f304aa14141a28343068230dc25b82ab085e053410740a1874e01d40f98255066203140e28017014200cc05881d701f210f408281191232051c16980f100c60edc1d682fc820b0b1439640f988b20312050c1f3018a0714050801a818b01d400d837103e60ec41d38341018a03e42d580c3020a0b2c12a832b0a0a160409b858715ea0f443ea880510421f92082c0c5003607cc081c39705e103e6062805701b707cc28e82f0818b) (ReplayFast.packedGroup 6 0x1d60178121023a241c03a894e81170fa41ad808a82430fa400a802f129e04765b88020823301f444940f7914600cc48840b98d6a294a039cabf129d008605c802f0242252c2898073035a0ddc014812d120a14b41a7848d149e10343f4835b004204741e4833d014624940b4845302b20cd42d5814d0b32085c3f98c370bea03dc2348118824300bc0968905035a0484039c02f035e252c017835b004202e408e87e9025624144a281ad0fd221f46078c59122a125c249892501ca2c5c0398164835f00bc0d6837706b6008419e894518b2047e08f8924825b02e428e80b906b6008408e8335179204ac09641ad86b6008405c802f165a225a0cac12b111d057e2898243012204aa096c0c1066a16ac5af831304c903de25084b106be2ef42f840b9805e2502052cb1701ca2bb40b080b8805f30c41e280f7025a065401b813d089a2ddc64f80c702c200bc1bb8373014a231c0af88b8832b0d6c0ca835b02f200820cac02101ee0f140c2812d07d206540178377154103de09680f706e60d6c1bb88e7164a066c010419f843227920a4c17912b504b65dc80f6821300b464f40f7805e05c422983c508c2162c6118a3e8177031c226403f987a10fa017cc3106b60f14017803f01ee00dc05d801f0212113409e80c712d60b3c4524109805e00fc07b8037017600141ad801f18620fa44d38979002a279408489eb0a16019c55f88c282130fa400a89e5107a00dc1e2808907ce1094255849b02920d6205dcadd15be25e201fc04b06b603dc01b819f005e20dc0d680f7107630c44d38027021227ac1ad84ab007e007c09680ba807f00bc41e803f078a05e405041ad81ee00dc025835b035a067e56e819e835b00bc461804b06b62c940cfc523003d03de07b835b02ee008207bc02f13b502ee5d389e4805f00bc0cf80f70176176c6188c3f078a04f44b8419f805e03dc0cdcc3f000d03de0d580f6805f0d6c00f802f02ef0f142bc402f974e02ec1ad801f164a05dc22483e9067a00bc5ef8388805f0cf44c98a47193600ba0c8c4d9156105de05d835b003e05e41288007187e05dc4348993016a27541f38b1b03a9057e07280b882a70c94455411f82a62c4205cc04b0171028e02480a281ef0d6c07b4023805201241bb83c907de1fe4011861f1962208a052c37306ee22b2017c3e9002a0eec31988e6804b087c0524021803e03dc0178021004903e65788529083a089a012c9450782106c55f838d10fe0d54012847d01f1008623e837309d200844e386230b7a187c30686210c0e0fa41778111112d00be07b801f023e00bc285894507822afc43f889700ce2452017c3c912c60f0420d8abf071a21fc451892106ee012401785b90c1a04fe09f85ca823f1ddc1f4894b02d6241207bc11f01ee057c00f4185818e2fda0afc04b0132057c1f48ba708fa0634291837715422884063819103421daa07bc01f02be00145d3898b10be0f9c23e8c31136e07d446f802701ed057e1b9882118620dcc274847d1702188430f86230bae181c30685bd02ee04440c2802d0066031c5d9815e830b229c4598c5d17422034460417787d200544c3415f87920cf43d0897682430f2428583731622189c31b8a6d005209b4084411f823e007c090815f009604d2090c01f02be0f2419e83e9174e262c0bb88df155e191c090839b136d05de2858067186226da0afcba71469047e00f8777023d04b6015804b06e62de409485b91962300208fc37307d2047c58886210bae04b4618816b12da229c0168c9f02bd04b61b98b110c4616f430f860d0c42181c28583c9009200a463085cb16f2318c0348a4f18ca1294096840309220744209411f868e0fa44c7811f04e6238c54080290f0626ea053c3c5014d05ae04a801482bf2e844bb414d86e60f244e385310c42187c09384a6826b142c3e34125931600cc510412192ee0bbc4ef411f946a0bbc4c7411b8ab2156c1af41199576294a05ec129017904461b98049005214c4630806907e60d3a084c04b1622142c30f87f914d6008c5294105801a2e32081c029188903e644b891501ef04a429840219042241200fc021003e24ea008c011024103d6008812481e3004461640ef80222b5206dc01107710086010801f112a2afc06d40ad80960f242e1860f0c4202b206dc01f07d22ab449c8021112a24d406d89330a2608741778903072e331c60b84a1091a11943078607069e00ac0f2891281b724e449f83e905de024c48140af809a199200fc01f015e2e541e2844d00fd02be1e2801f089602ba05ccac5166902be01088ce803f008400f80c7015e02ce61f88cc815f007c063802111a10296625819b02d501d61b98092803f282400f897f07d2038401680748143322418c85811562117204dca6b0c1a294c2398bf080eb012c19e8074812729bc5d58b10803f00841f48093003e02dc62e80091871024e04d8abf0126026c5a280210306234204dc3e9002a024c01088d3078a2fdc0c18a0e8127008405988ce80c729ac306806314a502462af8be680f7317400483e7016e144c057809307462f32031c46d0b950086010806315fa0242031c933174e0082011c5df03e20ddc60c811f058209da010c0231272008c03d809100420fa404d809512061f8c3ef850b00c5026e011809b0122087c03d802107920ddc19e893f0a26))) (q (q (ReplayFast.packedGroup 6 0xa40218b8b1502170c2e289c30bae16f40948cbd174201941b889e9040a05c410c8111022501c650580711386291400a899707b20cec1cd810913d101c61c281e4802f005c0578017003e11f40028a43132a06343f788e9000e30fc0c18070802f282c5228015132e06345248a530b8a16f406288eb01c2005c5408cbd138503165228015132e2924025833b005a18b464f89e8815f00540564089816a19443e78ace80e729ac3068a5315a628b201fc0d312a604ac49a8073113202244a78005007e2542044c01506f203144834073800a25440448073126a11f400a80ae828301642ec83ba826b028c1c18a0d0a161dc2099c0430269046e285811a825b00144a8412b832e001a090c0d3007d022611583c681070384041406d88a60f1404483e501b6086416e848700d904761f38059095e2b2c1b783ab062a11d208dc7350b1d045e22980a681db00a40764071872e01c407c4113870613545828c71095a3222077c0051219020e1e28a9a80ef0e5c112849509ad01c61e2802d01120e5c5fb807700e207f45e8808301de022c050825709121332088c49516d9020e2208083087d040e2d6830b0b49020e202808281eb00144af403f86fa0f0401f40f183421e9a045c01d0115028e1c180a281d30e1c09940a3895e174c2668205091a028a02ec0a70752017206fc02d0c7501761c181d304ea307421584b3095a160c2d6831f064e017201fcc0f08362b5c2498497007e0544131853681bb00a41bc8c6481730e0c5fc40af81be1de2056c0051485005e00b8a4481570de4081408b801a022a01fc451007d028e1bc81568137156c08b409587060c82008c0110351024e00f8a1c81171024041c0f5085d014e0298385154501d60278983031625ea02ec05300ea0e1402e89ef056101d62b08c7e80db01641b5843106dd016e2ec805b042e174a033c15b0155018e2468350809f0634154404d881e10442e6402f872e0792012c5c314a5008e3e3801e8043004c25b400580422dc40028025009604d40114005805e00144b180230eee009201fc58108b5009608e802f007e0134012888e809b00fc017833d0046242c1b98b810c3e0014488807d1202142c31185bd0c42181c0108c6300ce293c09388ff081a2e4a012c03f005e0014488804f067a008c48583731702187c03e8901170a009447f403f800a008c0d5802f07d201344b18095007d01360028023035600bc1f4837302d60054031847d01462e02012c02f000a24441b9850b0105001608e802303560014010802f07920cf41ad802506e6022c026890b0cea1f1c284894f028a255a026c22500621ff410a804d015e1e9448d8247033a141a012c0231042008c0d58005004200bc1e4804f004a242c3fe83e7006612ac5c0889d0c3e188c024860d09ea16f4605892b16f2128448d8adb00ea0e8c07840258042013c01285090956026c0498021004600bc20f806d0eca226a051c6210c3e188c303860d0b7a0442049c02303560014010802f07d20bbc3ea80930145026e010821f0136008410f8023005e0f2419e87650f6e1ecc448847d170200ac3108c450c0e015c2fa8491091e0d3422285b70bca1954104815d0f5d026e011802f07d20bbc47f802b19423112012c021009e00bc1e483ef0c42181c28984210136009444d802f07d2028a04dc021043e144c011847d0135028e177890881370f241f7861f0c1a046c31185bd0c42181c2748023005e0fa419e811101360bbc1cb87d111fe1eac02b85f500562f4c1048445188a10442f2848f0b6d026e1f7862111221ecc0158bd300ae3114208840f091e16dc2f282090f59024e0c080e90506160c17a402583020092041c02f004600ac010821f0792019c6328c95111d01d60748c1502da108a031c09501ed015e22385f48047018c1bb83c9067a01d41ad801f00ae09440108023005e145c0418197121101d605680750be9020e0608b1b15ee145c19a8bc90bd6086c5674063805e00841ad801f00ae018c1b88b1d168e022a03ac08317de026c30f406380ea018c08e80ad005e0f2419e889d0bea020c5f788230c3e11cc34b408388d2119c05c406386b6007c02b8b2d00ae0944011835b003e00bc031407586b6007c596805680c71ee40ca4057805e0d6c00f811d129e0dcc03a8099004600841e483e90a5a020c284803d1132037452780a300ae10344938063171205a42dc839d0746117c6318113024e167c0e7408386e602b41e4833d179e187c535860d14a62fc423985f480eb0474027c02f07d200fe1eb8906807b00c41128141072e020c0278397028200fc2cb40238042024c10f802f00ea203c405835b003e2dc45968963114600f448880230a120cd42d58cb316ca098201ec02f165a228c010821f018200f430f86330a120cd42d58cb302332d94133409380ea00bc4aa403d902200f427a893080eb0d6c00f8021005e0fa403a811901260dc41bb8b1d165a2a5a049c50b07922c44313863714da188c2de861f0c42181c0108b71165a0484049860d0792172c2ef84a5094600bc19e87d1121600a45278c6318ca30642a284030582081c2f283050b6d04860178093111d046608e802f0066022c588861f067a046403e802f0066022c588861f0c1a0f242e584290c4616f4310860704f21ff401e892a823300cc3dc803d0231) (ReplayFast.packedGroup 6 0x2401c8003001a02dc5ca83c5027a005c322851d016e01140358b0d0486317458d809100aa2a0c54281a2808b00141bc833b079a2c4464789e0802f00e40338003807200241f480d3008a0134002802906f20fa4001880510061ffc4b383cb01562e0412183e7091a124424786210c46251c30381e10b7a08541a684450892111c2db892d0c56005c02080b10c3631b44ac404d87d2034c0048039008a02ac1bc802917021884303834d081a188c2de848d0a3a03ea022c045003e019410f815f018201c2022c045043e0de4026819307962f141c1893f0a1602a406e404d80b2013419d83cd1622187c03a8c7900dd01d628580c10ad608bc0aa8bf2809b0134090893e808b0de402281931265011602c8045129601361218b3b0a260472022c33b023d00e60048075007201f41e2802906f20cec618807f006e30fc5bb8c9f02c225c409483cb01562e0423e85d50c42188c31488151026181c02b85bd0bc6123c1a68b79000206e40db804d008e011415d82fb052901fe618807d00520de44b68b810baa1884303834d081a01fc0b9897680fb05dc03e8c3f130101f60bb897c8073010c00483790a46002403a83c5186205dc03e8039006e2ddc64f80868073002403a817700a2007c01c8a0280fb007c0288039136101d600483e901a601d403e890301561234002890d02fa241203ec07d12221f5400287bd121901f61e5807c80e30cd43e0851d00e101f628587d500520de419d800516220e6448689050c3e103403e890102d20e0c22f8649048a16144844075801201d4021837900a2148c49f8039003d01d600283cb0012014403a8967000a0de40148043010a24b42298169011a144c19a87c10b56065c2cc8089030e170459081270b86181c1a6840d087a022c51f40898c06192a042cb35089207842e14075801200e428e819712b9014628583cd06f22c44313863714da187c535804301da014413687f9164204541608239046e29ca035c005147100e628980a2802f2de420940098012005c47380750072001456b88e8802f0024042806b001202b4004806b011e01d452383cd10d20fa40fb8089140e11f4563861f002e185c08382af085212b423c819e81130fa443480d3016a05e42b5808903fe0aba047c075001201ac51080371326010c0848149140d02161f4805280eb00244a7806b974e0024002811312a10026004806b00ea02141e2813d11bd0216004806b07d2034c057800900d601d447c88ad02ee234c03cc18d04dd01d60358009113901ae5d380090226001444f4035911e02e4451400980d600245d38035000a272c1e28075003e032c22680c480eb0f142ea89f108a605c44788a4c806b00d45f5807480130fa406980970011008e0c1808e801301ac00480b700462e9c5ca8075800a2932033c0b716ad008e004806b07d2034c006c0b7172a0f940798067016e0f942b5823b00b20c44641862502f20cbc5de81ce801301ac0048ba7001a00144d0400d800a2964021850b0046182c526400980d60fa406984f700ea02140508171193e0e0c1e9881d001a00245e08a8f061a069c09180eb06da266c256858305ae2ac403c40a1810a260c4bd85d5186225ca03ac3cf02ee01d450d818d1642170c0508453014e2942050ca1b13ea068423e84490d7e17d203ac1770086142c03a87c7078a05c45bb89fc80eb05dc03a81a10a16010c3e3806f0c5a147436240858c16266a035c11100d60fa4069800512be1ff43de406b87d2034c042865302be007c20d800510fa24742ea806a810b0fa406983c1010a03bc00f8005100a2434021841b08fa148c1b88ad106a624742498635014103be0778c59000a2014496887d123a039408c411187d2034c08d811107d2258c0958003127104ae06087fd12ae0ca40bd8ad9039a2e3c0a18199159e085c11d825e82430cd428e805919022d7a088c11b07d2034c4858963022204cc49c4111921600144af87fd070604844a2821f025605a41e9851d0f82300c5eb8581022214da095c91b125603940b2814f02c2255c16a83290b160bca090c0050c2a257a08dc11302362dc44a5411b87d2034c5b883cd0782142c20d8c0f071a1234249849702a22c5c22d857d09ce1904306894706ee04fa08cc16502c20692089c3e9024104263e380f187d2142401f40df800a23f205cc003112902161f480d300b70f8c1bd81d30a2612bc04285b100b5019e05c83e500b210b4033409787c60e0c04ac1d315fd023e2ec8009012e025404740c5800a28c204ac3a3012902be00288f50f8a1ef2038c1190b5501b610f85130ba5014e287803e807b01b4018822500a600f4036cb2512810196002894680bb08ac077403f807e2e9c00bc03f0256019400b807108fa0f2c069805d10d20f1405788e7018a01640a08ac70c3e185c03689e50892175423c811b137e10a4523817f096a088a036c86900d90316473847d132603840c6804315021de43b58523137e07dc0d08b7f06e204a41f1817101d6051c3ae40af88fa037c4c9818d045604240fb80f080bb00fc0958065002e01c423e801500ba03841c187790ede142c1bc88a911da06342ec876b1422068202ec03f0256005c069805c80e3281c00a897f01a6017407088cf06f204d202ec05d000d019600b8a45002a265c1e28a0b10e2034c03888eb01c2)) (q (ReplayFast.packedGroup 6 0x7c19d80bb00a2010c03f405580e2011e02a8c11071626fc02a8c11008e06341c881e90a36032457488b50032270202ac7db1365014e5d3808080a30f145bb81710c5a0192025c38b1229003e025818d00a2035444883910a3e00640074051961601f2025c07d15d6244a023cc11150e26aa018c5c50c22012c1ea837504f628b425084290052170c2e286070b7a2dec034812700a100860f4851b156a0e440188225005e01dc0238cbf00420aac152810501ce2d7c04581c680a310ec102840d00c61342015c02b06ea02f2026c51b09a9011e28d8cc6808b0e4c0f2404196be096465f403f82d2114c5cf810d0b22115417286028017035c00540338676043a000c001025e014c000805f00b600cc02f838d0836315c43e8c0f02a201f40488047092e124c052403380023164000812f000221f40008ba7157e01f404a809f004e02f41b88b1d0039003653d813103110006000800c80330dd41ea8029164217745f485c5091a0814308801909a1003601280a28003072c000800d004a0202000c00d0002009400b80ad011d0006000800d004a02145c585c30bae2e84033801702e20f14011cb770069006625080fc801b0094006400f95d22472006c00f0186003402a807100f61ef2006c00f01860cec000800d0022022402283c507c600cc02180ae801b00340568029003202f4011401986e20f6419d8019007e024c1cd805c80330f1404b817116ee0132006c047001a1ef2007c0250002003c03e8071003201e406582b3003d006603a837507aa00a419d818d171617742e185c50922123c3038611069a28b402b809a801f00041ba8029001e010405e806b0676010c05783c506ea0f54014833b003101061ba8029017a02b4011c3c50046060c051402396ee008a007c001002200a41ba80bd012a003c1ba83d500520cec021862d012200665c4840d069a01cc302400f80520dd405e809507460e841ce851306ea0d6c014833b008618b414280910b7218140b48b7b069a049c206845f001e10f400c8a3e8067023416e84db03210006000802587be1452000c0b3013e014c059806d000202b4020400180a2063401283c50bae00040b88b77006502ce05983bd07262af2059c053016329c4051406d8a2201b4115803280db14440368052815f18b402c40ad8c16028a055c33b0c590236046845301b5022e1de8cc280330064045401b83fa006a027c18715ca013a054c0cf1729000600088ca8147000409b40a1800225a204fc00111410256000893c81230004497408f80022912044c00110e1021e00088f6810b000450c40818002273203fc001117901f6000891e80f700044174079800226ba03ac001105901c600089c280d700045054067800227ca032c0011351017600089f680b300044f440558002273a028c00111f501360008a36808f00044b2404580022922020c00111ad00e600088ea806b0004519403380022382011c0011401007e00089b8803b00044a4401780022582008c00112a500360008808801300044d1400580022632001c90f00030004006819b001100060068005000600041f4812505de261a002c001000a08ac0068a27001a03c41e7801108fa00d41f840118002003401e89f8800b00340028a22801b0004004802d17d600240068001018e00b409d8033000a2672006c0010012031c016813b0452004400f847d072e08fc0408127008214040b083c5030900261f48001001a00f400480e3002e03a409640179282003600083e900120bbc030800d0046005c00e80471212005e000803900f2005c0008397000a00c40808229100a259c2898bfd065608f41208ba504962f1a01cc079000a00044ac822b12b9008e00083e900120bbc48280011286005c0008023072e0014114800312ce144c07c402380f2003200ec05d01ed005e1158044801b0004008801f0456011449b40098006253c0018009127211f40008033121600340c6822b04d2258a008cb2d0001003600180f48013000401e80d100022c7c01e4003957e0006004800d003a0f3c000833b002e00140018011186222ec1cd81171191000e001804d0046003200bc039001a000400f80b3002d008e0118016809b00340228002803b000400183e901a6004400e807b000a025c457401d802200340018001009a22c405b8b9480230004001804d002e037c28981450019002e0ba8a93083e04e4321803b0016042c0e48a7b003a0c24008404d801a000c023c4e9008900d60c6809e802f00e4001800107d2034c3dc8035111e1ef400b8894806b0fa404c8097006901162c5832b0a3a040c5af403f87c6025201cc003001a003e2c587c0801b00341e2800f02e22ddc00088dc802f01e4451400f801e000c00080090676003446888c502a60f3c618839b116d003e0018177001b000444d40038002000c0038c3f11b5000e44c800180060fa402983e9000600fc004801707960de428483ef0c4616f400680dd00520e642a2840d002a03841c184410ee6049c5f08001008e2fea006c00307d2002400a802906f2034c0068179079600fc284839907de0374206861f091a0b744d6864908be29ac2c38039162e014c00b84ad0916003c4ad403990362b8c41e400d80060fa400480530019005e1f48015000a26540288a4a801b0fa400a895500a2241a001c3e901a6) (q (ReplayFast.packedGroup 5 0x147c01f8033181a01241ba83a9001e196c22d8001081a12745bc400f8006004400383910a3e2ad4620802500560814007801f009a1fc42c0803b195a32fc241801b01fe004a006c00d000500ae001802b004e00361ca851b001900ae0018391000600441c580230052018401a8025008200ac06c821f188200cc024837500d21ea42dd85b90c1a0c042338360808307a4001403580060ef401a8cb7006500d600180110716008c014804906ea328c00183bd03d22acc65a81c11665001600280410005005e01a8017008330fc0514001800223fa01fc001120500f6000896e807300044bc403380022432017c001130d00b6000897e8057000448840278002223a011c00112150086000899880130004004401d8002260200cc0011325001600080048023000448240038002000a007c0010fa500361ff80d5001702fc0f480c9000f241c000c00700460004005887d002d002e0038023000231540e5895680030044011800f000e000404c800d0142002c027851f18820e4400c8966801b0cec00780430c5a008400680110046003c003816f009e147c6208391003224b2006c023000e0264048841f001a00ec00e40218046001c0108027007e0242013caeb0023008c0078043000e004462a816f129e02ac493400f801e008e6188006801f001c0078c5502de008c44e889911260cec2908ae917b618b2011c045000d0086224833b021e172411a8b74801f001c017809e800f0084011800f005a022c003400f80460084532802100462eb4019806f00660084011875f004e0efc00789e5118600ac65b89e680670084011875f004e003c1ec8033175a239c0ec88ce8067003c0728449031e0084011875f004e179c0b285c902c600e40f480cd00660ab201ccbad077e000450a87fb014d00b605481dc804f00843ed80238042009c05880390086008c19d862d00b2008401e80990105008e0108023174e021c013c02d17d6028a011c00f004e00841e2803d008202f45c583710b86315c2eb8ba100ce05c40114041974e021201ec021007a02b4020403d8042011c021803d067602bc0568020808f2c94056803880832e9c047403d8042059c1e2845311e2028a010c021006302c400840218eb601040108047046a00f45ed83d9013a254444c89410722146c1c58031129d011e00089548043003c020875b000224d44a889410716253c015802111310106000801f8a422ba465c83bd07222bac5858ab30082007c65a843f082a301a020c2a70556010200fc14705a20a6c65f400f803e011c48d804b001e01f2023c01f008d012e00f8916808f012c03e401f808e014c02383c500aa) (ReplayFast.packedGroup 3 0x600040038005174e00c2003c01700070ef40038ab2800300040018014800f0f840004005801a0002001c001187602c2000c003000a107c1de800102fe2ccc55940038016001c0018001000a164c054801c8007001400080030011002e0038005005a2eb40004007800e001400583df0a320ff406780008017001c00f8004800f002c0028025000a06ac00480070295002e00580048013000401087db001100361f08b08800f0014001c7db0ebe000c0b8817902fe006401c802d007a0cec66440038fb630bc01b802e8003000c1c880110716008c1de800d004e00a40038aeb1882))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18798 : (runProg 6 (evenMask 217) (s18798,get4 s18798 0) p18798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h54 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u24 := (R u54 (R u22 (R u21 Z1099 21) 22) 54)
  have u18 := (R u54 (R u22 (R u21 Z1102 21) 22) 54)
  have u30 := (R u54 (R u22 (R u21 Z1104 21) 22) 54)
  have u6 := (R u54 (R u22 (R u21 Z1105 21) 22) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6066 u6 6),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z7403 u18 18),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2063 u112 112),Z3619⟩,⟨⟨Z190,Z6534,Z190,Z190⟩,Z1347,(R u57 Z2490 57),(R (R Z4024 u8 8) u112 112)⟩,⟨⟨Z488,(R Z6885 u6 6),Z488,Z488⟩,(R u27 Z1570 27),Z2854,Z4512⟩,⟨⟨(R u110 Z716 110),(R Z7071 u30 30),(R u110 Z716 110),(R u110 Z716 110)⟩,(R u116 Z1850 116),(R u128 (R u110 Z3187 110) 128),Z5067⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6170,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,(R (R Z7502 u18 18) u24 24),Z1029,Z1029⟩,(R u108 Z2158 108),Z3690⟩,⟨⟨Z331,(R Z6723 u6 6),Z331,Z331⟩,(R u91 Z1384 91),Z2594,Z4150⟩,⟨⟨(R u91 Z555 91),(R Z6915 u6 6),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1640,(R u128 Z2905 128),(R Z4596 u112 112)⟩,⟨⟨(R Z772 u111 111),Z7128,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u101 Z1891 101),(R u128 Z3299 128),Z5231⟩⟩,⟨⟨⟨Z88,Z6258,Z88,Z88⟩,⟨Z1183,(R (R Z7641 u24 24) u30 30),Z1183,Z1183⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3810⟩,⟨⟨Z387,(R Z6765 u18 18),Z387,Z387⟩,(R u27 Z1402 27),(R u116 Z2680 116),(R Z4228 u112 112)⟩,⟨⟨(R u108 Z609 108),(R (R (R Z6947 u6 6) u18 18) u24 24),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2952 57),Z4680⟩,⟨⟨Z814,(R Z7229 u24 24),Z814,Z814⟩,(R u110 (R u101 Z1936 101) 110),Z3382,(R Z5986 u30 30)⟩⟩,⟨⟨⟨Z141,(R Z6366 u18 18),Z141,Z141⟩,(R Z1249 u86 86),(R (R u110 Z2379 110) u112 112),Z3864⟩,⟨⟨Z404,(R Z6798 u18 18),Z404,Z404⟩,Z1527,(R u54 (R u22 Z2766 22) 54),Z4404⟩,⟨⟨Z671,(R Z6993 u6 6),Z671,Z671⟩,Z1787,(R u121 (R u91 Z3041 91) 121),(R Z4752 u8 8)⟩,⟨⟨(R Z931 u86 86),(R Z7311 u18 18),(R Z931 u86 86),(R Z931 u86 86)⟩,(R u101 Z1988 101),Z3472,(R Z6042 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6072 u6 6),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1012 u18 18) u24 24) u52 52),(R Z7425 u24 24),(R (R (R Z1012 u18 18) u24 24) u52 52),(R (R (R Z1012 u18 18) u24 24) u52 52)⟩,(R u121 Z2106 121),Z3635⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6564,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1355,(R u121 Z2529 121),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z504,(R (R Z6890 u6 6) u30 30),Z504,Z504⟩,(R u91 Z1585 91),Z2859,Z4532⟩,⟨⟨Z726,(R (R Z7084 u18 18) u30 30),Z726,Z726⟩,(R u108 Z1855 108),(R u128 Z3197 128),Z5079⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6190 u30 30),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1034 116),(R (R Z7512 u18 18) u30 30),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2170,Z3696⟩,⟨⟨Z347,(R Z6736 u24 24),Z347,Z347⟩,(R u91 Z1389 91),(R Z2618 u52 52),(R Z4164 u112 112)⟩,⟨⟨Z576,(R (R Z6921 u6 6) u30 30),Z576,Z576⟩,Z1646,(R u121 Z2933 121),Z4628⟩,⟨⟨(R Z776 u111 111),Z7180,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u101 Z1895 101),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z5375 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6302 u24 24),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u85 85),(R Z7652 u24 24),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u47 (R u37 Z2291 37) 47),Z3829⟩,⟨⟨Z392,Z6770,Z392,Z392⟩,(R u91 Z1422 91),(R u116 Z2689 116),Z4252⟩,⟨⟨Z618,(R (R Z6951 u6 6) u18 18),Z618,Z618⟩,Z1726,(R u121 Z2977 121),(R Z4700 u124 124)⟩,⟨⟨(R Z825 u112 112),(R Z7240 u30 30),(R Z825 u112 112),(R Z825 u112 112)⟩,(R u37 Z1959 37),Z3390,Z5996⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6456 u24 24),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1254,(R u47 Z2386 47),Z3875⟩,⟨⟨(R u65 Z441 65),(R Z6820 u24 24),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1539,Z2806,Z4420⟩,⟨⟨(R u110 Z701 110),(R Z7014 u6 6),(R u110 Z701 110),(R u110 Z701 110)⟩,Z1813,Z3105,(R Z4772 u8 8)⟩,⟨⟨(R Z935 u86 86),(R Z7335 u24 24),(R Z935 u86 86),(R Z935 u86 86)⟩,Z2011,Z3510,(R (R Z6048 u6 6) u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6096 u6 6),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R Z7435 u30 30),Z1016,Z1016⟩,Z2137,Z3645⟩,⟨⟨Z295,(R Z6714 u6 6),Z295,Z295⟩,(R u27 Z1364 27),(R u54 Z2558 54),Z4084⟩,⟨⟨Z510,(R Z6899 u6 6),Z510,Z510⟩,(R u91 Z1596 91),(R u116 Z2891 116),Z4560⟩,⟨⟨Z751,(R (R Z7107 u24 24) u30 30),Z751,Z751⟩,(R u116 (R u108 Z1861 108) 116),Z3226,Z5163⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6226,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1160 21),(R Z7522 u18 18),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2251 108),Z3713⟩,⟨⟨Z352,Z6746,Z352,Z352⟩,(R u91 Z1393 91),(R u116 Z2627 116),Z4192⟩,⟨⟨(R u108 Z595 108),(R Z6930 u6 6),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u128 Z1650 128),(R u121 Z2940 121),(R Z4652 u112 112)⟩,⟨⟨Z787,Z7200,Z787,Z787⟩,(R u101 Z1899 101),Z3327,(R Z5907 u24 24)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1232,(R Z7695 u30 30),Z1232,Z1232⟩,(R u110 (R u101 Z2310 101) 110),Z3840⟩,⟨⟨Z396,(R Z6782 u30 30),Z396,Z396⟩,(R u91 Z1428 91),(R u116 Z2696 116),Z4276⟩,⟨⟨Z647,(R (R Z6973 u6 6) u24 24),Z647,Z647⟩,Z1736,(R u121 Z2981 121),(R Z4712 u124 124)⟩,⟨⟨Z830,(R Z7293 u18 18),Z830,Z830⟩,(R u47 (R u37 Z1969 37) 47),Z3432,(R Z6029 u6 6)⟩⟩,⟨⟨⟨Z173,(R Z6464 u24 24),Z173,Z173⟩,(R u121 (R u91 Z1284 91) 121),(R u47 Z2394 47),(R Z3978 u8 8)⟩,⟨⟨Z459,(R Z6830 u30 30),Z459,Z459⟩,Z1549,Z2824,Z4456⟩,⟨⟨(R u110 Z706 110),(R Z7042 u30 30),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1818,(R u121 Z3136 121),(R Z4864 u8 8)⟩,⟨⟨(R u27 Z954 27),Z7353,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2035 u8 8) u38 38),Z3568,(R (R Z6056 u6 6) u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6122 u24 24),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1025 116),Z7445,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u110 Z2150 110),Z3665⟩,⟨⟨Z300,(R (R Z6719 u6 6) u24 24),Z300,Z300⟩,(R u91 Z1379 91),(R u116 Z2582 116),Z4126⟩,⟨⟨(R u91 Z544 91),(R (R Z6906 u6 6) u30 30),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),Z2895,Z4576⟩,⟨⟨Z758,(R Z7116 u24 24),Z758,Z758⟩,(R u37 Z1879 37),(R u128 Z3246 128),(R (R Z5175 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6246 u24 24),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z7537 u18 18),Z1168,Z1168⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3762⟩,⟨⟨Z383,Z6754,Z383,Z383⟩,(R u27 Z1398 27),(R u116 Z2674 116),Z4212⟩,⟨⟨(R u108 Z604 108),(R Z6936 u6 6),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1659,(R u57 Z2947 57),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R Z803 u8 8),(R Z7207 u18 18),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1904 101),Z3351,(R Z5956 u6 6)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6354 u18 18) u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1244,Z7739,Z1244,Z1244⟩,(R u110 Z2374 110),Z3860⟩,⟨⟨Z400,Z6791,Z400,Z400⟩,(R Z1494 u85 85),(R u101 Z2738 101),Z4308⟩,⟨⟨Z666,(R (R Z6983 u6 6) u30 30),Z666,Z666⟩,Z1763,(R u57 (R u27 Z3014 27) 57),(R Z4728 u124 124)⟩,⟨⟨Z918,Z7299,Z918,Z918⟩,(R u47 (R u37 Z1973 37) 47),Z3445,(R Z6036 u6 6)⟩⟩,⟨⟨⟨Z185,(R Z6494 u30 30),Z185,Z185⟩,Z1307,(R u47 Z2404 47),(R Z3988 u8 8)⟩,⟨⟨Z478,Z6846,Z478,Z478⟩,(R u27 Z1558 27),Z2839,Z4472⟩,⟨⟨(R u110 Z712 110),(R Z7056 u24 24),(R u110 Z712 110),(R u110 Z712 110)⟩,Z1831,(R u121 Z3150 121),(R (R Z4885 u8 8) u112 112)⟩,⟨⟨(R u91 Z971 91),(R (R Z7399 u18 18) u24 24),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2059 u112 112),Z3614,(R (R Z6060 u6 6) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6067 u6 6),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z7409 u18 18),Z985,Z985⟩,(R u57 Z2067 57),Z3620⟩,⟨⟨Z191,Z6536,Z191,Z191⟩,Z1350,(R u121 Z2516 121),(R Z4028 u8 8)⟩,⟨⟨Z497,(R Z6886 u6 6),Z497,Z497⟩,(R u27 Z1571 27),Z2855,Z4516⟩,⟨⟨(R u110 Z717 110),Z7072,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u116 (R u108 Z1852 108) 116),(R u128 Z3188 128),Z5069⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6177 u18 18),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1030 116),(R (R Z7503 u18 18) u24 24),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2159 108),Z3691⟩,⟨⟨Z333,(R Z6729 u6 6),Z333,Z333⟩,(R u91 Z1385 91),Z2606,Z4152⟩,⟨⟨(R u91 Z557 91),(R Z6917 u6 6),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u128 Z1641 128),(R u57 Z2929 57),Z4608⟩,⟨⟨(R Z773 u111 111),Z7150,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u101 Z1892 101),(R u128 Z3305 128),Z5234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6286,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,(R Z7643 u24 24),Z1184,Z1184⟩,Z2276,Z3811⟩,⟨⟨Z389,(R Z6767 u24 24),Z389,Z389⟩,(R u27 Z1403 27),(R u116 Z2683 116),Z4232⟩,⟨⟨(R u108 Z610 108),(R (R (R Z6948 u6 6) u18 18) u30 30),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2953 57),(R Z4684 u124 124)⟩,⟨⟨Z815,(R Z7230 u24 24),Z815,Z815⟩,(R u101 Z1938 101),Z3384,Z5990⟩⟩,⟨⟨⟨Z161,(R Z6370 u18 18),Z161,Z161⟩,(R Z1250 u86 86),(R u110 Z2380 110),Z3866⟩,⟨⟨Z405,(R Z6804 u18 18),Z405,Z405⟩,Z1530,(R u54 (R u22 Z2768 22) 54),Z4408⟩,⟨⟨Z672,(R Z6999 u6 6),Z672,Z672⟩,Z1788,(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z4754 u8 8)⟩,⟨⟨(R Z932 u86 86),(R (R Z7332 u24 24) u30 30),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u101 Z1996 101),Z3475,(R Z6043 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6093 u6 6),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z7426 u24 24),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,Z2112,Z3641⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z6570,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1356,Z2537,(R Z4044 u8 8)⟩,⟨⟨Z507,(R Z6891 u6 6),Z507,Z507⟩,(R u91 Z1586 91),(R u54 Z2862 54),(R Z4544 u124 124)⟩,⟨⟨(R u47 Z728 47),(R Z7085 u18 18),(R u47 Z728 47),(R u47 Z728 47)⟩,(R u116 Z1856 116),(R u128 (R u110 Z3200 110) 128),Z5080⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6198,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1035 116),(R (R Z7513 u18 18) u30 30),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z2198 108),Z3707⟩,⟨⟨Z348,(R Z6737 u30 30),Z348,Z348⟩,(R u91 Z1390 91),(R u116 Z2621 116),Z4172⟩,⟨⟨Z579,(R Z6922 u6 6),Z579,Z579⟩,(R u128 Z1647 128),(R u121 Z2934 121),Z4636⟩,⟨⟨Z777,(R Z7190 u24 24),Z777,Z777⟩,(R u101 Z1896 101),(R u128 (R (R Z3315 u112 112) u124 124) 128),Z5378⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6306 u30 30),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u85 85),(R Z7658 u24 24),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u37 Z2294 37),Z3830⟩,⟨⟨Z393,Z6771,Z393,Z393⟩,(R u91 Z1423 91),(R u116 Z2692 116),Z4260⟩,⟨⟨Z628,(R (R Z6957 u6 6) u18 18),Z628,Z628⟩,(R Z1733 u38 38),(R u121 Z2978 121),Z4704⟩,⟨⟨(R Z826 u112 112),Z7248,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u47 (R u37 Z1960 37) 47),Z3412,Z5998⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6458 u24 24),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u57 (R u27 Z1258 27) 57),(R u47 Z2388 47),Z3880⟩,⟨⟨(R u65 Z443 65),(R Z6821 u24 24),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1542,Z2811,Z4432⟩,⟨⟨Z702,Z7037,Z702,Z702⟩,Z1814,(R u57 Z3106 57),(R (R Z4777 u8 8) u112 112)⟩,⟨⟨Z936,(R Z7341 u24 24),Z936,Z936⟩,Z2028,Z3512,(R (R Z6053 u6 6) u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6105,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z7436 u30 30),Z1018,Z1018⟩,(R (R Z2140 u44 44) u46 46),Z3651⟩,⟨⟨(R Z296 u86 86),(R Z6715 u6 6),(R Z296 u86 86),(R Z296 u86 86)⟩,(R u27 Z1371 27),(R u116 Z2570 116),(R Z4096 u112 112)⟩,⟨⟨Z511,(R Z6902 u6 6),Z511,Z511⟩,(R u91 Z1597 91),(R u116 Z2892 116),(R Z4564 u112 112)⟩,⟨⟨Z752,(R Z7108 u24 24),Z752,Z752⟩,(R u108 Z1862 108),(R Z3233 u64 64),(R Z5165 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6233,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1162 21),(R Z7523 u18 18),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2253 108),Z3750⟩,⟨⟨Z380,(R Z6750 u18 18),Z380,Z380⟩,Z1394,(R u116 Z2630 116),Z4204⟩,⟨⟨Z596,(R (R Z6932 u6 6) u18 18),Z596,Z596⟩,(R u128 Z1651 128),(R u121 Z2941 121),(R Z4656 u112 112)⟩,⟨⟨Z793,(R (R Z7203 u18 18) u24 24),Z793,Z793⟩,(R u101 Z1901 101),Z3337,(R Z5953 u6 6)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6315,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1233,(R Z7697 u30 30),Z1233,Z1233⟩,(R u110 (R u101 Z2311 101) 110),Z3854⟩,⟨⟨Z397,Z6783,Z397,Z397⟩,(R Z1446 u124 124),(R (R u116 Z2697 116) u124 124),(R Z4288 u112 112)⟩,⟨⟨Z656,(R (R Z6974 u6 6) u24 24),Z656,Z656⟩,Z1759,(R u121 Z2982 121),Z4716⟩,⟨⟨(R u65 Z859 65),(R Z7295 u24 24),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1970 37),Z3437,(R Z6030 u6 6)⟩⟩,⟨⟨⟨Z175,(R Z6485 u24 24),Z175,Z175⟩,(R u121 (R u91 Z1293 91) 121),(R u47 Z2395 47),(R Z3982 u8 8)⟩,⟨⟨Z463,(R Z6831 u30 30),Z463,Z463⟩,(R Z1550 u86 86),(R Z2827 u53 53),(R Z4460 u124 124)⟩,⟨⟨(R u110 Z707 110),Z7043,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1819,(R u121 Z3138 121),(R (R Z4865 u8 8) u124 124)⟩,⟨⟨(R u91 Z964 91),Z7354,(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2037 u8 8) u38 38),Z3572,(R (R Z6057 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6124 u24 24),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,Z7451,Z1026,Z1026⟩,(R u110 (R u108 Z2154 108) 110),Z3666⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6720 u6 6) u30 30),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1380 91),(R u116 Z2583 116),Z4128⟩,⟨⟨(R u91 Z548 91),(R Z6907 u6 6),(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1631 u24 24) u64 64),(R u128 (R u116 Z2902 116) 128),(R Z4580 u124 124)⟩,⟨⟨Z761,(R Z7118 u30 30),Z761,Z761⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R Z3263 u111 111),(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6247 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,(R (R Z7633 u24 24) u30 30),Z1180,Z1180⟩,(R (R u108 Z2271 108) u112 112),Z3763⟩,⟨⟨Z384,Z6755,Z384,Z384⟩,(R u27 Z1399 27),(R u116 Z2676 116),Z4216⟩,⟨⟨(R u108 Z606 108),(R Z6937 u6 6),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2948 57),(R Z4668 u112 112)⟩,⟨⟨Z808,(R Z7213 u18 18),Z808,Z808⟩,(R u101 Z1932 101),Z3352,Z5964⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6358 u18 18) u30 30),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1246,(R (R u110 Z2376 110) u112 112),Z3861⟩,⟨⟨Z401,(R (R Z6794 u18 18) u24 24),Z401,Z401⟩,(R Z1495 u85 85),(R u101 Z2740 101),Z4312⟩,⟨⟨Z668,(R (R Z6984 u6 6) u30 30),Z668,Z668⟩,Z1765,(R u57 (R u27 Z3015 27) 57),(R Z4734 u8 8)⟩,⟨⟨Z924,(R (R Z7308 u18 18) u24 24),Z924,Z924⟩,(R u37 Z1974 37),Z3446,(R Z6038 u6 6)⟩⟩,⟨⟨⟨Z186,(R Z6496 u30 30),Z186,Z186⟩,(R (R Z1329 u18 18) u30 30),(R u47 Z2408 47),(R Z3996 u8 8)⟩,⟨⟨Z480,Z6848,Z480,Z480⟩,(R u27 Z1559 27),Z2841,Z4476⟩,⟨⟨(R u110 Z713 110),Z7058,(R u110 Z713 110),(R u110 Z713 110)⟩,(R u108 Z1846 108),Z3155,Z5057⟩,⟨⟨(R u91 Z977 91),(R (R Z7400 u18 18) u30 30),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2060,Z3615,(R Z6062 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6068 u6 6),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R (R Z7423 u24 24) u30 30),Z989,Z989⟩,(R u121 Z2093 121),Z3632⟩,⟨⟨Z192,Z6538,Z192,Z192⟩,Z1351,(R u121 Z2523 121),(R Z4032 u8 8)⟩,⟨⟨Z499,(R (R Z6887 u6 6) u18 18),Z499,Z499⟩,(R u91 Z1580 91),Z2856,Z4520⟩,⟨⟨Z718,Z7073,Z718,Z718⟩,(R u108 Z1853 108),(R u110 Z3194 110),(R Z5070 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z6178 u18 18),Z35,Z35⟩,⟨(R u116 Z1031 116),(R (R Z7504 u18 18) u24 24),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u110 Z2160 110),Z3692⟩,⟨⟨Z334,Z6732,Z334,Z334⟩,(R u91 Z1387 91),Z2613,Z4154⟩,⟨⟨(R u91 Z558 91),(R (R Z6918 u6 6) u18 18),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1644,(R u121 Z2930 121),(R Z4612 u124 124)⟩,⟨⟨(R Z774 u111 111),(R Z7174 u18 18),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u101 Z1893 101),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6294 u18 18),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R Z7644 u24 24),Z1193,Z1193⟩,(R u47 (R u37 Z2287 37) 47),Z3823⟩,⟨⟨Z390,(R Z6768 u30 30),Z390,Z390⟩,(R u27 Z1404 27),(R u116 Z2685 116),Z4239⟩,⟨⟨(R u108 Z611 108),(R (R Z6949 u6 6) u18 18),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2954 57),Z4688⟩,⟨⟨Z817,(R Z7238 u30 30),Z817,Z817⟩,(R u110 (R u101 Z1940 101) 110),Z3385,Z5992⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6450 u24 24) u30 30),(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1251 u86 86),(R (R u110 Z2381 110) u112 112),Z3868⟩,⟨⟨(R u1 Z411 1),(R (R Z6818 u24 24) u30 30),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1533,(R u54 (R u22 Z2771 22) 54),(R Z4412 u124 124)⟩,⟨⟨Z698,(R Z7001 u6 6),Z698,Z698⟩,Z1799,(R (R Z3076 u44 44) u52 52),(R Z4759 u8 8)⟩,⟨⟨Z933,(R Z7333 u24 24),Z933,Z933⟩,(R u101 Z1997 101),Z3508,(R Z6044 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6094 u6 6),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z7432 u24 24),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z2117,Z3642⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6572,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1357,Z2541,(R Z4048 u8 8)⟩,⟨⟨Z508,(R Z6892 u6 6),Z508,Z508⟩,(R u91 Z1591 91),(R (R (R Z2884 u24 24) u52 52) u64 64),Z4548⟩,⟨⟨(R u47 Z733 47),(R Z7087 u18 18),(R u47 Z733 47),(R u47 Z733 47)⟩,(R u116 (R u108 Z1858 108) 116),(R u110 Z3203 110),(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6201,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R (R Z7514 u18 18) u30 30),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,(R u108 Z2205 108),Z3708⟩,⟨⟨Z349,Z6738,Z349,Z349⟩,(R u91 Z1391 91),(R u116 Z2623 116),(R Z4178 u124 124)⟩,⟨⟨Z582,(R Z6923 u6 6),Z582,Z582⟩,(R u128 Z1648 128),(R u121 Z2935 121),(R Z4640 u124 124)⟩,⟨⟨Z783,(R Z7191 u30 30),Z783,Z783⟩,(R u101 Z1897 101),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z7688 u30 30),Z1199,Z1199⟩,(R u37 Z2296 37),Z3833⟩,⟨⟨Z394,(R Z6779 u18 18),Z394,Z394⟩,(R u91 Z1425 91),(R (R u116 Z2694 116) u124 124),Z4268⟩,⟨⟨(R Z640 u5 5),(R (R (R Z6971 u6 6) u24 24) u30 30),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1734 u38 38),(R u121 Z2979 121),Z4708⟩,⟨⟨(R Z827 u112 112),Z7249,(R Z827 u112 112),(R Z827 u112 112)⟩,(R u37 Z1961 37),Z3413,Z6000⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6460 u24 24),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u57 (R u27 Z1269 27) 57),(R u47 Z2389 47),Z3881⟩,⟨⟨(R u65 Z450 65),(R Z6827 u24 24),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1545,Z2813,Z4440⟩,⟨⟨Z703,(R Z7039 u18 18),Z703,Z703⟩,Z1815,(R u57 Z3112 57),(R Z4822 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z7344 u30 30),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2033 u8 8) u38 38),Z3515,(R (R Z6054 u6 6) u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6107,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),(R Z7442 u30 30),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u110 (R u108 Z2144 108) 110),Z3661⟩,⟨⟨(R Z297 u86 86),(R Z6716 u6 6),(R Z297 u86 86),(R Z297 u86 86)⟩,(R u27 Z1377 27),(R u116 Z2571 116),(R Z4112 u124 124)⟩,⟨⟨(R u27 Z518 27),(R (R Z6903 u6 6) u18 18),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1598 91),(R u128 Z2893 128),Z4568⟩,⟨⟨Z753,(R Z7109 u24 24),Z753,Z753⟩,(R u116 Z1863 116),(R u128 Z3239 128),(R Z5169 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6235,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1164 21),(R Z7529 u18 18),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2258 108),Z3752⟩,⟨⟨Z381,(R Z6752 u24 24),Z381,Z381⟩,(R u27 Z1395 27),Z2632,Z4207⟩,⟨⟨(R u108 Z598 108),(R (R Z6934 u6 6) u24 24),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u128 Z1652 128),(R u121 Z2943 121),(R Z4659 u112 112)⟩,⟨⟨Z796,(R (R Z7204 u18 18) u30 30),Z796,Z796⟩,(R u101 Z1902 101),Z3339,(R Z5954 u6 6)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6316,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1235,(R Z7710 u30 30),Z1235,Z1235⟩,(R u101 Z2320 101),Z3858⟩,⟨⟨Z398,Z6784,Z398,Z398⟩,Z1447,(R (R u116 Z2698 116) u124 124),Z4300⟩,⟨⟨Z660,(R (R Z6980 u6 6) u24 24),Z660,Z660⟩,Z1760,(R u57 (R u27 Z3003 27) 57),Z4720⟩,⟨⟨(R u65 Z866 65),(R Z7296 u30 30),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1971 37),Z3441,(R Z6032 u6 6)⟩⟩,⟨⟨⟨Z176,(R Z6486 u24 24),Z176,Z176⟩,(R u121 (R u91 Z1295 91) 121),(R u47 Z2398 47),(R Z3983 u8 8)⟩,⟨⟨Z471,Z6839,Z471,Z471⟩,(R Z1552 u86 86),(R Z2829 u53 53),Z4464⟩,⟨⟨(R u110 Z710 110),Z7053,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1822,(R u121 Z3144 121),(R (R Z4876 u8 8) u112 112)⟩,⟨⟨(R u91 Z967 91),Z7360,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2056,Z3574,(R (R Z6058 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6132,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z7453,Z1027,Z1027⟩,(R u110 (R u108 Z2155 108) 110),Z3670⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6721 u6 6),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1381 91),Z2587,Z4134⟩,⟨⟨(R u91 Z550 91),(R Z6908 u6 6),(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R (R Z1632 u24 24) u30 30) u64 64),(R u128 (R u116 Z2903 116) 128),Z4584⟩,⟨⟨Z764,(R Z7119 u30 30),Z764,Z764⟩,(R u101 Z1889 101),(R u128 Z3292 128),(R Z5191 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6248 u24 24),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R (R Z7634 u24 24) u30 30),Z1181,Z1181⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3784⟩,⟨⟨Z385,Z6756,Z385,Z385⟩,(R u27 Z1400 27),(R u116 Z2677 116),Z4224⟩,⟨⟨(R u108 Z607 108),(R Z6938 u6 6),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2949 57),(R Z4672 u112 112)⟩,⟨⟨Z809,(R (R Z7227 u24 24) u30 30),Z809,Z809⟩,(R u110 (R u101 Z1933 101) 110),Z3353,Z5966⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6362 u18 18),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R (R u110 Z2377 110) u112 112),Z3862⟩,⟨⟨Z402,(R (R Z6795 u18 18) u30 30),Z402,Z402⟩,Z1496,(R (R Z2748 u85 85) u118 118),Z4384⟩,⟨⟨Z669,(R (R Z6990 u6 6) u30 30),Z669,Z669⟩,Z1773,(R u121 (R u91 Z3038 91) 121),(R (R Z4744 u8 8) u112 112)⟩,⟨⟨Z929,(R (R Z7309 u18 18) u30 30),Z929,Z929⟩,(R u101 Z1985 101),Z3449,(R Z6040 u6 6)⟩⟩,⟨⟨⟨Z188,(R Z6502 u30 30),Z188,Z188⟩,(R Z1330 u30 30),(R u47 Z2444 47),(R Z4020 u8 8)⟩,⟨⟨Z481,Z6854,Z481,Z481⟩,(R u27 Z1560 27),Z2850,(R Z4488 u112 112)⟩,⟨⟨Z714,(R Z7068 u18 18),Z714,Z714⟩,(R u116 Z1847 116),Z3158,Z5065⟩,⟨⟨(R u91 Z979 91),(R Z7401 u18 18),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2061 u112 112),Z3616,(R Z6064 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6070 u6 6),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z1011 u18 18) u24 24) u52 52),(R Z7424 u24 24),(R (R (R Z1011 u18 18) u24 24) u52 52),(R (R (R Z1011 u18 18) u24 24) u52 52)⟩,(R u121 Z2100 121),Z3633⟩,⟨⟨Z193,Z6540,Z193,Z193⟩,Z1354,(R u121 Z2525 121),(R Z4036 u8 8)⟩,⟨⟨Z501,(R (R Z6889 u6 6) u24 24),Z501,Z501⟩,(R u91 Z1584 91),Z2857,(R Z4528 u112 112)⟩,⟨⟨Z724,(R (R Z7083 u18 18) u24 24),Z724,Z724⟩,(R u116 Z1854 116),(R u128 (R u110 Z3196 110) 128),Z5072⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6186 u24 24),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1033 116),(R (R Z7510 u18 18) u24 24),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u110 Z2161 110),Z3694⟩,⟨⟨Z343,(R Z6734 u18 18),Z343,Z343⟩,(R u91 Z1388 91),(R Z2616 u52 52),Z4156⟩,⟨⟨Z565,(R (R Z6920 u6 6) u24 24),Z565,Z565⟩,(R u128 Z1645 128),(R u121 Z2931 121),(R Z4624 u112 112)⟩,⟨⟨(R Z775 u111 111),(R Z7176 u24 24),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u101 Z1894 101),(R u128 (R Z3312 u124 124) 128),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6296 u18 18),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,(R Z7650 u24 24),Z1194,Z1194⟩,(R u47 (R u37 Z2290 37) 47),Z3824⟩,⟨⟨Z391,Z6769,Z391,Z391⟩,(R u91 Z1421 91),(R u116 Z2686 116),(R Z4244 u124 124)⟩,⟨⟨Z612,(R (R Z6950 u6 6) u18 18),Z612,Z612⟩,Z1712,(R u57 Z2955 57),Z4696⟩,⟨⟨Z820,(R Z7239 u30 30),Z820,Z820⟩,Z1958,Z3386,Z5994⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6454 u24 24),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1252,(R u47 Z2383 47),Z3874⟩,⟨⟨(R u65 Z437 65),(R Z6819 u24 24),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1538,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z4416⟩,⟨⟨Z699,(R Z7007 u6 6),Z699,Z699⟩,Z1812,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z4765 u8 8) u124 124)⟩,⟨⟨(R Z934 u86 86),(R Z7334 u24 24),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u101 Z2000 101),Z3509,(R (R Z6046 u6 6) u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6095 u6 6),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1015 u18 18) u24 24) u52 52),(R Z7434 u30 30),(R (R (R Z1015 u18 18) u24 24) u52 52),(R (R (R Z1015 u18 18) u24 24) u52 52)⟩,Z2126,Z3644⟩,⟨⟨(R Z294 u86 86),(R Z6713 u6 6),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u27 Z1363 27),(R u54 Z2547 54),Z4056⟩,⟨⟨Z509,(R Z6893 u6 6),Z509,Z509⟩,(R u91 Z1592 91),(R u128 (R u116 Z2890 116) 128),Z4552⟩,⟨⟨(R u47 Z739 47),(R Z7093 u18 18),(R u47 Z739 47),(R u47 Z739 47)⟩,(R u116 Z1860 116),Z3211,(R Z5162 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R (R Z7520 u18 18) u30 30),Z1148,Z1148⟩,(R Z2222 u111 111),Z3712⟩,⟨⟨Z350,Z6739,Z350,Z350⟩,(R u91 Z1392 91),(R u116 Z2626 116),(R Z4180 u124 124)⟩,⟨⟨(R Z588 u44 44),(R Z6924 u6 6),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1649,(R u121 Z2939 121),Z4648⟩,⟨⟨Z784,Z7194,Z784,Z784⟩,(R u101 Z1898 101),Z3319,(R (R Z5400 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6313,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u85 85),(R Z7689 u30 30),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u110 (R u101 Z2307 101) 110),Z3835⟩,⟨⟨Z395,(R Z6781 u24 24),Z395,Z395⟩,(R u91 Z1426 91),(R (R u116 Z2695 116) u124 124),Z4272⟩,⟨⟨(R Z644 u5 5),(R (R Z6972 u6 6) u24 24),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1735 u38 38),(R u121 Z2980 121),(R Z4710 u124 124)⟩,⟨⟨(R Z829 u112 112),Z7257,(R Z829 u112 112),(R Z829 u112 112)⟩,(R u37 Z1962 37),Z3415,Z6022⟩⟩,⟨⟨⟨Z172,(R Z6462 u24 24),Z172,Z172⟩,(R u57 (R u27 Z1270 27) 57),(R u47 Z2392 47),Z3884⟩,⟨⟨Z455,(R Z6829 u30 30),Z455,Z455⟩,(R Z1547 u86 86),Z2815,(R Z4444 u112 112)⟩,⟨⟨(R u110 Z704 110),(R Z7041 u24 24),(R u110 Z704 110),(R u110 Z704 110)⟩,Z1817,(R u121 Z3132 121),(R (R Z4861 u8 8) u112 112)⟩,⟨⟨(R u27 Z945 27),(R Z7345 u30 30),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2034 u8 8) u38 38),Z3564,(R (R Z6055 u6 6) u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6114 u18 18),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),Z7444,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u110 Z2148 110),Z3663⟩,⟨⟨(R Z298 u86 86),(R (R Z6717 u6 6) u18 18),(R Z298 u86 86),(R Z298 u86 86)⟩,(R u91 Z1378 91),(R u116 Z2581 116),Z4123⟩,⟨⟨(R u27 Z522 27),(R (R Z6905 u6 6) u24 24),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),(R u128 Z2894 128),Z4572⟩,⟨⟨Z755,(R Z7110 u24 24),Z755,Z755⟩,(R u116 (R u108 Z1864 108) 116),(R u128 Z3241 128),Z5171⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6245 u24 24),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z7531 u18 18),Z1167,Z1167⟩,(R u108 Z2264 108),Z3756⟩,⟨⟨Z382,(R Z6753 u30 30),Z382,Z382⟩,(R u27 Z1396 27),Z2646,Z4208⟩,⟨⟨(R u108 Z600 108),(R (R Z6935 u6 6) u30 30),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1653,(R u121 Z2945 121),(R Z4660 u112 112)⟩,⟨⟨(R Z799 u8 8),(R Z7205 u18 18),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1903 101),Z3341,(R Z5955 u6 6)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6342,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z7733,Z1236,Z1236⟩,(R u101 Z2322 101),Z3859⟩,⟨⟨Z399,Z6785,Z399,Z399⟩,Z1483,(R (R u116 Z2699 116) u124 124),(R Z4304 u124 124)⟩,⟨⟨Z665,(R (R Z6982 u6 6) u30 30),Z665,Z665⟩,Z1761,(R u57 (R u27 Z3012 27) 57),(R Z4724 u124 124)⟩,⟨⟨Z911,Z7297,Z911,Z911⟩,(R u47 (R u37 Z1972 37) 47),Z3443,(R Z6034 u6 6)⟩⟩,⟨⟨⟨Z184,(R Z6488 u24 24),Z184,Z184⟩,(R u121 (R u91 Z1296 91) 121),(R u47 Z2401 47),(R Z3984 u8 8)⟩,⟨⟨Z475,Z6840,Z475,Z475⟩,(R u27 Z1554 27),(R Z2830 u53 53),Z4468⟩,⟨⟨Z711,(R Z7054 u18 18),Z711,Z711⟩,Z1825,(R u121 Z3149 121),(R (R Z4884 u8 8) u112 112)⟩,⟨⟨(R u91 Z970 91),Z7362,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2058 u112 112),Z3613,(R (R Z6059 u6 6) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),Z7459,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u110 (R u108 Z2156 108) 110),Z3689⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6722 u6 6),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1383 91),(R Z2592 u118 118),Z4136⟩,⟨⟨(R u91 Z554 91),(R Z6909 u6 6),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u128 Z1636 128),(R u116 Z2904 116),Z4588⟩,⟨⟨Z771,(R Z7120 u30 30),Z771,Z771⟩,(R u101 Z1890 101),(R u128 Z3294 128),Z5230⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6254,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R (R Z7635 u24 24) u30 30),Z1182,Z1182⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3787⟩,⟨⟨Z386,Z6764,Z386,Z386⟩,(R u27 Z1401 27),(R u116 Z2679 116),(R Z4227 u112 112)⟩,⟨⟨Z608,(R Z6944 u6 6),Z608,Z608⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2950 57),Z4676⟩,⟨⟨Z811,(R Z7228 u24 24),Z811,Z811⟩,(R u101 Z1935 101),Z3359,(R Z5982 u24 24)⟩⟩,⟨⟨⟨Z139,(R Z6364 u18 18),Z139,Z139⟩,(R Z1248 u86 86),(R (R u110 Z2378 110) u112 112),Z3863⟩,⟨⟨Z403,(R Z6796 u18 18),Z403,Z403⟩,(R Z1499 u85 85),(R u54 Z2764 54),(R Z4396 u112 112)⟩,⟨⟨Z670,(R Z6992 u6 6),Z670,Z670⟩,Z1786,(R u121 (R u91 Z3040 91) 121),(R Z4751 u8 8)⟩,⟨⟨(R Z930 u86 86),(R Z7310 u18 18),(R Z930 u86 86),(R Z930 u86 86)⟩,(R u101 Z1987 101),Z3469,(R Z6041 u6 6)⟩⟩,⟨⟨⟨Z189,(R Z6504 u30 30),Z189,Z189⟩,Z1344,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R Z4022 u8 8) u112 112)⟩,⟨⟨Z486,(R Z6884 u6 6),Z486,Z486⟩,(R u27 Z1566 27),Z2853,(R Z4504 u124 124)⟩,⟨⟨(R u110 Z715 110),(R Z7070 u24 24),(R u110 Z715 110),(R u110 Z715 110)⟩,(R u108 Z1849 108),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z5066 u112 112)⟩,⟨⟨(R u91 Z980 91),(R Z7402 u18 18),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2062 u112 112),Z3618,(R Z6065 u6 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18798 ok18798)
