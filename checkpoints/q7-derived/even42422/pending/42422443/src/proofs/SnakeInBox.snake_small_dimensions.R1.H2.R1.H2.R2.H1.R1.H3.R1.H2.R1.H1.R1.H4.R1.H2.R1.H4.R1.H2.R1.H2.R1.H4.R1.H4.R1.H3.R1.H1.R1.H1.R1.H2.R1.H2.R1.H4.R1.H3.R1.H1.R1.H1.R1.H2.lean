import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32401 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 891787500996575240) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 129751768203276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 201218144911406)) (node (node (lf 900812293645844612) (lf 878300893853155356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 19998818338) (lf 936830091722645524) (lf 19998818338) (lf 19998818338)) (node (lf 13490512009) (lf 7674638252865355120666) (lf 13490512009) (lf 13490512009)) (lf 2023639)) (node (node (lf 5838675991) (lf 17047060606) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 891820483057057843) (lf 1482931) (lf 1482931)) (node (lf 1531287650685304852) (lf 114362497499206) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3318163)) (node (node (lf 33537050976269) (lf 9297915704756752678942) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295844221082) (lf 8707583853505326350344) (lf 855787295844221082) (lf 855787295844221082)) (lf 55531981545509) (lf 3211569))) (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 720652914179440652) (lf 125905692598437) (lf 125905692598437)) (node (lf 7121298999747529801888) (lf 7674584203072756809742) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1974481)) (node (node (lf 918828891447050372) (lf 85772107743256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 12013748250) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925325) (lf 90170691190816) (lf 1925325) (lf 1925325)) (lf 17114816747)) (node (node (lf 31337759285257) (lf 105565599039546) (lf 31337759285257) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 13288529990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101255833) (lf 3293453)) (node (node (lf 1302559) (lf 9297969753449839362088) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 129751499767816) (lf 106115557187757) (lf 106115557187757)) (lf 16443547813) (lf 3309885))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 891789700019830796) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 8707800029585975410702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023635)) (node (node (lf 82814444134824463330082835) (lf 11544002588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015240155279) (lf 1062947929088426016) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 129753110380576) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980549821)) (node (node (lf 12416393353) (lf 131956697071716) (lf 12416393353) (lf 12416393353)) (node (lf 1564839) (lf 15838666860) (lf 1564839) (lf 1564839)) (lf 6107586587) (lf 3375385)) (node (node (lf 855771900802154638) (lf 954858790057574446) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9298023808194401632412) (lf 84671790792716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16175112393) (lf 3408201))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 882803942785318926) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 103364025614356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564565)) (node (node (lf 10182981059645553180693) (lf 95668786282536) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1369155863667154984) (lf 846775148047990832) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1080987069898653896) (lf 7305793455477668479024) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16980517089)) (node (node (lf 120409073901723) (lf 7084306414808068325404) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 5903624711100845686792) (lf 8120639529) (lf 8120639529)) (lf 1576329145255378974) (lf 3227941)) (node (node (lf 88521357631641) (lf 108863664611398) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 6936768482219049484300) (lf 17114341567) (lf 17114341567)) (lf 1639378441600868452) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 1112503466297262088) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 8707529813608332689422) (lf 106115691323553) (lf 106115691323553)) (lf 1974385)) (node (node (lf 1155211) (lf 107212853674012) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 12013699092) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 7674728324857902694426) (lf 114912455598217) (lf 114912455598217)) (lf 2056315)) (node (node (lf 14429659287) (lf 109962840309806) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 936856486645727300) (lf 1482805) (lf 1482805)) (lf 14295802005) (lf 3547567)) (node (node (lf 86322065875085) (lf 783720904437121064) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (lf 64328208785445) (lf 3375413))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 738667312688955404) (lf 125906229436549) (lf 125906229436549)) (node (lf 811075) (lf 7305703364793423233038) (lf 811075) (lf 811075)) (lf 1007733)) (node (node (lf 148436083138566) (lf 98966247473176) (lf 148436083138566) (lf 148436083138566)) (node (lf 1433647) (lf 806234503990509600) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 7674638256163890004000) (lf 1925327) (lf 1925327)) (lf 16846119099)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 1062958371697426502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14295834777) (lf 3244303)) (node (node (lf 2214846479) (lf 9297996775047603634216) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021021) (lf 7231763265011608305676) (lf 139100906021021) (lf 139100906021021)) (lf 1892455) (lf 3522881))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1112503466565697548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 7231844334202947633172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465417232526) (lf 846775147242684452) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 7231970443788607258660) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023591) (lf 5903588682303826657288) (lf 2023591) (lf 2023591)) (lf 137453652033690) (lf 3162395)) (node (node (lf 35736342749209) (lf 1080962878159061044) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 6936696424625011425292) (lf 4362592303) (lf 4362592303)) (lf 131956832239784) (lf 3244363))) (node (node (node (lf 40134925950983) (lf 15033983072) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766217) (lf 9529876494) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 108861583835156) (lf 40136939708425) (lf 40136939708425)) (lf 16980549845)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 1112503468981616688) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933395) (lf 108863462883376) (lf 5704933395) (lf 5704933395)) (lf 139654890127584)) (node (node (lf 8043618171440365453450) (lf 1135001674567352348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 7305577260705321746440) (lf 12953526441) (lf 12953526441)) (lf 15101206689) (lf 3375401)) (node (node (lf 864779649745649816) (lf 630578722608611336) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 96766418878476) (lf 12819226783) (lf 12819226783)) (lf 139104127590573) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 1315106070263537698) (lf 16577003528) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12953559225) (lf 7231844330904412749838) (lf 12953559225) (lf 12953559225)) (lf 62129722499121)) (node (node (lf 17985404941) (lf 95669055479854) (lf 17985404941) (lf 17985404941)) (node (lf 130304812916909) (lf 1112518860265586708) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712329) (lf 8707755000186771390490) (lf 1712329) (lf 1712329)) (lf 8523833435)) (node (node (lf 14429708439) (lf 102266661453876) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 13154312260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5839052823) (lf 3227913)) (node (node (lf 103914654638229) (lf 6641611585233067819048) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 103363220307976) (lf 33539064504349) (lf 33539064504349)) (lf 13134604257418382180388) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 792710508217499660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 103363622961166) (lf 1859779) (lf 1859779)) (lf 1007699)) (node (node (lf 927828394254614662) (lf 116558433779736) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228259887) (lf 936836688792412192) (lf 4228259887) (lf 4228259887)) (node (lf 1925339) (lf 103364830920736) (lf 1925339) (lf 1925339)) (lf 1711436586065756268)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515699) (lf 13959618640) (lf 1515699) (lf 1515699)) (lf 123159665344664) (lf 3490067)) (node (node (lf 88521357615247) (lf 9371810772940340330536) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 6051198665889813790732) (lf 139101174472861) (lf 139101174472861)) (lf 15504007367) (lf 3227973))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 16577036300) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027664485213765386246) (lf 7231862348601457147924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2007157)) (node (node (lf 29139004497941) (lf 11544018974) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 936838887815667748) (lf 35737416622121) (lf 35737416622121)) (node (lf 184725470322760) (lf 107763145932836) (lf 184725470322760) (lf 184725470322760)) (lf 17114816703)) (node (node (lf 10404224882845128286226) (lf 810742501127651352) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 7305541231908302716936) (lf 4362543157) (lf 4362543157)) (lf 8523620439) (lf 3293467)) (node (node (lf 53330676293661) (lf 1135009372222488634) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 87970325725196) (lf 4228341791) (lf 4228341791)) (lf 131956697792680) (lf 3178833))) (node (node (node (lf 1188989886728839174) (lf 16107724912) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12416524453) (lf 1062947927880466446) (lf 12416524453) (lf 12416524453)) (node (lf 1477220814650114056) (lf 129752305074196) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 11678351406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564880044) (lf 16577331248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 107764756545596) (lf 14698586323) (lf 14698586323)) (lf 139654084690112)) (node (node (lf 18143888236557) (lf 7084360458003596869660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 84671522357256) (lf 1531963) (lf 1531963)) (lf 13060754226330580041762) (lf 3506473)) (node (node (lf 1008911880453079192) (lf 806229004821676040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356162593) (lf 7305793435686459179020) (lf 35738356162593) (lf 35738356162593)) (lf 9298240007368015970476) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 1112470481216372748) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 8707583856803861233678) (lf 106115288670369) (lf 106115288670369)) (lf 16175177905)) (node (node (lf 95118293049477) (lf 1080962874132160564) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 882803943590625306) (lf 130303739076749) (lf 130303739076749)) (node (lf 22146662466) (lf 6493992592248802672672) (lf 22146662466) (lf 22146662466)) (lf 17114833147)) (node (node (lf 13745439023113) (lf 131953475846196) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 936857582130823238) (lf 103916265447573) (lf 103916265447573)) (lf 15101255893) (lf 3178765)) (node (node (lf 846764701413228692) (lf 6862999535715749363752) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311925) (lf 108860778528776) (lf 68723839311925) (lf 68723839311925)) (lf 16443613413) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3277179) (lf 13221601413) (lf 13221601413)) (node (lf 6912548903) (lf 882803942651101196) (lf 6912548903) (lf 6912548903)) (node (lf 1459221259681833026) (lf 7674737325460087685134) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 2007267)) (node (node (lf 1204243) (lf 10201530392) (lf 1204243) (lf 1204243)) (node (lf 385039) (lf 10737836064) (lf 385039) (lf 385039)) (node (lf 14027432077) (lf 108862389141536) (lf 14027432077) (lf 14027432077)) (lf 16980599021)) (node (node (lf 10268876937) (lf 131954818023496) (lf 10268876937) (lf 10268876937)) (node (lf 2023609) (lf 1062963869255565392) (lf 2023609) (lf 2023609)) (lf 1794139) (lf 3227925)) (node (node (lf 87421577519247) (lf 9372080988917983051816) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 7674512144379207122956) (lf 139100905906333) (lf 139100905906333)) (lf 15504023753) (lf 3211591))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 806232303759261710) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 7674638249566820237332) (lf 127008023060679) (lf 127008023060679)) (lf 8121131061)) (node (node (lf 10182836931263069331474) (lf 131951999451166) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1369129474381430824) (lf 11006271524) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1008921229322191048) (lf 114360215797796) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114833089)) (node (node (lf 10404369013426501148690) (lf 774706007795548188) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543145) (lf 5903597689503081414664) (lf 4362543145) (lf 4362543145)) (lf 6107619359) (lf 3277089)) (node (node (lf 87046201075363972919820312) (lf 8265042160611307880494) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341855) (lf 7305649320498383061004) (lf 8523341855) (lf 8523341855)) (lf 68727060930661) (lf 3293521))) (node (node (node (lf 110512261111943) (lf 878287699444989976) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653513) (lf 806241100255068180) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 7305649328194964455450) (lf 13490512069) (lf 13490512069)) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 13423181896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 12617932860) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 108864805060676) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 33537051025421) (lf 7084387479601361141788) (lf 33537051025421) (lf 33537051025421)) (node (lf 8254873627) (lf 7231844327605877866504) (lf 8254873627) (lf 8254873627)) (lf 8634112179769926238370) (lf 3260715)) (node (node (lf 6644080675) (lf 846775145363636232) (lf 6644080675) (lf 6644080675)) (node (lf 96716463925156082222497824) (lf 108861046964236) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7584145455) (lf 3506533))))) (node (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 1017911383462019235) (lf 1112497968739041288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806208974138999439392) (lf 6051198666989325418510) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 201219084517422)) (node (node (lf 7379454317793297612932) (lf 900827138327379996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 19998916654) (lf 936847138716516372) (lf 19998916654) (lf 19998916654)) (node (lf 13490512009) (lf 96767358402586) (lf 13490512009) (lf 13490512009)) (lf 206716307161204)) (node (node (lf 5838659603) (lf 98967723868206) (lf 5838659603) (lf 5838659603)) (node (lf 1532083) (lf 891820490371940420) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 8707800060372300988486) (lf 14295916741) (lf 14295916741)) (lf 3326211)) (node (node (lf 88521223397525) (lf 783720903766032414) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004373065261234) (lf 7231862342004387381256) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 64328745918533) (lf 3244337))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 1112477078286237708) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 90169483231246) (lf 565315) (lf 565315)) (lf 1974449)) (node (node (lf 918828892453707914) (lf 92369177608216) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877965025420) (lf 10335739930) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679499) (lf 8707601881097975398432) (lf 1679499) (lf 1679499)) (lf 17114816731)) (node (node (lf 31338296188937) (lf 131953878499386) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759972) (lf 16577511494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430052505) (lf 3326221)) (node (node (lf 18144022454287) (lf 9371756729744811786280) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 5903597691702104670220) (lf 103916399665325) (lf 103916399665325)) (lf 15369543845) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 1112497969007476748) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 129751902421006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056419)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (node (lf 855780697969049742) (lf 1062937480976498720) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 7231916400593078714404) (lf 14027448519) (lf 14027448519)) (lf 16980484285)) (node (node (lf 6789122479188201341064) (lf 15301804132) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564823) (lf 16577822828) (lf 1564823) (lf 1564823)) (lf 8255135771) (lf 3408153)) (node (node (lf 855771350710796430) (lf 1026916384095633454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298010295745849426076) (lf 8707556834106585333772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16175112361) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 1112496869630050318) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 7674728321559367811092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852564533)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 882803945067020336) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 7674728336952530599984) (lf 1728595) (lf 1728595)) (lf 16980517057)) (node (node (lf 6862900449933387776138) (lf 9297915703657241051164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 6051198663690790535176) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 3260709)) (node (node (lf 106113677910173) (lf 114361222750288) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 7231916387398939181068) (lf 12819325103) (lf 12819325103)) (lf 139104127639781) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 9127223304) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 84671925010446) (lf 12953575601) (lf 12953575601)) (lf 7584194641)) (node (node (lf 1171595) (lf 1080950779504255006) (lf 1171595) (lf 1171595)) (node (lf 97318390243469) (lf 1062930883168067604) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 107762474844186) (lf 1646789) (lf 1646789)) (lf 8523849851)) (node (node (lf 10671546515) (lf 125356003328046) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 1112503470323793988) (lf 33538930286613) (lf 33538930286613)) (lf 1098995421161226388) (lf 3383707)) (node (node (lf 103914386186389) (lf 810742502201393192) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 7305703361494888349704) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418382426148) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1112479277309526028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 7674638246268285353998) (lf 1614019) (lf 1614019)) (lf 958563)) (node (node (lf 148437156880390) (lf 102264782405656) (lf 148437156880390) (lf 148437156880390)) (node (lf 3288719375) (lf 882803943993278496) (lf 3288719375) (lf 3288719375)) (node (lf 1695883) (lf 96767761055776) (lf 1695883) (lf 1695883)) (lf 9372081034554964132026)) (node (node (lf 10268893333) (lf 131954281152576) (lf 10268893333) (lf 10268893333)) (node (lf 516153) (lf 1112518863621029958) (lf 516153) (lf 516153)) (lf 15101141145) (lf 3293455)) (node (node (lf 2080595983) (lf 9371783751342576058408) (lf 2080595983) (lf 2080595983)) (node (lf 106115557138605) (lf 7305550241306580729868) (lf 106115557138605) (lf 106115557138605)) (lf 6913024071) (lf 3547567))) (node (node (node (lf 1543626759) (lf 13087604776) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 9395658764) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7674566191972782178324) (lf 1630279) (lf 1630279)) (lf 1859763)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 855780697969049742) (lf 882803944261713956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62128917192777) (lf 103365099356196) (lf 62128917192777) (lf 62128917192777)) (lf 1040507)) (node (node (lf 50029859659795) (lf 16912449656) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023575) (lf 6051162634893771505672) (lf 2023575) (lf 2023575)) (lf 6510305367) (lf 3195163)) (node (node (lf 53328528793625) (lf 98967590207540) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 7231844329804901122060) (lf 4362592287) (lf 4362592287)) (lf 1080990369708572840) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 15302418532) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 12013649934) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 8707754996888236507156) (lf 44535120453641) (lf 44535120453641)) (lf 16980549813)) (node (node (lf 117108257235077) (lf 131952670539816) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544936) (lf 11811577904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839151123) (lf 8707755012281399296048) (lf 5839151123) (lf 5839151123)) (lf 139654890127552)) (node (node (lf 8043618172539877081226) (lf 6641611578635998052380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 81372987424776) (lf 12953526425) (lf 12953526425)) (lf 1843361) (lf 3408169)) (node (node (lf 1008894837821505688) (lf 1112466082901360648) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 8707655913298387664908) (lf 17114325167) (lf 17114325167)) (lf 9298240007368016167116) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 1315106070263562277) (lf 1062947927477813256) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 106115557105825) (lf 7305631307199385174030) (lf 106115557105825) (lf 106115557105825)) (lf 1657386792527724592)) (node (node (lf 2195469) (lf 102266124656698) (lf 2195469) (lf 2195469)) (node (lf 130304007577741) (lf 806232304564568090) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 114359544709146) (lf 14027399305) (lf 14027399305)) (lf 8523833403)) (node (node (lf 14429642887) (lf 105565196386356) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 16577495108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430134471) (lf 3260681)) (node (node (lf 103914654638221) (lf 6862972514117985091624) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 7305793433487435923464) (lf 68723570860085) (lf 68723570860085)) (lf 15906676963) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1112485874379390988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7305793436785970806798) (lf 1613893) (lf 1613893)) (lf 111830139851395718072385586)) (node (node (lf 927837190347636870) (lf 117657945423896) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719375) (lf 936847139521822752) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478226382986) (lf 107762877497376) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 14020088513050675347516)) (node (node (lf 101715631349909) (lf 123158724870216) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564857) (lf 16577593424) (lf 1564857) (lf 1564857)) (lf 117661972889752) (lf 3522835)) (node (node (lf 105014166282395) (lf 9298167911833444024360) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 6493920523659648335884) (lf 103915996946589) (lf 103915996946589)) (lf 15503777959) (lf 3293509))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 1062947927746248716) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736542807803314182) (lf 7674584206371291693076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8389599349)) (node (node (lf 46731190542357) (lf 95668115193886) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 936847139790258212) (lf 62125695688745) (lf 62125695688745)) (node (lf 184725470445649) (lf 7674737337554715590692) (lf 184725470445649) (lf 184725470445649)) (lf 140204511772862)) (node (node (lf 10404368998033204142098) (lf 900814493675225112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 7674476113383164837896) (lf 3825639465) (lf 3825639465)) (lf 6510272543) (lf 3326235)) (node (node (lf 53330676293657) (lf 1026930677746794568) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 8707583855704349605900) (lf 8523341883) (lf 8523341883)) (lf 15906726115) (lf 3211601))) (node (node (node (lf 9740205152083657170950) (lf 1597560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342749833) (lf 806229005626982420) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142154248) (lf 87971265249306) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2023543)) (node (node (lf 7822122132367603810436) (lf 12081004596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080969475564880040) (lf 882808893070671932) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 108864268189756) (lf 14295916691) (lf 14295916691)) (lf 138554573062336)) (node (node (lf 33537319477275) (lf 8855247889082935050268) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358203) (lf 6051252706886319079432) (lf 4228358203) (lf 4228358203)) (lf 15504023779) (lf 3162411)) (node (node (lf 1008911880453062808) (lf 806232303356608520) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738222010401) (lf 7674728317161321299980) (lf 35738222010401) (lf 35738222010401)) (lf 9298226494919463764140) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 806229005090111500) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526449) (lf 6493992582353198022670) (lf 12953526449) (lf 12953526449)) (lf 16175177937)) (node (node (lf 112711552966797) (lf 107214464286772) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884109) (lf 891811142845382682) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695949) (lf 7231862355198526914592) (lf 1695949) (lf 1695949)) (lf 16980599019)) (node (node (lf 18143619768329) (lf 12080578612) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 1112503470458011718) (lf 101716973625493) (lf 101716973625493)) (lf 14430150857) (lf 3195149)) (node (node (lf 846764701413228684) (lf 7084360464600666636328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311901) (lf 8707754990291166740488) (lf 68723839311901) (lf 68723839311901)) (lf 15906676933) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 1112496869495832588) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910847266882) (lf 108861181181966) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2007219)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 3154436111) (lf 12013797408) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 8707755003485306273824) (lf 15906480325) (lf 15906480325)) (lf 16980598973)) (node (node (lf 12416393365) (lf 139651399532616) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 1112518864292118608) (lf 1564851) (lf 1564851)) (lf 745555) (lf 3277077)) (node (node (lf 105014032031887) (lf 810743601981456430) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 81373255860236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15504023721) (lf 3227975))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145828) (lf 806234502782550030) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489772093634) (lf 96766955749396) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389566565)) (node (node (lf 10182981046451145187346) (lf 10604183582) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11216124835161333678120) (lf 12013830180) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080978823360118984) (lf 8707800041680603316260) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114734817)) (node (node (lf 87421711769747) (lf 774711505353768988) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 7305550239107557474312) (lf 4362543129) (lf 4362543129)) (lf 8523571231) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 8855274923874838855732) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 7674584201973245181964) (lf 12953575611) (lf 12953575611)) (lf 200118633341028) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 783709907374686232) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524425) (lf 846775146168942612) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 7674584209669826576410) (lf 110514274869385) (lf 110514274869385)) (lf 974935)) (node (node (lf 7822230220957885309060) (lf 15033794656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 12617441340) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 114362363281476) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 18143888187405) (lf 9297996768450533867548) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 7305631303900850290696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876069) (lf 3309867)) (node (node (lf 319523) (lf 882803942382665736) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 8707754992490189996044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8523751471) (lf 3359079))))) (node (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 936823494652878856) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 7231790287708884205582) (lf 106115691421857) (lf 106115691421857)) (lf 1648386740367179822)) (node (node (lf 900812294652502150) (lf 954870333855924252) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 19998916642) (lf 936830094340128788) (lf 19998916642) (lf 19998916642)) (node (lf 14027399365) (lf 7231970438291049119770) (lf 14027399365) (lf 14027399365)) (lf 1693419988264583224)) (node (node (lf 10671562903) (lf 102266258800686) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 891820486345408580) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 129755660517446) (lf 14295916693) (lf 14295916693)) (lf 3416479)) (node (node (lf 88521223397517) (lf 837764099294576670) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 7305649318299359805448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 64328745918501) (lf 3309873))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 738667308125552652) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 8707601871202370748430) (lf 581699) (lf 581699)) (lf 16174948529)) (node (node (lf 7527046286980775231620) (lf 11543969816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 16577151002) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695939) (lf 7231916398394055458848) (lf 1695939) (lf 1695939)) (lf 17114816699)) (node (node (lf 10330428900450345598996) (lf 12483231802) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759956) (lf 1062958370958917683) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101239497) (lf 3162383)) (node (node (lf 2214846491) (lf 7084387486198430908456) (lf 2214846491) (lf 2214846491)) (node (lf 103916399599773) (lf 6051171644292049518604) (lf 103916399599773) (lf 103916399599773)) (lf 130307497435301) (lf 3375425))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 936825693676134412) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 7674539170375017906196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056403)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 104465417232550) (lf 1112518861070893088) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448463) (lf 96768029491236) (lf 14027448463) (lf 14027448463)) (lf 139104664527037)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 5239505895649074839560) (lf 2023615) (lf 2023615)) (lf 14698569883) (lf 3424537)) (node (node (lf 1318945) (lf 837768498280611892) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 6051252709085342334988) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16174882985) (lf 3162443))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 891811142040076302) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 107762072190996) (lf 1646665) (lf 1646665)) (lf 7852433461)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 891811144321777712) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 107763951239216) (lf 5839167571) (lf 5839167571)) (lf 16980385985)) (node (node (lf 8043492070650799079562) (lf 810742501396086812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 6936642379230459625480) (lf 12416622761) (lf 12416622761)) (lf 6510223393) (lf 3309861)) (node (node (lf 123705863954589) (lf 630578718045208584) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 7305703363693911605260) (lf 12819325087) (lf 12819325087)) (lf 139104396091565) (lf 3162463)))) (node (node (node (node (lf 1161964990027153414) (lf 3211631) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1315079681179164706) (lf 12013600776) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 12953575585) (lf 6051252710184853962766) (lf 12953575585) (lf 12953575585)) (lf 7584194609)) (node (node (lf 1269899) (lf 864783491928686632) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1062947928283119636) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 7674737332057157451802) (lf 13490495625) (lf 13490495625)) (lf 8389615707)) (node (node (lf 14429642899) (lf 131953073193006) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 13153894451) (lf 33538661720085) (lf 33538661720085)) (lf 1761367) (lf 3178761)) (node (node (lf 103914386186381) (lf 837764099965665320) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 96766150443016) (lf 35738222026781) (lf 35738222026781)) (lf 13134568224772871192612) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 792710503654096908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 96766553096206) (lf 1630403) (lf 1630403)) (lf 974931)) (node (node (lf 148437157003279) (lf 105563317338136) (lf 148437157003279) (lf 148437157003279)) (node (lf 401455) (lf 1112496870838009888) (lf 401455) (lf 401455)) (node (lf 1794243) (lf 8707655924293503942688) (lf 1794243) (lf 1794243)) (lf 2072701)) (node (node (lf 10805780631) (lf 12885884992) (lf 10805780631) (lf 10805780631)) (node (lf 974871) (lf 13959299123) (lf 974871) (lf 974871)) (lf 123159665344712) (lf 3326223)) (node (node (lf 4228112399) (lf 864783495485456424) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472885) (lf 78074720927756) (lf 139101174472885) (lf 139101174472885)) (lf 6912794663) (lf 3178821))) (node (node (node (lf 2617368583) (lf 1409091) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 12013633548) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 87970862596116) (lf 56630687899719) (lf 56630687899719)) (lf 1728691)) (node (node (lf 29138736029715) (lf 131951865233436) (lf 29138736029715) (lf 29138736029715)) (node (lf 104465350049934) (lf 891811143516471332) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513271053890756680) (lf 7305793448880598712356) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8523833407)) (node (node (lf 50031738740763) (lf 774704908015468568) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 6493884492663606050824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8523620443) (lf 3244315)) (node (node (lf 53330676293663) (lf 1135006073687605300) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 7305631306099873546252) (lf 8523358271) (lf 8523358271)) (lf 126459139653800) (lf 3293515))) (node (node (node (lf 1188972293469052934) (lf 15436636262) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121808009) (lf 9530433550) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 114359142055956) (lf 44535120437257) (lf 44535120437257)) (lf 16443547861)) (node (node (lf 117110136316053) (lf 11275272232) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320616) (lf 12013928496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586579) (lf 114361021104176) (lf 6107586579) (lf 6107586579)) (lf 139654889996480)) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 6493947543058389352456) (lf 12416524441) (lf 12416524441)) (lf 15101206689) (lf 3424553)) (node (node (lf 8265006124671624773784) (lf 806222407751811080) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 7231970430594467725324) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167084) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 806222408020246540) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559217) (lf 7674566188674247294990) (lf 12953559217) (lf 12953559217)) (lf 1974509)) (node (node (lf 17985404941) (lf 131952939196528) (lf 17985404941) (lf 17985404941)) (node (lf 103915460010125) (lf 806234503587856410) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 8707800036183045177370) (lf 14027399305) (lf 14027399305)) (lf 8255135803)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 1062957276212330564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14430036119) (lf 3293449)) (node (node (lf 103914386137229) (lf 7084333443002902364200) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 7674728314962298044424) (lf 68723570860061) (lf 68723570860061)) (lf 15369789637) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 846775145632071692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 107761669537806) (lf 55531042054213) (lf 55531042054213)) (lf 2023669)) (node (node (lf 927837191354310794) (lf 123155503644696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 385063) (lf 936836691409895456) (lf 385063) (lf 385063)) (node (lf 14027432133) (lf 8707745996286051516448) (lf 14027432133) (lf 14027432133)) (lf 1711436586065756220)) (node (node (lf 10805780629) (lf 125357748158536) (lf 10805780629) (lf 10805780629)) (node (lf 1515687) (lf 1062963868517138483) (lf 1515687) (lf 1515687)) (lf 123159665246360) (lf 3178773)) (node (node (lf 88521357582479) (lf 1134999473396580392) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 7231790286609372577804) (lf 139100905971885) (lf 139100905971885)) (lf 1108012517094375590) (lf 3342661))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 1112518859728715788) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 90169885884436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121131109)) (node (node (lf 46732801155093) (lf 98966650126366) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 936838890433151012) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 108862657576996) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114833137)) (node (node (lf 10404369013426501156891) (lf 94568201519128) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 76974940848136) (lf 3825639449) (lf 3825639449)) (lf 8523620383) (lf 3178785)) (node (node (lf 10625612834976808796184) (lf 1080973873275338824) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 6493992581253686394892) (lf 4228243487) (lf 4228243487)) (lf 16846266603) (lf 3244369))) (node (node (node (lf 1188989886728962057) (lf 16913031292) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101716705222793) (lf 806232304161914900) (lf 101716705222793) (lf 101716705222793)) (node (lf 1477224663142137864) (lf 6493992588950267789338) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 991351)) (node (node (lf 7822230220957885309074) (lf 12483657786) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080969475564863656) (lf 891816092325429308) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698602707) (lf 114361826410556) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 15944730714125) (lf 9297969746852769595420) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124059) (lf 6493974564656153624584) (lf 4094124059) (lf 4094124059)) (lf 15504007331) (lf 3195179)) (node (node (lf 1335331) (lf 806234502379896840) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 107761535320076) (lf 35738221944865) (lf 35738221944865)) (lf 9298240007367613317292) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 720652909616037900) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526433) (lf 7231862345302922264590) (lf 12953526433) (lf 12953526433)) (lf 16175177905)) (node (node (lf 774704907278172292) (lf 1026930679290298440) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 936847139119169562) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 7305649331493499338784) (lf 1679555) (lf 1679555)) (lf 16980599003)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702591025301) (lf 13288128563) (lf 134702591025301) (lf 134702591025301)) (lf 14430150809) (lf 3244301)) (node (node (lf 846763051944411276) (lf 8264952085320225423400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810909) (lf 114358336749576) (lf 68723570810909) (lf 68723570810909)) (lf 15906676901) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 11745435815) (lf 891789696731340812) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 8707754993589701623822) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2056439)) (node (node (lf 1812111379) (lf 86871887822876) (lf 1812111379) (lf 1812111379)) (node (lf 4228243471) (lf 10738393120) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 114359947362336) (lf 13758931085) (lf 13758931085)) (lf 139105067180221)) (node (node (lf 10805780617) (lf 131955757547606) (lf 10805780617) (lf 10805780617)) (node (lf 1466535) (lf 15838576691) (lf 1466535) (lf 1466535)) (lf 1007707) (lf 3293461)) (node (node (lf 7010483411371519295630) (lf 837765199745728558) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697964) (lf 8707529812508821061644) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16175128745) (lf 3293511))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (node (lf 10920724715757726105608) (lf 806241099852414990) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7896134315035445444742) (lf 8707655917696434176020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389566549)) (node (node (lf 10182981059645284720658) (lf 138549069316126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1369155862660497448) (lf 11006828580) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1080987069898670284) (lf 129753378816036) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114734785)) (node (node (lf 102815008792731) (lf 6641584557038233780252) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 7674485120582419595272) (lf 8120705081) (lf 8120705081)) (lf 1576329145255411798) (lf 3178789)) (node (node (lf 10625756967207516225560) (lf 8265042170506912530496) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 90169349013516) (lf 12953575599) (lf 12953575599)) (lf 200119438671981) (lf 3375445))) (node (node (node (lf 756688309476966532) (lf 878297595049787416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6789194545579406164104) (lf 882803943187972116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 90170288537626) (lf 14027399367) (lf 14027399367)) (lf 2089207)) (node (node (lf 1677910035) (lf 16107536496) (lf 1677910035) (lf 1677910035)) (node (lf 417827) (lf 16577429564) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 8707800059272789360708) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 33537319477269) (lf 9298023790048298139676) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 7674566185375712411656) (lf 105016045559963) (lf 105016045559963)) (lf 59930162520133) (lf 3326251)) (node (node (lf 811043) (lf 891787497708085256) (lf 811043) (lf 811043)) (node (lf 11806208975238779568160) (lf 114358605185036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8523669551) (lf 3408231))))) (node (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 936823497270362120) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575613) (lf 81373390077966) (lf 12953575613) (lf 12953575613)) (lf 201219084435502)) (node (node (lf 900812294652502148) (lf 1026927927893983260) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 163831125229602) (lf 1112503467102568468) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399365) (lf 103364428267546) (lf 14027399365) (lf 14027399365)) (lf 206716307161144)) (node (node (lf 10268893319) (lf 105564793733166) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 1112497972765573188) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 129756331606096) (lf 16443416773) (lf 16443416773)) (lf 3514795)) (node (node (lf 103914654638235) (lf 8265042151815214858270) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 7674584199774221926408) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 59930162274341) (lf 3326257))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 806234502648332300) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 7231916388498450808846) (lf 680003) (lf 680003)) (lf 16174948529)) (node (node (lf 1171471) (lf 95667712540696) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1062947928685772826) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794255) (lf 7305703374689027883040) (lf 1794255) (lf 1794255)) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 109964048269376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002839869819446395028) (lf 1062958375723958342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101239449) (lf 3211535)) (node (node (lf 18144022421519) (lf 837761897721184296) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 6493893502061884063756) (lf 139100906021037) (lf 139100906021037)) (lf 9003074083391570215076) (lf 3440961))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 936825696293617676) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 84672327663636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056371)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 96768768655502) (lf 806241101328810020) (lf 96768768655502) (lf 96768768655502)) (node (lf 13893165199) (lf 8707655926492527198244) (lf 13893165199) (lf 13893165199)) (lf 1139548161054703804)) (node (node (lf 17044376608787) (lf 16107110512) (lf 17044376608787) (lf 17044376608787)) (node (lf 1368215) (lf 5460866824533992112136) (lf 1368215) (lf 1368215)) (lf 16846119067) (lf 3490073)) (node (node (lf 35736342749213) (lf 1026919682630516788) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 6493974566855176880140) (lf 4362592315) (lf 4362592315)) (lf 131956832239816) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 15033524320) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653543) (lf 1112497969141694478) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 7674737328758622568468) (lf 44535120453701) (lf 44535120453701)) (lf 16980549861)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 1112497971423395888) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8707746005082144538672) (lf 6107603027) (lf 6107603027)) (lf 16175079617)) (node (node (lf 8043618172539944263818) (lf 837764099160358940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 7231790284410349322248) (lf 12416622745) (lf 12416622745)) (lf 1843409) (lf 3326245)) (node (node (lf 106113677893785) (lf 806221308240166920) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 7674638245168773726220) (lf 17114325179) (lf 17114325179)) (lf 139104127590605) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231330) (lf 9127780360) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115557171361) (lf 6493974567954688507918) (lf 106115557171361) (lf 106115557171361)) (lf 7583965233)) (node (node (lf 1155085) (lf 92367030345768) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1062930883906732052) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 108861986488346) (lf 13490495625) (lf 13490495625)) (lf 8389615675)) (node (node (lf 10671546503) (lf 11677925422) (lf 10671546503) (lf 10671546503)) (node (lf 64324987297813) (lf 13154803780) (lf 64324987297813) (lf 64324987297813)) (lf 5839151175) (lf 3211529)) (node (node (lf 88521223348365) (lf 864785697729937448) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 8707655911099364409352) (lf 68723839311931) (lf 68723839311931)) (lf 13134604253569890156580) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 806241099718197260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 8707655914397899292686) (lf 1728707) (lf 1728707)) (lf 1007715)) (node (node (lf 783713206178758790) (lf 109961363914776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719399) (lf 891811143248035872) (lf 3288719399) (lf 3288719399)) (node (lf 1925315) (lf 7231970441589584003104) (lf 1925315) (lf 1925315)) (lf 68727732019261)) (node (node (lf 10268893321) (lf 138551351017536) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 13960110160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1008923978503880856) (lf 3391763)) (node (node (lf 88521357615255) (lf 9298023796645367906344) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 8707502790911056789516) (lf 106115557073053) (lf 106115557073053)) (lf 13208400238163494748198) (lf 3195205))) (node (node (node (lf 4764852231) (lf 1597612) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 9396215820) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504451858498) (lf 8707583860102396117012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9224480056518695862450)) (node (node (lf 46730922074131) (lf 10469965852) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 1112497970618089508) (lf 1450033) (lf 1450033)) (node (lf 184724396580936) (lf 7674728330355460833316) (lf 184724396580936) (lf 184724396580936)) (lf 1040447)) (node (node (lf 50031738707987) (lf 774711505085333528) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 7231754255613330292744) (lf 1515577) (lf 1515577)) (lf 6510305311) (lf 3277083)) (node (node (lf 35736342732825) (lf 1144013272942362676) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 7674566187574735667212) (lf 4228341807) (lf 4228341807)) (lf 131956832010408) (lf 3342667))) (node (node (node (lf 1188989885655097350) (lf 16107044931) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11879653541) (lf 16577052686) (lf 11879653541) (lf 11879653541)) (node (lf 1477224663142154308) (lf 8707800032884510294036) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16443547829)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 11812134960) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 129754184122416) (lf 14430150867) (lf 14430150867)) (lf 1144052859925168320)) (node (node (lf 18143888236565) (lf 6862999529118679597084) (lf 18143888236565) (lf 18143888236565)) (node (lf 864792845361676440) (lf 7305604282303086018568) (lf 864792845361676440) (lf 864792845361676440)) (lf 6913040483) (lf 3457321)) (node (node (lf 1008911880453079196) (lf 806225706286743560) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 103363488743436) (lf 1581121) (lf 1581121)) (lf 8855504637150434525356) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 806225706555179020) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559201) (lf 87970459942926) (lf 12953559201) (lf 12953559201)) (lf 16175177937)) (node (node (lf 17985404941) (lf 900815592314437678) (lf 17985404941) (lf 17985404941)) (node (lf 130304812884133) (lf 806241100657721370) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646729) (lf 129752707727386) (lf 1646729) (lf 1646729)) (lf 13946306041455445753914)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 936857579513495603) (lf 103916265447589) (lf 103916265447589)) (lf 1108003719927611542) (lf 3326217)) (node (node (lf 720662262378037388) (lf 9297942731852075089960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738221977629) (lf 107761266884616) (lf 35738221977629) (lf 35738221977629)) (lf 15369789605) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 3154452519) (lf 1112492471449255948) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463588810818) (lf 8707745986390446866446) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 2056437)) (node (node (lf 7600842271574514024582) (lf 131951596797976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516143) (lf 1112503467907874848) (lf 516143) (lf 516143)) (node (lf 15906513101) (lf 7674737335355692335136) (lf 15906513101) (lf 15906513101)) (lf 1711436585663037500)) (node (node (lf 101715094446217) (lf 126457259802696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 1062963873282097232) (lf 1515671) (lf 1515671)) (lf 123159531028632) (lf 3195157)) (node (node (lf 105014166282383) (lf 1144006672785539112) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 7305577262904345001996) (lf 139100905971869) (lf 139100905971869)) (lf 16175128805) (lf 3162439))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 806225706689396750) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 7305703368091958116372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121131093)) (node (node (lf 46732801187861) (lf 102265185058846) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 1112503468176310308) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966728) (lf 8707755005684329529380) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114833121)) (node (node (lf 10404369013426366930962) (lf 9371954879332323426328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 8707493781512778776584) (lf 8120639541) (lf 8120639541)) (lf 8523571287) (lf 3211553)) (node (node (lf 10625756950164884652056) (lf 126455380901990) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 7231862344203410636812) (lf 8523341871) (lf 8523341871)) (lf 1941613) (lf 3260753))) (node (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416589993) (lf 806234503185203220) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 7231862351899992031258) (lf 13490512069) (lf 13490512069)) (lf 1040503)) (node (node (lf 7822230218758660702340) (lf 12886310976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 12616958003) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 129754989428796) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 33537051025429) (lf 9371756723147742019612) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254890043) (lf 6936696422425988169736) (lf 8254890043) (lf 8254890043)) (lf 15772442787) (lf 3244331)) (node (node (lf 303139) (lf 806241099449761800) (lf 303139) (lf 303139)) (node (lf 35737953509409) (lf 8707745985290935238668) (lf 35737953509409) (lf 35737953509409)) (lf 8523751527) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 806232303625043980) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953460897) (lf 7305649321597894688782) (lf 12953460897) (lf 12953460897)) (lf 132507057660081)) (node (node (lf 918820095354028164) (lf 125357412778084) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1062952877965025444) (lf 936833392875012122) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794253) (lf 7674584212968361459744) (lf 1794253) (lf 1794253)) (lf 16980598971)) (node (node (lf 31338296188949) (lf 139650057355316) (lf 31338296188949) (lf 31338296188949)) (node (lf 103915996881045) (lf 13289021510) (lf 103915996881045) (lf 103915996881045)) (lf 15101255881) (lf 3260685)) (node (node (lf 846764701413179532) (lf 810740299956912168) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11658630518499585720348) (lf 8707800026287440527368) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16443547845) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 891811141905858572) (lf 15503532199) (lf 15503532199)) (node (lf 125908377182341) (lf 114358739402766) (lf 125908377182341) (lf 125908377182341)) (lf 2023651)) (node (node (lf 5570207763) (lf 92369446043676) (lf 5570207763) (lf 5570207763)) (node (lf 97318524477583) (lf 1062937480237834272) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 8707800039481580060704) (lf 15906480269) (lf 15906480269)) (lf 16980549869)) (node (node (lf 12416458905) (lf 131956428636256) (lf 12416458905) (lf 12416458905)) (node (lf 1466519) (lf 15839158380) (lf 1466519) (lf 1466519)) (lf 745499) (lf 3326229)) (node (node (lf 855771900802187414) (lf 900815594529030190) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401697948) (lf 6493947545257412608012) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15503794345) (lf 3375433))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145800) (lf 846775145766289422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 7231970434992514236436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389566517)) (node (node (lf 10182981059645553156114) (lf 11544100904) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1369155863667154990) (lf 1062947929356861476) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1080987069898670280) (lf 103365904662576) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114603713)) (node (node (lf 102815008776339) (lf 6862945485923151052828) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 78074452492296) (lf 3825541145) (lf 3825541145)) (lf 1576312652178309150) (lf 3195173)) (node (node (lf 10625756967207516209176) (lf 135799081689100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 8707601870102859120652) (lf 12953575583) (lf 12953575583)) (lf 200119438647396) (lf 3391829))) (node (node (node (lf 900803497552822404) (lf 1008889885857701912) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 163831125229602) (lf 891811142442729492) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646791) (lf 7305703371390492999706) (lf 1646791) (lf 1646791)) (lf 2023655)) (node (node (lf 2080579607) (lf 1409144) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 1062952878165819452) (lf 417811) (lf 417811)) (node (lf 1531287650685304900) (lf 129755526299716) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293443)) (node (node (lf 33537319477261) (lf 6641584558137745408030) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 87970057289736) (lf 138001394393243) (lf 138001394393243)) (lf 59930162520101) (lf 3178801)) (node (node (lf 11208532131) (lf 891811141637423112) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779502624) (lf 8707800028486463782924) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 201219084517478) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p32401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c73546fb8b0e1bea38dc71b012507ae387872700de02a408b81a103d539e60298e789cf716a42e54e7980aa0d3269ac07100de0d7c69a45e18d5a15ec2f04e779ace176a73ac4671ce339c426847178f461c5a739c50d022e14ba738c7d31cdf39440484e6d88d61342735c13d010f09e4042c085001e021a69dc32f0c6634ec3c9423584e20d32116c235002a08b2734c6670d8d399e0dc834c9ccb000c0364e63892e01fa730c27b0699397e38087508f330cbc3d587988e9720dc3a54e5d997a05cc6494d5b8a6e17446ad85c69cb717442e785730b69396601882730469395e21584b5088539565f78cb102e2321a729c70f1ca320dc38d4afd95f22bf41a64e4f885600fc2224e4d980e05dc6054e33892a137a6afcd5f05c11dce71987729c970144017807c870b0c0c1f283849c9339240bf8173178139265e8817918e5391e18183849c8b0c2407b4e4387ea0b7a720c5a304611e1e3d187869c7f13bc327481b903618ca71ec157000e0a1271dc0350312031407c4e39803a08ba401c803106e1f4a39bc8370e6d38de24884de8e73209439c4e35817a055a719c8350f591d5611e82c487070c0c1c1474983aa1d2441a87549c6301440594e2f80a200b40404e2d83be38ae3ed875b8f461d6a05ac08b016938a61c782829b1f10ac019848d08891f7e6c787de9c4f02f406c4d399a72200a712c11701e5388e31c86430d8d388615588f09c3f1a7c1c14e1d8862193a70dc9a90716268270cc36b0841385e18482129c2b0c6c07b4e139ab22002708c13100fd1c8e3d187228eb3203c3ac4e0f8f020b7a706c773106a1dfa703c0891c0d382e21584bd0072168c2224e098116381e02880b09c0b05fc04a4e038f0a1f62700c30904611d3e407874e9bff00cc0414dfd8d761b043274dfb80ae11ec22f4df9848e0b126fbcded012537d609a8df38a1203ca206c40d083a0d326f8c49d094637be1838305005537b668e85dc9bd709541064de9822e074c041824b05c1379e1ba88f48f0b1fa43c24de5826e09a41a6413784f604dc0414de382f602426f0c1b5036e0d326efc0971a3a176a403c7e9100d377625e80a4870300fc223432386060e8c1928323070200ec10c80c50055376e019848d088d376618080e706ce0c926e6c3031b99375e2b586f29bab07dc68c47258e4a20d438647cf8f9e12626e9c7af0fa5374604984cf1b9f1c8c3d187da9b9b0f941c04dcb892213626e4c0930e3a01c4388c8250e21371e3938dc5906e200a6e1cce51b8311b45c64dbf84e608aa1bdc2fb06f536f629f81ab02a536ee6d880929b731c9c3d7c8370f5d36de38c80909b6b054c69187189b67024421b8db18e461e8c3da4daf8f7620943944dad9a4e02a23d4c7a90f562102421c13900fd1e36416878c8f370354189478b90861e6a343c6750d0d1c16382878b062536ae2c9864e9b2b36541894da9827a01fa6cbc2f90cb2365a6d3c13d03d9365e33a83571b2d369609a80f09a6b096c1978d350ed11e3e33583268e131c243c7431385f20c4a6d1c83f0fbd36865e68bcb08ce2f3a1d6c301075a0d8c33583249b3b0d8433a8d9c8f23366c12f476f902e1dba385c32f0f221c2c41386849b3f1e9c415c82d10550ca618083289b3b097c3428d9b8ede205c4174d9986020d8c19245e58bca0a8a6cbc685062236566c688288e0f139438387e30a01364e0eb8d918e3620dc3ab47458e121ea2093c745024d1ffe40b87fe9b1f20fc3a148198e1620643194d8d907e1e2a6c5c70b0f220cba3b6c7a7105a1db23fdc8430ff51d06092832f1a6a1d023a2c745105a1e9a40ac817102935f634c864e802300640088d7c9b1304f40414d8788ce27fa3a3c7070e8d3616181867d0d4a193a6c1c30106450c9e18083269b0304e40414d7f892e02026bec49701052d4e3fd88430ed10b265a98b4f08ce2d42163c2c706820b226bdc1ff04911cee407873a9af306cc0d7816906060e0c31e834c86430c04190496192c2266c1c889a4870f0c0c34f83869aef0c0c1c04d758cd21b1a6b9c4011ae30cbc69a87a49adf063c6b54d6d81d235ae0448035013d102e20d840b069935a60448299097e00dc0504d67900a1ec641287b09a2300e4688445f885a117a6b2c089007212f40504d6385160282059c08b0165358604982dd1abf1c6c41b87809abb022c05880b3010201fc08883e91ab70db46894d1b8112346a6acc8350ee51bee049871d0df61ec421c477b8846161c21c47018e021dea6abc13101e1355630f84dc9aa7108c21c82111aa31ecc3b2c7e90ec91dd641b87749a9f0acc0554d4d9a4a1d7268fcd1f0ee9352e26284da9a3334640494d498c2e17ba6a3c2551a8b11a46a1c04900e1350615682809a7f007400a8d3d84f2020269dc83f10351ede41a87b69a7320dc3874d378c1a176a69ac8430f2134ce1ee82cc9a630aa430482ee9a5f09b40404d2d8ee620d438c4d2b809e02aa694c2730101349e38c8d25906a1c92691c8350e9134863a58d1f906e1c9a68ec8070fd21c8268dc4b9014134661078d178e3a1d86412876089c3131405944df89be126c2704d158cba1ad2689c67f047e0d32688c4bd0889343e1e581cd0801343633e8d0b848e16d2684c27704ce0d3210fc35107160fea10ac215043e00aa341c6750d05275e33a867913ad) (ReplayFast.packedGroup 6 0x38527c9c5b50b91399e0dd8e669f2315042a18f8f8a023e363f187cc9f1712ec7764f898e3234947b64f87807a3e1625d8f838a12110a7c0c0431ec53dfe00e82309efb07dc108425f9b161da412f412b827604ac1a64f7b850a34b404a4f799a3e02b26c0c02f1b013dde030834c9eeb1c647b9cd251ec53dc60d180a89edf02f406d4f6d809e3d8a7b5c5f90bb53da628684571ecf16a42e64f65857202b23d5c3e50f553d8e0d480a89ec3010c0374db19b6202427afc11d00dd3d762cd8d109eb700b404f4f598e021bfa066c1f7041a033437c4f57897e0a6401b80a49eab12fc14980a29ea71cec38f4f1b89763c6a770c0311dc13d460d580ac842f023406280f1042e00aa7a7c0f10ce203ca7a6c0931b6336c421c4f4b8baa174c3274f498cde0ca27a3c0bd02ea36f2412c82501253a7e0fb8e9e9c2f13e421a8e1701e93cc679880929e8b15ec21c47e78f2e1f9a7a1c24b00e137ce01e8df29e7712ec79d4f418b62171a79fc2010b6215e279ec025045d3cee2d28e4e81f7167413785d081eb03ec00980f49e730174263883701660afc6f084191e6f04fc0f94f35836202da799c5450c9d3cc63c987189d4306c47504f2f87c61eaa794cf2901213cb672980909e57351c72980929beb00f46fa4f298e3a1c440374f2781263c9638c8f239a4a372a412c8250e313b760198edc9e4301442478da89e3f1afc32748358e421c643808d2510693c760fb80971a5a350278dc59b1d1939be4118e6f0e4d3c6637a8db69e2f166c78ac48b1a213c4e1498d649e2311e42224f0f8ad63c3637986f10d321b4a785c3e70d4a1b4a6d5c5991b553c262c58f078fee1f22782c49b0fff12a42f747338ffe1cca781c03d0b363bea780cde1016202d402c8eff85820d3277ec0b100b20d3277dc50908913be624584449def1d3c24c4ef58a7e1f3c3a981529dd33ba42ea85d31de7140c283864e9de31ed439180909ddf18642ce85ee9ddb00cc2848ec69dd71edc3864ee9897618642cd85ee9dcf00e425e84790b461112772c03501f13b8e01b828b01393b86139807c9dbf161c0fb85df1c260a02279c4f301913b7623d805700fd3b6e2b585369db3161c05e842303ee12643e787c50e9e1d9c3d881531daf084406b843c9dab1aa41c24ed38216043c0154ed19a4a02a2767c72701513b3635685de9d9719b42854ec983ee0a02763c48d08853b1602b802a9d87147422e4ec18eea0aac3cb8ebf80160a0275ec1f70e061f3a75dce8708713ae6079866f044e0d9c6c14eb78936027a75ac79310013ace2aa86029d633ac4140473f8e7e2022758c77d0f9d3abe20f8ead8c460a2c13782f49d5712f401c809e9d531b4c3754ea78ad614d2752c4970a6d3a8e3fa87fc9d43060c7484e9f85720a0274ec5a90a1a115a74dc4c700ba0aa405b4e9983fe00aa6aec1831ab93a5e3a286329d1300ec7444e9590221802749c48f01093a4606281649c3f34241794133808602a2094c12902660d326f2c0431d05372e02182b9015535e602180aa8f531ea435a4d63898e017405b4d5d818a03ca41fc6a507ce0e0a41ec1ab1b7a000405448398566180a13ac47f08bd09961328275069920de263805d016120d6055882d80060a02412cd2510470aac69548218342207e29f8db4903b1fc435a481b8a7e1f3a40bc0431a9d203e0178de4901702346bc47ed80a2357237dc4230df51f2e2b38dca826f00bc09b46858112358a2d7c6790b5d10de21184368877108c21d443d884610f221cc423087119d633a868488af109422b444f884a113a22ac42508a9114e212845286230be4188431585f20c52228c42508a1087e1e3821e8f570c0c70f472f8f561cba3cfc7ab0f3d1e8e41687ca8e071e8c381477d8f461df23b3c7a30ecd1d4e3d187528e7f1e8c39f472d8f461cb23cbc8370f2d1bde41b86f68ebf20dc3af40c18fda03023f1c7ed0fc51f0e3f687c28fef205c3fb47f5907e206a37ec83f0df91fc641f883c8fd320fc3fa47c78fd21f1a3d0c7e90f411a5e40786968df3209437c47bb904a1eea3c9c8350f251bd641a86f48fdf20d440547e5906a1f9234bc8390d2d18ce41186328f9b208431947cb903a18ca3e4c81f0c6515c63f885708f8f1fbc2b844998f9612623e2c7c909311e5e3e384988f2b1f3424c47938f8a1262197c797065d1cce3ca832e8e631e4c19740c18e620302397c73301811bf639780c0801b1bf400646f78dee0032381c70300191bfe37f800c8df31be400646f58dea0032747c185013e127c0b24e8d806611126edc42b1bb537760448ddc870310ac1c04167811a059a0b1c08d02c505a6046816882d702340b54463885a118a22dc42d08b502be04580ae816f022c05b46d38cfa1b4a0b2c08d02c9028e04480a2814b0224052409d81120272221c42b0885032618380c8864b0c041924d0b8cfe342a2dac67f0b691186216846088bb10b422e4579886215e2220c42b088111262158448888f10ac223444588561112101c305040502c604580b089c3022c27040a18112028204fc089013d145e34085169d1713147044d11885634426dac175017a36d404b4e89869a04cc18d80f09d0f1ebc3874e858c461bc2741c1ab01513a0615f834c90231fa44084e7f8b2a167c3274207840e036273ec2a90c011c6e41b871a9cd7)) (q (ReplayFast.packedGroup 6 0xd9c190466384aa13543e987d90faa1d7c3c2871105c24354038807507ee0fc40018045008e0474106820f0e62198c38251118fb220442ff5105a20a02aa887c057010144362638e80a217045c0ef5109a02213320d3c04b034e02a2883c139010938e60078e38a20b1cac4088602a2071804880c77d102543fe02b845ea1fb06dc68450fb808643e6268900d00e143de2358e6d201a350a270c05109c1346e0168d1aa1eb378405750f38ea243c63808284a1df064c147809ca1db031c0d78164a1d70d9419050e983260272873c31f04550f160c88417078943962bd822c83cb079441b50e38066111a1e8c2fb07a21e62870c23921bf15bc2d750dd8c16134a86dc617096e136a739c71d0e221c643db804900de39cc2284e4f896a393a86cc37509321e543a787011c790f0e3bd87b30e02201c2c381f71aa60a142ef830906e21ab41e150d7897e0a6c05150d587ea0b82869c4b90d093b1e01684bd1d8d434630884d3219f200c2ed50cd88da10da865c051219338c47edcfdb20d9431e6f081f0a18b012422950c38ace137a860c59d0bd942fe2b38536a17b1b0c2f650bb88f2393a85cc4791e7542de1ac81dca16b12e47ad4f7780be3dda859c4bd088542c641e87188a63143408b8530a15f0ddc69d50ad88da010c38c871d1a4a1c4405580a900e2425c07f83d5046e0d7c3a044498072112280ec043203a01ba855c1390a6d42a6024846900dd412e12d8d9b0ce90c5618a8d8d2095429e2728500a09720a4825470b84a21c2a392c04302661c9484b50a580ba131c22e50a388da133a850c47f0ba1427e30784d0a13b00ec07b80250461426e2b2904c939b000c106496983020242075c6570ce9038e07580e30055259e47d84cb11f12596180896712d227341ca896493a3017413a496992ce0e4c1c88968938b29e41868ac692cf0c0c18089d1138a0e744b35099943606ac50a508b820a070a076c0ed2115425e236806ea12b296c02189f49dcb0c041838ee4a1271f44268483d9a46349441e50918e9e1f5a847c10d005542363a7871f012d422e3388326a11319647e85087892e14d2842cdbb086d420e0218070a10300ec078507f8c2240f283ec2df20f71e148024e799cf2020a22cc4590a6d41e630884d29b5b010c6d650778c1a177283ac02d00fd41ce20f813d03e541c60278452a0df0fa4162506d80fe020411e8fb2a0d700b47e15069898a13626f6cded012d419e20982f0a0cb013c2285063806611ec3f650619b9e134a82fc721012541760248450a0b7374c21b5059823a05bc05e80db0e6a34947dd4fd38a7e3f4a75bc02d1d6e38c282bc76f0f913f0e25f8fc2a0ab08e412e45f58caa1a0a2f6c5ed094217d2829c06b1b3909060158def04820d3234ec69b0d3a12ca7c2c03d08ee3e12828c1b70169413e1568282a09b119c267504b8cb219d2349c69306f51e6e02e84c70165197632e835b07321e6a824c6691aea12ec2855047879a0ff2822c3cb07f90ede1db8dd8870b05741c2504386ba19d46cf83fca08315ac298503f8c2239b281ec4d1202602aa81dc617096e135a81cc1ab0a7e3fcc0545007a00e39b281bc3ed0da51a1601b8684a06b07ec11d8280a0671bdc818c1f7205f07f40fd9022a0334064117502d8e223892815c71b20513f1e7e38e90a047096c811858aa0531f4c80f50278af640962d4824b0b91408e3f4876aa0430624748501f8aca133a80ed00d099d406e09f812d069940660fa86f6a02f09bc14682f49c03154c22840dd9c02037280ac41f05e93b4676887d0a0271cb43ed50118f261f42767c0bd1d9d403e80487678ece2022806c7170fb51bf637e8730a01701247ca500983ee083a803c7bb0fa940163ec84d0a007176c68e8092a003373c0494ef5817a3bd27ffcd250efd3fe67fc8e9e9ffb0aac6928d591ff720b46a747738ee61dea7fcc7010e5606a40564ff78036020a7fac337066607027f9c72d0f9d36e623481331b7210e275cc0391d713f763378fdc9fe33a543ca4fef800601c27f6cef702ad3aee2348eba9cc704e47314e478d3e391a7f5c57b1a213ad675a8fb49fa71f3c3a9877d1fa535466a8820e9fd3092c1774ebb9a8e161c75d494f84aa253a7e9cfd302a53f9e01a84bd1f053f962c3843c9fc7013c0544fe18a2a1172712c43700de13e47124fdf892e021275cc0c51c763ae46ee4fdd844e360a78dc48f1e353e0e2458f829f7314247dc4fdb9c0e0fa47184fd9856602b23d5c1690f5605927ebc27304613f5624087ed898e015c22f87ed08b93f4e00382809fa30d5c33a4fcf857234aa7e6c34705893f2e0fb86f69f93036c000806e9f8f0f940b44fc58e4e1d2c6de46b38fe21aca7e1c293014135c66b883fa9f833a7c68f8d2a9f7f1804408872a9f7b090c2d182029ee3010c7af870d1a4a3dc27ddc1a302653ee623b84429d9f109402781a30dee3b3a7dbc2430aea080a7dac5871a6d39861348e609f670504097834c9d0302c474080b29f630d9c1924faf804a02e4118830901b13eb605e8f969d030fa47404d2f806201446974fab818a05a27d4c4b302d21a9c1c14fa7888611147d2c5951de53e8e18482109f4318242e74f9f8b460e027cec24b0ba13e6e1a983109f33050c19981be9f2f069429f8152840f081c37a4f9582f63cb47af4e158276) (ReplayFast.packedGroup 6 0x2f943088a41147a108c86887970b0615f429d853d0fea1ff4156921f21c20b72910c2ad244148d67098ec89cbf05cc1ba904f1cbe47722afc1a50a7e157a908c0b705524842919c53f1dee3eb2918c17321b148be2d48e67245e18341568601101a1dd4901522f806e09c4916c60d055a180440688131b8a1dd43c385db1a820b7c2bd81f507ea08c418b8cf4a45703140c480f2a45303140c59080a38f0a548e35227898e1194912c05d08be16cc837522380ca017422f85a9243d48867648e131f69487e156860d08463fc4300853b0a7a20344098dc50eea1e1c7da85db1a8244c416e85830afa07ec82b825ca43b161c2ed506f906e41bc3cd521b8aca434290ccdc51f69485e1568600a42b06fc0ad802a82bf0f940af81bea193014401690c8a427200c8e750cfa19e473a908c2df0c021fbc3bf520f82fe076a625c17f0302312a906c08b00a200c46f7520b997a324c7d68c6ca4130b0405a83df05e10eb611683ad05e93cf60098f3ca40f0c041828232a40b01047a18e38a38b05fc65e419b833e47140cd52039d923362900c17f23ed47fe24f84b10be13c06780834723fb016c74051fb80ba20dc0da8e80a3f319fc340805d08c543f614686190b3a09bc8de822d060243f28fbccb1030231328fac17906ea3dea8f9c2c1036e02ba87ecf0521fa0afc1608efd23e3106413b82f4a1fb02cc05a82ef00b243f2725c1311c9547be80084d0a3db11b42338b7aa3d719fc23151e9834215828dbc49b236d374e6e9901ea3cf14fc3c951e5822e092c03a51e386120c7c63691e1823a3d7c00080d8a183186486051df84d6471a8eec53f034a055269ec051005e34f263cc307060605a23f6ca9508ca119c3f68c78a3b702c40dc8e80a3b3185c24a85d0a3af119c26850698ad241a26a4c4b71a91474e36191d2a3ab03140c5803b063e03e28e9c6170bd93cce2a38f32a3a3014470851cf8aca134a8e6d195086d41862b29060a397418404851c9a03607a28e3c31704594716062816aa387129401551c18cde360a77ecde11df946fe3408111069946f633f85c892ef10541784973837234224b5c97712e617ec4b550e5a1ca10e286dc4c5092a436a8ddc1051d01247e48185fd123d417e82f82faa3730c7c1164fa789163e9a093c1c9024d3de615c8f789d733ae422448398c1a20e232ac6550ce9405e30c90169ddf0a3477747c788521f1a2b8c4290ae1030617f80c08e5f0bfc3975191897e46427c1c03d1f051a4e1e986929f7300f47dc4e779cee10e2859c0392165112625e844881db0d9c07643b78cd60eda8dbc4a90be146d61488619217946ce84884d2a363374c2684e018dea1c340384dd39ba610e223ec47d1c013fe615c8ff8a35f125c2e851ad8e32024a17dc2fb05fa0a128d5c1050381380626190da901f400484f461b9fc6380426742178c1a18020d7c273010904de30d84de822b015c2408d81085a04e401780c503063d3c10b80f1026e360c8c9880f0a2a06bc08a480f80ae04dc4078d130d0211828d4c6f90e51398e0178e62a34f060c0d9914d07b607b278cc2ff05fa3c62204c1b3081207ba873c03b21cd46962118db2a347108c17f82fd008611b426887030fb5003639d800ca34312f43424ddd8072377217cc2ff05f2467e08e80d8a33b11ec746505f8e02417a8cdc4bd1b1d37ae17e82f91bd546660249096a32f11ac86251959ba613328c9c18706fa06cc0b15191853602828c7c1951eb5187e25b861f09b538460178e109d173a2c83784e0a31b0acc6b0518b9a4a3d928c4cfb3010536a60288da8a30f06dc7305185a002134a8c1c033091e34f27edc051005a027c75b849b1fb5460614f8d64a2ff20ac3ce517d800635028bdc4670ef53fee3e88d250fa61dd41558ffaa2f3059425380b0a2ef1d843bb51758922436a6aac4b71aa907ae02181eaa2e7342417a51718a7645be40c883b0d6938762178e1ca2db0ab4484516b834202c27d6c16f1f5945a60c480c51c49459e2458e0a9edf05bc7b7516580923d7a8b1d0cf1cd9458612a90f68f931f243fb858ea2bf182c2684e4f890e393a7f4c2a91fd1393e2d18e4e9df700f477d515d897611dc8adc59b08814566019847b08853b563d687b50f62349438b87d5015601c416984d082c3058476a4d519aa210e28abc46920c9455601a80a4a2a71c346928d4ea2a315a426f506d80a23a2c83684e09e5f0e9c797514f897e02927f6c3751fd9453606281629d3310b40308e989cab05d46004e499c9239528a5c65522930d8433a51478f4e20ac34351458d1e1ad20e1c1110385049e07f835b024e41123c4c78b0f113f4632c8fd0a287194c33a51418cbe0c4a89fc68f06f53f466cf8fd0a27b3564141513b8d6a1fc44144f799ef23a7a68bcd170421410e3299042a2730d1c166513783ee083289ac6c30be144ce388806c90cf21a4433802a9d1f06c40c28e8f013e006c24d80b0a0db0fa48364843805e210a7ffc0ad1ffe0b7a898c2dd06b20b7a897c4ef0a2d44b603f85c500f944ae0fb8d409af7098c2d98d7aa2530954170512780ba00aa892c1891ad5447640b82b32239424e6a78d252125448e05e8fc4a2430aac88fcd4f223b3ffc16e5117806e445a88dc4b91add446601b82950141445e14a80a4a22b1f54889c56509a913662b484d88e0b))) (q (q (ReplayFast.packedGroup 6 0x16c02e909700e23d7c5f2811704962ecc86286cd213a180c18d82a9248a02d2510c4d10fb220445188a2d01660aa430086030b521b3413a8be48d9b13443e987af0872433433087d50e221f443db90f720ba46642d684e50202048c12d87691b161b3440c49e598021fb44f28a2913ca300410787ed143a27a45a54a1d8c2228924f2c9e50fda083c5a48c010846184450e8a21213e1f443e98dc50eea1f643c288110f5e433421c86610afa2d4e156904f0f26177416f91310c061a3c1c784e71d2e411a4e8c4c713a1091e263906f048e09d24f2cc010fda27944f4d09f0fa61ebc21c857d219a19843ea87110fb220443c287af219a1dd46e2861108460ab417d82810506485c3cb85dd22620b7c81a80030d1e0f1c33c84e7212e1fd408d873093cb0814600820f0fda27a44f2909f0fa21edc3ec87d30c222ba68888b52930f00ec923434b85621b2c301420f8fda083c1a58a4916762ba491c8fdb15ad0d2e10789870c7e0d241a2834b24de00b4028808b058a080c75b8e31015e129490a526f858a00b4028808b1d6e38c4057849b094a02840df815b042a4982936c295045d499e36386ea930f083c3f68a55130e28ca888c4232221261e5738a430c22475c3e987af0ef628ac6e2867f0bb615ec139889d892e1732107c89d19da22743f6820f24ce261a935cfdb193d499e91c860d144a336292fc53f21b143260288e628ee71dcc7644fdb8ef648fc3d94987913a2ff2107c89d17fe00b459b9239092e38bc8648fdb0496083a44ec7ed130e497c44e926719553f361a18fcca4cf184444e923924cd49a62c38d50a4cf2894650526587be0ebc210525d8a7e3fb291cc49704e638ba88ac3991b2d432e0fa828098eb0c041828230913b00b4028808b092e38bc03f8273025e497444e90cb1fb6126c05092390c16108c63a877b0f62445263acc751fa6444a44ec4330c76192c6f78ac70b4e161c44e525d9c5e00b4028808b0c2221846f7925d1cc148c629f9230a4c708741b283b30641497e92f8ceea4c3125c717525f8fda261c01680510116125c717807f10c209a46f78fb30c1e497612584d112721f642de8785126e0b7415480af07da17f449d4e039c060b7292dc195013949663ea901ea4af1f4c92ac7752255261e4c387ed0542125c47c52538c1246ba4c3c273130e2fac3f6909f0fb220443e987af0c1e125c21c8a3d8af646224c3c7ed147a2f1c4c3925197aa493e2c38dd2a49b0aa47645249892e3602922ca2f1cce479c5df49878c1628f41398497130e2f943f68423248928f63f692491479492e0c58168a49318448eb87d308461f643e887b722230ab48885247845e08c418f82a2a48b475c3e987d90fa21ebc40887b7087215ec2e685a9089e17fc2ab8792a22320443ba828122221e5a921c3f520f9483624b91898b9a2f362d49216947b18444c387ed147a28945ec4a41892e462251ec205130e2f345208a3d00ca1fb484f87d916a71e142b28b5282bf042c0af51118c06000c2ab8450930f0144045842d130e00b46f78fd4930f131c02887ed130e2fac241845f0c1e427c2d48a1f8fb2280e4089216930f261c3f68a0317aa287c3bd4a298c222f14512c5871ced280e26380510906117c2d4898700ca1fb450f877b1452289490f4987898e10b49068987090243224c3ca0317d61fb42118bc70c16444c3e891e7177e1594216920d0062131c028848304e6117422f80830b5216cc0a085212222399c4c391f98ab61e4a501ca0317a6131c02887ed0902117c2d4901f0fb220443079216a00b39f46b14acf83423a6a501c6110fda40143088807085a48340188481098e014422f845d0bba1ab413985b3010614847d98a031ac60f7c1f686ec94070fac1ee86ec8fdb1fb45678ae7140628242348b1a940711b42338a0295cf131c8fc4acf8fda2ccc340867f08ca0144230846714862cac5738e2f0c22092c1398acf0b0e403e80785daa48348d42348fb519a548fe2c39227900e489c2ed52359f6a2e1a913c7010eca40241698ec8943f1ec43ea8a1f178e484e30591ce943f1ec43ea87b3100e18448e78fb517891fb63f68b2f08ca022c2368467143e284c4fb89f313ce27fc308842d00ba37bc01b91cf13ea48643e94a1f8c9618ec219808b00a2287c51f8b27005a38bc6f78273159a169c65dc58710d5287e028808b085a48346f7802d14a628bc50f8a270c22161c9098d368fdb489c3f68cbb246948f61568602a477340c2348b9ea46f001c06f4505831200dc7a7908101e60c6c2828e670c9e151c81052359a0248862348b9ca1cf07fc7334cbb8fda119465d802d1c5e3f6c864824b04e6083e24d80a100a2398c91c8d070846439c1078ca918b248cc640420f83ee083a8d9c53f1d69439e63d8c9f2466314a75ac4231d6932ee3f68bfc994f160c8b74c91852a439a11ac263046931fe063816a98af48d490e47ed88ce11b491387ed17312d4e30882ad243e434416e913121c22d4c82a47eda44e48dc01684652192126c0508fdb02da38bc139805108ce108c73192390fda329c62b923318fd1fb623387ed197631ac64885650c1e46cc7d6420f8b0e3ed43b3820e9fa7479c3e847ed88ce488464e84230fda0ab40d28fd2a473063414f523788ce11b491384331b422fec5f28611239e1f643c287d30aca) (ReplayFast.packedGroup 6 0x324455c89df16de46cc5c24ab988da2e824f4c46708da11946d48b9900ba277e26388370f36117c0db8df88f8b00b46d44153818e083c4ef8bbf13d2054c01b8c9108462ae466287ad0ef5054e4f48bbf1d1e108c6418ab90c1614fc3d687d10f8a1f3c3bd90cd099a1eec3a98cc509f2158c5f0883719d2417428685532082054c09a8c5a97c33a3c64181a1036a054c62d8135031e410429b80f309ee11fc28b4153817a054c0b68177013a0a5466f4aa384963d9a4f4cbbf143a184421184d10fa227a401b8c9123ce31f24f4c61109a21f4c3d784390afa433433087d10fb220443c281c508463a3c3ba8dc523ce2a8c4f44bbf99de183c5f08bbf1923003c00981b1030a45e25f0ce8f0c1e2efe21184d10fa2479c64b49df818e083c4ef8b8d018e274c10749df93be274c5cc824780ba091c3cd4a25852a43a24efc9df13a618445df8037144a2e225dfc4231d1e18445b882ad0a7e479c3ca8eb10f2e1f4440880030f721334301855108a12ece1568abd83ee3ac24efc9d31741275618c836e93a700b44a9c4971b51083e107846708ca2fe4498c4c72449083e5f4895300ba2fe4063820f126230024a9c20f018e3004308842309a21f643e888111262479c5fc8bc104ea06c42d490049263184426887d30f5e433427c87d50e221f443db87eda0ba46642868117208114c638887b70a6109d62638274841f083c5aa47138c061534266420f949a294410780c7027a30043088713054e125c04289d50b86274c3a4c58717b91c4e10780c7027a30043088497010a09ec1348de1082e07c42b184cd0fa61ebc3bd8bdc8cc709a424b91bf0a69083e06381c980a204f477040c78fda083c0e480c70cc5077e0b9811d061a389a063c0c719d9069621c8d670bbd031e65e8b9d1a0e2af466c80c7173a341c0d28cf507ea077c38a87850a0b18344f241df973a341c06381a519ea1c4c08b81df19ea0fd401a842316662cbc64980c5031203cc84084f9063610dc3d68749018a00d4045842d00ba3a6401582010a091d263db80c51a0241743c985390aae3a440b481bb107e1084498471387ea01bc001874883bf397c67a41a593be2ecc3d980030e023502063cb9d1a0e031c67a83f5034a1c3438987b70eb231b408e817d03be07540d0855320ba20dc68041a598da0fd4683811d02fa3d7c5998b2f034a01040248c931a02131c23f845f0c1a16a42d9922f24211d263068d411c1a2792063cabd19b21d2464989530e1e1ebc21c857b031a445c24f8c7916662efc13182711cce05940b380c706fa0d324a9c18d222e126c14a803712a52efe0c69117093e31e414a80371e7a471c11790e702c9254e636811d1ebe01d402080490496340423f845d08be254c28a85a9245a050a3a4c1450e921c3c3a5920a8e930a540a28c6d241604740b7874d00ea1ce43d8824b23c643920d2c1a50e923eb25d9c9df1d0e01c4037824b022e065418f8c91004a420255ec77b0b0e09543da8d510e2e3fba514c31f032a00dc07a80f9022e009403a824b1921277e21c84370af613e44ef469780de01c408b824b2139198e5fe81c9841e1fb434b81c90cc628a455e8c9916a7182c5124abda03e1f4c3d7877b198928a60e48cab0392198c01b8b8d0846022c80f87d30fb21f443ea87db0f5e2044388875b219a10e427c857b14522ae462d89df018a062471d8e251dca0c6c02487930a7240840b481bb070618f47338e9919d12ae68f38c829453182c21c857d0b064334211811d09f628a47af8aeb15de01d402e84c708fe0114023856508be1e4c2d4853d0bfe18cc367855b216e1e62514c11d233233a2331ccef0393198c0e48a28943305dc71a41c99432072433187d30fb21f443c288110f5e10e42be8583219a184421187751b8a2ae455e8b52945b417433d89e985f62d4a331ccc10393286451689e9203e1f4c3ec87d10faa1e143f2871119ba095403a860f0ebe09546f582e10392074c33186770cf61582574c2551b2d29560fb830d041928b650c89e91459290e30890d4946f15ec73b4531a0ba14c48cc4a2d9432407c3078a2d0fb21e144f58cf6945b1f4c3d784390af61f543888295240a28b43ea87110fb2204408e91990c1e3414263847f242e16a422f4a33849608c2518c4f9213928b63e987af219a10e42bd84f913be31c250cca1916fd28a630884d0943328645d08a1d171128862728f8d214d28665d0901f0fa21edc3ec87d3040a18445078a0b15d1277e01b829513bd27ae1fa89e5855a0b7a4efc195063e24b607c802504651f5e06786f48e1706247d546cd8aca077234bc20f0fda1a5c19c83450ce619f457389eb1446295451989df1486184481f80491d7643dc3e987d90fa21f54515824b04b21ebc3c287b70e22433421c905d23323d7c27c86610af6040408b8a19213a0c7c51b842107ea390c498892d07ae1c2a34bc7ed180227945e39251041e27945a68bc7146228b460087ed0846081451084c717ca01242b2901f1ba6182c8e687d90fa21f543eb85830afa43dc8f384f910221edc3888bbf218a41748cc8f5f04721b34272810102462ecc301825b23aa1da45f08d8b10320f3c357853d0d2d2886102820f13ca2d345e38a31145a30043f684230c1613443e987d90fa21f543d788110f6e1c44866843909f215ec2be8a210082)) (q (ReplayFast.packedGroup 6 0x261c0e2842301261c643db87210e0220443c288070c1a28b20f4c5af03d2190406380930e42201c7da8a07140a108c5018718930f031c32080930e321edc390880703d216bc2118987246a49049358f4d210a1bec2c1857d19a62b4456a804920ba1e4c83b8f95150313943468f8e930f031c2d781e90c822a04049871d0e721c843808785100e023c5698cb70c1a34dc1568d410af60b74001800703ea092c59d898718cd2cee08e817b1f2a10d406d4ad3818e16bc0f48641150211a404987190f6e1c84408842320ba1e4c30682ad153b155c3014a81840a024c38c8721100e108c5038a0514071e4c69b90770d1a160c2be860d10221e14156921705ba44c482a853b20ad1f5e3eb806e9077047485447f980763852383c5a9218919060f485af018e48ec5cf8d031e562ce459a84230126421432087190e3a13ec27e87b70f62431421c856f0b161e4c3f9853d103119067958093210a1c6438e87b70f62431482e84390ade19841d9c58b0e0e1fe20f4c3b3027a01442d780c7086620ec24b87c51cc6021412581e9036e06d40d8864115a646cc54e41e9827a014405782a903d22a0404b41e98c1a05b40f483ef05b61e046e28be08c8309ec1348497027a190241dc3b3027a01442d78423166e2cec24b87c51b52021466d801304d209ec6f08e09015e129c1628bb307c614fc0b58c94876716bc41d83b3197e2ad45588481098e488a1d9c83b0902131c028845f0b5201942d780c71716024c3908a031076131c2408051018e16bc5c58e2501261c84408880708be16a43068d370c020ecc74d4e2581261c8424084c700a2117c2d480651dc2280e91f8ad115aa487a441c171211a280a41dc5af018e2e2c41d80930c1a125c3908807102234dc7da857b193e09cc8c4483b818e2e2c2d780930e42201c5f080c70b5e2e2c04987211076389409c8497100e01440188273110615ec69b4883822e024c38e87390b9a220c636817b1f5d220e0458e870b6a342c0ff88829d0f10c4100802a9c4b38940634e2781262a06390880717c120ee0638b8b01261c844038d37018e16bc5c58e2701261c7c3ac81a1022e04e439088070e32108c2c385830afa0ecc5688ad518a61e4c5c7817b20ee14ec40c81d510760fd435a43b38af604e424b80c700ca16bc13985cd0b520ecc0bd8a80876715ec24b82730b9a16a402880c701261c7c3ac81a1022e04e438e87390e32348c03285af011607541fa8cf5241606ec1d98a8195022a1490f4e7d82f631b2713c0c7171638960498721100e01442d78ee117c334dc2c38cd895af0c0407b4883a38602d21d9c57b006209cc63a82730062045c24b857b0b9a3ebc33f8fb303fe08c4117802b06120ecc441843501c12b4e5698ad71cc12e3e29e8792971716bc6834a0382e23e5a2d7c0c708462f84232846d08ce16bc5018b8b171e01742638cd788be32762d48b258c16024c39087191ca220443c987d30bfe15342694a03818e2f8423285af1406108c67780931ca21f4c39088110e32131c028845f0b52182c5924c6b99de2cae0498e510fa6484a501cbe108ce33a42d7c60f018e2f8450185ae964b1e4c59290dc94071194263805d08be28062d489fd9406024a331c31706dd16be0638be108ca119c2d7866308da2e6c0498e510fa61c8440888070e3228044fe842309a61e4c69b85dd0d1a160c2be854d0a76180c2ff87f5055e1ff486f466396de04f4042824b0cc61e6c1548d608cc7092c09e80511656024c3908e51100e1e143e982dd055202bc0db84d30ac609ec3318fb515992cae1258051164e2cac6b0826904f60aa487a45af818e2f8423280930e4220442d7805d098e117c3cd85a91cf916be2d780c7012639443e98be1239e47b22d7c0c7012639443e9872110221c645f08465084601442d784c708be16a42698793164b15342ff45af818e16bc049872117c2119c5928c6b247e3272635ca3d018d2c9606385af012639443e987211022201c38c8be108ca108c13984d30f2634dc2a6857b1ece17fa51ed061012516be5f0846708da11942d78b9b17021e6c02e84c708be0aa42d491cf1d2a1f622d7c0c717c2024c2d78465098e014422f85a91407280c39045af818e024c390870117c2119c2d7912b19ad16be5f08467018e024c5948b250e3a1ec4390870110221c6402884231dc204e46358a3d087a13ec27e8d41242e413c81a879303fa16bc34a8ea2947b09cc390881108ca28f26f5c53723ca1742298c093210a1c6438e84f90a612f866f58cef0c162f826fcc61123dd37ae3078be09a530d8c1a64c918a46118a320ce61237e18d4320850b0a652f868f780c693bf07fc10085b48f8b00c4694420f9ca240a20a9c57b0ba1031e06389df08ca083c3e28153173a11a44988d00944b00dc5124bbf863203d25b7c0311b512db66488e8e93bf054c063820f13be2db45b78037192231ec7ed8c8096df2db4063820f02a63a3c6494b6d841e277c0a98b6d006e2dba5b6c9df02a62db45b7ccd91fb633b25b6c0c7041e054c5128cf519da108c1ba904f0e0214fc3ca4ab9826a27a60c780f093bf054c683420f97fa054e0638423041e054c232846d08ce277c55c800f005a32445c58b8f16da09d43cd853f0b520aa44f44ab99b522e324f4c60b1fe1277e233846d08ca27a4007802d006e) (ReplayFast.packedGroup 6 0x499e83285531fc5441e24b9106a4a3188c923c1530871491615f82c11f65490615282eea47f015c924523b989633d256bc30715ad48d62b18497215546ee24984da86170c2c82bcf4d1d2315ec7484f9b85123a3a748c2790c4646ba0c5c18b1d213e3e20a82f49d9b125c6974e9786020c141154e8f882a4752313c6272185389624991069a5319fc2e74b6582f605fc5b24c39a37602c256acd2b0bf241c2568c17b16d52a7e0bf8b90950b1244747430b93c60c2a518cd0b0b91281668485d093c7124474b47078c4a1c1a384c67306151c1e24885d08ce7024c38e87110922421427c8f4d0af6389218dc3011a51072e0498e510fa61c6469290e70266072c267430b9d9a1c1c5188f4d01261c743888709196e0c6c13786731ac61ce439087010e3215f42c190850df60b3c211879309ce0c2c0bd811d1f2a0be48f08075000601240238353050a2c6412d869520ad0c2e842842301261c643c984e70e3a1ce438887210e023d342be85830af61bec17d8b8f06162a147c7430b8f6e0b3c8728cf51a02431433c830a8ce73d342c190850df6108c33982a901261c84416c701105a3e52339c2a901261c7438887210e021c641678281000607ec038806f0246096c3b58da30f2614ec280431b84de0c6c3398cf501261c7439c87110e421c0438c90851e9a15f42c182fb0df60b3c2118b31061519ce1378289245d0c6e0d080930e3a1ec438887210e023d342be85830af6421437d82cf08460aa415f8a0519ea2a7c17d82810506000c0fd837300de046c69a867313c6399c18d8f9515092a7e0bf80930e3a1ce438887191a461c8438082fb18722a7c1854a05857e0aa404987210e021c6414490e5239a08b4140830100063e545438e6714091c2651886fb196e2b5456880930e3a1ce438887191e9a15f42c19085059e108c18586fb15aa2b44049871d0e721c4438c8f4d0afa160c84284230f262e3c29d863310321c243ee850102f604748f08f9b00e90c2e0bf8793171e14ec3fa88190ed61f74280811d1f2a478403a80470616096a917c62305d936460eb8d91012148b631185c8946332dc22a8cbc86370c6c09d8a30a45305e461c52238af63ebe23f8f458c46174261cc375050a001c0a842ed882a0bb2383ccb70e0e40145ae4707996e1c1c02180930e3234947b186fb08aa0b3c5588ab51f5d308687287af1e891c1e610826f1e9a024c2bd87190f6e488c61c86230e0e1722912c62312ed428602180931e9a1c742bd871100e2092c85052238c4630841378f4d0af6428290fc1050285115622a85d7011e107c311856b05e609bc20f86f10de61a64178903703de0ee415252158b0e3b24908d177201147b631a863d0cfa499a8f2c1b102d5478e31182f28a93152425951df8a7205aa22ac4550582107c3118f0ea3ab09bc31182f49d13060c74451cd8512477a825c3612095471e30091c390221f648af51b38b0e06923c7c3c10f1e0eea8c4c5a70b9945e600e801500fd3ec63378fb0a27b015c2305111a022457a744c0c51d11443e0988086a1eb11fc49c50e9854a47c2873c0931ca63d827d7cfaf0125439614491b8962f104c58b50b78af63d3284ec67d0de13ebe02187190e3a0aee6928711015202ac15d806e97c32f840f94c218df630825f0c10503dd281e3ea915e88ab39ac7d78455211a15ac3118be108ca45445c38587083e024c3908807140d2f86311909d22a22f8284ec6fb09222e1a846c623083e024c390880720b715ac37986ad20ab182c2ee50358c16176a810c56b19a61bca802c2b910693fc637886f31fdf1a641f586d29fb7144c2964faf9cd63ebc20f826f0c460bcc15488349f5f11545af4835906a024a7d5d05b09a13e36241910e9d9b32dc5ce4b1785120bd222cce6b16bd115622a8459162e010c2328623083e175c21980930e3a1c442b586f10de61a64669824b00da045c29b8ea70cd235d4277850b03223b32669cebb0cce174258bc41f01261c84403856b162d116622a846d0ada30fa22ac56d08aa3e3437d80430846024c84287190e3a39443db87110fa601bc08b845909f215ac29b904108fe14348328cd288b3349422c4f8d88aa1bec6114eb788fe30ea22aceb7008608142b68623059e024c7a690850e3a15ec27c871100de01c42b584549d9b40dc0f64ebb8ba2173c2b985a6962f1194311826f0de61744356857b0bbd116626780a90a9e1e4a22ac24b022e010c38c87b72082172428685a908aa116472887d322be010c38e87110e32349458b8b19015235e415dc0ff07aa0aec69a4eb79e9a15ec311826f0ba209bc7a6857b012639443e987190f6e15b4311847f0b9216a48af90c5187136de1ba8179227a36da2b6c6230ada38da751c4a5093a137274dc05d08b93a5e31090c29d2b19dc33c85fe9d1f18842e84e77863e48a23e3c1fd0f8d389631085671bd5385602887c496472b9c5914e098c1639da518c439086e15ec5184cb78c1647ba5f0c6fb170d2e2e0ba91e71b6d2cee65f8587193d037600381f501b92b4e1ba913c95470c241164a2d892e1f122d7c1391dc1031e2d780c719d9281e76686f2940b479c62246ef8ad61bba501c6c90dd9261e2b586f0818f091c2d780c71a011d0e55182dc8c83139408081e9824a1d0c6d18500818f190406381e908d23d342be8583210a)))) (q (q (q (ReplayFast.packedGroup 6 0x9e44b58d2d0c320eb2696c96b061634f46968c6f2056313a696c4331a5e09e431f896b061601443cd8085022e34fc2118cc102f6025c72887d31a5a3ec4712909b19b53ec6028817b012e39443e98fb1015e05047d98e6707be0bcc30491ef171632527d8d01f166d38960bd80970e3a1ec421c87390e321edc12485a908a6000406c820b11d134b680f8d0292d710cc232896b16bb138415f84c50c3e34bc13c8625010a18fc26f8e5b0a423a6a59dcd2d1d9125ae4b5846504f20214697843300a205040978b3b15ce131c74d8e810a4238941488619165e259e4b388fc9677119413c896b16ba0a4430c8d2916752d762328279010a34bc2198b5d057e0b0431f8fb30c76192c68585a71d6f188c2e5463f8cfe18d431f918896bb25ac20a827923c525ae2328279010a34bc219896b16ba2b9c41b879b057e0fa413c8fb31c4b18ec3118eba96cb09e49204b5d92d611946978b5d0c4609e4047924096bb119413c82bf0c4634a472d496b88ca09e40428d3d1cd618644b584c7106e1e6c74d83e9020a0afc0a0852116ba023c0cf8f0d05ca23025aed20115f92cee17782bf1cb525ae2328d3d011e39ac0cf861900a209e40408013010a045c6978141025e0c8459d80b3015e0bbc17984a703420f7c1f781bf235e05a42f4883f0dd2158c4b584672476025c38f875903b232f24b5c08f033e335465c8cf318d20c340bf896a9677119469482bf05820d3458f8467165d2a3e0b5819c95172d947128b608ce70c7c01d8672925b3ec4115470799ee05fc6604673887210dc2bd84f91259051e0a38b3b15150eb68178092848b0a341d64241848209141a6432d84de1c1a0a3d0050ce60cb45ce8b5d01261c743d88439210a2a2c1858423059e2a3c0a34b5d987e0cb6049871d0f6210e42bd87210e022a2c30c905f06160b3c75b8abf065a2e6423f85d104de2d72196c0930e3a1ec421c908508462a3c1964eb7951618645af8eb70ac6374275bc0930e3a1ec421c857b0e22421427c85311d6e37aa033c20d0002019c06c4a8f8cc2024c38e8711151e1c62712cb6503022dda1d6c61904de16741d690c0973f0cd47124a8b951609e45cf8625092a41c6049871d0f62491a817c71d0f6230f69358438973f0c2c68380c1187a2e7c1858cc11e0b083c6f14e7b8af6494a61ece6b15170c2c5d080c1151649f4021830b173e3e546604b9f861631c2545c56d018249f41858423059e024c84287190e3a1c443d884390cc22a2c5cf8c6f151f439c021908306be2a3a545c1c506160b3c5d08093210a1c743d884390cc21c4438c842321ce010c841835f15162a3e81887d695172a2c54790ac963331c40c08cf68c831ebc06984368183190459d80c08c8303043208b191cf642dc04987210e0230f425b86191e0a1f2a810c4c30f9539ee58c864121ce045c84284f9092242fa712c33305992c660608641019638945ce81479c4a186482f90e70126010c38c871d1a4a1edc388908321422c647b181469c4b417c0498abf0e421c041968b9908fe23e461ec28d16bb3a7c5c4432d83960cb20a3c35f008635e40548237028d2c6633c90711631202e40581648c5b15ec8da432da10a024c38e87b10872198438890e721061d041af832d0c5a07a2320c0c10c822cee049871d0f6210e42bd82790c3246ba561c1f723e9190632086738ce62d7a320c641187e024c72887d3203e305a320c0c1187e2b0c0e2908501261c743d884390cc21c4438c87b701962d7c61d8d43233241741af86409587024c38e87b1087215ec388908509f2186423f8ac316ba15ac6f54ac396be421427c847f01261c743d884390af639443e987110c32428c2b18dea94cf2994533864e865f0a4485e40c181820cbc13c8e2515852ca62bd8e7a958709e41858093210a1c6438e8e5109f21edc3d887d3087215ec91a84972492015c9378d02957f024c72887d30e321edc69287e1a4ce133a3efc279247d1dbe69287b724cd0cbe06082791c4a0c2c620827901261c6438e8e510f6e1ec43e9843924ea15ec24b92490b96010402b85a908a630f2060c0c124fa0cbc18582cf21ce421421180930e32010c102871d0e22420c3d8843906be198481786f509d21c8438080cb0a020d7c81787e10ede096c11b82808e83024c0e590ac81830304339832f86162e820a3c0ff07aa1d02060d27d061603040a38b9f20562e020a3c0cb0616024c02187190e3a34943d884391ec62afc59d8ac3215903061858ba101960c2c21180930086051c78c80c11a0e1c74388908304961c643db81c5086642b433c9071165211fc20f902082971f7c09240c1a10a024c38e87b10872439c388908306be1c6469280430616108c30491ef19b62ce412782091af202a437a82bd01fe13a419780c102961e4a0a3c09301960c2c0a3871d0f6210e42bd87112106092c38c87b70b9217442d4907108fe34120a3d0e701261c74388908306be1ec421c87191a4a4214021830b084618248f78cdb16722cd412782091af202a437a82bd01fe13a40a386fca50f060c07852858af6374a91ad235099d4a0e241845ca503167471c85aea4ff1674872527d8616310a93dc6b90c9d49e636186f29a63010c84184d10156092c698527785520bba93ac60909a149ce30c8f04a4e3125c2e5526f9ece41c2935c57b235d) (ReplayFast.packedGroup 6 0x166c2e34d3b88d6182c8af916321ee1f442bd824b0f6e465c2d4848b1d6d34be23580490126402c8f78dc9196e1c64304824b0f6e465c2d4848b0b96166c6384d298bf23b22103ccbd17fa31b45188a8b023a39f40248425012e1c6438e87b70e221ce47af806d08ca092c10380b90856112c043808b0c4634a42e885cf1cb616a41a3833500b6090c22b81430056143421f853297f70ca43378bfa951728c451d8a8b1937021c5bf4a8b9516021c5aa8c9b195f166c8da4c9b833e021c568844b0b3618645fd8b6b118631461868b9097f70ca419083650b9218e419a85b49517021c5aa808715162e845bf860b15a202546f68e510d5a1f4c86e8563082a188c3794a8b810e067c5458ba10c16188c4664b838976122c8ad4a31810e2fec5c18ccf18a2326c5188bd697f72fb45858bf5196611ac8058c6496172c2c0394bed810e2e5a5ecc57b1f3928c6235900a92e701248058bf30c163d7c80684d0856b11a4805407389b633ec15a8073006a3f0c6834073997a28ec68384bf0526028c050816d001e25cc0c68c93009211a42128c6d023a02f40fb86f50e1a1cd43d6807301b2082c21c497399ea0664234844b18da07dc1868d530af62cbc30c927312e617bc8ed85d304ee28c25e1c0bd06ea1be43bb81408d2b1c042b842b599f628ec5fe8cbd20be040e598804908d210940fb908501261c8438c871d0e021edc3c986f50e221ec49018141218a4174273810300de10e415b82b50d2a16ac09185891a752d9681290c4801b00340ec497385e20bbc05783df12e52d760fb87650e0208347f48ec8955b23cc38288a4952307dc40387650e02177c10883930281291e5c88b710ae30dd40a041f983f215c23b9c5a90496173a26dc4db13c61dcc66c4287800e0a1a3b9ca3b08d21dec3d687b7218a1dec3d988070b0e3dac3b94a3b810e2e7226dc9e319f502fe248862509b502ee18681f70e7a1cd43b287010dea08441068ec9050a02fc05d857f0b0a093c12b82b7215d054e311815284930d8412d40879d9a021a097c0331e41021e02891831cd604bc0438aad148e092451d4a47825e021c5ae8b0b04f240042b2867f099e473c2328fa0948b062475548039c56075a3f5c7230fd504be097808b00a2200c515c42b006637ba4edc1b10162220e253816a9007021c58747c782e2220c048800923ce1c62097d0c9025d1d5e186837513b51b368818ec882c341846f1415f82be05847d4412f849204ba0ecc17d061a0362097ce6b025d05060fb8284825f014413c8497010a020400981d90c4601440a0812f1d02129c8178fb3057e02bc17782f3037e0ebc1d0816883b307643118279092e02142eb902f1f660afc5b241d99cd6076231fc53f02ee0dd40fb90f31c6907660289183010e076467f44cd861a08420ecc2790c3240bc028918316ba021c24b8085022e3ecc15f80af05de0bcc0d0829107de46bc2bd84cd03b218fc049871f0eb21b32266cbf3199e318c2668cf483b32ed45eb8bcb17da15940fb817d061a0764108875f0ead18fe6248c9b195e13360fb83ad83020c3468b809684cb200c81a41a5851e496a043d0c9034a0994043846504f238ba043c43316ba119469783ad144e28ac5ec879b248a021a132ce6b1f6209240d283ad04ca3b345ed426584ca133402882791afd13360d283ad00622f1430591130fa61ebc748843884cb09941d68c00889f02f47f642a595222a341a641a5834a092613c9260834b39ac2198b5d04f20eb45fe81a508ce11940428141025e081413284330c7e09242c382a505523b24187ce1320690a960d28467075a1e6c5fc424984ca0eb40288a53221a2fea0d2c265075a09245228a4717722ffc3bd87b30e02201c3d68587084607dc3b98b8f0f260a147b58d53034a14ec1c987c7061e45ba124c20504ca10cc24b863f010a34fc0978141040a09941d6805116a6294c74084c7177a0eb4132842314a62f4c5fd856524662f0c12482bf1dfd0926132842300a202bc73382490b520a9426687d30fb21f443cb88110f6e17fc2ab844e854b182417982ef082a0a92132ce6b04c92ede0188e968c3f125c2e74265a19209942328bb7098a187a5dbc26508ca2edc71882c1057e41ac1d682790c3234a46d08084976f0994232906b075a09e430c8d29010a40bc5db82bf1b4329347d94bb7875a41ac13284651a5e131c5ec81f700a209e40408013010a04bc08b8619205e2edc2198da1094e02bc17782f3034206fc14883ef033e46bc0b4857b0bd20dc478582850dd21ddc3bc85630ec21ec43ac8ed703b1428639d876297b32f6c2338bd8976f2ee42338bb684cb099426284930c3d099612283ad20d62f741d6906b17fa09941548ec90eee1c043d887d917a210e4889857b0c1209e48d74265875a41ac5dd8051015e41ac1d681f7214206e40dd906b149a2944132861905de0a445f791af061a15ec6a950a188462f449198bc0a13709e47ef50718e0a0212817c051058202bc1ef82f29f6310cc5ae43ad88660eb45aec49516b938961b783290c6e19ac7544d3d98c205e46234d2d82e2324a49ac291126925de148861d12ed0eb624b83ac92d718248f749358c3a3e3a1d6ce6b04f234bc4b5830b08660eb415f82c1126a18648384935810a18fc7d983010c76192c56f85a7126a23a41058914875b)) (q (ReplayFast.packedGroup 6 0x1bdc3db8b8f219a139c82e86330a221cba081c049084a33d45fe91c51e32040c66c43b3801a0ecc54580cb0896206c3de803b04de167411782011615206e14687bd840e30021d9c20508d200340658425010e33d45fe8709238a0eca3cac37502821ddc38087b10f2a43345e184388ecf09bc74b42b5a19a0ad421c43b39b6602446d887190cc21edc862905d0b560eca34dc375065f14fc77b91dc856b160c2be8f90840f11a4212860b1c12457c2c1857d0fa61f643e88dc50eea1ebc3cb88110f6e415417d90cd1d2a2a0482e400d810e0cbc5bf832f189a081c197876713963a1c10382b5065e1d9c6508049084a07dc006869b103631ca34dc18d21ae3302006c32f056a3284006830d196100360068207056a0cbc3b3846b194207dc6a9857b1396112c66084bf24e618640508bfb16ba27242f685ef001e1ef434d80b1232e40dc2fb89ce903702f4381881a93970a4c6604767865e0ad40068207010e272c5b981f70ece0a3c6b28b7908ce2d4a3b3cb7316c22ddc18687670af6161c78a8b789397003419782b5040e31342358ca116a6272c743cd651965272e650828f08d62d4c6598cb103ee0c347748767a06a1d9c1084805851e3592197c2b5001a081c402832f1396021c5cb8f131741272e4e58c651e2631c24e5c46b00923d7c387870d0e221edc3ea9197139635442fc91129aa31dd476449cb99a23c4c66e432f9aa20cbc0438b6a865f0ad44028d511d1e021c5d08087040e0a4c30c81f7141e282c0068467056a1094225832f17222fec1868d5316ba16242c087950a7614f44e587f510521a0a6a8c00d100a0ad41038ecd18aa354473690f70fa6092c3ba8c711d920a4c30c92769aa30034628c6091aa1201600680871d6e11ac5b58207056a00340438e871d6e11ac74784651dae021c5cb8d110af640d4402876103ee31441084eb7810e081c00682b51d6e2dac743860b18ca3bfe8b18ee98af63c5275bc0871d0e182c69d8e8f0c1634ec0438eb71daf0a3c6b28b969d6f182c69d8087172e182c69d8b910c16444c24587d91a2215ec5484e8f810e2e22743ce8708ce2d4c62a4e8788ce182c69d8d9996a62e2269dc0491cda40347af4bc38b1216047c84b958af648b215ac2b5010e2dfc10382b51ad23304006846b040e0ad422591a1196609bc1458037011638242bd8e391e7a08bc7438b0b83fe16d491642b5810e0ad45b582b5040e35a4638800d08d60ad410391a1040a182c8af87d30fa21f543db8711232e41742d68c650f5e11ac02482cf219a425c21c90f70246160c12d876b1b46429a15ac207234200340438531056a28de2338b96856b081c0068d690a62021c5d08207001a14c430586850936468414580370896021c5cb8a3704de0ad2298c04908d63ada006c00d197902ee0fb8bc2801b31b4043800d173a11942988207023a11a42d08eab1aca42cc688816d051e13e42bd8cf519b20c34070873d0eca3df2006c531040e021c5ca85a11d5635940b68293051e2e7467a811d001a336c18681f71e2a15ec10887630e762c2a006ccf5084a3364186811d009207dc00682ff16160124212873501761edc33c90c4972b14c4219807399b22ccc0394b0b81c225ce27c848b216516865858cce8a63081c8d0853119f6021c9104531840e468467d85310b4215ec103828b006e10e43d9870104de188c74791d505de366415490cb045514c6103828b006e09bc342849b08960ad60458e391e7a3a1c0598d0b2459081e2988bfd0a6228ec1038531197a0ad46364207840e14c40438973150e2e524b9c9730a62081c5decbbd0b4633ea5dec46504de3d124b9c20704de14c44b98a4918c525ce8058cbd0a6314c44b98bb5810e2d524b9c53112e62ed47668bba976b2f44298c973010e14c45b584671e0a326a298c467205631342988a078fa61f5472887af0e22024486680d3233114c62338531214525ce503820712e6021c5438b4e970f09bc6974973970e281c103846b177a2a1c5fb8973176934be2458f44977b09bc146859d0c3208b48de8301177a2fd25c3ca0717a12d2e3ea8e6c940f081c5038b4b170d2ef61468e30970f021c5438b96969711ac8058b4b08d6402c6388d3b18c92d2e137828d0b3a186411691bd060238c46324a07840e021c5038b79150f09bc524c6231411281e503846b196e3302504c5a309161742503c245040f021c1038a071412314c64f8b87056a2f6a504c08708ce28245a58bb1178a012475b4a09810e32845c482b518a9281e1038433010e281c0398a09156e2a1c15a8a48940f34bc50382071dae119c0438b5316ae01242338eb717793b5e0438b550c323542766c04908ce3ade5188f5e9aa3119c80f8d3f8092119c3e987d10faa1ebc3db87110872465c81380709a5f281c5e8432f865e24d42bd824b1aa1281e1038a071517119c8154a318e224962503c2071936119c6e885318ac614c2103ca31040e33640438b8908d601245458bb1178a04740378711140e34fa545cd2f08d601245454e319dd22e0a545c48b1b9247bc65b824b0c123684651420794622a2c1038e311d232f44235842501261c6472887230f6e1f4c82e84cf0a961f3a72dc48b0b9538c66978d3b08d601242458d3f1ebe01c45de824b1c5718646d0c59b0ba134fe245870d0f6e465c2d48c010c32) (ReplayFast.packedGroup 6 0x7547ca80751f9247840028047008a19941a9879309ce0174263847908be16a421980b71d2a17fc30083d71b161f7427f40b780ba131c23c845f0b5218240fc81d7034202dc154855b0c0d07e626384791d36145402e845f0b662b9c0fc41d580ba131c0af847908be16a46f1871f0eb21c84408817b023a1a6c2ff86010d920aa46b181a103ae07541f786230ac61bc234dc15f02f6378c38e873905f2047434d494d869a1744375836f0b46167c6fe8328918b2b9c20587088d3710cc006846f0d361f02384cf0d0de20b0437ec3ed1ac51a6e26384791d36145402e860908be16cc2d48ae71bc61c7c3ac871d0e721c64691872110221c8c0bd81f903ae068405b82a90c0e19dc2ad86cb0f9e10a4004842701b6036433287f483f3158c9058b2f1396102c1998f0c82bf057c305800d010e07e434d8b4f02c22d9a34dc087084613045b48b47098e0174185846519ad13060438b550c1605820fcc15f001a07e467c808708da1c245fc41f983f231945fa8227823a0174263860b1bc605ec390871f1ca220443ac87d309a2134c232856308be16a430085ff05521b246b181a103aa0fbc74241f98c16021c236870916a613443e987af087215ec0fc86fd176107e6236860b09a21f4c3d787d50e22047403a824b244610e20afc00d1a02021c5ce8bfd02be089c1c48cfb1cfa024438e87b10e721c8440387230e32017426380870e12119422f8c6d0b520be42118cd90b0e3f9427e84fb16622e3c0fc916f0bbd089e0af8cf519f639f4048871d0e7231b466c811d0b0e076400383ac82bf021c5ce8bfd001a340467d815f1cfa131c14480870e12119474d8c6d023a089c0cb84c1129a25640848f98844f021c3848465023a0174263845f0b663a6c573851505120e2413782050c46105491782c11e1a14844aa8b2f1b2e272c18b895082bf021c5ce800d02be34020a9c46502a5057e0af8cf5139e13045fe8cf5012e1c8438082270e3113060d08836844f348c9148c9282bf057c5fe80870e121a6a0afccf5139e175c260819f17fa025c39088070c46131c2328e9b04de021c0af895b00d62534084852102860ccc20d8f0c82bf131c2168cf504de022c3cd82c1106e17440af857b044e23142ef83931185273e625817d1771272e733834d058202da4e4c40b1e1920b62bd86fc8d3733d40438bf318c648ec702869b023a3e5438e871f0552000c00087390eb2358c7bd80d903420e2c0ea46fd84de3eba34dce050e121c844168c62801b021c0398b7f0dfa00347f386fd001a00d47e1807319821a6c2358073139232cc5a98ca093931bf40068035034a01cc2128ee302da0624658925f18e51bf604380730dfa2dfa397d055100e1f6473646fd80e63a4434dccbd00e7003404380730d3600d40d286fd234229145ce89c9097a182c77d857b0bb620045c48d59148d1bf634d800d00e61bf401a8fc3010e1cbc5d049c9806a3f0c0438ba08e5f10940438a370e5d206e0c48ee28e5f00d40d28087172e2e445a98b891dc606249188b708d3701cc006872f0d36119451d8087176a206c7c38ba09037024c39088070f7b40d42bd83b28e5f01cc043869b146e1bf6043807317391a6e0398a3b205601cc5da46978b3a174c11781ff1f25046e233830a8207054c81a4073820600347f38103001a00d47e18073023633fc235915f0fa21edc8cb85a90c1643dc1258b950b41046e0398cfa8207040c08d862d88d640aa08dc11b001a13ac00681030c5a046a33dc5a3076518b61d9857b180216863059162876700f4284848b088d046e0068073020616845fa811b05220ecc668846b0092024c6e4872104961c04926922e8237040c235800d00e62fd406582cf19e22c3408d45a18b422fd22d2c171191516862358589996e33fa26dc4651f0d040e006807309b6040c2d084eb89763c0a081c2cf040a00ec275858902060ecc67a4589851a112c232826f0c32167411789df0b9513ae5f985a509763bea26dc073001a136c2758bfd0092109404987210e321c043c9853919b207dc0a086f506e202e40a7924b192513ae67d826f0b46439226dc073001a33d42c485a117fa341c16780cb1c0a1c8438082fb0236119401e8cd9152215ec26d411b9c0a1c7438887190f6e1c843808049084a040c82e84531a8601bc0fb8ec9028219ec2d6825702361bd415b837509d61bf22c4ccf500e60b3c1028bfd177a040a26dc509088d040e0248e050e421c6438e87010f6e1c4417d90c500de19e42d6811b1a6a0adc1b9828280e700340818073040f00d40d2407382060034039820708d20ad63168dd2840f081c545846917ba2d4c600420787660a2415a8469040d0ad6234804920521ebc15a42079802457c1378c210fa501ce0818433001a01cc0438207076709bc93f42b5863e10e421b86730af613e40b68f2d0d2d081e2348bfd0e12341a081c00d0196040c01a8fc307660ad426d820719ed136e23480cb084a081c66e8b3d1682162215ac0351f8611a406584251dc605b40c484db15f62bdc67b8c8722be1f4c3d782b50f2d136e0658425040e1a6c64b43b38206003401a8fc319ea0ecc21984db1a0d0ece7718189084a48c46494103801a0ecc0818a8b17de11a4065842517ba293c52585898f2a07dc2348049084a374c80f85890b021f4c3e887af0f2e))) (q (q (ReplayFast.packedGroup 6 0x9f419f833102862aec5448a0d023a253a4aac94d1bba06540c680050e6a01043de805103ee25545508a89163e3b3c535495583ee2abc52c8a9314ea109441180bd235125364a68af892a30aac483494d9e2e001455d82cf06760cc421086470c7624be1fa86c712430c0c180891312420e4c49749338556238246bc8e70416244a45ec57b233521fe2848ee481833d6414240738af6363a002caed00e62aec06080048f7b022445e4735811210ac01c8dee800b001453540998a1242ca002c0050e1202620d2c467028d05be20a86c6800b02648d68d251ec6001419d833f06060c1c55081c102d614e43c940998c9618ec52680890e6a0264016869b02de3dcc020804f145637bc5938acd0b4e32ec581416f85161ef204cc16f149a13f439a8089060a0c1c0d28189031a3dcc020804f008627fc4f78a1313f210b40158039006e02644fd887f13e906960b78a4d034a1cd6526816f0e1a1cd446b84fd02da2a845068189031a010c5448af91ebe0474232846d161e42cc70584f915b60c3407048d78f5a2934044816f005a1a6c55084db0312063446b830506022cfc58f8b0f08ce10e43bd857b04f208c456d48d7891a46843ae8d110af62a2457c8adb11ab07dc26648c5851e06620d2cd25035202247f18133153622f44f8416f949a0cec19f8145037a2cfc0d28089034605bc6928fbb1fc6283458f88bd805a1a6a0b7c16f019602240d181450e1a1eb44628a0d005a1a6c45e8b1f03320a3c6b287bd161e45ec56d48c5808604747b89059212e119427c90b3161d06960d186470c760c0c1808933005a235c46a8a89034a1b1c4628af892672a2450681a3026634943e8901f11bb11b47f38b0e918b0e4c46e4767851600dc3b348b383ee3b3a090c7d121b9030655d8073024203045268a6b0e1305c4303d0b1012103060908aed157601cc06043b1835229aa060c0c1076213f655084db86760cfc18183070382058a1d8c0cb067a0cec1818307032e067c26d816b059a187414891ff07620bc226dc33b067e07021dec6c30779072e32586470c7619345339005147d03060608a890396136c58741cb88da283423381cb0fbe2a6a0e5c467011a181c58f40c18182072c5068b0f1f162a220e5c1471499030627e80c10396293227eca6b0086293458787091511030652b80c1142904860398abb15da0a4c27e88b320d628342eb8a6b008604847b148b39166453c4628a8903122a82462c8b3229e0cec19f8303028a06f4544819514d62be40d18375130922ce01a8a88916311b450644fd89fa11947ae8b0e89fb2c3c83584fd141922a67b987d089fb29ac8358039011210ac6f78041097e3d8c19e833f007202242158def00c6010439487111ebe3ee4544412188da108c02187270e521ebc38890cd0872425c84184fd019e0484819487f8bae192c31d8301040a0c342c385a7138d1fe618283011c811ef61368bb680e701cc55d47738e321c743db87110916114c3b980708e1300f418083070a1203dc07c811702da3ca2332c51f13f611ac581451f88da361a27fc303060227c44fa89f901af0c341ba891080e72bb4264833b067e035c0df883700e62c7a06bc56515da021c384902b149a1ef406b8a89031235ac24f8c7881af28342b28331067e0c0c18080cb023a050c45a88a91156149428f88b1117222cc06b866509ca422441488331b461d1427f821f1c5a428a3deca0d06620cfc49987bd02862a2408e88ae8f7b0c0418381891c7600d429380f08e13021c506856501161324323833b06620cfc232846b08da2c7c587842d214a01746f786d3007a00e405b81431512293459f811d1bc605ec5c187190e3e14643ac895710fe47e40eb469b860a0c1c2168ec48c0f10b41828307005e3b122afc051145513064be839312f10f5e32f914486a70a6c8a7431d81e60d9c07c42278b3a17420fcc0930277347481a40b7816e04ec00681f8816f02dc09d82270aca43743e98dc50f790be62bd9034844f04ec595808716aa04ec5958227242509d60028792844f2fd430587d91022017413a85a90c020aa46b18a4d0fa61ebc211846d087215ec7e98bc10376131c23f8e9b0a2a2b9c6848f4482bf11b4185413b801a34045fe80b70276057c69680910e321f94263847700ba117c284803d088e10b40458def0b6616dc2638e9b0a2a14345738c9308161c242b1855e82bf131c23b805d08be142401e84470ae610b404580c51f7a00aa09dc0b7027634b4048815f0e3104ee597805d098e2b9c2eb827508fe16cc74d8515139604ec17c85190c46089a17cc05d04ea16cc263847f1d36145431188c482bf324c691815f23cd089e02e84c708be16cc0628e9b0a2a2b9c4e5840b0ff209dc1b7831d1d75057e21180091f2e322205bc15f001a02dc0fccb2b17f1057e0af80b7010e13045b5415f82be02dc5958bba83ab400486e415f82be02dc113811d00ba131c305847908be16a42b290dd03f21f643ed816f10221d6c30085ff0552358c0d081dd07de131c23c8e9b02221b245738a4d178206ec68481d483f3182c86e87d90fb61d6c40881d7159e180205bc087173a31b405b8bfc83ab188c02e84c708f2117c2d885b31d361454289894d0a42231205bc0b7001a340205bc15f02f6378c38e873905f21c7c3ac87110e32348c3908811023a) (ReplayFast.packedGroup 6 0x10fc4598a6a80cf000c03348b381261c843808e9e8abf10fc01f80330072279c4fa80930e421c0474f89ec887f00cc21f8a13006600fc4fa803913ce0014007803d13de157c4fb884d81261c84380912a8abf24144f884ff17160a44426443f807a00e421f8a17151a157c474846508d623e453f455f807200f450b803f14ee024c390870103ee350453c443f9166003c01c843f007e00cc00289090abd249e15689219c1a0b72484c33b06620cf451389051436035c51a829104fa0b145178255055a238206bc3030602035a482c303060e276a2afca2706060c042af88f3145e0c3451a83bd88260ef221fc905121224845c1843f066200cc19e803f04fa192c19e85b512d6396a490c33100660cf401f890504fa11dc490490988ca0cc4019833d007e241413e89091243457421f86150ba124262358b1e920b23a4232846b163e23e63cd90a50c32166c5c185190ba20b8c4b348e991d21e6c23b88f905c60b9c6d048e98c8e0cec369864b067a16d447449038496166c72d48b3807200143258647067a0cec52986d311662c9c2da846b11d347bc24588dd926e17dc49d48b3906e06840d8881f154d228e12a895881f3142407c47bd81261c84380924c8abf0b3c19e8331040a095413e88de80f3022c2af400580f200148308aba80f71b4c37440058c1e001203bc07b00ee00aa03cc09300f11d0668685ce8e6b12ec2cd85ea80f301e4526452d852e167472c42a588da1d020dec467143901e639a87bd054a001416784c900f206f42968aa915562abc52c88231a4a228c3e88ac10c22475a296c73500f214b456d88a3805a0c1418082990b3a08ca296c4c9000a0b3c152873500f206f43de802d114614b458f88b3162a2bcc530861111af0fd415581a91ffd22ce1828301116629c452f861123ae1f4c3ec8dc50f0a176c521857b1465228e5658acd15be296c233804f120514b6016830506020a546df41bd805a02241988303060201446f88def1eb60284252885b10ae381c932885f071606f40638acb22322bca0decd6923222b2203cc7350f7a00b41528089000a0b3c19d833106060c0445181bd00f201446f7919110b6215c210885f07162bd4233849710c101e600282a50e6a228c0de87bd00f22abc52c846710461c9c3948d250f5e1eec3e8843720ca413427c850d0ac6125c2964079800a0b3c19e833b05860a9439a88a3037a1ef419888dd084201e4155890707ea2bd42338497121101e600282cf06760cc445182a50e6a06f446e8421097e1ef401680890c96191c31d83050c9a0c041838a6714be119c1fa88e710be2484493802b0bd201e446b892891cf00b405048dd8e6a136e0169190837b0b3c19e833b067e2aac46e8a6105860aac0d488e709b60a6c0de898291cf2aac167833b0662108457983f5120d2376555802d01120b3c19d833100a237bc8c8842115e60fd442f48a38e6a1ef41528b0f000a0b3c26480c711462b045938a711167119c4118d250fa2407a451c611143a315c23382ab14c91cd61528005059e132439a88b311ce0a6c45189f513f6284c063861113da0aac62b48a3800a0a9439a88b311ce0a6c16784c911462b2c56f846d018e2412451c2a50e6a001445988e705360cc419e82cf04fa0cfc12a892f15562c5430890f7160611fc47488a311ba050a451c301060e228c08e8a7d006a0654078492f83ee095416784c9067a0cec23680c724d20b0c4998a7091cf2834198833d000a0b3c39a827d11ce2b6a482ca5b212a240e308909291cf095446f48bd88da2872459caf9000a0a9439a88b306620cf4167827d06060c0445e83f515520954471838b11c922f600282a50e6a22cc167833b0662108419e827d10fe239a459c2cf06760cc4210833d04fa192c31d830113e627d44fc83f511ee235c49089290bd2169a453c397133121fe12a8ada8e6b0014167833b06621cd421082a50c8e18ec6b4887f155624bc579487f9ad2001416784c9067a0cec06382c3011200dc43f8def000a0b3c6b484c9018e010419d83310e6a1084453846d13e627e44f683f512a1229e00282cf0992031c19d833108420ab4181830112062414483838b15fe41fc52f487f800a0b3c19d83310e6a1084152833d085a129400f866510fe0a6445382c3085a0c0c180885b10ae217c429838b05a20b544fc90f715e9229e00282cf0992031c0598aab162a2bcc1548611248521fe01b8df101411cd601b8301060a0a541158233000a16742e18389040a0c0439a8611167d1cd64a38d9712310a9618283010072253415282950b4608ca152c005059e253425e8735067a0cec19f887f00a20b0c26d81bd231e0a945548a5b152a0aac0d188d2854b253439a887f00a2136c3de894f0536229c45e833d06760cc419f82a5164e29c44598aa689b7063426d495b9a3e3b2245ec0050e6a014402084bd00e6489c3958d4f14d5229e39a887f00a21ef44a6894f0536001445e8ac1155e296441192270e5521fe55d8735000a0b3c4a6894f053621fc4538331067a09f45068005067e0cc44a6887f02860954451811d1511256608e88a2914f0cfc1988143000a2aa453b8adf13ea047430888a700ba2b344abc46b1a75229e167833d0676296c16182ab114d21fe0ca887e92ab184487b494f800a0b3c4a6833d0662377456d819512aa)) (q (ReplayFast.packedGroup 6 0x404c8e74b6984aa350a5b3c17b18c12b3e2b58ace96c312e48dd43d787260f5a5aec29d1fa92d3e21291e6887f078c932410d95ce043208ac43f02292d1e0c48eb8966f10943cb43bb83260eea593c0c51f8d1fe601f87f8962b01e48314b0b892a385257fc28d21812bee1b09142956700145594af981ae2cda001c2550126346438e80032265249e493912a95ef06c441b4ae5883e375a570c92900dd2b7e39387b924cd210e240884295af010c76890a2959f107479b4ac18c16180255dc4250f251bbe20f86ee9573119c55f4aaf88ce47ba555c47b00ae09cc2d18dff233a438c24d8ec295532f3428f4aa780ae1f1254bc13d092e06ba54ac48f1c152a466b4893a951b00e42af4a8b88f238aa540c60b14ff11b415c903c94f713448068f6094ef1ab4539c41f14e3188c6eb4a67831e3b8a532c46d14bf18447fd84d094bb057c0634a5788da2d4a529c0710b52092c72d495584aa2552523cd371b8e208a521c621121928ee25485ea93e700f44f944d9896a136251bc4950c42454251acdaf20c928ae1f4908a943b007400a8080942f260c162483187ba0fa40f847c387d246fa3c7c7c310610f8e199840507c61e3a509cbf1009e2ea24ffcef10879242625f890893e712144f944d9890a13624f9c5091cad27be0bd8d931bc520d6155883493d3015c22f85bb0101277e0ca8d6a93b7183472149cf86ea248a4e3c60f09a5271627c8e72930b063488b44f383463f8a083c105020e02c2085c5d30af10396085815b01ca13ca4c1c0b307d202c24b5c0311efe020a4acc18f1eb5043626391fa819313dc08680c892a7131426e47538ea61df471e494da00e465a458c03f04de1fe228fc05d098e117a21fc02f087d13fe25e8d6e887f0c041838131250d035e21f80d7161d0ef618083071b49049e0178d5681af2cfc093851f077a035c211800506060c0418384ff028e2be4049871915b62b0c3c98aa10a72479228fc00508da39ac50640d78a3e22c452680051eaa063c0c980d69163001452681851ea9147e18084ff851a09bc2ce822c824f049c3078aec84670c04183803513d1049e0938b3f09fe283428f82330af611b448f8439129a36ec513451f8b3a08ce1828301116200ec448823304960a6428f89f713ce024c390878512a30ab416e451f88da43dc28f91ef147d147e87d829d0a3e2972458c8b113ea11b448f91ef144d22c648f88b1129b47bc4f38a2f04aa147e156851e923f001444bc301060e00d455c4891860a0c0401d82308a5b12fc6b7451fa0f60b7227fc127112e147c4488127112e13fc296851f0846279c5178a3f09a2237615687d30fb21f443cb88110f6e1e56301855720b913fe19e833b058a049c59f88970a3e0014323830116da35a436984d10fa61f443ea87af0f6e1c4421b88af09fe25348cb91990cf21e5406a891e8f2b108c17b8a7714e61e5453d48af8326435a44bc33d20de108c448846d13ee27b4156889709a622bc3cb8727101a3acc05648af915e1cac408854d0c0522be2a780ac912f1f4c3ec87d10f2e204469286030ab602b2448ca0d09a21f44692887d9b9629aa43dc46d213e404c40b41258fae0492296c51f23dd0b0e12a8d60853b022c1828307085a449a093cb3f087e049c007802f00620b0c14e852d08ca18ec326850b000a04f476d452d812639443e9909f15d90a764a8829d12a2289c2118303060e0ae40fb8f791d6206848ef90988587254400289050a5a21ec50b813d092e0b0c2338931147d0b0e1808915115e035406882c290f7024c3908785000a193419f813d092e021412586070f360aa430782dc8c0f145c753452d8c96191c19e833b145e29e454b881f0342125c41b8ae50da616d423388dd23dd049e59f8951000a049c4c18953053b297452d884d1429072e2b184f9027a3a92093cb3f12a2049c4c1800502622b5c27c8307060203c40c8818302da072c5178607152d072e1618467014e0cf419d82cb053a0aac0e588910d350b0e2118db31499049e0538b3f12a20cf419d8959058614b40938a27145e0aac053889708ce28fc34d808d21323de2093c52d067a029c19d82c30712254400280930e421c643c287011a4a25ac2328985055602ac0568041027a0194041824b05b2049c43d887d1bdd25ae04987210e020cf4053833b05862614155889792d6120c44b869a930b3a7c563452d860214b24accb3f12b2260e18283010b3a3f5a4b5c00512d628fc842897d89f225e609e84971db525ae0028d2b0e4e1ca469287af0f761f4421b9065209a13e42868563027a125c2974959814e2cfc4a8833d06760c0414e82c31c422b844e288f292a3001401684bf1ad246444a7cd6f013e061406bcadb15422be406b8a88929b2bd45668a7f01ae2a6a49dc087018d0eee1818301051e0eea21fc43f167d24de25e8909830a3d6a21fc4bb087e24222afc4bb0abd24ce2458f3a89ff13fc4f7492f861a0dd453949298a1a045c75349098b363be22afc59b1e210ef6002830306020ef221fc00506060c0401c803f087e157c4848a1514e2024c3908701125224bc1dec291077924be1568a5c92533b2452d43bb88260eea484d005007e00cc01c89e7144e23e602188e9857202ac459c7270eea3a7a2afc039149a157c21f803d007e22cc52d8a771592060479280909167) (q (ReplayFast.packedGroup 6 0x35c81a857b07a631d44fa43d381ae40d47da857b1a2227ea1dfc9ed14be035a1c8c0d704aa0e44736916308d647bc3e8857b1a4a205c1df439184aa035c1c88cb722be1f4c3e88dc51a4a40d440b857b077f285463a8a5a8723095406b846d00d23a1c6a782b30e4e1cac6e28811206a4154560865b21c20e362b787fd0fd2163a119cb2f01ae175c1198aed03c61824063838d072221fc06b89e7196e024c2328721100e204481a857b077e147c2d48ac105521e6a1dfc4650c960cf46ca439181ae175c00283911cfa27ea1c8c00501ae175c12a8e7d15950e3606b85d7018e1fe44fd838d18ea00dc2bd829d0b422c0a1c6c0d70bae031c053800507a62c240498cb7098e01743908e5108ca20443e9851f21ba16a42ff8ac10a9a15541548db51e6a2a6216dc615018d08ce5978aed03c62a24002833d06760cc419f823305b6064457e42db923e08cc00282db071a049e1808307024d0e3606b8005071a0dec356905510121c8c0498a4c871b2b2412a89f886f70c0c1808417077d08ce06b85d7071200141808233149a0dec0b6813b0af6224456d82a7041623ca1bdc6470c760e2436382db054e2592119c18f04660b6c0988adb04aa283216dc03b0779078e57686090c8e18ec1808b2f000a035c2eb837b071a0e2416d820507fa0a9c0c786c71c360e444cd86dd0dce078c544830d134626742aa897e8723386c1c889ae87fb0c0c180898d13160e2c1c98391131d0b6e0b680d70bae0cf419d8659055a0b6c51387f907fa28e216dc3890bae191c31d86c71c360b6c3c08dc50bb62b6c2bd8c748cb3035c04a8721100e1e142ee8ea505c10f4e50a80c714710e3615680d70bae0cf419d838d07a62b243fc8af307fb031c16588e087a70e3400281c5067a0cec20b82c506060c044ca8989132626441a883b907fa265c3d3865f0f1a0c421c6c0d70bae001419e833b040a0e340c982c5054226221c6c33d06760cc419f8afc86f70dec1818301071a25841c883d307260e544ae43d386060c044cc839d12bd0dee18183010f4a0dec4d289990dba1b8c4d589a713521a2c32c913b21110dee3d280d70c1226043ce869306f60f3c1e982db0f021dd43cf89ad0dba26da3cfcec91b2d1a4e30486ad0dc61b542ee888d0d2626c21bdc7a513021e741bd8d970c120ab48958e0d05b50dee304888f136a1a3c156837b05b6479c3bf479d8f3a1e7c4158841211226b437183d713691e9600281c506060c043d288a71331260619e833b06020ab41628990914f0f1c4cf835d228e0ff23d2c3ef000a071406b860906a2229c1e383fd0f4e1e94415878b2112260435686d50bba223c4db86939002479c3494981867a0cec198833f06060c044c048a787de00140e2833d06760cc419f83030602229c4c0c3bf15f9229e1a886d51356269c7e89046871b0c0c1808981071a229a4c0c303060225741c5895e92c7013c890439187120cec198830306021b7437186e7084226e44d489a113660e444b181e30aaa26024cdc3030602266c1c989a49c370c0c1808e1b1d4b0c0c180838f0732266274dc57b1d2f176c6e38d4e9437279c51f8a1b084a3f4c7364e9383263aaa63ac03718e93a4612a900e9cfb3aac6b291671cf93a1e53087f914b52c264fd8a3916122c0c73fc46b23dd39f60c9829e9ce724ec03c8a3892b70aac4ad88229cb70f5407f8d8a829f1dd40fb87970dee053c1424e5988da29ea71bc6251c6d36ee6dd843c9caf10bc215850a8d571aac70e4e55885612742f885a68f232bec1b087909c87194c57d868b227516962d28bf49c8339045fa4261806209823a4cc010e922fd2720cc6502f632ca1efc3df07ba38826d9c26d1c79270e6388e55192d27064e18435138109861308db29c7b38e43e24e2d869247f22d2c5a5196538ae23691ee85a721c442982d31095388602880ae9c2b18542f64e139966159467d4e098b6a171a703c17d02ee31ca700c18118b536fe5b88b5502f22e422bac57508fe16d26d9c1ff045d36be09a8d3d9a7a3184643817517dd36966498cf502f22ff26d0c23720952dee0068b7a9b3719fc2e64d958b6a17326c9c67d0dd1361e07381429a7b34f45dd8177178134f60c08d3c849309243298d9b0d05016e02d82bf015d338e306860b19c535ce291845f0a2d35b609e8e929ad704f47ef4d579e360a7a6aac13d00ae120483a4c4b897a312a6a1cf751bc534ee21192329a6b129c3e54d2d898a3552691cffb20f134863ba8797055a3afa68fc1a91fb11f863d687b11a4a1edc3ea87e099af18548d74cc98a1242aa65dc23d059504ee09d80948d67196484486b3105131de63b8f4b0d7e16642f64c778bde17c42cc859324f5315e24990c2989735b4859464399920dd463b45df83ee177c70982848aef18dc32185a68a9300a410186490c8615dc2a44bb9832a2ee25fdc341066609f22a3ce510a8e2fea610cfe3202641325fdc7d320992fce3d7902c82431e4c0904bcd809e22a25e1cf471a423792132c26521b92ef62c381f8821716c408545478ede1c622a2c5470a8a39fa5dcc4bf053645523e1c23d0f850ffe33c8359047235ca195c40306560ffa5dbc4a709521aaa5dac6591b2a42224c9c3c9078e264a5d8c05708f600cc76e80810a3a16ec89e48a99152407a5cac425009211ac7004b779ec6) (ReplayFast.packedGroup 6 0x5d45528aa11cda281c3d2ce31191518a60ba817b18e6023c0658d3d0f3a18a43d1c6090f3f105c3618dd68c5305d43148e2b191518a60ba8c830c52302c3ce84bb0b361e7c647805d098e11e485d845f18fa183c2d484aa8f3f11ac40746298f3a05d43148c8b09161e7a314c46d0c511e7e79d8c7d0c1e0acc161479d82ea023c065817b18e605b44e1879d08ca11ac647879f1906024c39088110c2220d45548c0a8f3f2a9455080931ca21f4c86e85631e724014605479d811e032c65b89c28f1b16a44e8477b8d8638523b3c3671b0d179e1b685348bc7178c2f384b28eaf065488b4713861a40d439f80de8dc710ac608842d1826127425286e28e0b0d5c5da46e388ce1f2c60a46938d721afc70e4665897e4492326c18d051e3772073c0e70e0904260848d728c971ec43ea87b50e2e1eb46928d308c8709e488346278926189a31dc2b91f8108ae1368db3143a0214115866f1bb118c602b848301050fe612a83f88c5318a486680d321cd18a6021846d1da916167e28de489fb168c245838089af448c6f243bb896e185c2cc83bb0be112162428f3a898716748e944b5930606fa255c2ad0d99128e490912a8913119c3078423055a44ac5d987010eea1f644068712890f183c4b143f98c1a44721e7cd65118a3aaa1ddc6bd0c9d071e1ae81c720890ec60e7904286f707443d4904686a318a43188500867f05746e641138226423a183c3a91c8d0c0e13c8f8c80c7018c07c8b0e85ef11a486241e3835236e207cc9e301f2035c597417181d2050a07cc9e301f22cba0b1c1f70b0e1dec8d98d530f660e4c87840f9800a2bb430580f902c61d9c5b683bb112e0dea0b1caed000a115452640f995da001422a80f9067a0cec16681630ece05c44f68a5714b505c630580770c95058e30581e281f303e47358aec81f30014597807718ad018e576806301f239ac32640f980ee12248614063941a03e403b85c101f22bb40b184a3096a0cec19f8303060e07040318a5913e629d45e18a931a6a05aa031caed094603e40b1817100c60bda0b8c16d02e213f2031c07701f22bb424384b50ac6135c255842b02c60cf419f84c300c637bc01e830706060cec25181c1094e05ac5358a8917862a8217bc2f7023a27cc54442f7876236420b1c4b500ee18ea07ccaed094622c407c8b2f01ae058c4fa80930e42204417b8acd08d632da17bc3cf01ad058e57684a301f22cbc00280d702c61994049872110220d4417b83cf80ba131c3cd847908be0aa41bcc5a915810d465a7871885ef2bb400281c501ae01dc17b830113c207dc04987210e321c04764828505520f3c1ba837915ea104c8f382f310ba10a4213885504960d441fc8d190f4e16143d1416386060c1c32181b1094e058c05a816d05522cec04b466593e2024c39087190e021edc76482a90f362a6c212846b0f2641742a58dd081f32bb407c84a30cca024438c8d2510fa2832332c303060e05b40b181a1141a29ac6d6809281f32bb4251866502da0c041838aa102ea2a2401e80f88ccb2bb425180910e3229ac41e8aa08cb3122c76d464d800a2cba325c2b91219190e181830723c918ee2428d4a8947128c4f18b2e8b8315a424284de894700145268039097a0eec3b3894e860b11e4182851e872307dc75e814f0df21c9c3bb80a9029a0a121bdc077067a0cec198833f06060c0456d8afd15121d5c55043058b521b3210ac5b70b82147a0f1c9e7142a010c53f40778c4601da0f0c469138a421203cc0790125049e0498d1d1a6d01de3108077165d01e67298d4480ef18240f185bd0b86171403b8079067a0cc413e80d70bae092c19d833f024e022401b9207058a0784332821500c6031c8b68ae2842b0224183886104290786216851f1bde010418281e115c64484530430593ee44844f641e188da43e2093c1270a3e07844f38a15147208ce23690fa83c3024c38c8d2503c22b8c4fd881714c1078606b8cb708da27dc7fe89ec824f035c3328cb703c101e619e81e30662182406b85d70b7a170c2e2807704fa00147058381007e481c222849b1be201e428f812683c3279c87b8a3e824f1824002833d0676193419f85171d4e0b1406b85d7000a02d415181e103620dec3568df7143501e62b58647067a0cec19f806308b60a8c28e86d3082e1bb41dc81f280ef0014182864d067e0c1c03c81270856363c24d84a321fe01dc303412781ae092c1398005024e0e441198ac7145e2ef4571423381ae18ec119864b142908ce11980d68c7729848c68a388723175c06380510a3e39cc0498b03120a1c6421291e71531049e0028aed13a618ec065864d000a142c13980d70bae049c0c98185067a0cec165830306020ab414f89bf137a26ec4e08643125e2bca093c63b01961934002850b005a02241828307013e127403b8eda80f3035c13985d7000a01e41c88127112e2a22093c0d7024e28bc50a8a390c97289c1fec3d31f690e4606391d114f9049e06b81270467024c3908719100e20441df8390824f035c0028ac714f22b8c093858702da04ea03cc2730bae0cf419d807923360b2c15088f1055a2bb20f1cb2f0466078a1e9c8010fde0efe69282b31072353c056855b04e90e4652d8fb514c108ce6b5800483c72cbc57681e30c1208cc1c889ed077e11947fe88010e320f4c04989e687a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f405f86eb07d60b121b2c86b0bb221c21abc0c719c6339a1a8c0e710a621c42658431085a248218ac35706290b8e32f8653113508760148017003e009c42f886703a62112073c0e706d21b9c36e88770b7a01dc0148017003e009c43688670bfa1554429855110921f0c43240e781ce213a084ca17058d039e05f801f094a039c05989830ea9039e42f821d0c2a170c2e285bd017e00a400b801f004e042443a886d10c221cc43585a706ba19d441387fb058e214c11d83c90bfa437c43b82b3089a1b6c432886705ca21240e690430dc60e241cc81ef01ce07c2084c5c510c20b8c30a85c3017e04241a8886a8213217c2de886d017e087430a844d10ea21cc43285a706ba0424172867517f621244198cbb0e8a214c2fe8d0f10ee1b6c4344351885610b4670858719d50b96217842d092504262de8017085e007c252810922590b8e42f8875043a185405f88730b4e170c2e285bd093a0d7488a8675105e1fdc436886b10ae15bc1b2858f130219c41938d8313be0a8210ec84f043a217c43a8857040a445443940bf817e188c13382e506a216ec436826f10e212bc218891f0bf2214c17183eb0da618dc72a4351886210b470442e5817e188c43885bf10da17e442982e3109d078e218842d046e08e44298d0b10d902fe43a862310e202fc0f186eb10ee17ec172885283c7212c311887110e62bec419874510523634218842f085a1b7c42f82f307ca343442d85cf0b92361429585250cde2114431865d10ad02fe43a884b0c4621c44398afb0ca60b3c37986e9082a106c05f884503c621841aa904b040a14a42dc886b0416215c6c1867106a2218a294c6230de60b944298871099717e443642e585ca213a1aac431085a08dc11c88531a1a21b20f1c87310960b3c232905306aa08dc42940bf90ea188c374867d0de6107c20d8029004e005c00f8867109621c44398afb1052368c32982cf093a129405f806313361d04291886106aa132c429823715f620bc40a82cf0ca6078c6ce45238a52148c43188650aa6429c42480cb243d078e215842d0c26176461f8cbd19f6078c68045a7886210ac328865b0ca6169c44f499b802e007c6bf43e586b20f1c1c783e493330f1c1c783fa868b0f841a245918baa1642270c08709c1265e21287ce932b12346644993810e2e424c4c4c91311165e2cb8f3e8aeb168c85d4243848615d24c8c0352455263e0308d7a931b03e4571498b86663892066c761019926262eb8a5c816f071405b4741803e12941b58c3886ab10c4216874081a30e2442b884f06aa0ebc0688846930321ac430843510c51aae2368b98868b12bc256834507b61aaa4bfc3a5107d25ee338850a92cb013c81c49638fb21e144f249618cd2142a4aecce5055630d24a7c67d0d3238723c4c789062124be69287b715a9248611f85b4923f21b42fb8876920b1c9c5f9872881cf039c42b48e1893a005c05083af013d231642f88750732215a458c60f23ad229e72d876904b5225e003820c8a8f119c2a380909123183c557488fa0360dba446c13d092e41d2112c1f704aa2e5210cc219044a00aa43fc057250521f62b2883da1ba1fbe8c587d0898313041c5839912f517a63f785e902fe05f45dd46b78c1a4632317c4230f9d0d4641487f11b4620bc3fb86090bb21bcc35b86b106c60e2431783510b16032c41e485d82ea2fa241ec205064120ae3458d148ff30f4c82a47efa3ee2f422f4c5e916ce2fba2f4d1f717910f9616b83fa860f17a4734415d82ba0f9418347cb874a0cfa3d9c21d21d5079e0f38e188f530da417484208f4f0f241fd465586c60eac210440186ba10046cf86548f4b12346ff435586aa45021e8c0ff07a1097e1e4823706b2097a315c81705663efa2c8c6150d7217aa2c6c58d0c5616423d1d21122551386270823d1d151e766728e6f1869196634085348ad307d451943c5863e0a5c36183c489bf04d428486588927044428b41e18126373c83c41b59ad606d48c34175892605ec0ba8c730196023c69e8c9303c2320c26f86110f46325a0f0c17502f631cc0f08e6b16e1137e0ba816d02f631cc04780cb1a7a07845b884931926125c5528aa10ad2270c04987210e3239444038785102234943e984df18fa3ed464580330f3a323c83c8563027a04bc6058fe30342369c1f7840f080a0b841258e788f3b2c541df8c0a89bf2dbc26f4569812639443e989c70ac6185420b927889bf20d4605449383c205ec0ba8c730196023c0b68d3d16e204f42498569010a07cc26f824b07de104c3048c831abe024a314c24b22651706340867f08b507860ba85c10c52324c0bd8c730f3a078460544d9896e124483441e1898a13646458569012612440f08931191d189602186248f3b010c0ba85c1190618960498d271a9d17063148175192618940bd817518e618a4649879d0b82322a3cec08f019634f40bd817518e6104c3148c9302da115464b829105e215a40f981ef1a5a28aa314c79d011e032c69e8629052205d45528aa10f4a05d40bd8c73011e032c69e879d0c521e9c6478e2b05222a8430487a9191611b40a391f102191e9e3ce808f019634f4314829102f605d46398413154a2a840b6846b0f4e18243d48c8b140e41342b1814705ea47c40f782671bc11ea61488aa5154238c23d3c79d011e032c69e86290522) (ReplayFast.packedGroup 6 0xc3491b84cc81e3005c06280350e16059459381c11fea04140878f4f064603c20f1c60d0c55071e8098d1e82e315948e5415d8f1644fa084c46b16d103a602e879b098e0aa41bc846281cf35443e940d587a6176a068d17f227d02fe1cd837a805306341a940279cc2174200fcfe51ace487200bc01f0b52005c05f86d70dc2247c438401f803e02fc00b86e110e1007e4368017017e1b5c218842d10ee17ec6858852802f03540748029004e005c00f886701a202fc751909d01ce215c180866b129e1bc2073c0d110be21c407380bf002e1274050809f077205c41c5810919e9035606a8029004e005c00f886701a20b3c05f80e710ae0c04335894f1d09039e068885f10e60d7405f908910661d14687821f1092216c0ae884703a20e5c19540d581a2217c06880e9213a3a8c06a80bf109e0ee40738cdf19ea21c4084c61119ee035c34940e781aa213c07480e7038a04240b880bf0772216c34f815d060e212443583cb080221ca0b8c0bf10b621c479782d510a5042606880e9213a02fc1c5817102121a4c1808856821302fc06a884f07721b1c34c81c681d70dd464040e9817e1b540e340e790e603a406a80d1017e039c084894f0de21824075816d0d5a10c421786c31bfa288c6f68ac481d7213c07480e70212034405f894f0bca1bc2073c0bf01aa034410e80e7076e21a442f80bf06ba0734431885701d6212432b882902ba363442d838b0626032c0cf83b9109d03a606a80e902e302fc335885681d302fc360819f10e6032c05f86bf0d82194418a82050731035606880bf0856005c01380e9043a07cc0b886510cd21b04333866b1e9e1afc2f48879110a221c444888101aa31246278587062905c606880e9043a07cc0848170838f0b94434410980ee3a8c55940e981d2034405f84ad085600a400b801f004e217c423886703a21b0c0848077131a31e44388ea315662be41de861117fa05d454141098052009c00b801f10ce042436080be81d302fc25680270f5603a20b8c029004e005c00f8867021302fc4a782e481d303a46d7884681d3392442340e781d219a472b40d1817e00a400b801f004e1b643728248817f039c4cd80d103c6039c425887505a6214c43983610ca619d441488330fe21d14151885f017e211c1cd81c710920fa408486ed0d6a1a2436941098736194c33a88290fe21b6c43b83cd10560ec44318527108902fe073884b03c6034443a82d310a60a8c42f884f10e602fc00f84a5021205c41c7823082e321a436d8e4310ed0426073884b03c6034443a82d310a60a8c42f884f10e6194c1b0867510521fc405f85630dda0b8c4bf856310be21cc42d868f078e345482181091f9a218c0e2821d066a05c2171c389071e20fc42d42a381a200a400b801f004e0a8a169c029002e007c01382d110be0a8e36e86e7049321dc171886683c721d4073884b01a200a400b801f004e185443983610d0e20cc3a281e304920a8c43382d30dba0b9643b82e38aaa21242a882e510c90b4e0148027002e007c433820501ce212c439836110ea02fc42f86ed1a1e21244cc885b05c62314169884e85c708141b48cde85a7127400b86a507460e1404f82a68547081406880bf0dce1b6c42f8877079a0fec1c4835081a3039c068884b10ea21c442f83590dd621cc34388330e8a0f94785885a81a3034415183ab109d0a8e15180d106c60c0407380bf086210b42108341068a19bc7c942a3909e039c06882e306c60c4415180bf05a60a9c425887510a6081411b824910e50b4e06882e306c60a8c24e8d6f06420c9416982050ca2214c6d0887285c703441b180bf07ba0b8c2104311895e12742f58fdd0be10b8e15180d101ce10c4216884b10ea15ac374887306aa343412485c9040a4702169c0e710950a8e073884b10ea0344073849306c602fc257849d002e007c16983dd109e19541d58fdd0bd60d9443582a319ee196c42d83950d1e211c21f81e7109201f4422835f17421ac45a0825107a22102151c49d002e35dc1518185013d0346068887505c6039c249884b10e6215c8a48829109e1fc418883a107ae216a188c0e7109621cc1b080d110ea0b8c42b9149105236341c98311040a21c442780bf07b6216c347860d0d650f6e41f8877053e1a2c2eb86b287270344073884f05a6215c43a80bf003e129426583930463216c3e580b1058d034605f82310a52081443a887110e6215c17180d1108a100c1c484cb118a0e4c0f383db10b5100e1188529040a21c4439887505c6039c425885701a2211457d88330e8a213c4cd8361017e10c42168cdf0e0a100c2e785230dd6217c68687a710a5148e256802711c20ebc1d0884702d22172201c0e7109621d44398afb1052368c0148017003e009c29586f310ce104420b852281a3039c425887515f6078c3c888330e8a20a46c6884f06c2215c05f905310c216e42cc8cdf0e0a034408e840310bd166642b8875017e10c421783890726216c14f85991b0a247a294c0e7109621d443981e30491132e43a8857073a211a118c0e70052005c11884af093a17ac05f85290996331a294c0e71096215c105886a89970d9443a4493909621c416b885e8213007c252810887330a9c4274369909e127400b83a5013e0a821a8c29f109d0b1633e86ea81cf0d4405f80e707ba1d52073c0e706a2)) (q (ReplayFast.packedGroup 6 0x10e45948452892700344978bac885b0a7c092842d16aa1324006842f175910c623588a8885b0494264842d001a3c5c5cb8c35085f11ac02488a8885b049420184670c32407c09287d11a4a3db469f8b5e88572d7c8b28c0688433f3c6184403899200321bfccc506ba308a16ac60f22c10a7e14f82d51e362fd409280051e363394668837f12b630d2200d2550e4d0dfe78d8b13005a12fc24b8051219238bc473919100fe319413487b319e23ecc1fa830d07be244a16ac29f05aa2fd45aa8313064f122c235840085ab3c5c6728cd105fe2e5a14fc125053e0b54193848917d10c9e233812506fe1224942849718b62bc425f8467000a100c30491af0b8e09ec13485b50c9218e463b83270536337c18689148807125c23384018c2a24e21bfc467203e04e423387d30fa21dd43d78d25086e13e44c8912b190643242798c2c85ab125c5ee8cc505aa12fc1ae88b118461f644738e2f0f0a0a6c12590d519950a7e092829f18a20c8e3078b8c8627183c5f442d58c1e331214fc46723ae1f4c3ea87750e220a7c1898bb905aa0dfc0248d471ebe316a189d1d70fa61dd4189832306ff44ac5c6432388ce46c42c091d70faa1c443e887b71f56198421280491a8e43dc82e8aef15d608241914313a3ae1f643c28cc513d6332a16acb891076315214fcbe917ba351c5aa4125824a32e210cc37f176d07fe74e8532824b08640ff812509920b548028c1684330a7c0ff821904f20c4c2008a491789100614f81ff024a132416a863b174508660ff812509920b5414f8b49200a2d6200bc01704310fee00b85e287cb005c7694241802e0902089c01702250ef600b869c86d3005c259402b802e00aa0ffc3691955038e00b848f006609cc04185a321c6038c0ff82011b290da60928313077a0da45bf848d07ca168c13985cd0b52109459243e5909a32821b4c3bd062604941f28369091a3cec656860f091a168c1398a010b990da61b48f1b109a328a1f2cb8116ea183c4268b731e7611948f743dd833e23321edc48f0f890f5e2468f3a87ab013c39387b90fa6186a1acc26d006228b4321909b003a24b471c431399660ef4233831320ae0d62189c3bd0626119c65943d1852e16743bd43cb8b3a335a1e3c273220d0ef614f8bd085df09b4043828d0c32167480b82ef04c234ca1dbc0510b5d0ed68759070876309e42478c4b01090eae3a9862e87430ca448a43658c1e424a1a2cfc51d050a7e1ac829f06ca0d121cfc30d073d0d966b2828f234232c46508365148a0dec626439f891a3b1c1a8c35112290dee1868eab02da12f413c848f1b1e0214859857b022e13e446a90a101c10d9625e8eed079d0a7e65c8345053e0d641bd8caa868b32e41ac802d06ca3f0c14f839f196633041a28f9b19410e7e1ac8365053e00b47e18cb319820d146508ee30516125c115439988ce0e4a1cbcd250f6e3f8c2ac906487273f3c809915e870b16a444e434588ce0d1214fc29f182d0dee54a895b19410de62bd80d486cb32ac14f8cb91966305c1aec823202622c214fc12519360d941ae8359197232ac7558d650bae0de40c68a95053d0de66398379052a1094650853f17650de625e8eed03310d96264835d0bae031c659435d86b20d941ae43699e3632b21b2cf1b19810d8e05e925c86c30b441cf435d824a32e4264835d06c235a45488cb486c332ac650848919650d765ba8b8116f235a4458925716e50d660928b7e86ab0ab4307909f20fa1f4c6e287751c5241521a8c5070651091669287b7048a3f8a1a2c7e122f50cae024846b0bda23f4497870d00e2092c17782f505521b6405587290f76465c2fb890086231f4c3e887d50f5e1c4421c843700e208243eb424f82ee135a122c55320b9049665c824f024a13240068c17009223a2092c12519422a1c127423b929a08ec23590f714f60d7c453412599660494122824f1972330408d8bd0848b3284127828d0b3a1864121c2450076090a092ccb31972093c19581250c12328401b828b08d61324006860b18320c44121c26f045e17241218f44824b328414582cf04de32cc2358e6d0fa21edc82e87d50e22253401b8049084a46c47d590a921ee15ec1af8101047208bc12d81f50ee21d1c092434188d646c47d591d7129a43dc2b786610faa08e4388902306be42a2195c24f194200dc25f82930c323bbc1378696864b05b426b43238fae2e3c5104315809211ac2128e6d21ee46c43e9824b0af64062127ccb9049e0c546558cc1207e1f4c728809317a10c561278cb9062a32ac12a90f70c22330218accb9049e0c54191916719310c8e65c824f062a0c943088322864b0c5477f8323a2ce328a18ac4c9198232cc65580c7207e3fec60b424f849e32e42358bd10627203c655424f9e2e093a188c57b087224bc3d6424f849e32e2183c22f044e090c2e4424f88d632cc65588b10c1e1f4c3ec87d1166e20443db82ad0f2903fe02190fb14f6134481e824f04ae1f4c3e88dc50eea349405480ff07aa1cc40fb82850bba176c347865b0afe1fd421386f709da1e5a17fc60f05a50bf635c8f1e85cb14dc0e085348577010c3e882bb0fa90b8e0068cb885ab021c5bd42d3855a095425142a3802e031401e802a8493060c8a6423185fa0bfc37a421f876a3f7210ec3d501fe0ffa0e0c66d1c7d043e2629174820b) (ReplayFast.packedGroup 6 0x12429f8541115e337c2a2c177017a07dc1ba86f90e9a38d22a0c0bd044914c67e58ade81a702f41a287e10356433406987248a53052c62a82d518b502860508e6b16e2052c1ae80bd17423d54457816d1722109492e4345809e0d121aecc7120d62daa050c0a1171a320c0a5842518b633bc05e84bf115e3d6c66f816d24b9028605089d309122e22050c35d02962d7c0168c071886308c25f88af1eb60284618830d092e35ac931891489e718447e984d089db208c69287d1213d135e14781951bb912ce52f8ce4892713240638b8d16be297c5d041af99ca184402780a712ba40f47e08465035e33421ccd0ed1d11090e233846b172d052e1cc814b011e112c042818f04863d54217ce6b1741090e7f383990296023c2258085099210bc1218959097e33bc071848786ba310a121c3990296090c5d0442f899a25645cb43998732023c2258085040e299c0a58fe7085e1194233910f172d10be218808713262e5c0b18b888733052c7f3808f089602141cc846508ce2e5c67291d11ad630d4210c24b090d0e662eb84c9084a457c3e8839307322db48f381f48733457c3e88d25185a10bc51283550841052e1cc814b011e112c042860b14ee1cba218c393085f30d45a98c2282973f9c1cc8243029508ee024846b09a240f411d87d10ede30820a5c08f08960214264860b0296029c5b680c70b421cbc215c65b0c1625342d5867908d6457c3e984c903ea2c346728955166e163c2a085431e0d052e047844b010a0714065846b22be1f443db905d0faa1c443e987af0c1610ac6168c35086e10e48cc90f70cc2429c0808259029510ae235915f0fa2349440b843119c90e66121808f089602140c78fe707322db42158ee3040e33dc67f8c970a7e18bc3be857119b910ae26480e287330124047844b010a0e646778a6718860f3e4748cdc873311ac84f87d11a4a208c6214243811e112c296808484570a5c8dc41f59816031c64540e3818e33fa042c00501c6090c0fa8bad045600fc2d1839308ca11ac2238b55076609cc5dd8d2f09f22fa40428823022e148c393422b975a0e645fa41f5824a459c0fa8037079e0e642158ce505163b8c1c984651f3608aa215c2730c16013c41182b30e56204456085a91d3622721e7c39909262e5a0facc3508ce457c3e98dc5079e09cc0fa8c2d05160be41398e39145907d6233915f0fb21e143e987751b8a182c01b84ed1a82176c61881f50af649b21e7c46722be1f5438887d10fa61ebc2128b5f08560124866909709f2045c4c88261a3ce302a121c0e3000a0f3c12189331801090e00280e3079e300400280e3079e16745d68bf506ba090c5f4420184c208042da9270848718641468242879f459c0928d69085e310a071c00509660494264800d0aca2fa418984d70bae43741e787d317ea00fc2d184f316aa123c02880e304e6438c0418bbb09f2045c29144d79802135c600859d0aca41343ec878513d62fbc14b877a8967459c25985d7024a1324305800d079e473c3e987d90fa220443db852924722e5a294cce50c161094235905d055a2a743cb44b3a2ce13246b484b319fd038e045805101c5148e39b877501ba3502279c95707662eea276c60f13d5135e4998bf4899b12fc25e8cfe8997183c67244b3814e127406344ad89f20382255cfd3207d12963808d590fb220048af9035089b11947f5443186ba182c233915f0fb2204474a8b53234612921e7c00d018d0a7e1ef87a8800b0a7c0028bdd0c760f3a201c8290be90f3e1e7829f000a04945d6840316aa2f740438be90c2244ac25582ad1ab216a42518801049634dc2bd889c88072f745d684c9016e182c8b08be8879f0a7c0028c008763182c5bb4105983a021c6614005820a049420180050c16013c5bb4005800a337421784bd091e363c2188cef07623aac1e78c71031a0dec67b44318af62d0c027842503ee353c15587270ebe1dd413f8371013231c476788d50dee325c67b80b90a8a06340b4442f809e33fc23388a8870b15ec1c24403820a04942018431089a123c85984bd1b1e12b42178c2d07623594603828f06f630c2217c60b085d12b625e8d8f0af6486a217c02d00a210ba226c403089a30d40438ce50c2244ac156870109461f64125909f08ca38ba226c467249d10c601684c91846021c028893b198a334430884bd091e363c859842f9c5e01fc2dd85c30a3a251449c844d1279100e01684c91886021c028893b19de33fc25e848f1b1e42cc717807f0b86149c3078565127d0dfe92b89c6820b0dfc0928403086212b42178b97097a00e42458f83216611145b584f90af63db439387370e961d7c7d68b710c9a2e440be8104895b10bc4ad8b8c8863013c2188b88892711ac1c9440386fe04942648493095a100c0068b5e8807100c61a848b013214c460344ad824a12b45c68ba10c2212be92b91ce895b11ac518804908d63d7c0848c5b1fce3392249c4c9171233446118cdd001a12f4662861112ae3e0c62a437f824a0dfc2338bcd09251296027915f0c161f4481e8d2504763f8a249c49308ce13245a9849d801a310a249c4c9001a308a1bfc4c9018e0dfc2338bcd037b13240638c43037a30b2216c0131fed0a7e14f842d20d6186478d8bf508ce021c5d6804f04f2132424b849d23ae124c3d68c3c893b1f4c3e887af0f6e))) (q (q (ReplayFast.packedGroup 6 0xb7c898865b017d055e0ab822181422fd20abc22102ae112c00280a1062604bc1698b5484430e440ab844b000a028416a895b04410b56050839f05aa2d121cfc48b0142013c1b2846b16ae166c30a84210ba10e460508611175a208c159804f06c31c9c6929105166e1f441aac54d138d0c5612582d72216020a188c565024909fe092823b8aca0782112cb8908d637e2110cf1b025e2eba0dec5910c9d06be0508c0082af02845ee41099de62e0a071c0a116a902a60718c428143055c05480a10212023c2258085030a2db40a58f57188613b467741578212023c2258085152e1194705824281530424047844b014202a4042814b830a3b8a054c08f089602142eb84c90296031c08480a9185a18442688fab0fa21f5427c87b70e222a5c3f684928153042454b814b0212013c2eb8205084a124c52f8aeb15de08ec3048d3f099e2b7c3cb854f0a9628d4054414b811e112c04280a116da04240a591671869052e25981091c1611940de41098296023c225810908ca11ac2338085044a33446328b97005a36a47358d6b186a339412581af19fe055c11041af844a0424233844b08ca023c042846b172e04f40168da9186a39ac0d74225811e112c084808508d609fc1128e6b0212023c225808508d609fc18a822484ff023c225808504fe39ac047844b0212021413f803921de0d142358361171109fe225808f06aa0212110c9090742353441141eba25e3a9a0ded167021308840f580a1011e112c0428b6d030a04241a28f55186a2d4c62141098142023c225808516da08840f5810916be24dc48481bd186904260f580a1011e112c0428b6d185a088408487110faa427a110c1eb0142023c2258c2316da02120f5c08f089602141c880a1030a09fc7aa842f0142061413f8f5507223aac67f814b18e2337402784250a620c44267856303d61ebc11090cc872302840c28eab014e10c21c3ce6b172d0d160c28eaa84ff13b431d8cc4844b3c5c5d042218ede033c38690a8829f15947d6909109a903060bb925c8143023c22580850142359411280c1029e31f41458c82829f02840a78221029602840a7822504fe02f40608eab02da3314043834518450306050814f044203021aac5d703e909fe54a8c54844b02840a78eab0326052c1028387044a0e1c050814f1d56064c25e814b084a02f413f839f010e0d54618804f07210d561028354873f08140a5855084ff0814060c0c10bae09fc0504387818202840a7814b084a311c1c38c5b010e25946034387840a175c13fc2cf03e903060a780a1018209fa1a8ccef1ad2331213fca95041b3c6c66e40c1841a02840a78eab0326052c10280c1044b0e7c64340c1841a02840a78eab0326109405e822520d6021c67b8c4303ee0dd402780c0844b08140508315029d0836050814f02963c6c638414f814200e4212820d044a43bc8d08eab02da09fc0a78ccb24be31f20a7c0a102960d840a78351190d0d865b88b9106a707dc1ba84a5050909fe05082251d5605b401c90ef02961094623925f18c1089610680a1044a320c5b8895522ce31f2112c20d0142089413f9167198909fe21284f2844b08941a98e9304fd0d4e1128e93017a2e345c8861102ee0c3426887d30e6e25cc06f42258296109462d84ab16d5083605080390296109410690ef1f86468467b8c97174231c466e804901750836050820d1e2e325a106c0a1041a02f41a98ba119de08948b38cdc86a73c5c050427f809202f421281f7044a1bfc66f870106ea0a12106c0390296316c5b58c7106a631841ba8d6918aa07dc084870f0eea0a12050c08f089602140508c8b0296319405e8387005a083404390ef186a33c40bb8344841b02840a58c6519160e1c0ab842509e633920abc02d017a33fc266906b06a635a47ad8ce519e233440b6830d06ea07dc29f81570ea21d9438087a1041a0d8413f43878142322c5cb857f0856053c668828b144a33c41ba88f5070e20fc31186ee829f0124212814f0fa6457a215c5d701422e5c672903f0c221f4c6e28ffb0bb610ac2ee457f8142052c63280491916109467f8d69115e334405d8cf086a30c341a842219aca12346b682211a2115461cf8cde874300b41a98a5519090d4e0c9835286a3122c1a890b286ab363c247830d0b3e0e8218acd651d26355a0face9323010286047844b01420212069c02d097e46440cc809e8143154475785510142175c21984c901a6320c52f81f481a7175c26480c7006e052c0698c07185a02f43088a9709260c5414a83551861034e2bf8a5f152e034c5c6457f8296297c62d4551814215445a98c7c8aa3028421285419fa6457a294ce6b17110cae5b18087180502860a58425014200dc1958d6921de3b8c243cc9718e233dc0b683628657132419580c7090e33ba195cd690143052c29480a1188e325c63e8293115e321c18688f3064218648f840a1814201240a58425065631c466e80bd0a8114c62128049029631c466e83110a624132195c529014210947aa88af02da0cac05e855124ba332a2a8c049065602f421285418a7e07dc381899686573f0c00788af0526052c630832b180e47cc6bb8de68657192c21c857b0c320caa294c0a10a52320c16a8c7c8a53028429484c90a82031c0698c428a8302842948541115e14fc6658177017a10947f64541884a) (ReplayFast.packedGroup 6 0x39443e98ce50f3a427c2328b6e843b01bc233897d23490726002827300de08746f187210f0a08840e48ce5099627ac678422180de119c73a8e7b1b610876632806f1cea183c62d420f82f631c2104c1a519fd07fe284813901e907ae1eb800480ab09cc0188497027a3b8473c8055081e0c5c44741e99cde01ba0e4c3d1000902162b7916e80df112c03781c5010906be29e8796819f10941ea8797019e133c1cb87d0819f153c2a580ce81c700c4139813d092e020c029c053092e04f40f5897880df112c092806f039207a40d7860b0896049473580e301420be45d641e9835e182c00281ff22be1f443db81e9010e0b3c10280a1084a2d54024894d20ba16b48af87d50e221f4c3d787d10c16479c5fa8bc10f2e43340d88559236201c4330904b11b507fe04380a108d62d520f4c60b000a168c043826f0142122c5aa8f6712990726037844b024a02840e4846717ea0724235846501c600142d1803f088e112c09e85031dc2014c30341c9839202840f481ff07262e9a0ffd15f0fa234940508823175907a60508baf009e2fac1b28bae8393001405081c908ca11ac5b78b548393028426480c717ea001405f80a117d202840d7860b084a2d5446e915e817f123c5b7406f800a07242eb8205084a07a4104846b009207fc167820f00de08848cc834100e20d7c49787ad0fa2433421c84cf0cc22b7c81880be841f072417941ff83920824024846b014207fc1794209814207a4002820905de2d52104c0a1000a1674264844b0412119c1648a1317522f8c139860f1a9e1cac408920c84130284179804f03ff0d945f441e9926600120e4c0050896049487e81c90bae07a4050831308d6001410280a11cda25341a090f71f5646c43ec87d11496293c2d585ad04b2198440887b70b1641743f985110a1e20641a58d8a83d3001449982208393112c0928005039200142ce80a1000a43f45a6844b099207a484f87d910221e1430792170b5243f45a686150b92092c4a841e988ca3cec16440fd85621b3c30240cf946a3f8a05cc56b20e5001605080b9000a2f72037c46b0e1a1c444978b4a800b07fc22580b9000a0714107806f08d610940678d250f6e09147f1905d209a156480840cf88d61f8421c90cd0cc20124212870d0fa24664038904d04ae082456f80bf8dee03f406784e903d101be10781ff017e112c05c8005014208745fa861900dd087611083870c1201be245804908d60b3c03180a1043a133c1228a510e1a107c572898700de01c434c811704963b6c7d28d2e843b012423581c5059e10943e887d51a4a1edc11882450e2234ac7f190c5203a01c420f856b043a27721c3c04908d60284212894d1cda19e43e8823101fe300217cc46b084a39b43e88d250f6e3f8c82e85530ab24422107c44b0172001405f820f05e606de0508619083e15ac5728987064e1e7c7858fef23e606dc00d81f103de02d409a88830339083e05c80a1041e3002179c0a11759083e0ff804908d6112c05c8005038a02fc16784250c16457c4a690f70fb21f443ea824b10221edc388905d00de0404311841f05e624ac11882a907fe0f3430141ff817e112c05c8005014239ac5aa41cb8126119c38c871d0f6e1c443d890c51a8a466421b843904720d7c2b78661204502e60e580930172119c10741cb8896049405f80b908ce051c04980a11ca21f4c82691d70c12158c20f8ae50de21a6436983eb07ce40dc8f980b505e207bc0f8801b094e0ee409a8a8e8173072c05c838719a1072e05f80b90396334416a8f6d0e521eec02788a908ca2ddc3048d43171209e462a861f0a1204e40ff42d59d1e308a0e5c1cb017e02e422581250a5211ac04991ef1ca218243e982f922be33720e5c0b919a1053614890668173072c16a81cb01261c646928f6d039602fc22581251cd6024c38c8d251fc606843908701009e10940fb82850dea1e4c1b8814d017214e40b58b7085ab11ac55f41cb83960b541c3ce7f0c12024c024846b0ee50be602487190e3a1edc38890c500e216a448142d5839602fc26482d5038a00340e582f91e362d7a17cc0bf03962d7c621827901261c8440382f91a5d0b56245844b024a0b5430c859b09761114007845923e60c9e20f8f0e85ab39ac21284591742024c30587191ca21e4c8f387d316e243740d8854f0c4623620e5c0bf039618b45f68c34839702fc2258125070e11ac04991ef0e421c6438087b71a524312081c2790205055e186818101c102fe0ab80bf01422fa205fc0bf02ae072c55784670c122e34049871d0f6210e42bd87190f6e2d9403c41578142055c5ee8489017d072e05f84670896024c72887d305aa119c84281cb1ba10b5680f812482af224405fc0a1089602fc0ab82d5000a0e445a6804908d60284245839f17d6166c19386090b8e17442d4824b218a3bac038439f809211ac8af87d10faa1edc3888ae120b90e460508bd5025e18ec5d342d5817e0b540ab839119de122c2cd8b8d08d6012473f86091f3a37221c8ccb708d62e3216ac157017e0b5422581251e3631aa16ac157017e04bc8028c2c82af339405fc157109a02fa112c30d1559083635c86ea817f33440ab80bf0c1e39fc1068b88817f112c13f80bf025e089205fcc230c1e013c41182b3148e1c9c3959105200239446e28b370f0a41e404a90550d22)) (q (ReplayFast.packedGroup 6 0xd861de85190dd21a841b08368880f363c5d89158843711fc2e0887f21fe144c2d985b11bfa1bcc203841104350f6623c89308473183415981270d6e353c41c88231fb244c4300823921c2012c1ec8732885f1834169442d8d5a375a215cff31fb104e609881388213174c2ea810888430ab438d8e0e87ff11b48d843e788fe42921edc29307af00dc137830687ab1c6c40643cd821a0a448f843c785522af20dac1b5106d0eee2368dd085630c3429f854506ea05dc71a875105621d321d1c3a322550ede163890c82af3d4c0ab43a3a202180a0f4c1f705723ac20e5c537039607a2183c59d060d0e8623f83130695059e0c38166873f0ab448642ef85de35dc0468368872f0acc4864395893628ea1c9c08f1b7d0e462368dd2862f004c18b43118cfa0c421c3c6150f3d070634081c0867b0cf41c342a3811a0a8a1c5c5930775097e168825e870f0d1c71643659a021aac67c43618cfa1a8c32784f509e214ca18bc4f70227044c28b422980ae12046c4421b80ae0c4c240834a83d70c5c10d822903d50d562b28caa86973ddc7f0834c868324ac491838f12910c2e1858cf486470e3c4af82d112d90c7e260896f12ea0e3c4b843138d0247aa0b4c0c51e6605a2106c20d1e3e1baa179c05d05e6147a188c6691af90c2e5fe818118d90be62b28b7e85e7146c23142ef8d520e0a164c6c50c9d0ac63b2873900cd0a9623b90a48417230c465820b117d095e01a8189229d09262bd8dd4848b23cc47a838b11ed090e0c88bbe8463144c6d540f589f210d47d180f4845f092c03642239e363382110c4b5016108760438ce88413015c4214201805e01ba0ffcfb708c5008e0118548805300b401440539aaa014c44640f381e6385c125842c81bf0c340c080de83d70f941a640df912e037a0e5c4ef0a1507262bd843a836f06c412441a587d6261a0b8c2551a9e454c066872882a7398452040cf84e6089a066c0cd00d902fe2c88ef28143064c7aa406f811a03140154055897e239a002c06f019e024c30480050142168c02a804908d602fa067c06f1cfe015205fc7190e3a1edc3888a532189015600280a10b462e1c037805502a6182c5c680931bee1c84380806f02a6109406780be82a7001402a80a112662e8208dc26f02a5033e10e8395209d02fe305806f000a0814212871b043a0ab43c087d3101a180c56082dd22620b7c86e85ad04ba07443b690468143028405f846b019d040e06582a4817f0284053805500de2e5c0d2806f00aa20945c640a180de040c05f846b0b12046c0818c35036e028208dc10300de02fc23584c91c26374205fc0bf02070284167806f000a0814233830b03960284037805516be4004002805508ce01bc1858ba1209a43f410440a180aa01bc0508ce50486203a05fc055172d02860378467014202fc6fc8989185902fe050806f000a081411781ca814301bc02a8323155d015600281030cf6015422581eb020601bc0e480550236001405081c5017e01bc0e480550236021c61a8f890129040e0028055020609b4524410380aa112c0f5806f020607fc0b8806f0392015408d8c5f1f1238120ffc00500aa09b45248055010e01bc0e4811b186905c60379005000a0154144826d03fe0154225817103d507fe24785a31c7905c602a806f0392046c0438c050207378c39088070392015424b810282730c7c0c8908080ab00141e38054817f05fc0b68139017e33c409c8e770b4902fe24685091be607fc6ed822308590156002806f089605c411080bf15da123c13985a31b3608040ba818102f60152100c0bf18b5015666f812504e604f402a842d232502fe110816d02e201bc002844b091e168c6c7849f040205d40c0817b0126049438c80bf1a4a09cc09e8ee1085a25ac71c816502d206841d18fe318610806100800502e2301c02883da844308840b880050b46123c03780950e321edc139813d1dc23a9c0208f68844305c400285a304e601bc2258125012a39443e991af0c12473a0f4c13d0a6905c60f48ce502e2080641a806e83d305c455c806e82e307a467281e902e200140508e41040211941104201839237e403741e98392175c03784c908ce08020b8c06f02e2151c67281e902e10826225831082e30014104846508ce05c4110cb6f186905c61048467039201bc225812519ca18440b84209839201bc107820919c9083e3088e708413175c2648201818e37e461641eb9cd604920e4c1eb000a09b4524806f039207ac043820883d700140f585a3076600140f581c900de112c1008221041e049405f8825188508060e48cee83d7072467f81c9045e33ba0e4c00503d60a341369281039107ae0f581c90402119c67280050c1e0ab41db81391dc230d40208361104508860378425043b183c15680950e421c6472888110f261f4c1aa8602840301bc100821d000a1674139822b00de112c1108cdf02fe04947258ab9185908060378201043b203c6724201800a1674139806f24a639d20e4c44b000a080400283d70392035c0378005089608740c0817b02ea04941228b1319e209cc2ce8230848b035c00282730b3a08bc66f8af104630a5c79e919300a908be2338221901e01ba10ec06f18b6224463241c98392112c0028201851a09b4018859d0c32080411741c9800a0f5c037800508960724092821d0122) (q (ReplayFast.packedGroup 6 0x33e210fc3970c22031c10f83df000a0fb41c08b5f187611b487a43818c220e0423f893908da10b617c8d228703001465c856507010fb6211861107da305c5348a6d0aca473c3e987d91b8a1e148688797035e17744f5857d0b0645c21f6c2730c220de48d743df843e031c1cb8611152e00141ef8b5f18760ffc2368fab0af6134427c87d507c31c441ea43df800a29945068a111732124c16387f9131e10b21eac56b08fe37aa10fc0c7072e087c1ea8b8914ca308a1eac8bd07fa2d7a10fc0c7072e02643088053043e308c6508399838e473a10fc587043e09921cbc069072e33ea066c537019a14d21cbc0c7187e0aac163860d12190dfe2118ff3102d0b962118ff31a3d092676082ab0e4e02b2089c6f307c21ba2071c56b027a125c4bc908722f203362778112813301a4066809903c2038c124809881c70264066806901c607860028cf881c7026406684570c22001404981e123de1c742b284650f62049409e8edb09f23f940718cd4819b02643088069019a031c1bf82e50e9203545d642e589660b921bfc0cd018e0b9404c861123de11945538bbd07310d8641a8c3485cb02640668249818e09245aa8a65175909263088e2b23de11941ea8b5e819b026403480cd17ea184461a91ef08ca0f52066c06917ea026403480cd1c260782066cae70c222c3c049872123de201c232851f092616cc255409986c201a40638cfa80d3026403480cd03db001468240df84920eca04cc0df080e033430780cd00d2037c23c90b303da0b8404c893f0a4e22dc5d08c71023a33020f6c4791c1607d206fc069019a037c55581ed05c20b941bf8bde85cb033403481ed0c1e4614170c565198107b606f806915f2054a096c6f11e1a0fb40f640df819a037c30780cd00d2134c3e98e510259085e28f90a50b62144c22c412d8126300206fc0cd00d22be42b1856518022e84660847709be31c4307821719ee2c6404a87210e321c743b28d250e72205c62182e519ba095409684f901bd085e20b86f3130e1aec7f790371ac60e5c621406985c201a410b80cd097a363c2bd821b243604921c0c0051a4630ea170c217080e01a210fc6110aca035460b4069819a085c0349167000a18445cc8cd5091609541708d1080d30e0410f8217019a11e4688857b0c22176c40088071a4a1f6426883df00d23ff45af406980d209546a78c2287bf176c404878712a10e060e08216843f3b9c10bc0cd043e085c22b421f843e03343088217147a049210bc217069f015c23d8edd069e2ec428e83df2339087e0668217043e0e0422bc00517f10f7e24d845c87330f546114381843e04bc1bec00504e320d461d421f8066184455583df0d36054a10bc0cd043e09c40028bf916aa11dc13f90790fb21f444088d2517a23e045d6851f0f3616a4154821684ff15945e84271819a087c13f861104e20cee17c918484e31844437833b01261c840f087850ac615946508255225223ac1f78270867711dc2d18c9d0b8d0b862bd900e84c72c9c1cc421f819a0b8410f800517f2001430880930e4233545cc878522520fbc6eb86ad04c50c460c88df485c3033410f84770ad60c4419d84770ad6105c84e8dd705c21aec2ca8a4d08b23bcc7ed43118ad618440498721100e0c4420b833b854e259a188c56b1bae1784170c5d104e32fec786421f843e13f42818a09049600141388bf9000a184404987210f0a0b841f78b1f1bae261c711831084e3001420b8dd70d5a2fe4131c6111bed087e2b584770aea137c27e84930936128428385031412165c1388263043e0cec3238f0d0da6105c82486e882a704f42b58153210d03360668d0685cb15d425085970936168c23c83810a3e124c28385030b662824138821e853b2b9c14e82e4836733641868c6c82cf06cc1be816687bf0a8444a436189822ff2172c4c7214a147c28c851d0ae60d8417241e787be079a1a7d159093600cc23d89e9088d070601c829d038103360669167069e2e7430682d319b1087e2b585c10c9e11d41a540cd819a11e422584330c1a251c49c88fd043e1e3c23740cd896a137c25a834f019a2e742d1848b1412171c12585a917fa340404980490e321c743db871108ae24a403644cf866e04fc30340cd869e0332096c56b1db6045c09680030af617445fd8d5a898320d461f40cd99b22ff46808b9d18da0954049842500921c7438880cc896b0d3c25a85a307662ff46808cbd173a31b40498049023a1c743148a08896b0d3c2458bfd1a0232f466c8b9d0126012412a87210e321c743b28d250e223e040368c3f022e04740458c6d007a0ecc284857b0a66084c0128e448437123c859808900662234281813d003a086a1a7c60d069d086e0898ea682a715ac4bc8033045209a402b86810a2a054c2068dd7062e3e9c6ba849b043511d62068316869f123c0328433127223f44a384750f1e087a18bc6d10de1087e2fa86870d0642243298941069e246410f8948804b009418b44b389062a9a22cc41708b112ae206905a880f12f4203449388fe04b428a8ea68913010c74b446b881a375c4c38f0d1fde1bf2216c40d085911666fe8dd687ab1adc12582b3024e15ec2e585a907aa2b0221dc03104e608a2218c2b31581104624185ce86d300b45ae41c1811212f426384792166344402e845f0b6242940e0851d0b3e) (ReplayFast.packedGroup 6 0x39623b803d0a123e1422385b70b4643a2064cf23100102d62f48f850e0d02be31184130ad629cc193909d0359027e764814105520dc4015c0af016a006c441401f88f2147c02e808b097a00e48d090b3013e3edc00f883680471e6c15f8af7106e131c02e808b097a00e48d084ff1d56008c01580c901ca429423185b90891079e30c83cc835b1aec0d641b594e6188c20f89870d3235d43638edb0b3e045c1178d2e835b059c8c9849f00263e9a0c8c3e70317131c02e8515044104f614984bf1f86028c01a8198827309dc1d041318c120f6a097d1b70dd60fac1338277069503ee11890a481e70a3402540858c3211fc07d40838cc60d2a03ecfb51b8e3f6203dc0850315014e028829f03ce01f2025c615060d006600c812f0021007e072802a8033007c00880330032012c114401f803e0f7a025c5bd0b8637ec24d919c803f00440198019091a007c11485bd0b8637ec24d8e8c803f0064008804b003e115c5fe404b891a34442e18d6c803f004400c8609009604f4019801e8097004478d80931a0e30fc5988b2d0095007e00280828023006430a801f12760044672401f80223394029801f00222fa409e807b002203cc018801d072d03ce03d8011198a2ef4677407b80222f9c0089005185500460298011003201dc0798131000a01ec67c413180320b6c079c0f306c22fd2079c011003203cc5d6813d0c2a00145fc805718023b840da40f380321854008800501e600643048131015230ec5de843b184504c6049872110221e148f78465230a158c09e89791d4e13bc4b08ecb05660b7416f824b07de227437685a90d92181208ac04b012503ce098802f0022006400280f317f22eb400e81b50c2a3002079c0190c2a06b409c8011000a0644098802f0846006430480930e421c643c280f3022a08a412582dd05660982079cd0501e63352041c083187506b600f8131005e004400c821b003a06b4153824b0b7a25e44eb84f9047230040da8bac8473006430480931b7608e48c680a88473161c56c804b1845086e002827117f100460298010835b00bc098863080971c8411c87188023004400fc6150031004667d801912f215ac09e84f90c12012c5ff801f17b600c400e8010809724ec00c897909f204f430480650436112c02b8ee11c4e2cd459c8c4119b6024c8c68719210a094c1268d2508e6353c7ec87bf009606b46c5421b927615ac0088e27188220946814083a3de119404141d592ba0eda0e5c467232a45ea0dac3fd17b903ce049871d0f621c843b2802f0df63f9423284f901e504e609e8ee1003604e20c3c0051875020e159860f0126358438c824b1a4a020c0208d4e8227103c202834c81c720d460e4019804e3c6c00c407b95ce06d200cc0190902015c708807a818302f40604019803201ee2b5813d092e3b6c0e586370cd2044c03d4019805e038c00c8e62804f01a46778187004e086c03481d5000a0704674421b80d2086c672429d8aca30b41d88b8c8437031c0c3c069030e33b46558565185a085e0d4883c830f009c034821b007212f4676808900c6061c1cb8477171a34448598507053a30b423b90b30a0e140c688857b097a3ee462d8af122ce085c662832919be0c34305903504ca22644008d250f26153c09943e195de2bac15d8c2c8437086c0348ce507be33b46e08b8d0c16457c1ff8fab0faa15ec27c83e0880f20dc5678de087bf0e5c676421b80a6009a10bc59508b1061e203821a804f01a45f4802703aa01a40c38216876306a456b4217872e085c23b8cab12622e3461680430761085e23f860b1b8624e20c3c06903aa009c1cb820906aa32ac62d817b07bd04ee0c88672804f01a45f480690ad61184013813b083a10ac23b84170ad642740318c5b042e2e3420b856b030d10ae23b81350a1214da20ec0690ad6009c09d8417083a10ac2b58417171a316c0c3cc2d1786320c6eb8987030e1aec81b81ee88c307540348396804f01a401381d482a700145f24027804e018c0a983968857031c672402780c6009c1cb441d826a06440f941d580d233b209dc06903aa04ea1f6c67f08c104ee09d8ced06aa2fa466f8cab02fe0f7e30591ca82772fa4676806319be00146728ce908f2024c39088070ad6137c2498c5b0302415409d86ad0af6375c08985d10b8e107468941d580d20f7c676835503aa2fa21efc06900c633b41ef83970866009a1efc06919da182c5f48e2b17190e5e0028ce8870311942d4851e84731e144088d2504710c5e5738b0683fb14fc0d5842a825b07f48b740998aca0262066c04316ed021659391ab1ced00761398630802309cc018813d1dc2125c008801d019901a60348085025a33fa10fca1f138d071e40b9013138d04b60428af900d202a4683812d10f62e82096c12d05c20264660412d800a009c6824099838e271a013c481027a15ac753849312f219642898027090204f42b5865912f2124c91f82691cc210340898317025a06446ba402792c2044c7658026810b01a404c83970c22087c5888b0d070232cc70991cf0fa61f646e28785102243442ee865b1a42485c4f5853d0a7602121c0c611000a33e41ef83811aaa2e5c1f68c3516da20dc6458a251b9a273c67843ed8c22297c021911f08ca2f6474b43818c2233441c084a304aa2e5a1efc2a90f3625721c0c0051aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc6db82411b6a479c67b8c710f5a0a2409d4195810a02fc01180630329077e30c81de83e70cd419b856b03cd06566008619032a2f440028bf9098e0174528846d13a211fc2d985b1214a374c28a85130af6077e2058253140a02c43689036832b00145fc846d084607140ca870d0f5a1f4421b843909a213e42bd815f8c120f52042c02308da02140a38456810b008c2368147017e30040428266817f008c05f815f08ad06565e88af723ce2f0205fc023017e11b4305882d236102fe011815f08da2d4c5ee409f873a0842011c023171a027c0118ce4813f02fc04f8023000a33a42648479151a344428f85b7004d02fe011809f032a33bc25d800519d22bc403184790b36457428f85b1017d065604f802317d200140728ce8813f008c0028ce9013e12f40ca85751989065647c8c2c813f008c5f48f271859008e04f8023172d06460d4887c8047027c01180ae82af2d448028b5a819300145cd40af800a2e62011c09f015e008c0648a8d1741032617c84771a2215ec1324023868a3a4c0118f1316e22e445af8ba105722b4c4008479032902be031809f015e07cc5d040af96aa13240578b6b200a2d7c05b8b7f15ee20dc4108b70815f13240578b5f016e2dfc0868229047102be8028b54813f02bc064815703c2132404f8190825304a40ef41919e2635941478cf72342029c6828cdd084a012424e834509fe325c05d8c70813f3aac0b68d65051e46841128125000a335430584a50322291404f8c69034215948e7811d10050896755816d1aca0a3c8d0834509fe064466a8c7d199631542128362832b3fac81a4191800a33cc1a98c8e82af03240578063003e055c67f8fc3006a3194266829301461a146688195196604740c88c6519a20894678419580ba131c4c18b6d115e322c0d68cf106ea216415841578f360aa40ab8cd1053e32cc1458ee30f360afc41b8ae7032a319408e82a3032306340c842a399e20cfc0cc8e67037222943b3836b048906560ca818919e20cfc6f38c8a853f3b8c0b6828b106e2db45338a2519163194678833f017a0dd4449925c82af182c3c686cc819302bc064815703c10a360028c3282af061c070c00501c23c5c68240e1800a359414584a51d3e3352064c0af02ae032461a8cff008635a40704157819230d4021860b02ae2ddc65941578086055c645814b01c1055e021815718ca02f447c8cd11dc605b42c2415794ce03864748cd0819303240708a8d188503868b38043151a0f3a064c4771a2215ec25e8039088613e47dc80c9180e055c60b811d051a302c3268c3102fa03848b38c2281c30c3481a873f01c10a367dc8c07023a15ec23b844309f23dbc39e88072069055e60383451d2635946058c31051602f472687131845032623b8d110af6032481a41298d2a1cf2057c063015e055c5fa800519f2131c02e8317099204a465980b719fe18643e38c8b13a211fc2d990a50a2a102c4e5833304ee079c50282270a4215ec668836f03ee0c2468b80928253001467c805d062e043457b91f30f3620dc19a841904ee322c15481a10a7e36dc6da8cf118ca04a44ea4271883e188c02e91f31e19067613886ea82af02bc61a8f2717e902d63118986815f018c05780b5033a115c002821b024a24cc2458caf17063e1c66a8cf309f231a4049811d02ad086e002861921fa33540fb80930e421c0414082a9029a33cc2b88c8f0362027a0cec1ed0992067400280b7211a32e20cecbf909920034528819d0936188c20f8a73130e0c9c34c91f3001e3e9a0cec4c9001a188c20f8a73130e0c9c7f79050816b02d405740e9a14a11948e180e8816b018c05a819c83cf18744e4419d95ce131c02e8479214a067414685151d01067654381e7033a33043e38c9705c211e428f805d04823edc15482a31ac631c40d0821a833b079c57b879b106e0aa40d0819d2172325c29f8db71b6a33dc1148c70833b1e6c154810d08322bdc0f3819d04810a3613b8a8a84833374118cb3b0125079e0f98c00833b3e14152824103ce06720f9c619019902d603180b501cb1e6c15480930e42394440887d315820e048af40b5899202dc5e8810d0f360aa405a8bdd08322bdc23c85a30a3e42947cf91cd0a3a14640f980e5033902d63058304815f02bc22b80051e4e30ea057c063015e02d20dac17b239502be03181b5015e08c43058b2b182e10546fb86ad14e108c630581b508ee02bc04991850e32158c6928d79055208c491240af975a010c3058b7717a2104c31180af14e6261c5e086bb206e06ac4459038836b11dc30581b50c46461447e85630463188c6fb90030d5a15ec37982e91e8906d65d680430c162ddc5e885d714e61ab40da8d3920a9042634083ec816b02d40848609019b166c8ae8477097616442e3867f0b623bca05ac0b5195e300406680af046109c678586c3078102d605a81099802401462140b584e202d413891850ac61864084859b22ba11dc20f86b9213a3d0477941098b3611dc39a83950b820422138d0b904cd08c66218c97178637946388d250fa208c426940cd9886033466040b59f0a02d430e83dc84cf2eb447c8bdc84a71854106424d8992090e3048026845314241144241827e07cc28c8b82847311dc072851e8463158c215422f973e0902114c10d027e090a10dc11d13dd06b61c186a705dd) (ReplayFast.packedGroup 6 0x1bcc3648f0b13fe2e24290856103ee262c07a81a10335039e02d80bf010a039c5b88b9106ea2dfc09d813f16be068c15c8f650e4e1d2c3ba828702a104fe0028b9916e22e441ba813d106e1e6c5d08dcd0c16248c17388f482772e445bf817316e1016e0428b910276016c05f8085004604fc0a58b6d17422e245af8587061e3a7a09fc42316e214fc1ba90d90f9e05b43be8ee3050a07dc5c4413b80b602fc042802302672d5422a8ba080b702fc031805b1f86003c149841f0c3a4054178823d0266069416641338ad6187420f909d23e6406c0f990c680b702145aa84c90046021405f806300b6119c07380ff08662bdc1b240e780460214099405b81ce04cc0d8805b083e15ac30e909d03e207bc80d813f23e60b04780801b05e2129c0b5897f130d04ce5aa839317222dc429f8375075503fe8028b5e81cf051c5aa40d983563b6205fcb8d010b039c0428023099202fc063829d195502fe07380bf010a008c236842319560d54851829d07221f4c3e887d50af61cdc3d78711086e03fc62d811d1ebe01d4000824b01b2337c081c29b0ef503660be81d901b233141848299045903fe27c800519d20174263803523ce320c12b899100de0a647db8c910a3d039e0428aef15d6008c23684c901ce031c6778c2d049a03fc26840e7810a02fc01184230206316c0998c2d0276320c0c28f5701cd04ee2368de5017a06ac39385850c821c92099c5d716da22bc1a88c830562337a081c52d017d03fe07f83e081cf23e466240bf810a2fa404280bf06aa0eec01140bf817e0e1c0428be9010a337c01180e7000a33a4081817919063804263856b026a3a840db91a7093e12c41774103800a33a42368091234a36c438e8e5109f215ec38887d302be1342073c0bf010a008c1c38005185a33a45f4905f19be11b4577810318b625a40c0871d234a36c438884f90af618541ea40bf810a008c26480270c1213240638cef08da30b40218e59207a08cc8d184d107fe08dc1af87d10b0e096c692876902662bbc72d40858276021405f802300c6039a09cc983037e20da088c4c700ba2b9c04480350222053c8ed40e7800a11b40f280e71a0a049425f82931f8615941c8901f0146003c01a857b0fb605b4634875b023a49cc8b581d681cf07942368423106e06840738ee31ad205b466082e1203e1f443ed91e70eb6325c0eb8189023a31c2073c79b057e131c02e8983106e0794073813921ae06340dfc1bf066e0e8209cccc1072215ec09c8fae81cf1e6c15f82a9098e01744c1883703ca0014591846d03ce06e473380e70526106c0d740e799823374073901e83cf0224088813d006a079a0f2c00508462db40ff81e51a0a323c2968f55014214fc634816d089e33ca0ffcb6d1dc635a45338a25090d07960868b6d08da108c0f2828f0142325c29f87970fa649d48f841e58f360aa40868419066e01748f98b6d000a2c8c21181e503ce0a4c0d741e7992e337467b863f18e107965b6852d192e337429f8abc835f18648b9413b810a02fc01181af0275053e263805d006a0624062831d00de3edc179411180ba131c41b8221022207fc1f2413b80c604ec1478207029e1a14771849b031a0014591846d0846182c8af83ff0fa21f542bd8711239a481474080b1022203a48f38c8e829f11b40a7818d013a028c007849b01660aa40eec00516a6182c8e3878d19a9053e2368b530c16328462a814f18f904ee236842300c604ec342849b03ba1a1424d828b000a2c8c236860b22be0ffc3ea857b0e22481405989830162476c15f81b904d608b418d8eac83bb00142a08c8f00ba20dc0748111044104ee0028b2300c604ec5a9860b22be332c66a87d30f3620dc6e2877520aa0aa415f81b90d5a0a0c205862306e20d020d7c023010a02fc2368b6d000a108c09d8ee30a82323c0f282708277108c5a9915f1fa631f2091c03522d102fe042802308da108c03180bf0276305c1c8901f0af61f4c3e887d50e6e1c440918c43052606bc6118f5702da479c6058665180e04747af80750002092c551919e835f0a4c25f846d0276305c1c8901f0fa61ebc21b86610faa1c4439b87d10af629bc5368a690112108c2c0861924e617bc2f683bd0ba61afc32791b5035e479c2718c311032302c3ee8665032a301c000811d03b1048e236813b182e0e4480f87d30f5e10dc33087db0eb61f5438887d910221f442b28a6d14d200142118b530c1615f4611828b04de1e4c0d7853b0c6620643fa87dd0ffa0654023804521be471c2ff82a9056e156c917879918620fcc09181dc832b3d7c280413b8276310c6b48f55014214b461181851862301c31f8c0a8277108c5a9915f18461f440a58260817f008c2368043010a02fc0ca813b0526186447c83d71152328209dc8a9198102fe05f813b1ad2299c0a58ee318e20c9464b413b8086108c09d8f55030a23e481c8c7c827723e466e40bf88da295c09d847f017e0a2c137864b24a102fe23680be832b010c54040bf95ba2b6405f413b800a11b461d8b1d164202fe15d915e810b021405f802300c6065409d821103ce0494236902a83cf0014591847f214a144c28a89d10b6216cc263805d03be102c1dd8dab04a6158c36881e68423086c1dd856304e104ee09d846d05c2374209dc0051a0a11b42118af70f3620dc64b82a90342)) (q (ReplayFast.packedGroup 6 0x2fc0098023008a184402387211022016c2328aa901050116022807b0192001403d804500262e4c78b807b008a004c5c9802316a203345c28f3b08ca203a066c07b008a2d44009884d004501ee00280451a0a01ec0098005008a3c5c67c40bf85a6333203dc07b12660114042c0130046001417f8cd480f701140098023000a2fc417f8ccd0c1e16748f7871b055a27f423287810e850116022807b1741011606b807b008a004c5cb407b80f6021425e85750026008c05f801705a63372042c0130046021405f807b019a310c10285a3059e0b1c155890b0b1a1fa4201890e819b02fc0098023010a033400b82ab008602ac88f872704aa39440498bde819b2ebc4268c24817f01ec23b84bb01ae157c2cd915d001e005428385030212042c0de40b388f2344428f85b7038102160098023010a01ea054c60f1c06271a051c0130046021616783d880f7004c67f807b1ad2004c011808501462fdc3128c368147004c0118085059e183c30a81d4813b024c39088110c1e053c407408580260484011408385fe038c5eb407b8026008c03d82d319a101ee16784ca80b70bfc4078bd6808f0b4c0498bd6808b18540664017859e132430480688027011c009805b008a005c216405b808e016c2328013000a011408884c9059e031c00b807b010a06145cc8a11141a0ff45c4809d17222614163849b093e263c8768167022608d480d8082813b2834508800517320acc30782cf07a64154356856b09260b1c4c78ffd081a1dfc376850505ba3c2c1cd824b064502160098047002e108c0fe8b7080b7011452f8012808f004c16781110992031c02d4013808a004c00b804716fe0be410b407583521fba023c04700b7005c5af4047800a016c03d80bf051e004c00b843309920114023818d1dc60274051800f093602cc15481dd08ca0be486e87d910222b042d4851f06c9011e0098045000a005c5cc818b01d1011600b81111741005e03d81110992021416780c7008a011c45e846d0c1e3eac27c909f0faa1c443e987af0eea21ec03a8c171846005c603917d1ebd005e01b80890312048c0628e3b013a010400b407588da427c3ec88110c1e3a541ff857d1f5619843ea87110fa61dd443d8423182e29a4605911109ce150c3e687e322fa0652023c4c9059e21ec054404589920b3c063887b01ea001443d8c3b01fe22f4236909f0fa61ebc3078fab09f21f5438887d1059e21ec6118133180e13ec23f804518620a5416382ad137d0116236909f0fa621ec53487d91022183c74a83ff0afa3eac33084f90faa1c446e280050bba1abc76d87f5022e1ff484b8075008e011412c90e101fa1cc2099c037030a11b40448123018a28a413a831d1d3214e440540ff88da427c3e8887b0846098207ac2cf015310cc054407b826603d408884c900f60b3c30780c701fe2d141cc8b4881ff044426480ff00f7001409980f50222132405f807b1736049405b815682670444099808481eb044407a813316aa044407a84c901ff0b3c09980c701fd04ce43d84c9059e031c3078e2b17590446002811102662e620a5c2ad02bd04ce088814b0c1e04cc25f815117722dac1c38b7f239e1f4c3a587751f5a2dc44c2912b17110546088814b0c1e2e440a88b7f07ea258c8e741518222052c3078133084605445af82b31ad22e240afcf7903d2156c1d14151972214b46b48b6d16d62e2431f8b70829f1194554414b826604442eb80bf00b6004c1478bb9029e0d7469d861902962dc20a7c11116fd052e0c684150d860672099c11116aa01ec307813302220cea09fd001138d04ce0888b55026601ec08880931ca21f4c07f860f09a6119428f90a50ac6175c06b851515ce16cc30a846a826701ec088880f16a90446042846d0bae108c307909f07fe3eac3e987d910221dd489586610222139c3cb41118eea0ab417d8110825f0214090c2cf048d044608887970c061804348856f1e11044633b86790c0901ee0428b5500c6008c04280bf00b6004c0888423025e2dfc5af8ba105f21c245b8860b177a04848e58b890a7205b403d8ad0825f13240318023010a02fc02d801302222dfc05b8ba082230444232861905221054361893512ee0b1409741318f7a0bb2088c2b516fd004e02d80bf010a008c00980f50222119c5cc4111944a064c050828f17420f0c5c4401380b602fc042802300c603d414781930146127c24d90ef001e004c209811115ee464c876813102c90446877800f051e064c051849b0222119422e845f062628941038413026616cc09f83e305e216f4175413f83864722099cacf0219044651280a1022104c6189847f1a12117c22e82eb0b662e7c8df41119b322e8207ac0bf010a008c099838700b5039e8bb858711a9016e02d80bf010a008c03180e701ea2dfc0888b5f05f206a4098883d174104c60d48f650e4e34943ba87d11d3e473c0988b88827706a43f791ce822300145cc8a111722029c263805d0222260c8ed82f9083604ec5d082650b0e3ab416a413b852612fc6b4861d05ea06b487582448223206c08840f581ce016c05f80850046018c5aa80ff16aa2dfc54f80911ca21f4c31187190fca1c843b280051732284404684230992131c02e80b717421e4c29c847f13a242942d985b105f2407c28685150a26272c0ef840b041a09dc2bd859d07f6) (ReplayFast.packedGroup 6 0x15c0308bbd017d01860098279247e007400880470082004c032860b177a05841954057800a011c00984c91276010461d4011803a011c0088013099224ec020812500ae303c04987210966201c7da8c0c80af004c00e8047002204942118279164a16a431184108023002400984c908aa0042023c057008e184483080930039015e00980090992011c16780191965011e00e800900261324023808706ae006451e8ca4808f0024020801d184e01845958c108083401400ec013099202040208019049a0074023805706d2305c8e790cf0fa637142ee865b0fa61dd417d8dc50bba1f6440887851a4235044f58e950a7a14ec0964057803a004c26480731276061a023c0cd003b01f4020824d010201d40098273003a011c06a401d802609cc2648019005a00240928057003a045c03d909f196616bc62680d50af610d4291889d101a16a421840758082093405984c9002600641aa807481670104059407d8082093426480130032020403e80d701b203248e787d31b8a004c264893b1f6a308a064c4c90026006406c8005095e032206cc013024a0da460b40d780fa033602084c90026033449d8c2c819b002467240c98012004c60e8369199902fe00480130992041449d8c1a80fb0104126813b0992004c00c80b3001201ec86e8cb300fa3282059c4c9002602be00c8caa80eb01d426940ab83523d9203ec07d0a9e3ad203fc0091965010604080411f36004c1458358808301040098087010200b418180ab00c204940578c3b0026159413c807f0026019416a40af81020104009802d0606021c055806505aa30ec009808708ce058c61840ab802600b4181808700120a32051c28f1f1d01060408013005a0c0c13c860b00c204945bb80411afd0266016830300c20492040c0130992020449d80a300320934002809917462e9c5d591cf09661f4c90c8ba48133132400980a3003202ac259815301320492055c0810146093405591cf01321f4c5ea8dc5243902ae264801300322f1c1fe8bc48147004c26480811276028c0c88bac814701845e840858a7e0362040c009002600cc5e58081049a2f8c8e780050fb21f445f8881109060efc5548ba8810300240198bcb0aca004c04382171751011e1c2804680ff0a3c0e586091f1d01ce00481e080c339ac009405b922e16dc48c40478c160acc218881310221e1c39687d905be3f640e69078808b0d0c89c4033802600242648e6b0021008e163839e8013011400280230026016c0438433008e002400984c9010e0064092856500c10026011801300b6021c0288ce91a0a2fe42648013003204942198047001233cc1fa84208013004c2478033086601941c4813f0ac626546348de302f6377c39087190e3a083c6fb857b0f0a1ce4238865b21c637a43e084f90fe2036c35a80090d1a1e4a030c4bd00a200cc2478d8f010201fc85985270b8624fa023c60f0c16011c675405b8046061c802802300c2016c0028013099200646798bf909fe4684634837b19a9016e011800500b601840118125000a33cc00980e119d20fd478d800501c233a4159860f1a0a0354226907c80c3008c0c3804500460014682806119d201cc1be8bf880e712f400983d300e640d2030c023000a201402dd00517f1011e009860f0445011678d801280470d3c009c013008e2e5c03080130046016c023804516be282c507811480c3028c030405b80b6018602380ae80b7011c02d806116a901ee3ec87d110220efa030c0450026008c308806108ee0de46884061808e2d7a02dc04701662d52023c07b00b6115c03d801300460b3c055805b008e01143088479010a15d47cf849b175a010c40b81e3038e0acc88287270b52158c13f854d0f2e117c22d885100c2147441882ca8157016c03d8005025e2fe2042c01300460114308805b00f60b4c5ee407b819202fc04280cd0086021410280bf0026008c167895d01561c9c3958dc50eea204400280450026008c308807a819b004c61a40c9810a02fc06480450026008c3088043059e25740e391050aaa153412440c9810a02fc0098023008a18441698c1c817f02140098023008a184405f848b22ce34442bd8e910026008c00280450c22122460f40bf88f234442bd8ee7010a004c01180450c220b4c0098023008a18442448c22810b004c002808519f211fc85285150a2627442d985a9098e01740098023000a021418b8045059e175c26480bf106e260c01380770b7a378480d8407081a3b6c0c7897b111d02fe0098cb30026008c0228611143e473a042d16701660212041c3750ea501ee2ed85dd0cb6350490b81fb0105016e022801300460ab430882c30191011e0098023000a0114023820500b62fc404987211022201c0028b01160a18440fc80c920ee0abc32d8083164a17fc21484270d961f2202dc0130046011403d805b1752010c30888170566071c88287270a9a3b0202dc07b0026008c0228611012639443e980bf106a016a05fc07b008e004c0118045012639443e987191a4a1c844088807040a001430881f920ee205c4e386ad0cb6298453185630926032415482af131e020c05f40c983f2024c390880720ee196c4088785000a184456082dd04a2020a03dc01300f62fd205fc5ff081a280a041c38d21bd01ee072804480b7473c60840478026008c00280450c22))) (q (q (ReplayFast.packedGroup 6 0x107c2b584091e1902ae80289e301c102864f180be803b278c00e4071a00a2fa200ec04f003a036c459807120d6372c030407180e202b4055840101c501c603880e302c644ac0c3806080e341ac14980a10a5a35947aa8061022a02fc06681850086108c05d807e803b00740cd80db1ad2013e80280e0803b066c0c08173003a060425c90211a0900760c090d30972013c88c8cf7216a346c0538cef146e0aac1638cc103520fd4469801d120d013e5d086210302434c7278cff19de205c24885670e521eec027846908a6455c2d4850d0e4e1ca43d787111ec201c408b8194830340146009005090a2fd40ce8be90b3a06045aa8043102e1ca4388847d150a2fe41258192833b1674196419b93c600a20cac52f049613e40e485ca811b00d40c4808d014905ce14c856702e5017e19b834300be0e820c9c46900e105ce24881728323171c281823f099e09f20c7c56b0c46107c7f840b5883e02d20c3c7010e56205a0c1c043056644120c0c59d04e647620bec387015905ee1c3811482e712dc81d86170b3a1ffa0b8ce6b003105b6735816282d73c740144095812a1c84156860d100e1e143808d3705ba35042bd856882cf265c0794021804214ca05cc0b900310376070807f017e018401c90ef01b905964618d97119d058e51b801882bf01fc014858702bd05860218469120a3f8a0afc3750bbd051e4f180ac81bb093c08a40bd88d2058a035c42300860aac0b88817224203540148727049601ac2bd843501b9021603f8085017a051a042c07f010a00a20abcfad00fd02f61ba853f017a05dc6de90d90ea2002c87841538c1a235a0a8ccff13b633c20a7c17b017d052e7a483290ce2112209bc495026d01063048040828f289408a4053875e014a09fc339027d02360c4808c804b0cd419e40218042009209fc331111d03c618081ea811b0234078413b87163522099c18304c5037639b877501ba0a02097c255006504b640b872b10220dfc2ab8838800b00140d94125800a3692075c00501d5048e002830a8243001472e411f800a2cca08ac00519e9044e0028bfe82230014598410b800a2cb2084c005156104160028ab481ff00145e740fd800a2ada07ac00519b503ce0028d0281d3001465f40e5800a31ba071c00519d903860028bfc81b7001468340d9800a2cba06bc00519f903360028cfa8193001463140bf800a31b2059c00518b102be0028ca8815b001465e40a9800a322204ec005188902660028c948103001463d407f800a324a03ec005191901ee0028c8080eb00146334073800a3402034c005163501860028b9c809b00145be4047800a333a019c005193d00a60028cd8802f00146294013800a2f6a008c00517cd002661f8005805200143078a3d0052001400984c90012021c00c8016800b004c24b8009010e01440148011009a1594002851f214a16c42d9850d0c2a01840348203040200cc662823101261fac02340698022033c00940618012004c02680290f8e021c6414005800a004c10e8008809b004c2648009010e02ba023c2a90bf647a46b14017813a0492004c029002e004c004804d0966308c4268c2c801300a400b80110026186413c8009028e119c0238c3b184648fc0fb8231235e301c154857b075a30c4148922e809b001400b80111852183c30a80228053005c0088013009a01841b480690c1e01d403d8bb90052473c3e9874b00e501ee0348075002601340308369002e183c8e787d90f0a27ac6184009802e002461a4075802601340308369099200448358019002e305a039cc071f5a302a034c01300c201341b4801120d6005c61640618992004c008804d20d6006424b812500d201cc717824b00c101ce0028017187501a60098011009a41ac1cb40618aca0ab4054404d8026125c2648061059e183c00c845704fe013428f85a9043d0186009804d010e2fa2026c0171759011e0238012802f004c00b827307960042023c031002209b4079401d9fea10fa00bc01d0c1e011c00b8ff91989011e8028013002241ac5ee8ff9002d00ce0e28355036a316a00ec13b002f40140098011003a41ac00b80330c1e32aa00ec03317a1005e019801700fe108c650814b1955005e0198011002641ac5e840118022004c264801d1276310c0268047002e0e64023404d808e132400982cf003200446604047808e0044677404780260044023803100e5011e0238013002201a4002804d19d6082462e817b0aca09348e5404d80d2004c264801d12760044030804d200a1f7c604404d80260074264893b0022310c03480471bc61c7c3ac87191a4a05ec03a83890022069c2b281a91ec627bc05681db009a2cf45a0811f057a35c203ac01d0026132449d80111886004467b801300c201d413c923f18e101d60bf80910e3234940d3871f0eb21c843b281c50022004c03282e119ba2cf45a0830d0352350c056920f04be2732034c0470026132400e893b002201a46178565035209343f784d280d300440098069005a01ce18181ec80d300446004061802207b2023c01d0026132449d80610022011c8028c18808f004c735804680c3011c00980990022011c0098e6b17a5015e01690ee808f004400984c9003232b2020c2cf00d10076008800919fd004600e80110476011c00984c91276010402b84b3030d015e00e80470082) (ReplayFast.packedGroup 6 0x95489b875d1ab244aa01bc05100020e240274001897e449402b800916da014401b82990002008a025c12f015d00de0048b6d00aa018402b805100e200dc02580ad017e038c08e83f5055a0b643c087830eea1c4473282808097092c0254071801201540308b6d00ae0144000c001005209540714001815a02fc0148005000101ae05680bf0052228c071405780122db41498fc3001e01a42638ae7106e260c01281b9059e018c20581ae80a7015c05940519e2e01440048053021e0452029c5d50c8e191431e829b027612fc35e85d5053617cc2f88009042a014a02bc2d3002d014602b8051095245d202bc11500ae014a034c00d00e5015e081800901b22b9c23f80fa80a3002425f8051022a0a6c0298ae708fe429428f85130b62015c2f785f300ee0b2202bc5b72269014e26d8061177222bc02980cd015a02fc0398157023a1d3438890a880a7063486b4051821e0022000c001226d00264f18008809f045402081c5033202fc03f8f57025200a2022cae700d1010e8b380cc80830074030403182fe0382000c11d0ec61d9439d871503b20004036401d80ca008a004c01d001100be5dc813c8047008c01789e301c500be00e802d010e189c004402d80c2008c5c680431c6d008e02080230bae00b40178045127603348b380e1055a0b3c02285d7005e24ec066848d003202b4028802d0062183438d878105ba092c6c087a5017e053c08b8ddf012602542bd871d0612111c39c84ac808b00bc585802c805f183400e8009055a0b3c1638a42805b007430682cf005a002416382ad148500b630685d7059e00b424a84e11c5e0a8431088fc805b18340148497055a3b243808d590e421dfc04982dd01c2092c7174023803a0104017802d0012310c30b82cf004500b6020802f005a125c0288a2d219200a4022824b124d01161678019015a38bc03580e0805b010486d849516162cfc5a1906d19ba00b44268c00805f18240178045009e38cc06d404f8c12013c24b80cf0052014c25f805680a7182402782cf092e006408f80d900e200b402a90c91c5e3d6c02980d304d209ec7f88e671c4101c6304804f092e033c0148057909a0382027c4b712a5011600e802f001204dc621402f803a1824017804518ae0022022c02d0c120b3c027805509b612fc6b48f5b008a006408a90c9092e02b402983f5076a0014489404f8c12036c022c4c516c100be022802f0ace036a017c563059e013c00c80e1015a015c018802f005201ae0a78f1c80af0b3c00c80ad092e0384028860900ae02fc0a78de30e421c7c3b28759062a01ac2e882270af64024014406b81c20b3c00c80ad029e09cc0b5405780a216bc4268028809f182426284b72375011600e85670011010602080438ace0182020c01d00862d7c03084c5008a2d54020860d22ea2e82022c4c509721372021c62100c10106020884d171101060208ba101261c8440390771a6e196c3808785040a0ab42108d41209e0b7489881fb0d1e0e3c12e881d0ed5010602082ad05be1e04728877522562e246b4809316a90106020806100862e4414b84c28083010c5c882ad17120184020829b04622d52021c01d00c22d7c1fa84d916fd010630b88fc803b01140558041223612e402b804f0086007405388170e521eec035842306fe04b481c853922ae02348108c8e80d7013c02b88170e561e1400e83f90566011402089f30156446c25c85d7196633443ab8150808300742eb804f059e015c0138077102e1ca43dd83f9008a02ac01a80890086019408f81730052108c1bf812d207214e48ab807f00e603140208e99026602b2027c04f00e2159c71b404f80d6013a038c07100d7278c022806301c601ac03f809b019a02844c884f901f2015c022806b00fe026c0668043015a3e0439388e90f5e00a421b811b08790286022806b00fe026c0668423018a062408f80350112015c0218135015a06a47c0872702c223a43cb8073005214e474c8b270255026e28484d7168d01ae022806b010b3f9c066405780ae278c02280610c86038a035c53f08461f3c39682b91ea1015e022900500ae27cc070850913e63b1c030405793c601840668041059e058c056404593c6011406680ab22ce00a402b8ff9015901160558045005a00dc03088f9005101160508057015a108c919807f035202ac044808500d6026c08f80d9014e23440ad82b911e201141f4822e80d7015c05681a9017202ac02b80ad00823b8c0714041803a042c08885d70082347c172806b0e4e14ec29e8dc501aa17742be8ca6810b028402b80ad084648cc03f81a9015602140528f7900522614145811500d6038a042c057015a06a404280b99ef200a2042c057015a02ac0508423246601fc0c6811500d61a14071406b82a6007202bc0b900d602ac05080e300fe06ac042806100ae355408a807302ee109477a40858172038c035900500ca021406e80cc810b0284035801d010a02aa05cc06b01560b3c0b1806100fe14fc1bf817280d702ac03580b882e7007403080cd07f2459c01440b9868a0332035c0ab02e6061405c856b01f202ac050801d01c601841fc837f102e04b40c180290a9a1ca401b87bb22ae01cc23f801d01c60acc05382c700d6276207cc56b030a0b3c20f80f917c2102408f841f031e188c70f4173830a00742eb8609004e)) (q (ReplayFast.packedGroup 6 0x8412a80288063278c017c02b008500b60328142802f019400b401f82da013a000c0090001006e78b805480330024091400b817e0026005800900e5002e23f80308013002400c800b006e00ac042401980323f9c00c867b00820024009801909d610bc0894019803e03340158019005e0384004c041005a0084004803301990026010802d001213ac1d980f50af6049a004c01f00820124010825501261c74388806d022e1c843b2803d1f0614241d9849b0af6084c18480f70036030c0628008805b19ec066802b20be01042348021084a032c2ce81111e62024c38d908500f23d3439087b909ce092c3308701218a1404115904f0b561f8c08a83770f99007e0168035003d00b60158171005a11a4025801f078a14b401d81351aba04940b8802d0092410428684510f72394404b80e08097007c0b8802d08d2012427c84370f5a1edc17b802b0b5210dc3da871702e200b42ce86151e86172200fc02109be033400f8171005a00ce7958028803f137c00f80330a5a0382019c02b01ad007e26f85d7003b00ac06640198032033400f80ff003a00b402980330096037a029c019006b19ec066401f810a006600f802b006a006407f4035806a00b4234802b020a007c0848f2b1e9a024c03c9085006615ec33087210e321c74125825904a21c043db87110456417417b90a9022a413c1b984e5020216ac85740018002014a02fc00100d5012e000804a809f0004027405d8002090a02ac00103e9009e0008026801308840044051820e002201ad0c9001100c60008931001100ae0048001018d00966b1800880430004071401f800202ba00bc00104f900460d88008801700040084005898e0022000c00b0ada008401480090016005c263802500ba47cc1678063003e1e6c154810d0832001404780011d921c04390809700aa09dc18c813e80430024030801f00160b3c0318017021a106402e91f3098e009441b8ae704d64734078813e803f002408a80170f360aa400280011b6e01fa00bc0090016005c00f90fd0051007e3118017003e002c0028001013203d429f826f162e04540bc808302cd005e000807f0012021c01680170092109400f80050a7e00845618114804300140fb802102ce1c8c3be8703012e05240a04021801618641e3814c802f007c0058005000203cc00b807c803f007c2128072803f01cc0028001003e2e2c03f401f800a002c22a80cd0016000400f84df0139007e24580050016023c0008b4f0e32025c02a81250622142409a8020802f2b0c0bd400b801200040058c7313c603f416780630a7e007c074861905c6131c4e8847f002e16cc2d890a5019a017c28685130846102c17e82530de61b242b18050803f00142eb89e3011e007a00bc0090002062c152400b93c6002c000807e80171f1c0024007919201ec450400593c6188c01582cf00c6038401880050d0a0a2c512849b00120094904841f23da40541358efc800b000403f800900560384018800721de0454043802d001613fc0a58029000a02fc42a82b0801700ac07080cd0062001c877811501b6000453b815e800f00c401c800708260a3c17882f501b6092c1548029242a0332003c035000204540338009000e045401a8039010e00b400b800b00120004043802d010201f405e80a880170dd429f800b1431005e00b80c9017a01d2005c7510e9e1c04142800b0931019e04c80f50c7e0392003c0090f360aa441b81a1022a00d401c8001000e020404e80a901ce3b22003c3750a7e0a0c3bb87790ec21d3c0aa815902ee001c00b80c91dbe161c04f40318012023400084c7004a0b3c031805d027100ae167803701c1003645088b503a222b2000c9e3005602b400489e3005601a4038847f098e188c00689d10b660b3c031805f081616c4852851305fa2bfc106800100620a448da85bb01c204c4014403193c60454018800913c604547858623001a16cc1678063081616c402e8aff0de63edc290806700de022407788370376399c684836e81133c2c8a681690c6e40da033c623033e019c190831e80e3278c015808c803f007c06d406993c6036c4f1802b0002007a015c009036202d40c78f0b0055011600481b918fd007e00480b7015900063118000801b00340044001803e00245b689e300020036006804480030024045808900e2278c00082cf00c6102c7568069058234241a680a3012a174466985771d51025629585251322262a034c00916da278c034407180122db44f18001059e018c03880890116102c7f880698f3601a200fc00916da278c00f808d80d20022045c00916da278c01284c700d102260048b6d13c606e441b806880f7074c46340718c6a18f484e816f1b25019e20d8277131501660048059037202c2030c08b0011015e157825105b901560708175017d01463f3855c807f168c01f8ef8809f18542458b830b3606442e8404d8c2a261a023c019006f003c01a8fc30a5a02bc017c05100323c5c007852d019a108c0008121005e01ec075832e8033003c29680ad000201fc72f8050801f35a40008f1700a200dc05f800f019a31cc0198e07084615c418680bb0eee1ce43b08067003a0132007c0bf00023c5c028800f008e020421180c0801f02fc028801901c60024028800107120a4c7e1800f23e635dc6f3807e80330c34167801900c2) (q (ReplayFast.packedGroup 5 0x1e143db859d12660b64066824b0b92089c2d4847f05ee01ca000c9e30012000400780e113c60024000800f004a004401083f5022a0f440b5400193c600440e2801d00820024005849b004e00fc00085c30006045c02f4001801600440e289e3003a000424d803f00ba122c220800d0082002402f89e3002200841fa8115038a0074000800b00ba122c24d803f0882003422280150a06141c01380770952129c0028025008200242de80310af237f432780070db6007c10c8196800f278c0048011038a0fbc00385350dda065c28b8f0b0089003600889e3008200240e280ed0a3a149c00685e7005a0d1c00b400d804a278c0048011038a1734006801b032e0514009401b8022278c01083f5119e082c6cb88c2801b278c008802107ea04541f78f0b0dda0e9c1d488c08017278c008802107ea04540e2801d0002010400480270c1200340cb814500b2002c08b802f005a0d9c24580030b9a004c1d2801a8027278c008802107ea0454020801304aa006c1dc803300b6365c4a140338022278c020802104aa0fc41fa83f70066252c48d89250cb61e2489f40338022278c020802104aa0fc41fa914b1b2e209c488815d1239004e4f1801100420fd408a80330772237a001c9e30042007400080410af6168c009800301c1004e4f180210026049c07a40338022278c01083f107ea23b447188ef11ca0344844401b8022278c020802107ea23fc4798ae911bd002e00689e3002200841fa8115004e0fbc00583b90dc2006a005c00d13c60044020800b002207144f1802107ea04540008009032e05141f883f7117222ec3298675104e1e2c89f88ab074a2292006c001004a003400f402593c60024008814f01c1007e4f1801100822284005c11d0015003600889e3008200841fa8009038a00bc02888bf005a09541b38164800f00441f7800d039e001a008c9e3002200ac0704011828e0084011856b07de004404987210e3a204438880330c2a01347f886c9004a01cc01a82d71a8a0334499801e806b48f4010403380460084049871d0e221c844088785100e1c64005811102160fbc02e80db00ae34dc83b865b0d5a1bb436486030bfe0aa416883c90ade00940398425157601245c7853b00da1fd41ad81190e61004600581a10022207c03f403186720d2400b402f80a20db4016402b808e000200dc8fb114a074c47b400193c600ac06689e30002459c00d80ac8003278c01580210082033401c84bd000200bc07a8255091611142bd87a28003278c01580cd097a01040108031023a183401f8000806300c44f180330082008430682ad05ba1e043c187750e2239946a040338082) (ReplayFast.packedGroup 1 0x9e300020084011802b01c2000c02e84208007038400480030032053c0be40038002185401082ad01223c7439087190052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32401 : (runProg 6 (evenMask 217) (s32401,get4 s32401 0) p32401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32401 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z5995,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1631 u64 64),(R (R Z7024 u46 46) u110 110),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨(R Z190 u72 72),Z4140,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6201,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1853 108),Z7335,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6533,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7770 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3326⟩,⟨⟨Z688,Z5206,Z688,Z688⟩,⟨(R Z1494 u85 85),Z6790,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2551,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z6043,Z922,Z922⟩,⟨Z1653,Z7087,Z1653,Z1653⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z296 u72 72),(R (R Z4733 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z6270 u46 46) u110 110),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z7405 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z579,(R (R Z4838 u8 8) u72 72),Z579,Z579⟩,⟨Z1354,(R (R Z6579 u46 46) u110 110),Z1354,Z1354⟩,(R u108 Z2256 108),Z3378⟩,⟨⟨Z724,Z5350,Z724,Z724⟩,⟨Z1528,(R (R Z6871 u46 46) u110 110),Z1528,Z1528⟩,(R u116 Z2582 116),Z3603⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u91 Z973 91),Z6067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,Z7149,Z1759,Z1759⟩,(R u121 Z2937 121)⟩,⟨⟨Z429,(R (R (R Z4753 u8 8) u22 22) u72 72),Z429,Z429⟩,⟨Z1182,Z6338,Z1182,Z1182⟩,⟨(R Z1957 u110 110),(R (R Z7476 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u108 Z611 108),(R (R Z4890 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1387 91),(R (R Z6663 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u37 Z2294 37),Z3432⟩,⟨⟨(R Z775 u111 111),(R Z5422 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1550,(R (R Z6926 u46 46) u110 110),Z1550,Z1550⟩,(R u116 Z2685 116),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z6130,Z1018,Z1018⟩,⟨Z1815,(R (R Z7242 u46 46) u110 110),Z1815,Z1815⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z485 u2 2),(R (R Z4785 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6450,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2063 u72 72),Z7643,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u128 Z3304 128)⟩,⟨⟨Z660,Z5077,Z660,Z660⟩,⟨(R u27 Z1403 27),Z6749,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u47 (R Z2407 u39 39) 47),Z3491⟩,⟨⟨Z804,Z5919,Z804,Z804⟩,⟨(R u91 Z1586 91),Z6971,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2779 u22 22) u38 38),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,Z6000,Z887,Z887⟩,⟨Z1640,Z7050,Z1640,Z1640⟩,Z2859⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4180 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1132,(R (R Z6210 u46 46) u110 110),Z1132,Z1132⟩,⟨Z1857,Z7354,Z1857,Z1857⟩,Z3105⟩,⟨⟨(R u91 Z548 91),(R (R Z4816 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z6538,Z1307,Z1307⟩,(R u108 Z2158 108),Z3339⟩,⟨⟨Z702,(R Z5313 u22 22),Z702,Z702⟩,⟨Z1500,(R (R Z6800 u46 46) u110 110),Z1500,Z1500⟩,Z2561,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z6047,Z929,Z929⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7109,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4738 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1148,Z6294,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z7426,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z592,(R (R Z4853 u8 8) u72 72),Z592,Z592⟩,⟨Z1358,Z6591,Z1358,Z1358⟩,(R u108 Z2264 108),Z3385⟩,⟨⟨(R u47 Z733 47),Z5361,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1536,Z6891,Z1536,Z1536⟩,Z2594,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3984 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z6072,Z985,Z985⟩,⟨Z1763,Z7192,Z1763,Z1763⟩,(R u121 Z2942 121)⟩,⟨⟨Z455,(R (R Z4761 u8 8) u72 72),Z455,Z455⟩,⟨(R (R Z1198 u85 85) u119 119),Z6358,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2011,Z7512,Z2011,Z2011⟩,Z3211⟩,⟨⟨Z624,(R (R Z4899 u8 8) u72 72),Z624,Z624⟩,⟨(R u91 Z1391 91),Z6716,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2325 u110 110) u111 111),Z3441⟩,⟨⟨Z783,(R Z5439 u22 22),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6935,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u116 Z2695 116) u124 124),Z3665⟩⟩,⟨⟨⟨Z151,(R (R Z4024 u8 8) u72 72),Z151,Z151⟩,⟨(R u116 Z1025 116),(R (R Z6145 u46 46) u110 110),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1822,(R (R Z7259 u46 46) u110 110),Z1822,Z1822⟩,(R u121 Z2978 121)⟩,⟨⟨Z498,(R (R Z4789 u8 8) u72 72),Z498,Z498⟩,⟨Z1238,Z6464,Z1238,Z1238⟩,⟨(R u57 Z2074 57),(R (R Z7654 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z669,(R Z5100 u22 22),Z669,Z669⟩,⟨(R u91 Z1425 91),Z6755,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2479 108),Z3508⟩,⟨⟨(R Z824 u72 72),Z5955,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6976 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2797,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z908 u2 2) u22 22),(R (R Z6008 u46 46) u110 110),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u128 Z1645 128),Z7072,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2875⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z4314 u22 22),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1136,Z6224,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7367,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4826 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,(R (R Z6547 u46 46) u110 110),Z1329,Z1329⟩,(R u47 Z2188 47),Z3353⟩,⟨⟨Z709,Z5327,Z709,Z709⟩,⟨Z1506,(R (R Z6833 u46 46) u110 110),Z1506,Z1506⟩,(R Z2567 u52 52),Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z6055,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7122 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z348 u72 72),(R (R Z4742 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u55 Z1157 55),Z6317,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1901 101),(R (R Z7438 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z602,(R (R Z4858 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1378 91),(R (R Z6607 u46 46) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R u108 Z2272 108) u124 124),Z3408⟩,⟨⟨Z752,Z5372,Z752,Z752⟩,⟨Z1542,Z6903,Z1542,Z1542⟩,(R u116 Z2623 116),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3995 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R (R Z6080 u46 46) u110 110),Z995,Z995⟩,⟨(R Z1787 u39 39),Z7205,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2946⟩,⟨⟨Z471,(R (R (R Z4769 u8 8) u22 22) u72 72),Z471,Z471⟩,⟨Z1206,Z6369,Z1206,Z1206⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z7525 u46 46) u110 110),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z639 u5 5),(R Z4953 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z6722,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u47 Z2388 47),Z3447⟩,⟨⟨Z793,(R Z5452 u22 22),Z793,Z793⟩,⟨(R u27 Z1565 27),(R (R Z6940 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R u116 Z2699 116) u124 124),Z3689⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R (R Z4036 u8 8) u72 72),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1030 116),Z6158,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7280 u46 46) u110 110),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2982 121)⟩,⟨⟨Z506,(R (R (R Z4799 u8 8) u22 22) u72 72),Z506,Z506⟩,⟨(R Z1251 u72 72),(R (R Z6472 u46 46) u110 110),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2096 121),(R (R Z7691 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z673,Z5116,Z673,Z673⟩,⟨Z1447,(R (R Z6773 u46 46) u110 110),Z1447,Z1447⟩,(R Z2511 u53 53),Z3514⟩,⟨⟨(R Z828 u72 72),Z5966,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1614,Z6992,Z1614,Z1614⟩,Z2803,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,Z6036,Z914,Z914⟩,⟨Z1649,Z7079,Z1649,Z1649⟩,(R u116 Z2898 116)⟩,⟨⟨Z290,Z4455,Z290,Z290⟩,⟨Z1140,Z6254,Z1140,Z1140⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53),Z7399,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53)⟩,(R u121 Z3132 121)⟩,⟨⟨Z567,(R (R Z4834 u8 8) u72 72),Z567,Z567⟩,⟨Z1345,Z6571,Z1345,Z1345⟩,(R u108 Z2250 108),Z3372⟩,⟨⟨(R Z720 u110 110),Z5340,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1513,(R (R Z6850 u46 46) u110 110),Z1513,Z1513⟩,(R u116 Z2578 116),Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3870,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z945 27),Z6062,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1735 u2 2) u38 38),Z7137,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨Z406,(R (R (R Z4748 u8 8) u72 72) u124 124),Z406,Z406⟩,⟨(R u55 (R u21 Z1164 21) 55),(R (R Z6325 u46 46) u110 110),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1935 101),(R (R Z7455 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u108 Z606 108),(R (R Z4864 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1382 91),Z6619,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2276,Z3415⟩,⟨⟨Z761,Z5417,Z761,Z761⟩,⟨Z1546,Z6909,Z1546,Z1546⟩,(R u116 Z2676 116),Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4003 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,Z6110,Z1006,Z1006⟩,⟨Z1799,Z7230,Z1799,Z1799⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z480 u2 2),(R (R Z4780 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6377 u46 46) u110 110),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2059 u72 72),(R (R Z7540 u46 46) u110 110),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z644 u5 5),(R Z5058 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1399 27),Z6733,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u47 Z2395 47),Z3472⟩,⟨⟨Z800,Z5544,Z800,Z800⟩,⟨(R u27 Z1572 27),Z6950,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2764,Z3694⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,⟨(R u116 Z1034 116),Z6186,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z7311,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z510,(R (R (R Z4803 u8 8) u22 22) u72 72),Z510,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6510 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R (R Z7735 u46 46) u110 110),Z2117,Z2117⟩,Z3321⟩,⟨⟨Z679,Z5127,Z679,Z679⟩,⟨(R u21 Z1467 21),Z6783,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2537,Z3522⟩,⟨⟨(R u1 Z840 1),Z5986,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1627,(R (R Z7003 u46 46) u110 110),Z1627,Z1627⟩,(R u55 Z2813 55),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z5996,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1632 u64 64),Z7039,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩,⟨⟨Z191,Z4152,Z191,Z191⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6202,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1854 116),(R (R Z7337 u46 46) u110 110),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u27 Z528 27),(R (R Z4813 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6534,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z7773,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3327⟩,⟨⟨Z698,(R Z5208 u22 22),Z698,Z698⟩,⟨(R Z1495 u85 85),Z6796,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2558,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z6044,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7089 u46 46) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z297 u72 72),(R (R Z4735 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z6271 u46 46) u110 110),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1893 101),Z7408,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z582,(R (R Z4845 u8 8) u72 72),Z582,Z582⟩,⟨Z1355,(R (R Z6580 u46 46) u110 110),Z1355,Z1355⟩,(R u108 Z2258 108),Z3380⟩,⟨⟨Z726,Z5351,Z726,Z726⟩,⟨Z1531,Z6886,Z1531,Z1531⟩,(R u116 Z2583 116),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z6068,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,(R (R Z7160 u46 46) u110 110),Z1760,Z1760⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4755 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z6339,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1985 101),Z7502,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3199 128)⟩,⟨⟨Z612,(R (R (R Z4891 u8 8) u72 72) u124 124),Z612,Z612⟩,⟨(R u91 Z1388 91),(R (R Z6664 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2296 37),Z3433⟩,⟨⟨(R Z776 u111 111),(R Z5425 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1551,Z6929,Z1551,Z1551⟩,(R u116 Z2686 116),Z3658⟩⟩,⟨⟨⟨Z139,(R (R Z4016 u8 8) u72 72),Z139,Z139⟩,⟨(R u116 Z1019 116),Z6132,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1817,Z7249,Z1817,Z1817⟩,(R u57 Z2955 57)⟩,⟨⟨Z489,(R (R Z4786 u8 8) u72 72),Z489,Z489⟩,⟨Z1228,Z6454,Z1228,Z1228⟩,⟨Z2064,Z7644,Z2064,Z2064⟩,(R u128 Z3305 128)⟩,⟨⟨Z665,Z5086,Z665,Z665⟩,⟨(R u91 Z1421 91),Z6750,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2435,Z3493⟩,⟨⟨Z806,Z5923,Z806,Z806⟩,⟨(R u91 Z1590 91),Z6972,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2784,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,(R (R Z6005 u46 46) u110 110),Z898,Z898⟩,⟨(R u128 Z1641 128),(R (R Z7062 u46 46) u110 110),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u55 Z2862 55)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4239,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1133,Z6221,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7356 u46 46) u110 110),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4820 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1319,Z6540,Z1319,Z1319⟩,(R Z2168 u110 110),Z3341⟩,⟨⟨Z703,(R Z5314 u22 22),Z703,Z703⟩,⟨Z1501,Z6820,Z1501,Z1501⟩,(R Z2563 u52 52),Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z6048,Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7110,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4739 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1151 21),Z6310,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1897 101),(R (R Z7428 u46 46) u110 110),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3155⟩,⟨⟨(R u108 Z595 108),(R (R Z4855 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1363 27),Z6592,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2267 108),Z3388⟩,⟨⟨(R u47 Z739 47),Z5362,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1537,Z6892,Z1537,Z1537⟩,(R u55 Z2606 55),Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3988 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R Z6077 u46 46) u110 110),Z989,Z989⟩,⟨Z1765,Z7194,Z1765,Z1765⟩,(R u121 Z2943 121)⟩,⟨⟨Z459,(R (R Z4762 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1199 u119 119),Z6362,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2028,(R (R Z7516 u46 46) u110 110),Z2028,Z2028⟩,(R u55 (R u47 Z3225 47) 55)⟩,⟨⟨Z631,(R (R (R Z4901 u8 8) u72 72) u124 124),Z631,Z631⟩,⟨(R u91 Z1392 91),Z6717,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2383 47),Z3443⟩,⟨⟨Z784,(R (R Z5440 u22 22) u124 124),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6936,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2696 116),Z3666⟩⟩,⟨⟨⟨Z161,(R (R Z4028 u8 8) u72 72),Z161,Z161⟩,⟨Z1026,(R (R Z6146 u46 46) u110 110),Z1026,Z1026⟩,⟨Z1825,Z7262,Z1825,Z1825⟩,(R u121 Z2979 121)⟩,⟨⟨Z500,(R (R Z4795 u8 8) u72 72),Z500,Z500⟩,⟨(R Z1248 u72 72),(R (R Z6469 u46 46) u110 110),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2080 57),Z7657,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z670,Z5102,Z670,Z670⟩,⟨(R u91 Z1426 91),(R (R Z6758 u46 46) u110 110),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3509⟩,⟨⟨(R Z825 u72 72),Z5956,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z6979,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2800,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z909 u2 2) u22 22),Z6018,(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1646,Z7073,Z1646,Z1646⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R Z4323 u22 22),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1137,Z6234,Z1137,Z1137⟩,⟨(R u108 Z1862 108),(R (R Z7371 u46 46) u110 110),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4827 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1330,(R (R Z6548 u46 46) u110 110),Z1330,Z1330⟩,(R u108 Z2198 108),Z3355⟩,⟨⟨Z711,Z5328,Z711,Z711⟩,⟨Z1507,Z6839,Z1507,Z1507⟩,(R u116 Z2568 116),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z6056,Z934,Z934⟩,⟨Z1712,Z7128,Z1712,Z1712⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z349 u72 72),(R (R Z4743 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u55 Z1158 55),Z6318,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1904 101),(R (R Z7447 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R Z3180 u64 64)⟩,⟨⟨Z603,(R (R Z4861 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1379 91),(R (R Z6608 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R u108 Z2273 108) u124 124),Z3410⟩,⟨⟨Z753,Z5401,Z753,Z753⟩,⟨Z1543,Z6905,Z1543,Z1543⟩,(R u116 Z2630 116),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,Z6090,Z1000,Z1000⟩,⟨(R Z1788 u39 39),Z7207,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z2947 57)⟩,⟨⟨Z472,(R (R Z4770 u8 8) u72 72),Z472,Z472⟩,⟨Z1208,Z6370,Z1208,Z1208⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7531,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R Z640 u5 5),(R Z4956 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),Z6723,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u47 Z2389 47),Z3449⟩,⟨⟨Z796,(R Z5467 u22 22),Z796,Z796⟩,⟨(R u27 Z1566 27),Z6943,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2732 101),Z3690⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u116 Z1031 116),Z6170,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7301 u46 46) u110 110),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2999⟩,⟨⟨Z507,(R (R (R Z4800 u8 8) u22 22) u72 72),Z507,Z507⟩,⟨(R Z1252 u72 72),Z6494,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2100 121),(R (R Z7699 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z674,Z5123,Z674,Z674⟩,⟨(R u21 Z1449 21),Z6779,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u121 Z2516 121),Z3517⟩,⟨⟨(R Z829 u72 72),Z5970,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1618,Z6993,Z1618,Z1618⟩,Z2804,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z918,Z6038,Z918,Z918⟩,⟨(R u128 Z1650 128),Z7083,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u128 Z2899 128)⟩,⟨⟨Z293,(R Z4460 u124 124),Z293,Z293⟩,⟨Z1141,Z6258,Z1141,Z1141⟩,⟨(R u101 Z1889 101),Z7401,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z570,(R (R (R Z4835 u8 8) u72 72) u124 124),Z570,Z570⟩,⟨Z1347,Z6572,Z1347,Z1347⟩,(R u108 Z2251 108),Z3373⟩,⟨⟨(R Z721 u110 110),Z5341,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1516,Z6853,Z1516,Z1516⟩,(R u116 Z2579 116),Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z6064,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1736 u2 2),(R (R Z7139 u46 46) u110 110),(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z408 1),(R (R Z4749 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u55 Z1167 55),(R (R Z6326 u46 46) u110 110),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1937 101),Z7458,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u108 Z607 108),(R (R Z4867 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),Z6620,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u47 (R u37 Z2287 37) 47),Z3417⟩,⟨⟨Z764,(R Z5418 u22 22),Z764,Z764⟩,⟨Z1547,(R (R Z6911 u46 46) u110 110),Z1547,Z1547⟩,(R u116 Z2677 116),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4004 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u52 52),Z6114,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1812,(R (R Z7232 u46 46) u110 110),Z1812,Z1812⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z481 u2 2),(R (R (R Z4781 u8 8) u72 72) u124 124),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R Z1223 u22 22),(R (R Z6378 u46 46) u110 110),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2060 u72 72),Z7543,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u128 Z3298 128)⟩,⟨⟨Z645,(R Z5073 u22 22),Z645,Z645⟩,⟨(R u27 Z1400 27),Z6739,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u47 Z2398 47),Z3475⟩,⟨⟨(R Z801 u8 8),Z5594,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z6951,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R Z2776 u22 22) u38 38) u53 53),Z3696⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,⟨(R u116 Z1035 116),Z6190,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z7312,Z1848,Z1848⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z511,(R (R (R Z4806 u8 8) u22 22) u72 72),Z511,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6511 u46 46) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2126,(R (R Z7742 u46 46) u110 110),Z2126,Z2126⟩,Z3322⟩,⟨⟨Z682,Z5136,Z682,Z682⟩,⟨Z1470,Z6784,Z1470,Z1470⟩,Z2541,Z3524⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5990,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1628 u64 64),Z7006,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u55 Z2815 55),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z5997,Z883,Z883⟩,⟨Z1635,Z7043,Z1635,Z1635⟩,(R u55 (R Z2831 u39 39) 55)⟩,⟨⟨(R Z192 u72 72),Z4156,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6203,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1855 108),Z7343,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z544 91),(R (R Z4814 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6535,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),(R (R Z7784 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3331⟩,⟨⟨Z699,(R Z5210 u22 22),Z699,Z699⟩,⟨Z1496,Z6797,Z1496,Z1496⟩,Z2559,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z6045,Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7092,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2904 116)⟩,⟨⟨Z298,(R (R (R Z4736 u8 8) u22 22) u72 72),Z298,Z298⟩,⟨(R Z1146 u85 85),(R (R Z6272 u46 46) u110 110),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1894 101),Z7424,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1356,Z6589,Z1356,Z1356⟩,(R u108 Z2260 108),Z3382⟩,⟨⟨(R u47 Z728 47),Z5352,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1534,Z6887,Z1534,Z1534⟩,Z2586,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3976 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z6069,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,Z7180,Z1761,Z1761⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4756 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6340,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1988 101),(R (R Z7506 u46 46) u110 110),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3202⟩,⟨⟨Z618,(R (R Z4894 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1389 91),Z6713,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2320 101),Z3434⟩,⟨⟨Z777,(R Z5431 u22 22),Z777,Z777⟩,⟨Z1552,Z6932,Z1552,Z1552⟩,(R u116 Z2692 116),Z3661⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u8 8) u72 72),Z141,Z141⟩,⟨Z1021,Z6134,Z1021,Z1021⟩,⟨Z1818,(R (R Z7251 u46 46) u110 110),Z1818,Z1818⟩,(R u57 Z2956 57)⟩,⟨⟨Z492,(R (R Z4787 u8 8) u72 72),Z492,Z492⟩,⟨Z1229,Z6458,Z1229,Z1229⟩,⟨(R u57 Z2067 57),(R (R Z7646 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3306 128)⟩,⟨⟨Z666,(R Z5089 u22 22),Z666,Z666⟩,⟨(R u91 Z1422 91),Z6753,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u47 Z2444 47),Z3495⟩,⟨⟨Z807,Z5953,Z807,Z807⟩,⟨(R u91 Z1591 91),Z6973,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2794,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3820,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R Z904 u2 2) u22 22),(R (R Z6006 u46 46) u110 110),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u128 Z1642 128),Z7068,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u55 Z2863 55)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4271,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1134,Z6222,Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z7362,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4822 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1324,(R (R Z6545 u46 46) u110 110),Z1324,Z1324⟩,Z2170,Z3351⟩,⟨⟨Z705,(R Z5315 u22 22),Z705,Z705⟩,⟨Z1503,(R (R Z6823 u46 46) u110 110),Z1503,Z1503⟩,(R Z2564 u52 52),Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z6053,Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7112 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4740 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z6312,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1898 101),Z7431,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3158⟩,⟨⟨(R u108 Z598 108),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1376 27),(R (R Z6605 u46 46) u110 110),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R (R u108 Z2270 108) u124 124),Z3390⟩,⟨⟨(R u47 Z744 47),(R Z5370 u124 124),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1539,(R (R Z6895 u46 46) u110 110),Z1539,Z1539⟩,(R u55 Z2613 55),Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R (R Z6078 u46 46) u110 110),Z990,Z990⟩,⟨Z1773,(R (R Z7196 u46 46) u110 110),Z1773,Z1773⟩,(R u121 Z2944 121)⟩,⟨⟨Z462,(R (R Z4764 u8 8) u72 72),Z462,Z462⟩,⟨(R (R Z1200 u85 85) u119 119),Z6366,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7522,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u55 Z3226 55)⟩,⟨⟨Z634,(R Z4906 u22 22),Z634,Z634⟩,⟨(R u91 Z1393 91),Z6719,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2385 47),Z3445⟩,⟨⟨Z787,(R Z5441 u22 22),Z787,Z787⟩,⟨(R u27 Z1560 27),Z6937,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u116 Z2697 116) u124 124),Z3668⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R (R Z4032 u8 8) u72 72),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1027,(R (R Z6147 u46 46) u110 110),Z1027,Z1027⟩,⟨Z1831,(R (R Z7266 u46 46) u110 110),Z1831,Z1831⟩,(R u121 Z2980 121)⟩,⟨⟨Z501,(R (R (R Z4796 u8 8) u72 72) u124 124),Z501,Z501⟩,⟨Z1249,(R (R Z6470 u46 46) u110 110),Z1249,Z1249⟩,⟨(R u57 Z2083 57),(R (R Z7661 u46 46) u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u91 Z1428 91),Z6767,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u128 Z2481 128),Z3510⟩,⟨⟨Z826,Z5958,Z826,Z826⟩,⟨(R u91 Z1598 91),Z6982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2801,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z6030,Z910,Z910⟩,⟨(R u128 Z1647 128),Z7074,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4354 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1138,Z6238,Z1138,Z1138⟩,⟨(R u116 Z1863 116),Z7374,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3124 57)⟩,⟨⟨Z560,(R (R Z4828 u8 8) u72 72),Z560,Z560⟩,⟨Z1331,Z6558,Z1331,Z1331⟩,(R u108 Z2205 108),Z3357⟩,⟨⟨Z714,Z5329,Z714,Z714⟩,⟨Z1510,Z6840,Z1510,Z1510⟩,(R u116 Z2570 116),Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z6058,Z935,Z935⟩,⟨Z1726,(R (R Z7131 u46 46) u110 110),Z1726,Z1726⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4744 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z6319,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1932 101),Z7450,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u108 Z604 108),(R (R Z4862 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1380 91),Z6617,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R u108 Z2274 108) u124 124),Z3412⟩,⟨⟨Z755,(R Z5415 u124 124),Z755,Z755⟩,⟨Z1544,Z6907,Z1544,Z1544⟩,(R Z2646 u119 119),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3999 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,Z6092,Z1001,Z1001⟩,⟨Z1789,(R (R Z7209 u46 46) u110 110),Z1789,Z1789⟩,(R u57 Z2948 57)⟩,⟨⟨Z475,(R (R Z4771 u8 8) u72 72),Z475,Z475⟩,⟨Z1210,Z6371,Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7533 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z642 u5 5),(R (R Z4963 u22 22) u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),(R (R Z6725 u46 46) u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u47 Z2392 47),Z3469⟩,⟨⟨(R Z798 u8 8),(R Z5469 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z6947,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2734 101),Z3691⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z4044 u8 8) u72 72),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1032,Z6174,Z1032,Z1032⟩,⟨(R (R Z1844 u44 44) u52 52),Z7308,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z508,(R (R (R Z4801 u8 8) u22 22) u72 72),Z508,Z508⟩,⟨(R Z1253 u72 72),Z6498,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2102 121),(R (R Z7706 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3317⟩,⟨⟨Z676,Z5125,Z676,Z676⟩,⟨(R u21 Z1455 21),Z6781,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2529 121),Z3519⟩,⟨⟨Z830,Z5974,Z830,Z830⟩,⟨Z1620,(R (R Z6995 u46 46) u110 110),Z1620,Z1620⟩,Z2805,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z6041,Z920,Z920⟩,⟨(R u128 Z1651 128),Z7085,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z294 u72 72),Z4568,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1142 u85 85),Z6262,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1890 101),Z7402,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z576,(R (R Z4836 u8 8) u72 72),Z576,Z576⟩,⟨Z1349,(R (R Z6577 u46 46) u110 110),Z1349,Z1349⟩,(R u108 Z2253 108),Z3375⟩,⟨⟨(R Z722 u110 110),Z5345,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1519,(R (R Z6857 u46 46) u110 110),Z1519,Z1519⟩,(R u116 Z2580 116),Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z967 91),Z6065,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1737 u2 2) u38 38),Z7142,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4751 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u55 Z1168 55),(R (R Z6327 u46 46) u110 110),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1938 101),(R (R Z7462 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3193⟩,⟨⟨(R u108 Z609 108),(R (R Z4879 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1384 91),(R (R Z6661 u46 46) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 (R u37 Z2290 37) 47),Z3418⟩,⟨⟨Z771,(R Z5419 u22 22),Z771,Z771⟩,⟨Z1548,Z6914,Z1548,Z1548⟩,(R u116 Z2680 116),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4007 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1013 u52 52),Z6122,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1813,Z7235,Z1813,Z1813⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z483 u2 2),(R (R Z4782 u8 8) u72 72),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6379 u46 46) u110 110),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2061 u72 72),(R (R Z7554 u46 46) u110 110),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u128 Z3299 128)⟩,⟨⟨Z647,Z5075,Z647,Z647⟩,⟨(R u27 Z1401 27),Z6740,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u47 (R Z2403 u39 39) 47),Z3488⟩,⟨⟨(R Z802 u8 8),Z5710,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1584 91),(R (R Z6953 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2777 u22 22) u38 38) u53 53),Z3707⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4068,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1036,Z6194,Z1036,Z1036⟩,⟨(R u116 Z1850 116),(R (R Z7314 u46 46) u110 110),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6512 u46 46) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,Z7745,Z2137,Z2137⟩,Z3323⟩,⟨⟨Z683,Z5146,Z683,Z683⟩,⟨Z1476,Z6785,Z1476,Z1476⟩,Z2547,Z3525⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5993,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1629 u64 64),(R (R Z7010 u46 46) u110 110),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u55 Z2824 55),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5999,Z885,Z885⟩,⟨(R u128 Z1636 128),(R (R Z7047 u46 46) u110 110),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u55 (R (R Z2832 u39 39) u53 53) 55)⟩,⟨⟨(R Z193 u72 72),Z4168,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6204,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u116 Z1856 116),(R (R Z7347 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z546 91),(R (R Z4815 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6536,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),(R (R Z7805 u46 46) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3337⟩,⟨⟨Z700,Z5270,Z700,Z700⟩,⟨(R Z1498 u85 85),Z6798,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2560,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z6046,Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7108,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 Z2905 128)⟩,⟨⟨Z300,(R (R Z4737 u8 8) u72 72),Z300,Z300⟩,⟨Z1147,Z6282,Z1147,Z1147⟩,⟨(R u101 Z1895 101),Z7425,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z590 u44 44),(R (R Z4849 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1357,Z6590,Z1357,Z1357⟩,(R u108 Z2262 108),Z3384⟩,⟨⟨Z729,(R Z5360 u124 124),Z729,Z729⟩,⟨Z1535,Z6889,Z1535,Z1535⟩,Z2592,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z6071,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R Z7182 u46 46) u110 110),Z1762,Z1762⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4757 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6354,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1997 101),Z7509,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3209 u110 110)⟩,⟨⟨Z619,(R (R (R Z4898 u8 8) u72 72) u124 124),Z619,Z619⟩,⟨(R u91 Z1390 91),Z6714,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2322 101),Z3437⟩,⟨⟨Z780,(R Z5437 u22 22),Z780,Z780⟩,⟨(R u27 Z1554 27),Z6934,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R u116 Z2694 116) u124 124),Z3663⟩⟩,⟨⟨⟨Z149,(R (R Z4022 u8 8) u72 72),Z149,Z149⟩,⟨(R u116 Z1022 116),Z6136,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1819,Z7257,Z1819,Z1819⟩,(R u121 Z2977 121)⟩,⟨⟨Z497,(R (R Z4788 u8 8) u72 72),Z497,Z497⟩,⟨Z1231,Z6460,Z1231,Z1231⟩,⟨(R u57 Z2070 57),Z7649,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3310 128)⟩,⟨⟨Z668,(R Z5090 u22 22),Z668,Z668⟩,⟨(R u91 Z1423 91),Z6754,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3496⟩,⟨⟨Z815,Z5954,Z815,Z815⟩,⟨(R u91 Z1592 91),Z6974,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2796,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z906 u2 2) u22 22),(R (R Z6007 u46 46) u110 110),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1644,Z7070,Z1644,Z1644⟩,(R u55 Z2869 55)⟩,⟨⟨Z247,(R Z4303 u124 124),Z247,Z247⟩,⟨Z1135,Z6223,Z1135,Z1135⟩,⟨(R u116 Z1860 116),(R (R Z7364 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1327,(R (R Z6546 u46 46) u110 110),Z1327,Z1327⟩,(R u47 Z2181 47),Z3352⟩,⟨⟨Z708,(R Z5316 u22 22),Z708,Z708⟩,⟨Z1504,Z6826,Z1504,Z1504⟩,(R Z2565 u52 52),Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z6054,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7115,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z347 u72 72),(R (R Z4741 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u55 Z1155 55),Z6314,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1899 101),Z7434,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3167⟩,⟨⟨(R u108 Z600 108),(R (R Z4857 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1377 27),(R (R Z6606 u46 46) u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2271 108),Z3403⟩,⟨⟨Z751,Z5371,Z751,Z751⟩,⟨Z1540,Z6898,Z1540,Z1540⟩,(R Z2618 u52 52),Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z6079 u46 46) u110 110),Z992,Z992⟩,⟨(R Z1786 u39 39),Z7199,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u121 Z2945 121)⟩,⟨⟨Z463,(R (R (R Z4765 u8 8) u72 72) u124 124),Z463,Z463⟩,⟨Z1201,Z6368,Z1201,Z1201⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7523,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u55 (R u47 Z3231 47) 55)⟩,⟨⟨Z637,(R Z4937 u22 22),Z637,Z637⟩,⟨Z1394,Z6721,Z1394,Z1394⟩,(R u47 Z2386 47),Z3446⟩,⟨⟨Z789,(R Z5442 u22 22),Z789,Z789⟩,⟨(R u27 Z1564 27),Z6938,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R u116 Z2698 116) u124 124),Z3670⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z4035 u8 8) u72 72),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u116 Z1028 116),(R (R Z6148 u46 46) u110 110),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7269,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2981 121)⟩,⟨⟨Z502,(R (R Z4797 u8 8) u72 72),Z502,Z502⟩,⟨(R Z1250 u72 72),(R (R Z6471 u46 46) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z7675 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3314 128)⟩,⟨⟨Z672,Z5115,Z672,Z672⟩,⟨(R Z1446 u124 124),Z6770,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u57 Z2490 57),Z3512⟩,⟨⟨(R Z827 u72 72),Z5962,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,(R (R Z6986 u46 46) u110 110),Z1606,Z1606⟩,Z2802,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z6034,Z911,Z911⟩,⟨(R u128 Z1648 128),(R (R Z7076 u46 46) u110 110),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u116 Z2897 116)⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z4382,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1139,Z6246,Z1139,Z1139⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7385 u46 46) u110 110),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R Z3129 u53 53)⟩,⟨⟨Z565,(R (R Z4832 u8 8) u72 72),Z565,Z565⟩,⟨Z1344,Z6569,Z1344,Z1344⟩,(R Z2222 u111 111),Z3359⟩,⟨⟨(R Z719 u110 110),Z5338,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1512,(R (R Z6842 u46 46) u110 110),Z1512,Z1512⟩,(R u116 Z2571 116),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z941 27),Z6060,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1734 u2 2) u38 38),Z7134,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨Z352,(R (R Z4747 u8 8) u72 72),Z352,Z352⟩,⟨(R u55 (R u21 Z1163 21) 55),Z6320,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1934 101),Z7453,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z605,(R (R Z4863 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1381 91),Z6618,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R u108 Z2275 108) u124 124),Z3413⟩,⟨⟨Z758,(R Z5416 u124 124),Z758,Z758⟩,⟨Z1545,Z6908,Z1545,Z1545⟩,(R u116 Z2674 116),Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4000 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z6102,Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z7229,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u57 Z2949 57)⟩,⟨⟨Z478,(R (R Z4772 u8 8) u72 72),Z478,Z478⟩,⟨Z1219,Z6372,Z1219,Z1219⟩,⟨Z2058,Z7536,Z2058,Z2058⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z643 u5 5),Z5041,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z6728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u47 Z2394 47),Z3470⟩,⟨⟨(R Z799 u8 8),(R (R Z5500 u22 22) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z6949,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2753,Z3692⟩⟩,⟨⟨⟨Z175,(R (R Z4048 u8 8) u72 72),Z175,Z175⟩,⟨(R u116 Z1033 116),Z6178,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),Z7310,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z509,(R (R (R Z4802 u8 8) u22 22) u72 72),Z509,Z509⟩,⟨Z1254,(R (R Z6509 u46 46) u110 110),Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3319⟩,⟨⟨Z677,Z5126,Z677,Z677⟩,⟨(R u21 Z1456 21),Z6782,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u121 Z2532 121),Z3521⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5982,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1623,Z6998,Z1623,Z1623⟩,(R u55 Z2811 55),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z6042,Z921,Z921⟩,⟨(R u128 Z1652 128),Z7086,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2901⟩,⟨⟨(R Z295 u72 72),(R Z4684 u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1143 u85 85),Z6263,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1891 101),Z7403,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z577,(R (R Z4837 u8 8) u72 72),Z577,Z577⟩,⟨Z1350,(R (R Z6578 u46 46) u110 110),Z1350,Z1350⟩,(R u108 Z2254 108),Z3376⟩,⟨⟨(R Z723 u110 110),(R Z5349 u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1521 u22 22),Z6860,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u116 Z2581 116),Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),Z6066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1758,(R (R Z7146 u46 46) u110 110),Z1758,Z1758⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z415 1),(R (R Z4752 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1180,Z6337,Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z7465,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4885 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1385 91),(R (R Z6662 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u47 (R u37 Z2291 37) 47),Z3420⟩,⟨⟨(R Z773 u111 111),(R Z5421 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1549,Z6920,Z1549,Z1549⟩,(R u116 Z2683 116),Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4008 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u52 52),Z6126,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,Z7238,Z1814,Z1814⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z484 u2 2),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6390,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2062 u72 72),(R (R Z7637 u46 46) u110 110),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u128 Z3300 128)⟩,⟨⟨Z656,Z5076,Z656,Z656⟩,⟨(R u27 Z1402 27),(R (R Z6742 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u47 (R Z2404 u39 39) 47),Z3489⟩,⟨⟨(R Z803 u8 8),Z5878,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z6956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2778 u22 22) u38 38) u53 53),Z3708⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4095,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6198,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7334,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6522,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7756 u46 46) u110 110),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3325⟩,⟨⟨Z685,Z5195,Z685,Z685⟩,⟨Z1483,(R (R Z6787 u46 46) u110 110),Z1483,Z1483⟩,Z2548,Z3545⟩,⟨⟨(R u65 Z859 65),Z5994,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1630 u64 64),Z7013,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u55 (R (R Z2827 u39 39) u53 53) 55),Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32401 ok32401)
