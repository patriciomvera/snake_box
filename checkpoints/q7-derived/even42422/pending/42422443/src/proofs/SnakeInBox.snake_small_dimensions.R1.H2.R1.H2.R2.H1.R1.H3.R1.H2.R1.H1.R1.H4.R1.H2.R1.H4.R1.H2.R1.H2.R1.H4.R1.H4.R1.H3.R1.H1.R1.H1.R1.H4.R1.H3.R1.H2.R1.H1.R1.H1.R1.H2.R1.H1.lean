import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s11487 : Store4 := (node (node (node (node (node (lf 155655) (lf 14832738445) (lf 1114120) (lf 155655)) (node (lf 97316510998665) (lf 15906676963) (lf 129755526299716) (lf 97316510998665)) (node (lf 6778363945) (lf 17114816699) (lf 6778363945) (lf 6778363945)) (node (lf 4362592287) (lf 3244369) (lf 4362592287) (lf 4362592287))) (node (node (lf 1006706695) (lf 22549217352) (lf 1146892) (lf 1006706695)) (node (lf 1677910025) (lf 7449976939) (lf 1677910025) (lf 1677910025)) (node (lf 128655344124076) (lf 3326211) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 3309935) (lf 1630403) (lf 1630403))) (node (node (lf 7379382255801213173892) (lf 15101255893) (lf 7305703374689027883040) (lf 7379382255801213173892)) (node (lf 1286173) (lf 9298240007368015970476) (lf 1286173) (lf 1286173)) (node (lf 12819243183) (lf 3326229) (lf 12819243183) (lf 12819243183)) (node (lf 8486466154191170060422) (lf 900814493138354220) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 1171471) (lf 9298167940976811344076) (lf 108863462883376) (lf 1171471)) (node (lf 10551816850933027127318) (lf 1666398940121808978) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8855234388183685070992) (lf 3408183) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 745551) (lf 76974940848136) (lf 745551) (lf 745551)))) (node (node (node (lf 1106053) (lf 909391) (lf 8707854069482969071624) (lf 1106053)) (node (lf 792713258540826760) (lf 16443547845) (lf 130855172161606) (lf 792713258540826760)) (node (lf 1368103) (lf 139105067180253) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 3195229) (lf 12819325103) (lf 12819325103))) (node (node (lf 4764852231) (lf 14430150867) (lf 120955675049996) (lf 4764852231)) (node (lf 10268893321) (lf 1941739) (lf 10268893321) (lf 10268893321)) (node (lf 3288702989) (lf 3326217) (lf 3288702989) (lf 3288702989)) (node (lf 1459212463588810818) (lf 3449251) (lf 1459212463588810818) (lf 1459212463588810818))) (node (node (lf 7379454317793767399556) (lf 1117015867253129368) (lf 120957017227296) (lf 7379454317793767399556)) (node (lf 6241394717) (lf 13503516619794991923246) (lf 6241394717) (lf 6241394717)) (node (lf 131404458762415) (lf 3440927) (lf 131404458762415) (lf 131404458762415)) (node (lf 4899528713) (lf 1135030261064368224) (lf 4899528713) (lf 4899528713))) (node (node (lf 783713206245908614) (lf 1843297) (lf 129754184122416) (lf 783713206245908614)) (node (lf 855771900802187414) (lf 8121131093) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564857) (lf 3547567) (lf 1564857) (lf 1564857)) (node (lf 12175328519692063621130) (lf 84671522357256) (lf 12175328519692063621130) (lf 12175328519692063621130)))) (node (node (node (lf 1204359) (lf 7449731087) (lf 7231844329804901122060) (lf 1204359)) (node (lf 1946361875) (lf 16040911047) (lf 130857722298476) (lf 1946361875)) (node (lf 1384489) (lf 139104597410012) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 3539303) (lf 17114325151) (lf 17114325151))) (node (node (lf 11208351879) (lf 12544308438262509879364) (lf 129751902421006) (lf 11208351879)) (node (lf 12416393353) (lf 1925347) (lf 12416393353) (lf 12416393353)) (node (lf 11879686285) (lf 3260685) (lf 11879686285) (lf 11879686285)) (node (lf 7822338331541218279556) (lf 3383707) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 1155085) (lf 6241869851) (lf 8117459193125526880288) (lf 1155085)) (node (lf 121506572230797) (lf 8855513644349823500462) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040452239) (lf 3309861) (lf 16040452239) (lf 16040452239)) (node (lf 110514274869385) (lf 1080956279746527256) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 927837191354310790) (lf 15101304993) (lf 120959567364166) (lf 927837191354310790)) (node (lf 10625756950164884652056) (lf 16443547861) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 3825541145) (lf 3293509) (lf 3825541145) (lf 3825541145)) (node (lf 1794255) (lf 87970057289736) (lf 1794255) (lf 1794255)))) (node (node (node (lf 9463472261) (lf 130855776862350) (lf 96766418878476) (lf 9463472261)) (node (lf 1243039678521868306) (lf 16175128777) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 11342766217) (lf 8523620417) (lf 11342766217) (lf 11342766217)) (node (lf 106115221553312) (lf 3309933) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1188972293469052934) (lf 16443416773) (lf 1261594) (lf 1188972293469052934)) (node (lf 102815008792731) (lf 1639370194860933164) (lf 102815008792731) (lf 102815008792731)) (node (lf 129754184654988) (lf 3211535) (lf 129754184654988) (lf 129754184654988)) (node (lf 98531217785703672605851654) (lf 131951596429336) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 918820095555379332) (lf 16846119067) (lf 129753110380576) (lf 918820095555379332)) (node (lf 1302559) (lf 132507192107185) (lf 1302559) (lf 1302559)) (node (lf 1369121227842879528) (lf 3178801) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1646789) (lf 7379481341585722294300) (lf 1646789) (lf 1646789))) (node (node (lf 88520417992841) (lf 1876069) (lf 1933420) (lf 88520417992841)) (node (lf 1335331) (lf 16980599019) (lf 1335331) (lf 1335331)) (node (lf 12416524441) (lf 3162443) (lf 12416524441) (lf 12416524441)) (node (lf 14832738501) (lf 96766150443016) (lf 14832738501) (lf 14832738501))))) (node (node (node (node (lf 286727) (lf 15906480269) (lf 129751499767816) (lf 286727)) (node (lf 97317584773261) (lf 15369789637) (lf 130855037943876) (lf 97317584773261)) (node (lf 6778429481) (lf 16846119099) (lf 6778429481) (lf 6778429481)) (node (lf 4228243487) (lf 3293521) (lf 4228243487) (lf 4228243487))) (node (node (lf 4764803079) (lf 22549364814) (lf 129751768203276) (lf 4764803079)) (node (lf 2214797321) (lf 16040960235) (lf 2214797321) (lf 2214797321)) (node (lf 128655344107682) (lf 3178761) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 3391859) (lf 1728707) (lf 1728707))) (node (node (lf 7379454313395251101828) (lf 14430150809) (lf 96767761055776) (lf 7379454313395251101828)) (node (lf 2214830107) (lf 9298226494919463764140) (lf 2214830107) (lf 2214830107)) (node (lf 11879702671) (lf 3162395) (lf 11879702671) (lf 11879702671)) (node (lf 1646665) (lf 900818891184865332) (lf 1646665) (lf 1646665))) (node (node (lf 9961593097067773902854) (lf 8265136760400524181660) (lf 8707755012281399296048) (lf 9961593097067773902854)) (node (lf 88521357615247) (lf 2056437) (lf 88521357615247) (lf 88521357615247)) (node (lf 8855301943827497320592) (lf 3424567) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 876623) (lf 7231754255613330292744) (lf 876623) (lf 876623)))) (node (node (node (lf 1204357) (lf 647183) (lf 129751499767816) (lf 1204357)) (node (lf 792721505079378056) (lf 1892455) (lf 8781713137456840015942) (lf 792721505079378056)) (node (lf 3154452519) (lf 139104664527069) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 3277149) (lf 12819325087) (lf 12819325087))) (node (node (lf 9597689991) (lf 8043744303020015894674) (lf 129751768203276) (lf 9597689991)) (node (lf 101715631349897) (lf 16040943843) (lf 101715631349897) (lf 101715631349897)) (node (lf 7315267629) (lf 3178765) (lf 7315267629) (lf 7315267629)) (node (lf 1459221259681833026) (lf 3187075) (lf 1459221259681833026) (lf 1459221259681833026))) (node (node (lf 106507) (lf 1794139) (lf 1310752) (lf 106507)) (node (lf 51129505521677) (lf 13503584176538449985582) (lf 51129505521677) (lf 51129505521677)) (node (lf 131403519221903) (lf 3277089) (lf 131403519221903) (lf 131403519221903)) (node (lf 4899512329) (lf 131956697333860) (lf 4899512329) (lf 4899512329))) (node (node (lf 927828394321764486) (lf 794717) (lf 130853695766576) (lf 927828394321764486)) (node (lf 1318945) (lf 16980549861) (lf 1318945) (lf 1318945)) (node (lf 104465954029718) (lf 3178821) (lf 104465954029718) (lf 104465954029718)) (node (lf 1695949) (lf 87970057289736) (lf 1695949) (lf 1695949)))) (node (node (node (lf 1335431) (lf 16040714439) (lf 8117288045344570212364) (lf 1335431)) (node (lf 5704491027) (lf 15503777959) (lf 5704491027) (lf 5704491027)) (node (lf 3288670247) (lf 140204511707326) (lf 3288670247) (lf 3288670247)) (node (lf 4362477601) (lf 3178861) (lf 4362477601) (lf 4362477601))) (node (node (lf 13355835527) (lf 14832804051) (lf 107761669537806) (lf 13355835527)) (node (lf 1269787) (lf 2056427) (lf 1269787) (lf 1269787)) (node (lf 15906250925) (lf 3293453) (lf 15906250925) (lf 15906250925)) (node (lf 8412634141899923931268) (lf 16107307019) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 147336437276682) (lf 14832853203) (lf 108862389141536) (lf 147336437276682)) (node (lf 121506840682637) (lf 9372026984762365821102) (lf 121506840682637) (lf 121506840682637)) (node (lf 131403384938639) (lf 3326245) (lf 131403384938639) (lf 131403384938639)) (node (lf 1646791) (lf 1080980469002698776) (lf 1646791) (lf 1646791))) (node (node (lf 79724190736521) (lf 15101296800) (lf 1622086) (lf 79724190736521)) (node (lf 10625756967207516225564) (lf 206716307144760) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8120639529) (lf 3342661) (lf 8120639529) (lf 8120639529)) (node (lf 1925327) (lf 8707583853505326350344) (lf 1925327) (lf 1925327)))) (node (node (node (lf 13221568645) (lf 6510207049) (lf 8707655913298387664908) (lf 13221568645)) (node (lf 1243039680132513816) (lf 16175128745) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 11879653513) (lf 3195139) (lf 11879653513) (lf 11879653513)) (node (lf 565315) (lf 3342701) (lf 565315) (lf 565315))) (node (node (lf 1188989885655097350) (lf 14430134471) (lf 129752707727386) (lf 1188989885655097350)) (node (lf 120409073885339) (lf 1639378441399517228) (lf 120409073885339) (lf 120409073885339)) (node (lf 1433647) (lf 3293455) (lf 1433647) (lf 1433647)) (node (lf 8486466157489772093634) (lf 900803498022076440) (lf 8486466157489772093634) (lf 8486466157489772093634))) (node (node (lf 918828891648401540) (lf 1810525) (lf 130852622024736) (lf 918828891648401540)) (node (lf 18144022454287) (lf 16175194289) (lf 18144022454287) (lf 18144022454287)) (node (lf 1369129474381430828) (lf 3211569) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13490495625) (lf 7379508363183486566428) (lf 13490495625) (lf 13490495625))) (node (node (lf 97316511015049) (lf 6778806341) (lf 1949806) (lf 97316511015049)) (node (lf 1859747) (lf 16980599003) (lf 1859747) (lf 1859747)) (node (lf 1531963) (lf 3293515) (lf 1531963) (lf 1531963)) (node (lf 15906480325) (lf 8707655911099364409352) (lf 15906480325) (lf 15906480325))))) (node (node (node (node (lf 548899) (lf 1695823) (lf 108860778528776) (lf 548899)) (node (lf 97317584773257) (lf 16443613413) (lf 120959567364166) (lf 97317584773257)) (node (lf 6778429485) (lf 2072701) (lf 6778429485) (lf 6778429485)) (node (lf 8523341871) (lf 3342673) (lf 8523341871) (lf 8523341871))) (node (node (lf 1543626759) (lf 22549364808) (lf 107761535320076) (lf 1543626759)) (node (lf 3825475609) (lf 15906726115) (lf 3825475609) (lf 3825475609)) (node (lf 128655344124066) (lf 3211529) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 3252619) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793297612932) (lf 16711950551) (lf 8707655924293503942688) (lf 7379454317793297612932)) (node (lf 1946378253) (lf 9298240007367613317292) (lf 1946378253) (lf 1946378253)) (node (lf 16040468655) (lf 3195163) (lf 16040468655) (lf 16040468655)) (node (lf 4899528773) (lf 131954818285640) (lf 4899528773) (lf 4899528773))) (node (node (lf 9961593105863866925062) (lf 9298167940976811278492) (lf 8781541988576371720240) (lf 9961593105863866925062)) (node (lf 88521357582479) (lf 2056403) (lf 88521357582479) (lf 88521357582479)) (node (lf 1507509) (lf 3522871) (lf 1507509) (lf 1507509)) (node (lf 647179) (lf 76974940848136) (lf 647179) (lf 647179)))) (node (node (node (lf 1335429) (lf 7449731143) (lf 130851011411976) (lf 1335429)) (node (lf 792721505079361672) (lf 1612345298024710182) (lf 129757136912476) (lf 792721505079361672)) (node (lf 11745435815) (lf 139105000128748) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 3342685) (lf 17114325179) (lf 17114325179))) (node (node (lf 13355786375) (lf 1744981) (lf 130851279847436) (lf 13355786375)) (node (lf 10805780617) (lf 16846282987) (lf 10805780617) (lf 10805780617)) (node (lf 59926672416781) (lf 3195149) (lf 59926672416781) (lf 59926672416781)) (node (lf 1459221260487139394) (lf 3219847) (lf 1459221260487139394) (lf 1459221260487139394))) (node (node (lf 122891) (lf 6241869907) (lf 129753110380576) (lf 122891)) (node (lf 6241361933) (lf 13503584176538181550126) (lf 6241361933) (lf 6241361933)) (node (lf 11745419407) (lf 3326241) (lf 11745419407) (lf 11745419407)) (node (lf 13490512069) (lf 138554572406908) (lf 13490512069) (lf 13490512069))) (node (node (lf 927837190414786694) (lf 6510321697) (lf 8781713125362212110384) (lf 927837190414786694)) (node (lf 53328528793625) (lf 16980549845) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825639465) (lf 3195205) (lf 3825639465) (lf 3825639465)) (node (lf 1794253) (lf 7231844327605877866504) (lf 1794253) (lf 1794253)))) (node (node (node (lf 1597575) (lf 13893165199) (lf 87970325725196) (lf 1597575)) (node (lf 5704491033) (lf 16175128805) (lf 5704491033) (lf 5704491033)) (node (lf 3288670217) (lf 17114808510) (lf 3288670217) (lf 3288670217)) (node (lf 106115624272032) (lf 3195245) (lf 106115624272032) (lf 106115624272032))) (node (node (lf 13355901063) (lf 14295916741) (lf 120955809267726) (lf 13355901063)) (node (lf 85232590831888008332066826) (lf 1941613) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15906218125) (lf 3326221) (lf 15906218125) (lf 15906218125)) (node (lf 8412670170696942895236) (lf 16107307075) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 147337511018506) (lf 16846135515) (lf 8707755003485306273824) (lf 147337511018506)) (node (lf 120957017759898) (lf 9372022478413690945710) (lf 120957017759898) (lf 120957017759898)) (node (lf 131404458745999) (lf 3375401) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512009) (lf 1117024659184746520) (lf 13490512009) (lf 13490512009))) (node (node (lf 88520417992845) (lf 7181492323) (lf 1802332) (lf 88520417992845)) (node (lf 106113677910169) (lf 2039993) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526441) (lf 3162439) (lf 12953526441) (lf 12953526441)) (node (lf 1925339) (lf 7305703361494888349704) (lf 1925339) (lf 1925339)))) (node (node (node (lf 13221601413) (lf 184724396556360) (lf 107761535320076) (lf 13221601413)) (node (lf 10671546503) (lf 16175112361) (lf 10671546503) (lf 10671546503)) (node (lf 12416524425) (lf 3227907) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 3162479) (lf 581699) (lf 581699))) (node (node (lf 1188989886728839174) (lf 14430036119) (lf 107762474844186) (lf 1188989886728839174)) (node (lf 120409073901723) (lf 9298240007368016167084) (lf 120409073901723) (lf 120409073901723)) (node (lf 61026184060943) (lf 3326223) (lf 61026184060943) (lf 61026184060943)) (node (lf 7896134315035445444742) (lf 900805697045331996) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 918828892453732493) (lf 68725987057755) (lf 1441840) (lf 918828892453732493)) (node (lf 18144022421519) (lf 16175177905) (lf 18144022421519) (lf 18144022421519)) (node (lf 97318524493969) (lf 3309873) (lf 97318524493969) (lf 97318524493969)) (node (lf 13490495625) (lf 9371846795140289593372) (lf 13490495625) (lf 13490495625))) (node (node (lf 97317584773263) (lf 7315693637) (lf 108864805060676) (lf 97317584773263)) (node (lf 3020234787) (lf 16980598971) (lf 3020234787) (lf 3020234787)) (node (lf 16845856923) (lf 3178833) (lf 16845856923) (lf 16845856923)) (node (lf 13758931085) (lf 8781442887394336833544) (lf 13758931085) (lf 13758931085))))) (node (node (node (node (lf 9518817198302440800262) (lf 647239) (lf 8707754990291166740488) (lf 9518817198302440800262)) (node (lf 720655664502898824) (lf 15906676933) (lf 129755660517446) (lf 720655664502898824)) (node (lf 1315106069726691362) (lf 8389501021) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 12953575583) (lf 3391829) (lf 12953575583) (lf 12953575583))) (node (node (lf 2617368583) (lf 6107603027) (lf 108861046964236) (lf 2617368583)) (node (lf 10805780631) (lf 16846266603) (lf 10805780631) (lf 10805780631)) (node (lf 1417261) (lf 3227913) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 3408249) (lf 1613893) (lf 1613893))) (node (node (lf 7379454317793767399558) (lf 15101255833) (lf 107762877497376) (lf 7379454317793767399558)) (node (lf 2214830093) (lf 13503584176538450182222) (lf 2214830093) (lf 2214830093)) (node (lf 131403519221927) (lf 3244315) (lf 131403519221927) (lf 131403519221927)) (node (lf 40136939708425) (lf 131956428898400) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 9961593105864873598986) (lf 9298167940976408625308) (lf 120958090969136) (lf 9961593105864873598986)) (node (lf 105014166282383) (lf 137455329886418) (lf 105014166282383) (lf 105014166282383)) (node (lf 1396149973103722518) (lf 3350935) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 876635) (lf 6493947543058389352456) (lf 876635) (lf 876635)))) (node (node (node (lf 1597573) (lf 5302181903) (lf 87970325725196) (lf 1597573)) (node (lf 221203) (lf 15504007367) (lf 130856648556636) (lf 221203)) (node (lf 15503532199) (lf 139105000063196) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 3318163) (lf 12819226783) (lf 12819226783))) (node (node (lf 10134610055) (lf 6241820741) (lf 1163278) (lf 10134610055)) (node (lf 12416458905) (lf 1958123) (lf 12416458905) (lf 12416458905)) (node (lf 7315234829) (lf 3244301) (lf 7315234829) (lf 7315234829)) (node (lf 8412670172896167502018) (lf 3416479) (lf 8412670172896167502018) (lf 8412670172896167502018))) (node (node (lf 221195) (lf 8255152219) (lf 107762877497376) (lf 221195)) (node (lf 88521223397517) (lf 9372026984762366017742) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819226767) (lf 3227941) (lf 12819226767) (lf 12819226767)) (node (lf 13490512069) (lf 8264898033328603856920) (lf 13490512069) (lf 13490512069))) (node (node (lf 927837191354318991) (lf 794657) (lf 1605700) (lf 927837191354318991)) (node (lf 53330676293657) (lf 16980549813) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543145) (lf 3227973) (lf 4362543145) (lf 4362543145)) (node (lf 1925325) (lf 8117288043145546956808) (lf 1925325) (lf 1925325)))) (node (node (node (lf 1597603) (lf 16040714383) (lf 8707583855704349605900) (lf 1597603)) (node (lf 1243022086335823890) (lf 15504023721) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 10920724719606218145800) (lf 8523849825) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115624206496) (lf 3244397) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 1122313) (lf 14832804037) (lf 96767358402586) (lf 1122313)) (node (lf 85232590957988797898440714) (lf 1639378441399517284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 130304007577741) (lf 3162383) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 131951596077067) (lf 1630279) (lf 1630279))) (node (node (lf 1206988891270258698) (lf 14832853147) (lf 8781541979780278698016) (lf 1206988891270258698)) (node (lf 120957017759884) (lf 16175194349) (lf 120957017759884) (lf 120957017759884)) (node (lf 1450033) (lf 3359023) (lf 1450033) (lf 1450033)) (node (lf 13490512009) (lf 7379454319987958022172) (lf 13490512009) (lf 13490512009))) (node (node (lf 97316511015053) (lf 15369789603) (lf 129757136912476) (lf 97316511015053)) (node (lf 8264866511433774596240) (lf 17114833147) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953526425) (lf 3227975) (lf 12953526425) (lf 12953526425)) (node (lf 1053962173398220994) (lf 8117360100739585015816) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 1105927) (lf 184724396556360) (lf 108861046964236) (lf 1105927)) (node (lf 14429708439) (lf 1117024664419893416) (lf 14429708439) (lf 14429708439)) (node (lf 128654538801314) (lf 3252619) (lf 128654538801314) (lf 128654538801314)) (node (lf 1614019) (lf 3285391) (lf 1614019) (lf 1614019))) (node (node (lf 1188989886728962057) (lf 118211594469526) (lf 108861986488346) (lf 1188989886728962057)) (node (lf 981871590655615122) (lf 8855504637150434525356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11142112670088899641358) (lf 3195157) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8486430125394151096454) (lf 1008892088102420508) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 918828892453707908) (lf 12839366271999406669852) (lf 8117459201921619902512) (lf 918828892453707908)) (node (lf 34636831121423) (lf 132507124990128) (lf 34636831121423) (lf 34636831121423)) (node (lf 7084346957107568115856) (lf 3326257) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1646729) (lf 8265042170506912530496) (lf 1646729) (lf 1646729))) (node (node (lf 88520417976457) (lf 7852564549) (lf 120959433146436) (lf 88520417976457)) (node (lf 3557138473) (lf 17114816731) (lf 3557138473) (lf 3557138473)) (node (lf 137451705688218) (lf 3211601) (lf 137451705688218) (lf 137451705688218)) (node (lf 15906611405) (lf 120955406614536) (lf 15906611405) (lf 15906611405))))))
set_option maxRecDepth 524288 in
private def p11487 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8e61598238816b008426e832506460d1424c80b48a6b08dc0e681b08a6700740fe80810262016a298c01d03fa08dc0ec81b08a5f09f429244a1805612821b4c11906d1140605880a902d5053e03d81430a0105360a6814e894301ec250452d864a0cb4029452b85420b2228fc0c70a3e014a294c2d3052a0b52293c287035d02d606d80b500c5149615082b8856f0a8415b4523804200ea287c50f00a5148619684b88a3f0cbc28ec32709b9146e101813500bd146609480548a2f01e410b8031096e11fa28ac0790a2700ac260c217098103de13480f68a2309c407b450f862206aa153c2a7054b0a94173450d837204ec14582d08a170a9c15282388a13095417382a703ed0d260cd834889cb04cc15f44df8546084c16b84e485030aa4099811e846707fc142828104aa099413183090465071e09481c709be01521a4c0cd045e0d22283c07f0a0b04d402d450384260e92280c13302360b740b0431383f60a1c2714301855204cc274418d831a0c0418944ff83d607cc15f44fd84aa07da27dc06b005e05aa27cc2a305b20afa17ec17f05fa0b7416044f1842213c227bc2a305ae0afa11cc23504720b9a0c4c18902fd13a60fd82dd050e0afa26dc22f0351130e18184da868f1264031433b852206ea141c1b3036208d4178828305cd0c56032833b06ba05620edc13b00c905ee0ed81b08243077402040b78362010412181bc809b023c128804d016e04ec0328339068a001c27480f9098502de08f812101f205ec18a8347016d13d6056804689270ae424981ac895b07f425644f382620d6a278c021094901c610a8033027601c2277c00d023d06b611781ac89db0e3c16444eb819a015a274c251011e02da273c21309cb0a4416844c7825a0152262c02100c912ce0f9811e8763085401984c0841f04f410743ad854204f416543ab83a606fa1d2c291037d0e7610a803300d5027e015809e8693012c1a4437b809612ca0b3c20702cd0c7e0cd831e8353066c0d441ad833606b20d5c19b035502de02780b6837306740dc4067809a019a031c04d00c5014e025805280af012c02b430d842e0c321bcc207098d0d9e10984c4863b0d9c18e435386ce0d4a1a0c36706810cf61b3833c800f0eb4003435787620d5a18ac3a506290dde1d2837686370eac18d432187560e720f4c37b03d10c6e1bc81e8800f0c6c003431d8642001a18ac31d000d083e107804d0629138e00d81b2837706840dd422b834608aa0d8c19f036107060d081c0837b06840de41af833e06ba0dac19f036906ce0cf81b28937084c24d4031842e00c21d4c19f0751138603e84bf80660854250425584aa12fa1d0c1eb03e2098a1c7c38f0741132e10b84ca809302140ef8048863f04bc13e831e874701fc1d144af89260ae21d1c20101a6006402c42e1838a0b84110432986ce0ca21b0c1f9095d0b861bf832d00a5059e0e48220809302b408d8047808e00240244145855e051408f415382ce0b841d18360806300c40a9806c897f094c1734369823a05aa1b2c16706d20d921a2c3ad06890ac615884be86c7067c0fc81dd00360d8a26fc325065b0eb419644dd814600ea0a7c14f02d5136e0c5817e89b30acc17344d7840e11ca1afc36706bd135613c82b8867f0eb419f41a5834a0ac40fb44d3805601cc036430d82a20c32268c02b003201cc021434d86ce0d32267c1f705570ab415582e6899b067c00d81db0365131e1048488898705ec09144bf81f604921cfc1a505cd0cd6067805903da02fa0f2c367066902d60f281e101690d2e1cf834a87130eb41c4430d855e0b4a046c06f00e200ac04642ed85da0c32247c02b00e601aa240c26f08a511fe015807900d511f61578124887b080403a80d300b110ce0f781eb05220b6c1684343868607e4135847d0412082c0f58435098e123a1a1c47d097e082410581e503c207ac137847f0866120c2278033098612041008425025e038c21e80d904020d0c21244cb829601b21a1c05506560eac1a180c5016911f6135820708fa081c0fc8484808b006c02244c980aa125e24b82ba898f00cc26240ab81560102262c291039e06fa261c15100e113060a8806c897f07fc0fd847f84d611fa1aec38f06b90e361c2838d043e078412f44bd801612ee101805e8973012c0638052896f0394073816a896b09b411244b380ae125c15c4399871e0e6219bc03b066e0eac19144b186da0dfa1d7c21f072b0cd41b38384864f0e941934387875a0e5205ac08f01690db61d6836c86c708dc0d8434980a606a4188c33506ce0dca187c0ad008108ce11982e681c303840b3836306910b8e1d783868333095c05f419786220b8c1874169833205a40cb44af81a612b600e805889270e5c1b7c3a506dd0ea600e849286c70ea41b141bf834206fa1adc01d03fa016a0bcc12900aa056419683ad06b5027e035806d0086010404f818f02f2043a255c14505a10c7e02a832f063e0dbc0d544a986620e2e1cf838a894f066c13e81aa86a30dc41c78350894b04f40324055809601520e3c115038e128e011803c80cb013403244a1828601b224fc013001a127608d804287470ebc1d1437587560dd224dc01700260a440df43158052019217bc2f7062912661d58336892f0e641c78332869f0e941a7410f821e05aa24ac18d060205fa249c1fd0365) (ReplayFast.packedGroup 6 0x5540188151055e13040378013003e00bc071847d092a05fc08780a7061a0b5417282f505160a6411f81b904920ddc1348542820f0944027810708f5106e00484c08833102c1d5c01903be0c3a1a8c0750a250a4e0208351039607140e18427006608540df83e500f202b423f8293008e047425b435188320fc42154187842a0eaa04fc4a704fa04ac08a837306a20ca42a04041813e0104268818708360824235441b8ac214720c3c4d10a3a061c1c68443021a106c137856e830f0e34268851d030e0fd228ec4d108d114061c6846289a30fc422683f10a0213d4268856d036e147227ac381064e13d228ec51d0921134626884868a7b15b4248451d871a121a284c36f070215b2245c04f091514061f8840a89cb0a8415d44d182ce008c28e448b84a212a216fc2a105bd0dc613e837085bf09f409584ae821b081c230409f8082027c03981df021a085c16f83c489130824103848a813f10ac020809f030f081c0c3841b86fe0db4253409f813e109a0a6c36f0702061a04fc14d00e6006404f414d829a106c0eb84e4829b0104253855902990fc6253827d02560dbc2a984ae86e30a84257407181b201c20a6c14d08310d4e09d8554829b0dc41cc84eb0859041e0cd853c808307140e583f1080a0fc428480730032070c08681eb00b6049c10b81f309a2047408c8111005601040e280a90a0211840e2848700560714244814d00d2062c09280f904fa13ac1a981068a13071421383f1839615141fc81cb0386102c286840d041214241f8459584fa04ac15c4545842a070c086841909cb0854086842b042a04342728209082a14262758399070613ee137822289cb0854086850d08590b2616484ea821b00ac039801902190b261648321072512c6066844887d309441f4409d80fa0b6404e43118622136a169c5450441064615484e4831307fc2844187838a08820bac2710465058e0918189023d043e25b84fa813b052c10b82a3030e132c169816102c601bc04e819102ea043a1a3c1c50962157a182c347072a1622141c1d90505061e0a5830481eb061c07a405980ea01620aac21702a912be25781aa8af300742bc44b1896206aa2c9c26b044515fe0e884e28a5f081c0e4857e89d704ac2974311862213aa187c02b00f20c3a2c8c0e706d1127600d81dd0939163e1bf85628acf044408340bf838a129a035c0bf03e201aa2b0c561094d14e6196805307020c9c0118566873f0314029438d806614ea0d1c1a3073d0d06064838d06520d0429c4239822a16020f3c389070e097c0f382b8800b001408341a5833e07dc0d2823889570abc16d84aa8b1b04bc2c5c055065a0dfc0b341bb848206ea29ac1fb039a149a296c01b03a206c2261c1f90a6902f605e84c286a30d440d544bd803a08dc2bc419981a212f40cc4177805601ec26540f581ea05da1acc38304450cd6010852d0079016607180cf066a016400881eb00d503ce06380f280cf019c1ac815a858b0544162416f82b205bc0ad434384d60d0a2c4c26d044515ee08a858289eb028c2bd4085810a13d22c3c02d008516160a5855485fb04c417e40dd804a03740314323864600ea290c52106fd160e10580210442152401e45818392059c2a484a28a3b14741c0453f896e01a2286c0330a050d0e2ad853683eb08841a1822483db07b40fa44ef84120a9626d84b10549134e1048222805300a424c83750a1a019217ec07702860bf402d8009001a12cc03642fd828607ac0f784ef0a7d050609882030552016c006811f0246050417e417b803207f40bd418f839606a2086c4d3031e04320d7c1d9046e06ba2bfc023037115f60f1812f057115ee08a803e8af307f40d8445984de11622bbc2070ac915d6063844c815f02bc01d457386fe088a1d7c3af00a5159e04a85668ae300cc10a81bc8677072c205419584260cea0bbc177032915be0e5821e8adb0824110456b8416087a0d7c1f9035d15a610080d300b9159e0e5803a866f008419b80648acb0cb41bf82208ac7082c1104561896208822afc20704411576010803c89530a84104831a836b089415c81c304f206d21abc12d05750d5606685370952097a061c35706a902d606180b4821b0104021810d0a010bee00c82fa892f125c02b40b7803602da2adc395044514de066805285f7080c29b42c5842e134a15ec2bd03de0b1217cc2f905f607da0aac15501ce01ba2acc1d7005a140a2abc1c5043d1556019821500d9154e0f1838104410cf61058221067a01922a8c2a30581153e0978054860b0b6410b82d0854b09ac10e422b84560a92133c26304ce092c182831b07260aea0fac1f5057d15361a383950a950d1e0658052815f152410f40a7815e029c0b54323868e0c8a152c2c5057e0be4152433d867a0e122a5c26d043d0d4e1a9839a8a930ca41c245478046147a2a2c39500a9150e1c0821c89db0564033835989320d62267c1a1099d07a627681e88a83000c01e453d825614f2282c2030a0914f6150853d0a5d0d461a881068a7f01dc098814300b601b40f78013023d14f61cc81e8891f04440ef804686270774189418f891e063c26944cf8426133a252c13d00cd027e0ea8215005a06fc04f81bc8423084425245398a72026229dc1d30a0514e6000803a816f00ac0e88215016d14de0408345826e016a159c12b0a49)) (q (ReplayFast.packedGroup 6 0x24401b8177090502560e1827909c5024617e804900f600ac24e8037083a00ac03d8209006e1274079844e80d301541ca84d2806f0bf40348177006e10b2036c509094d01a603d8069006e12fc0e2841e80d3053c01b807b03be127c034812706e2108a035c143050100de0ef803680d312840a184b2806f01240a1806b063e01ec015806d03e601a408d8047015202c424f8177006e055c030814f024a05942ba818d031605ac074810901720f6c1ee83d907ae05b40c2813f0186045a035c07b097e050c035807b0386046c02380a9029e127c024802b00da01a410281f301ea057c092818b01d205f405c8091024e09a42ad8054812307c40f583a105da0992035c14f00f6070c08d804700920144015817701ae050c0368069040a024407a827302be049c02b832d06fe0ccc1cc81c500d6025422a406b8b1201ac1df409584fa071422a852508ad024625880cb038a11c2003c42f0122001c0ac83490891001e217800705ba06e413c81ab0a1e0dbc06083810ad609a4119409180920242049c0ef012d004615f82a703a608ec00881d4812302440868091000e06f4188843481230d24003842f012a02441ff80210126147c25840918122063c06383ea812b02541a48474812b001c0ff82dd031e06440608174812307fc16e818f032209e404881aa800f07a4003831f02fe12e4226400780920c7c00381e9012a05641f94095800e07a418f80210a3e1132003c007021a07a2003c1e9000e0c7c1a484768127024c2874007863e001c287840b0127040419a4007863e100c1058127063e031421d825704e2024400381a8812300840cd804b06e60ca4291855d01fa024418e4007804203040cd804b045a025404982630a460cdc0f783250276001c07c811e83d30c7c21841d784de112a0dec055065e0dbc0de81aa83ab07b411541bd84f20b740dcc1ff032106de16e84fe828f051c0a4816a831f014c0bfc32d0b1d03b6076856a82b314842b14011802206f208ec0210645046609d828b0119043e18383cc821b082c16940cd83ae161a053c213052212aa02cc033037900fe09282b109b100c60668307092d002e01f81cb00b20fe401f81c3005600c410a81bd047a002c03c80ad08fe1644023400b80160164053844308d6041e10480f28063029c02c803f038a070c005846308ca00c4150810700f202b4023827d025e046408e837b092612dc060851108bd041e0e2844101e7039c25c40a7871a00fc0e2846100b3002c01f81cb0386016405380f3006608540df828b020e04b42638333065a0e641c7837f021a043c111840d05420aec0aac317058d043610a81c300660e92083c1c3014e0cea079c00b007e072c0e181c500b21014053c079015a011c0888079005605e408c811d027614fa046c2090a5501660058059098e0ccc1cc80a7071a0234275845a81cf0cb41bf84fa814f00fc0e2845300160164046c4c7065a0dfc199839904fa15f427d4059801604a402c84910412002c02a832d06fe11641114059807e0714005812900aa0ccc198832d06ba0d2c1bf838d042e115427d821b03261154028815b0276023406c80f2807f002c02c80a7063e0fec073846d04120884169837f07020cb41b6832700a606a40d58101012a00fa073c501040e039a07bc0c705c101660058059098e0cb41bf82210ada11ec1c684d680d709bc22840598016029c02c838d00d5039609482d280d70394035840681cf08841bf836d0a7206a2072c239090d029e01580a700f202b4072821503aa06f41ce8047047a1642072c10702aa029c005810d025e02b403c81df008e03dc07380e506d103de253837306de07941c08057043a030407b4155814e02b403c802b0016041c09684c706660cb41ae837f04420814036813b091e0562083c0a7015a01e40158107042a07540df804705360f12083c00b014e145424480ad00f208841bf832d06da014c0d481df012a0eea053c00b014e0c7c23440a7814e002c08384c7065a0dfc2b68225071a09bc22d4107820e002c02cc0590a79041e1c680a78016029c18f844508c6031c103844500a60cb41bf826f043d029e00580a7098e0cb41bf855f09020892071c26f0449029e005848700d7157c02cc37f065a1462020c57700a900be17a829e801701040cd82930016070c0e581c5005e016400c83f880b301d402c830f087a0f9c1fa83fb07ee013c0198215071a15540df83e907fa043c09d828b054207a2017c02f038a072c0e1807500d6002400c810f0676101410a8555037e04ec145840d05420b22035c1cb03860c3c200402f839607140e1807508360c3c1c6840480170104149800b005d00c6104820708c9002e03a803100d6038c053800b033611ac21b84a704fa0a841b584af0916049c2b48466814f0164071806b0062066c083846b014e10da083c43d08cd038e1f8806b88d200c403a810680170024005807501c6033c0354107892204542b6858106fe0e04243836d064e063c26d803f091a02540e980d3077900c622e83f108d208e403a83b1090d00be0208293005e00c41fc40a789160dac26d403180820eac149402f805e029c20c81070061043e104840c820f00641d18059061e07541bc8485020e10fa053c02f00ea0d440a88555080900be20c83ab005e00c616f840c805f081c0db8075042e) (ReplayFast.packedGroup 6 0x59c239803308ba0ccc1c78399039e0d9c071847b05160824150803502aa134a002c401000a003c217820b001a11e4008846f03f207f423a8421002a1174263832d06fe164a00ac01108de07f421081f908ea003423c801508f60a840978030802b004423781fd0842003c217800d08f2008410580e500aa0cac24c80650276162c21984728023003c217800d08f20164210820108ea072c10582a4801f004423d801503fe080c0fd8475084211bc0e5800f08ba071c1d88472801f132c0078033024e11cc04e80e708950056008847b08f20054210805908de01a422e84cb01ca00cc2c5847280d3131c196837f02ce013e1c68472802b07f4078846e802300540088420802b07f4100846f08ea072c2774011801a11e4104805908de07e423a83050896004422e84e10b1a11ca008c12d009d00360ff820303f611d4210846f03960d22002c401000a117400a800d024e01a423782dd00ba004423d84f70aa209e40d5836b06e612641ba8329012211cc01182070a5e00f41458111015205840ed842e81230a8c16e84df04260a440a482f7059d0046093806908de0b7402e856d06fe0e041b68327035206ac1168279036e049c13c82bd0202041401e802308e6074c00882ef078501760e5806908dd003600a800508ba1004006842100ba072c03dc30108dd017602a845d00ba05fc217405d80aa003c196837f008315b423d400f899600cc0208472801b001422e801501220034007806b085d003e200800508ba0054048800d003a11bc03d81cb026e017400780610782074c10c82a9028207dc05d812280f704dc0a2403f8042018c0768522802b11e40028401007e11ec03d856d06fe0cb4200800508ba0054237854f09e6108203dc4790542082422e801508de070c0e4847300f6025c1da83b301aa06cc261827908ea039415c839307360e6424581e5070610e402a85890842112c06784ac81cb049c097835b0841035600e84210a9e04bc264833306560cb41cc831b06fe0ae4111827904ba02f60d78474812f11e405e801d0842153c097833300620e6404b8474817b11e40d981b109860a5423a8197038209ac1838241079101ee1048479001206cc261827908ea01ec135839906b1029e0cb810e807f1004002845d002a11bc01f81c3039211cc109829106ce0b6c00481b1098606ec23a826b078d00fe200800508ba005423784f3084204bc16980a709ad00560e5806d094e11ec1b7838102ce0884239820b0b0a10ba002c401000a11bc0e58015013e11e200ac401002a08e423940158802001423781cb007e108400a842f0252043200ac1cb007e108410a801508f60824072403f834204542c1842f073a085409a82a900b607dc00680bd0245001620080050842055c094805506560cb424c837f02ce11cc0e7803f08f2013c23d8367093606542868009003e10bc0d981b1041601941448229027604e4155811e809f0154196837f02ce11cc195849906660e3c278842f0066155408c8186807f00fc23d84f1022a05e41a9842e807f0d9c00480c28027143423d4005800a12b41ad844b024e030400e85310506076423a80d5075206c4136825904f20a1c1168479034a079c1028572800b0d6c09384ad003a10041b080cf08ea10e40278251047211cc0e683a904f2030c00984790a76045423d8209054214941c9839706360d3c0024013806610bc105801f002600740e681b1046a0ea417881270506045418a813b027a00fc23d8303099d02be10381c9015d00d61508356805f140c14884e7006a0574017814680df04d423c401589820abc0a88013002a07dc03780bd08f903ce00d812081e30bf400540ef84ee058a021c02d037e0a5c0214007806e001a074c15109bd039e0e482070a99038e0198215037d035e0e28040818f00dc00540c383f60a1c0e781b28153052c10b82a305b20b42038c285031101660e5831e80af016402b8107084d016605480c3020e028c0198215039e01640df828b01ae01c40648215039e016401981bf018e10a206bc0c701ad01c62698383070a0d341c780f100e2023206bc26d0851031e0d3825b018e06bc11b8269048e091414a829707a6134c1ea83b707720f441be82e9095205cc1798227074e0b8c11840c7851e08ec0cf81f9035e08dc144825505ce0be413040c3818602a608380a8818702c408384248173040c07f85248163072c036405785fa015a054c03707c9015e05880a900ae00dc1f08023038a083426e8327070213ea058c0a900ae0714058806d082d02c616e81c5016207fc0c882790a1206aa058c1c509de104a054c0570152012c10680f68153015c0e2831f089a0b740e28349089206e413c8346812f13540d740698162142c27440578152015c04b80b9082a04bc03440b9812e103c0e4820d05a501a6180844c80af02a4180803700d20f84106803701720a84097805700620fba02bc20d018e039c02b40b987e60c142044069806e0f941068037018608dc02581f9041a0674150812f01720304133826900d1030e07983f2817304bc02b83330732149413c81ae816307ec0ec8526815302c401181c901521044051803b064e0e0407140a98152111a058c20d006e0fb407983e2815307242a340978392008c26e85490ad90246101834480f70c1c15b4037806e01ec015849c806f))) (q (q (ReplayFast.packedGroup 6 0x421082090a320cb41bf822306561264199838f06ba04a4002817902b605bc0888113002202b40238079085e0844252802503020d941c88319059a0b2c13a828c8003001400c8001085e01cc001850508f1000e0028001085e01cc15a80c708de0d6c09381fd001200ac10484cd04f2002a000c0090002049c007845d000611bc0098479027a0824275839307360e64190835f07060eb40ad831909a5004e09a80008007000403781fd0012003c22e813d0002049c002801309320c84108820f011a000c00f8473051615fc29681d104f207042928243072e01141a7856680270e4c1be8525012a15b2007c1310003002410480050032003c23c82fb040612ec22e805b00fe112c000847501a210e406d84a509320df4008c1d704450006004800505f6117406082090b120dfc1be8389067e0db424c80dd04221294000802701be09b40028011062611ba008c22f035a097c04c827f04f6093412780a502a5003e00480050032003c23a801106b6016c23781eb04fa01b40e281c308e603340168043037e0a6c1e5401180120a84104800500fe0204225845d0b1204ac1bf837d070e12642ca8525041e11bc13c847303fa15fa007c0090412001400c82010746016c02f844b01020304068845d087204ac09e808f01b613b403384a5067212641c3833f06fa02e40498222801b00140e18084801700140bd80f3045a02b4007844a801311ec002800b08de07f40ee84cd001211e4006844b00fe0e8c23a80ad008e0a74053400d88f600142ac8473040e002c23781fd003207740d8822d099a09e40048479001a1174095800f800a0d8c23a826d019216240f3837e801b0014005853308dd002e0048479000a031c217820b0ab211cc0a680be8013001400c820300120034217820b001611bc002855908e60b5c007855701d6075a007c1c504160a8c1bf837d06da00a40d58279026a13fa006c2c50009002e18980048013141c2254005880200242398005001610bc006842100ee08e422e4009801e0684005842f042a002423c800d0842080c00881f704a600cc0c3828f04aa01c418581350585004600482a908f1003e005842f000a00342108075089611d4136800f00ee117413981690326074c1ef400f801a10840048479080207240e5847308de0074061400d801610bc0048479080200340e481cb08e611bc0d0821503f60a1c29a850b03ee06bc116824b08ea09ac1aa400d801a003c29b8474801f004c0088381064e0dfc1b6800908f207fc200800d00aa049c005842f0a32003c22e84a3055201ac23982c3002e03ec10a830b09f9004e008837f06da002423c827903560a1c2374011801211e40ff800d00aa049c009856d08f60a8c00a82c105b2004200ac00b085e085c0048479054607fc02a812705d60c240d181f704ae03bc12a4013801211e40ff800d00820154093800908f213e4008c12908b9003e094845d001211e408081ab00f50036200800d004611cc196837f001610bc00484790ada03a423d400d865e0c9c200800b085e001401e811508ba01f428f844a8017002423c800b0266003c21084010016002423c805d001a082c060856500a50036200800b001211e402e800f0842082c0088439073e031419683af06fe0032008c4010016002423c805d00c20014007808701d6082c05980110ad60036006826b08e90046010837d0702126419384c500c600f401d818302e2042c05080e0801b1004005800908f20174006856b0ada09a423d823309ed003e00584010042082c0048479000a04dc041805d0896028c26e80b5023a0c9c21c80d90702152c0cc8474801701840028089001611bc00e808b0802002423c8021041604d4154851b0182033c069843908ea01340ce80c308e5002e22e8401039615ea004c005056a0024210800f08de002c217820b0021002e03b800a80231004007846f039600242108005013e129c22e836b06e60dbc041807709320ca41c0844b007e10ba007c00f08f600242108005080207f400e8011085e082c01080130896020c22e8015038607241d4857908e60bc411a82130506045409582ab099e0c5417f813b0a5100560048421000a004c225808308ba1004008857b085d004e0ec80090842004400280eb0116004c00a8473080210bc01084bd08ea09b405180ae802b007420081cd098615e423a80a3045a09b41a04013801e11ec0048421000a10040e181c9075215e42398289046a0b6c155802e8023003c23d8401002207240274011800a00242108075089600740088221096a135c2618474802310040028009084201d4225807709ea1172007c00f085e0ad40028009084201dc005846f08ba01d42258401022a1604239801d039a130c1d4857901c615c423a80a3052e0904121826d079d003e0048421000a1004010801108de003c225808308ba13c409e8339067a0e1c0e183a904f20aca008c0b10801003e20080210412002421081d90a6215e423a822d0b120324051837f07020e1c19f8327013602e401c4009825e00142008055065a0dfc195849906660e64028816708e6003c02c846f039e0024225808700ae004a004c005080201f4217820b0042019409d800908f61394292830704f202f2004c36705b610cc00484e7055a0a0a007c05500a2001404482b5001611bc196837f0802) (ReplayFast.packedGroup 3 0x7d425a855f00110036002803708ba000428c842080170014003836308dd0026239844b00f202da003c0010842000c23d80050ab211cc0e2800708ba002406b400380061174002800b001e046c006400f802211bc007800108420014097831308f100460008421000a000c003845c8017112c0008421041212e4196800a801f00042108005000611741048055065a0124005c37f0021000e00280010842000c00480d708de0c4c23c82a1033a012c02a84c906560cb4254837f06c6134c12e847480130004094842080070004210800508e60824094851905a60cb40e1837f0446000c09d813d085e155403c81d68007)) (q (ReplayFast.packedGroup 2 0x10bc0058475041600041a184208007001c237800500060d8c23a4003800a000c23d800708de006c00481c3001e112c01b845d00021084006833306620cb41cc838b06fe032c2c4826d03c2078c103825f08e608b429681fb08f204b40da400f8056145c03c80aa80130014003846f001611d4006832d06fe) (ReplayFast.packedGroup 0 0x6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11487 : (runProg 5 (evenMask 217) (s11487,get4 s11487 0) p11487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h30 h38 h47 h56 h74 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6513 u30 30) u47 47) u94 94) u111 111)
  have u89 := (R (R (R (R Z6514 u30 30) u47 47) u94 94) u111 111)
  have u59 := (R (R (R (R Z6515 u30 30) u47 47) u94 94) u111 111)
  have u123 := (R (R (R (R Z6516 u30 30) u47 47) u94 94) u111 111)
  have u40 := (R (R (R (R (R Z7707 u30 30) u47 47) u94 94) u104 104) u111 111)
  have u64 := (R (R (R (R (R Z7726 u30 30) u47 47) u94 94) u111 111) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s11487 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1940 101),(R (R (R (R Z6834 u30 30) u47 47) u94 94) u111 111),(R u1 Z9 1)⟩,⟨Z391,(R u116 Z2568 116),(R (R Z7760 u47 47) u111 111),Z391⟩,⟨(R u18 Z896 18),(R u121 Z3144 121),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u27 Z1559 27),Z3691,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨(R u1 Z89 1),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R (R (R Z6987 u30 30) u47 47) u94 94) u111 111),(R u1 Z89 1)⟩,⟨(R u10 Z567 10),(R u37 Z2703 37),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z3327,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3824,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z189,(R u108 Z2250 108),Z7425,Z189⟩,⟨Z671,Z2803,Z671,Z671⟩,⟨(R u85 Z1176 85),Z3420,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1815,(R Z4803 u8 8),Z1815,Z1815⟩⟩,⟨⟨Z300,Z2376,(R (R Z7655 u47 47) u111 111),Z300⟩,⟨(R Z747 u47 47),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1250,Z3574,Z1250,Z1250⟩,⟨(R u37 Z1879 37),(R (R Z6720 u30 30) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u40 (R u37 Z1961 37) 40),Z6871,(R u65 Z19 65)⟩,⟨(R Z402 u104 104),(R u116 Z2581 116),(R (R Z7789 u47 47) u111 111),(R Z402 u104 104)⟩,⟨Z936,Z3192,Z936,Z936⟩,⟨(R u91 Z1590 91),Z3743,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u1 Z101 1),(R u121 Z2093 121),(R (R Z7022 u47 47) u111 111),(R u1 Z101 1)⟩,⟨(R u108 Z600 108),(R u101 (R u85 Z2736 85) 101),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u18 Z1107 18),Z3359,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R Z1734 u2 2) u38 38),Z3861,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩⟩,⟨⟨Z193,(R u108 Z2274 108),(R (R Z7438 u30 30) u94 94),Z193⟩,⟨(R u10 Z684 10),(R Z2829 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1183,Z3463,Z1183,Z1183⟩,⟨(R u40 Z1825 40),(R Z4887 u8 8),(R u40 Z1825 40),(R u40 Z1825 40)⟩⟩,⟨⟨(R Z347 u69 69),Z2435,(R (R Z7679 u47 47) u111 111),(R Z347 u69 69)⟩,⟨(R Z773 u111 111),(R u57 Z2949 57),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1379 91),Z3620,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6774 u47 47) u111 111),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1974 37),Z6936,(R u65 Z25 65)⟩,⟨(R u10 Z460 10),(R u116 Z2626 116),(R (R Z7846 u47 47) u111 111),(R u10 Z460 10)⟩,⟨Z989,(R (R Z3210 u94 94) u128 128),Z989,Z989⟩,⟨(R u91 Z1598 91),Z3792,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2138 u44 44),(R (R Z7125 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R u108 Z611 108),(R u101 (R u85 Z2745 85) 101),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1124 85),Z3376,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1760,Z3881,Z1760,Z1760⟩⟩,⟨⟨Z247,(R u37 Z2285 37),Z7455,Z247⟩,⟨Z706,Z2855,Z706,Z706⟩,⟨(R u85 Z1190 85),Z3495,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1848,(R Z4948 u56 56),Z1848,Z1848⟩⟩,⟨⟨(R Z352 u69 69),(R u108 Z2474 108),(R (R Z7699 u30 30) u94 94),(R Z352 u69 69)⟩,⟨(R Z799 u8 8),(R u121 Z2980 121),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1402 27),Z3639,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z1895 101),(R (R Z6788 u47 47) u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2009 u104 104) u111 111),(R (R Z6977 u47 47) u111 111),(R u65 Z62 65)⟩,⟨(R u10 (R Z481 u2 2) 10),(R u116 Z2679 116),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u116 Z1025 116),(R u64 Z3274 64),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1658 u94 94) u128 128),Z3816,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z162 u2 2) u8 8),(R u108 Z2157 108),(R (R (R (R Z7348 u30 30) u47 47) u94 94) u111 111),(R (R Z162 u2 2) u8 8)⟩,⟨Z647,(R (R Z2776 u38 38) u56 56),Z647,Z647⟩,⟨(R (R Z1147 u82 82) u94 94),Z3384,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z1788,(R Z4107 u56 56),Z1788,Z1788⟩⟩,⟨⟨(R Z295 u69 69),(R u101 Z2322 101),(R (R Z7480 u47 47) u111 111),(R Z295 u69 69)⟩,⟨Z724,Z2889,Z724,Z724⟩,⟨(R (R Z1224 u8 8) u56 56),Z3545,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5105,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩⟩,⟨⟨Z384,Z2541,(R (R (R (R Z7724 u30 30) u47 47) u94 94) u111 111),Z384⟩,⟨Z830,(R u121 Z3136 121),Z830,Z830⟩,⟨(R u91 Z1428 91),Z3661,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z1936 101),(R (R Z6824 u47 47) u111 111),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u101 Z1941 101),(R (R Z6836 u30 30) u94 94),(R u1 Z10 1)⟩,⟨Z393,(R u116 Z2570 116),(R (R Z7761 u47 47) u111 111),Z393⟩,⟨(R u18 Z898 18),(R u121 Z3150 121),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u27 Z1570 27),Z3694,(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z6989 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R u10 Z576 10),(R u101 Z2729 101),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z3351,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3835,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z190,(R u108 Z2253 108),(R (R Z7429 u47 47) u111 111),Z190⟩,⟨(R u10 Z672 10),Z2804,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1177 85),Z3441,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1818,(R Z4828 u8 8),Z1818,Z1818⟩⟩,⟨⟨(R Z322 u8 8),Z2377,Z7657,(R Z322 u8 8)⟩,⟨Z752,(R u121 Z2931 121),Z752,Z752⟩,⟨Z1251,Z3575,Z1251,Z1251⟩,⟨(R u37 Z1880 37),Z6721,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u40 (R u37 Z1962 37) 40),(R (R Z6875 u47 47) u111 111),(R u65 Z21 65)⟩,⟨(R Z404 u104 104),Z2594,Z7794,(R Z404 u104 104)⟩,⟨(R u27 Z941 27),Z3201,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z3746,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u65 Z115 65),Z2112,(R (R Z7028 u47 47) u111 111),(R u65 Z115 65)⟩,⟨Z608,(R u101 Z2738 101),Z608,Z608⟩,⟨(R u18 Z1108 18),Z3372,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R Z1735 u2 2) u38 38),Z3866,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z2276,(R (R (R (R Z7439 u30 30) u47 47) u94 94) u111 111),(R u37 (R u1 Z201 1) 37)⟩,⟨Z686,(R Z2830 u56 56),Z686,Z686⟩,⟨Z1184,Z3472,Z1184,Z1184⟩,⟨(R u40 Z1831 40),(R (R Z4890 u8 8) u56 56),(R u40 Z1831 40),(R u40 Z1831 40)⟩⟩,⟨⟨(R Z348 u69 69),(R u64 (R u40 Z2449 40) 64),(R (R Z7680 u47 47) u111 111),(R Z348 u69 69)⟩,⟨Z777,(R u121 Z2977 121),Z777,Z777⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3632,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z1889 101),(R (R Z6782 u30 30) u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1996 101),Z6940,(R u65 Z26 65)⟩,⟨(R u10 Z466 10),(R u116 Z2630 116),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u18 Z990 18),(R (R Z3259 u123 123) u128 128),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u64 Z1626 64),Z3810,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨(R u65 Z127 65),(R u108 Z2144 108),(R (R Z7132 u47 47) u111 111),(R u65 Z127 65)⟩,⟨Z618,(R u101 (R u85 Z2746 85) 101),Z618,Z618⟩,⟨(R u85 Z1125 85),Z3378,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1761,(R (R Z4033 u8 8) u56 56),Z1761,Z1761⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R u101 Z2307 101),(R (R Z7456 u47 47) u111 111),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z712,Z2856,Z712,Z712⟩,⟨Z1193,Z3496,Z1193,Z1193⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5025 u56 56),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩⟩,⟨⟨Z380,(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R (R Z7700 u30 30) u47 47) u94 94) u111 111),Z380⟩,⟨(R Z801 u8 8),(R (R (R Z3076 u44 44) u52 52) u59 59),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1403 27),Z3641,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z1896 101),Z6790,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u40 Z2016 40),Z6979,(R u65 Z65 65)⟩,⟨(R u10 (R Z485 u2 2) 10),(R u116 Z2680 116),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u116 Z1034 116),Z3319,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3817,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z163 u2 2) u8 8),(R u108 Z2198 108),(R (R Z7350 u30 30) u94 94),(R (R Z163 u2 2) u8 8)⟩,⟨Z654,(R (R Z2777 u38 38) u56 56),Z654,Z654⟩,⟨Z1148,Z3388,Z1148,Z1148⟩,⟨Z1812,(R Z4741 u8 8),Z1812,Z1812⟩⟩,⟨⟨(R Z296 u69 69),Z2329,(R (R Z7481 u47 47) u111 111),(R Z296 u69 69)⟩,⟨Z726,(R u116 Z2892 116),Z726,Z726⟩,⟨(R (R Z1225 u8 8) u56 56),Z3546,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z1859 108),Z5117,(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨Z385,(R u18 Z2551 18),(R (R (R (R Z7725 u30 30) u47 47) u94 94) u111 111),Z385⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z3137 121),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1447,Z3668,Z1447,Z1447⟩,⟨(R u101 Z1937 101),Z6826,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1958,(R (R Z6851 u47 47) u111 111),(R u1 Z17 1)⟩,⟨Z396,(R u116 Z2578 116),(R (R Z7782 u47 47) u111 111),Z396⟩,⟨(R u18 Z901 18),Z3158,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u27 Z1571 27),Z3696,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R u1 Z99 1),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R Z6996 u47 47) u111 111),(R u1 Z99 1)⟩,⟨(R u10 Z577 10),(R u101 Z2732 101),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z3352,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3854,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z191,(R u108 Z2255 108),Z7431,Z191⟩,⟨(R u10 Z676 10),Z2805,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1178 85),Z3443,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u40 Z1819 40),(R (R Z4864 u8 8) u56 56),(R u40 Z1819 40),(R u40 Z1819 40)⟩⟩,⟨⟨(R Z323 u8 8),Z2379,Z7658,(R Z323 u8 8)⟩,⟨Z755,(R u121 Z2940 121),Z755,Z755⟩,⟨(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94),Z3579,(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94),(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94)⟩,⟨(R u37 Z1881 37),(R (R Z6726 u47 47) u111 111),(R u37 Z1881 37),(R u37 Z1881 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 Z1970 37),(R (R Z6876 u47 47) u111 111),(R u65 Z22 65)⟩,⟨(R Z405 u104 104),(R (R Z2618 u52 52) u59 59),(R (R Z7834 u47 47) u111 111),(R Z405 u104 104)⟩,⟨(R u91 Z967 91),(R (R Z3206 u94 94) u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z3749,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u65 Z118 65),Z2117,(R (R Z7029 u47 47) u111 111),(R u65 Z118 65)⟩,⟨(R u108 Z609 108),(R u101 Z2740 101),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1111,Z3373,Z1111,Z1111⟩,⟨(R (R Z1737 u2 2) u38 38),Z3868,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u37 Z2281 37),(R (R Z7441 u30 30) u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u10 Z689 10),(R Z2831 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u85 Z1186 85),Z3475,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z1846 108),(R (R Z4899 u8 8) u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩⟩,⟨⟨(R Z349 u69 69),(R u40 Z2450 40),Z7685,(R Z349 u69 69)⟩,⟨Z784,(R u121 Z2978 121),Z784,Z784⟩,⟨(R u27 Z1396 27),Z3633,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z1891 101),Z6783,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1997 101),(R (R Z6941 u47 47) u111 111),(R u65 Z27 65)⟩,⟨(R u10 Z472 10),(R u116 Z2674 116),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u18 Z1001 18),(R (R (R Z3260 u111 111) u123 123) u128 128),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z1655 u94 94) u128 128),Z3811,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),(R u108 Z2145 108),(R (R Z7158 u47 47) u111 111),(R u65 Z129 65)⟩,⟨Z640,Z2753,Z640,Z640⟩,⟨(R u85 Z1131 85),Z3380,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1762,(R (R Z4035 u8 8) u56 56),Z1762,Z1762⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R u101 Z2310 101),Z7458,(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R (R Z720 u74 74) u94 94),Z2858,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1194,Z3508,Z1194,Z1194⟩,⟨(R u108 Z1853 108),(R Z5051 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩⟩,⟨⟨Z381,(R u57 Z2499 57),(R (R (R (R Z7718 u30 30) u47 47) u94 94) u111 111),Z381⟩,⟨Z809,(R u116 (R u108 Z3098 108) 116),Z809,Z809⟩,⟨(R u91 Z1425 91),Z3642,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z1901 101),Z6820,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R Z6982 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R u91 Z555 91),(R u116 Z2686 116),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u116 Z1035 116),Z3321,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3818,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),(R u108 Z2205 108),(R (R Z7357 u47 47) u111 111),(R (R Z164 u2 2) u8 8)⟩,⟨Z660,Z2801,Z660,Z660⟩,⟨Z1158,Z3390,Z1158,Z1158⟩,⟨Z1813,(R Z4758 u8 8),Z1813,Z1813⟩⟩,⟨⟨(R Z297 u69 69),Z2332,(R (R (R (R Z7638 u30 30) u47 47) u94 94) u111 111),(R Z297 u69 69)⟩,⟨Z729,(R u116 Z2898 116),Z729,Z729⟩,⟨Z1233,Z3550,Z1233,Z1233⟩,⟨(R u116 Z1860 116),Z5156,(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨Z387,(R u18 Z2560 18),(R (R Z7736 u47 47) u111 111),Z387⟩,⟨(R u18 Z884 18),(R u121 Z3138 121),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u85 Z1493 85),Z3689,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z1938 101),Z6827,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u40 (R u37 Z1959 37) 40),Z6853,(R (R u1 Z18 1) u2 2)⟩,⟨(R Z401 u104 104),(R u116 Z2579 116),(R (R Z7788 u47 47) u111 111),(R Z401 u104 104)⟩,⟨(R u18 (R Z906 u2 2) 18),(R u64 Z3172 64),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u91 Z1585 91),Z3708,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R u1 Z100 1),(R u57 Z2070 57),(R (R Z7004 u47 47) u111 111),(R u1 Z100 1)⟩,⟨(R u108 Z598 108),(R u101 Z2734 101),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1095,Z3353,Z1095,Z1095⟩,⟨Z1712,Z3859,Z1712,Z1712⟩⟩,⟨⟨Z192,(R u108 Z2256 108),(R (R Z7434 u30 30) u94 94),Z192⟩,⟨(R u10 Z682 10),(R Z2827 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1181,Z3445,Z1181,Z1181⟩,⟨Z1822,(R (R Z4885 u8 8) u56 56),Z1822,Z1822⟩⟩,⟨⟨(R Z324 u8 8),Z2381,(R (R Z7673 u47 47) u111 111),(R Z324 u8 8)⟩,⟨Z758,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z758,Z758⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3613,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z1885 37),Z6767,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1971 37),(R (R Z6935 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u116 Z2623 116),(R (R Z7835 u47 47) u111 111),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z971 91),(R (R Z3208 u94 94) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),Z3756,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u10 Z2135 10),(R (R (R (R Z7123 u30 30) u47 47) u94 94) u111 111),(R u65 Z125 65)⟩,⟨(R u108 Z610 108),(R u101 (R u85 Z2742 85) 101),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u18 Z1114 18),Z3375,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1759,Z3875,Z1759,Z1759⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u37 Z2284 37),(R (R Z7448 u47 47) u111 111),(R u37 (R u1 Z212 1) 37)⟩,⟨Z699,Z2853,Z699,Z699⟩,⟨(R u85 Z1188 85),Z3491,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u116 Z1847 116),Z4945,(R u116 Z1847 116),(R u116 Z1847 116)⟩⟩,⟨⟨(R Z350 u69 69),(R u64 (R u40 Z2455 40) 64),(R (R (R (R Z7692 u30 30) u47 47) u94 94) u111 111),(R Z350 u69 69)⟩,⟨Z796,(R u121 Z2979 121),Z796,Z796⟩,⟨(R u27 Z1399 27),Z3635,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z1892 101),Z6787,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z2000 101),Z6943,(R u65 Z33 65)⟩,⟨(R u10 (R Z480 u2 2) 10),(R u116 Z2677 116),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R Z1014 u52 52),(R u64 Z3267 64),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1656 u94 94) u128 128),Z3813,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨Z141,(R u108 Z2154 108),(R (R Z7338 u47 47) u111 111),Z141⟩,⟨Z643,(R (R Z2774 u38 38) u56 56),Z643,Z643⟩,⟨Z1137,Z3382,Z1137,Z1137⟩,⟨Z1765,(R Z4105 u56 56),Z1765,Z1765⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R u101 Z2311 101),Z7459,(R (R Z272 u2 2) u38 38)⟩,⟨(R (R Z723 u74 74) u94 94),(R u116 Z2886 116),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1201,Z3536,Z1201,Z1201⟩,⟨(R u116 Z1854 116),Z5078,(R u116 Z1854 116),(R u116 Z1854 116)⟩⟩,⟨⟨Z382,(R u121 Z2523 121),(R (R Z7720 u30 30) u94 94),Z382⟩,⟨Z825,(R u121 Z3132 121),Z825,Z825⟩,⟨(R u91 Z1426 91),Z3645,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6823,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨Z88,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z6983 u30 30) u94 94),Z88⟩,⟨(R u91 Z557 91),(R u116 Z2698 116),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z3322,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3823,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z2222 u111 111) u123 123),(R (R Z7365 u47 47) u111 111),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z666 u69 69),Z2802,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1169 u21 21),Z3413,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1814,(R Z4761 u8 8),Z1814,Z1814⟩⟩,⟨⟨(R Z298 u69 69),(R Z2351 u38 38),Z7654,(R Z298 u69 69)⟩,⟨Z732,(R (R Z2909 u104 104) u128 128),Z732,Z732⟩,⟨Z1248,Z3551,Z1248,Z1248⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5710,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩⟩,⟨⟨Z390,(R u18 Z2561 18),(R (R Z7754 u47 47) u111 111),Z390⟩,⟨(R u18 Z894 18),(R u121 Z3143 121),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R (R Z1496 u89 89) u94 94),Z3690,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u101 Z1939 101),(R (R Z6833 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11487 ok11487)
