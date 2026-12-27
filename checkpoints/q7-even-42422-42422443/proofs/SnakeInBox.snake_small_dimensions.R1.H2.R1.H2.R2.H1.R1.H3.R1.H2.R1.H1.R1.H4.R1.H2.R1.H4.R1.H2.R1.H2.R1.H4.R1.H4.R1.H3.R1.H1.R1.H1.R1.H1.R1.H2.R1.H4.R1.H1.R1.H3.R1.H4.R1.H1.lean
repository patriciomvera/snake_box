import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s36191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114734785) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 864777999202385950) (lf 2617548835) (lf 2617548835)) (node (lf 103915996946589) (lf 7084360464600666636328) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 78074720927756) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 40134925950983) (lf 3211553) (lf 40134925950983) (lf 40134925950983)) (node (lf 828755251310133384) (lf 1026916381881040942) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 1117024664419237990) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 8117414147233648443406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474180087848) (lf 131955758227542) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 46734814781461) (lf 10335739930) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974511) (lf 11006410788) (lf 1974511) (lf 1974511))) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 8264852999531353325596) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 15838576691) (lf 139103322218709) (lf 139103322218709)) (lf 16712114409))) (node (node (node (lf 1138823) (lf 1144050660901912768) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 878300894658461736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 7822203208151649861676) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004452) (lf 8559982881516640485388) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1155085) (lf 3178801) (lf 1155085) (lf 1155085)) (node (lf 4094009381) (lf 1116999922052169780) (lf 4094009381) (lf 4094009381)) (node (lf 876611) (lf 999873892053663752) (lf 876611) (lf 876611)) (node (lf 16846266603) (lf 8781641049076476379150) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 93089501971846011145191444) (lf 131956831969382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232641470535) (lf 1071946878650048548) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 8117459208518689669180) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230805) (lf 954846693215076376) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 1080958479038251036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 6051171642093026263048) (lf 69825364451359) (lf 69825364451359)) (lf 16846250171))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 878300894926897196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532537) (lf 8265105209906579554348) (lf 532537) (lf 532537)) (node (lf 131407143297191) (lf 120955675049996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745353871) (lf 3391803) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884133) (lf 954870336271843392) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 16577036300) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416036) (lf 108861583835156) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1677893641) (lf 3309933) (lf 1677893641) (lf 1677893641)) (node (lf 466967) (lf 7822122132363240767512) (lf 466967) (lf 466967)) (node (lf 6376104027) (lf 135802974158916) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 15972810820) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375596059) (lf 878296495806578716) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860077) (lf 1080987066340999196) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 8191047997842755108872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139105067049149))) (node (node (node (lf 1543626759) (lf 3195157) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 131952939196460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 1080980471284400186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 6936669404126758780942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 7449468943) (lf 131954818244680) (lf 7449468943) (lf 7449468943)) (node (lf 1974473) (lf 738671706172063764) (lf 1974473) (lf 1974473)) (node (lf 140203907735727) (lf 10335322138) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404369013426501156891) (lf 3408249) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023591) (lf 7379481339386699038744) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 1044943977214443590) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8707908146763358076998) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 1026906486276390940) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557187765) (lf 8265006123018195828766) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 108860778528776) (lf 15369789603) (lf 15369789603)) (lf 17114816751)))) (node (node (node (node (lf 155655) (lf 16980582593) (lf 155655) (lf 155655)) (node (lf 811043) (lf 963877533244899358) (lf 811043) (lf 811043)) (node (lf 7084401006900703232156) (lf 1080969474959999016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076773038304280612) (lf 666609715228344332) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9740205152082650513412) (lf 3227941) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962452104) (lf 1116999921649516590) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 666607515064238088) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052578913616040) (lf 9530015758) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108525703317) (lf 3539287) (lf 117108525703317) (lf 117108525703317)) (node (lf 167130062749736) (lf 1026943873429831776) (lf 167130062749736) (lf 167130062749736)) (node (lf 64327135043605) (lf 1071941381091909658) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974505) (lf 1071946878650187812) (lf 1974505) (lf 1974505))) (node (node (lf 51131384569883) (lf 94567328669740) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 1044956071842349148) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8523849851))) (node (node (node (lf 1204363) (lf 3195139) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 954870334661230632) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 8707601870102859120652) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1206988891270258692) (lf 3326257) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315365933) (lf 900827140340645946) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 1062924286836965384) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 8117261028144852451348) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3457381) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025196665124454420) (lf 136355549110392) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248573974) (lf 1112497972228702268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 129754989428796) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 1026904287253135384) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 7822203199355556839452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186910) (lf 8117206978352254140424) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 68727732019293))) (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 864785695783780396) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 8412580084404233699374) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 130851279847436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171597) (lf 3277117) (lf 1171597) (lf 1171597)) (node (lf 129754989961380) (lf 1026926277485690944) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695943) (lf 1071955127001006092) (lf 1695943) (lf 1695943)) (node (lf 1135039063399366828) (lf 127553281785876) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515699) (lf 6346391613663047041048) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 2023492) (lf 6376087635) (lf 6376087635)) (node (lf 8389566517) (lf 1044957166320730180) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375596047) (lf 878300893853155356) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311925) (lf 9298275991627431346204) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 90169080578056) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980484317))) (node (node (node (lf 9597689991) (lf 3326229) (lf 9597689991) (lf 9597689991)) (node (lf 7046766629) (lf 1135001673426501676) (lf 7046766629) (lf 7046766629)) (node (lf 56630151028807) (lf 1080987068756918336) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659625) (lf 8559982882616152113166) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 1144024269602144328) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9932529684) (lf 5839167571) (lf 5839167571)) (node (lf 140203773255855) (lf 1071941381092048922) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 8265006119719660945432) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 1071965574978715718) (lf 68725718605909) (lf 68725718605909)) (node (lf 1040503) (lf 129757136912476) (lf 1040503) (lf 1040503))) (node (node (lf 4362330137) (lf 1116999920441557020) (lf 4362330137) (lf 4362330137)) (node (lf 103916399665325) (lf 1080987066475216926) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 127552476479496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17114718399)))) (node (node (node (node (lf 548883) (lf 16712081633) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1026927928028200990) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 1080987067146305576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681061) (lf 8559955859918876213260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11342651529) (lf 3408169) (lf 11342651529) (lf 11342651529)) (node (lf 1342130966965370924) (lf 900827139937992756) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15638012103) (lf 846751500763291656) (lf 15638012103) (lf 15638012103)) (node (lf 8255283307) (lf 108861181181966) (lf 8255283307) (lf 8255283307))) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 134705007206549) (lf 135800692441124) (lf 134705007206549) (lf 134705007206549)) (node (lf 974931) (lf 127554355527716) (lf 974931) (lf 974931))) (node (node (lf 4093878285) (lf 774702708119928856) (lf 4093878285) (lf 4093878285)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 1112518865902731368) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523833403))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 1026927928699289640) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 1080966176693501996) (lf 17114325179) (lf 17114325179)) (node (lf 108203214755541699262988326) (lf 8560136003903971360780) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1171471) (lf 3506485) (lf 1171471) (lf 1171471)) (node (lf 7315234853) (lf 1026922978950807610) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 806234502648332300) (lf 1925315) (lf 1925315)) (node (lf 1639370194860933164) (lf 846758098370002964) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429642899) (lf 3457383) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 1135043458626453624) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 16577429564) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 13288128580) (lf 2056371) (lf 2056371))) (node (node (lf 846763051944411276) (lf 1116999920173121560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026805) (lf 9297969746852769595420) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 5682263782215928414216) (lf 140202833862871) (lf 140202833862871)) (lf 14020088513050675347516))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 954870334929666092) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 1080987067548958766) (lf 811075) (lf 811075)) (node (lf 57731273498665) (lf 8560289126291302236172) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 1116999922857476160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972615) (lf 891811142040076302) (lf 14966972615) (lf 14966972615)) (node (lf 61029808201775) (lf 8707854076080038838292) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 101165338640520) (lf 3359091) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023609) (lf 1080950782188306456) (lf 2023609) (lf 2023609)) (node (lf 8255135771) (lf 129754385449028) (lf 8255135771) (lf 8255135771)) (node (lf 16980582645) (lf 1071986461069115460) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810925) (lf 7822194193255813709854) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 8781388844198808289288) (lf 15101321437) (lf 15101321437)) (lf 139104664395965))) (node (node (node (lf 10134610055) (lf 3490073) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 878300895061114926) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 98531217785703672605851654) (lf 1080990367828721736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 90169483231246) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 130853629116558) (lf 131955624009812) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916691) (lf 990873288056397844) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 122056126218266) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618171440365453450) (lf 3375485) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 1080987066072563736) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 16577691740) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 130856782774366) (lf 2089207) (lf 2089207))) (node (node (lf 6509797401) (lf 878294296917508126) (lf 6509797401) (lf 6509797401)) (node (lf 139100906021037) (lf 8264916056523206393896) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520133) (lf 8707854069482969071624) (lf 59930162520133) (lf 59930162520133)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138821) (lf 1144052860462170336) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1135014319085289502) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 1117024660258488360) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 693631312992616460) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 368677) (lf 1026919680415924276) (lf 368677) (lf 368677)) (node (lf 127556839325832) (lf 9127780360) (lf 127556839325832) (lf 127556839325832)) (node (lf 876643) (lf 127552879132686) (lf 876643) (lf 876643))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 131956697751652) (lf 1466531) (lf 1466531)) (node (lf 134154714497172) (lf 16577232932) (lf 134154714497172) (lf 134154714497172)) (node (lf 679987) (lf 990895278289092668) (lf 679987) (lf 679987))) (node (node (lf 51131384569877) (lf 837753102903230488) (lf 51131384569877) (lf 51131384569877)) (node (lf 8254890043) (lf 7084324429206577840156) (lf 8254890043) (lf 8254890043)) (node (lf 69825498701911) (lf 1112519965682810988) (lf 69825498701911) (lf 69825498701911)) (lf 16980599003))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 1135014319756378152) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588751483038) (lf 1080969475228434476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777095) (lf 108861046964236) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1216014783430770703) (lf 3424567) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 59927477723173) (lf 1116999922454822970) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398139018) (lf 1112497969007476748) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 139104396091627) (lf 9932668948) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 6641530511643681980440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 1044938479656304700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 14764703812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651824268) (lf 756690508633669660) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 33539064504365) (lf 8265006121918684200988) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 8707529810309797806088) (lf 140202699612375) (lf 140202699612375)) (lf 16980599021))) (node (node (node (lf 1006706695) (lf 3293455) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 1008913530458210348) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 9371981916323250487348) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 81373390077966) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3260741) (lf 1812127763) (lf 1812127763)) (node (lf 385039) (lf 963880284506996808) (lf 385039) (lf 385039)) (node (lf 14966972559) (lf 1044933529370951694) (lf 14966972559) (lf 14966972559)) (node (lf 110621361574202983892762670) (lf 846761396904886298) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564839) (lf 7822194189957278826520) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 13288128563) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 129755660517446) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 954870333855924252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 95509714830349899919687724) (lf 1080958479172468766) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6913040483) (lf 9127362568) (lf 6913040483) (lf 6913040483)) (lf 14093884496544902529118))) (node (node (node (lf 13356032135) (lf 3277083) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 954870335063883822) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 1080987070233313366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 8781388847497343172622) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980732527781374738436) (lf 3277139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154485289) (lf 1144030866671910996) (lf 3154485289) (lf 3154485289)) (node (lf 8043744303020015894674) (lf 738675004706947098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 8560280126788628873242) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946378253) (lf 3473789) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 6420178592157042720796) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 15570108467) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1693419988264583272) (lf 8707908158857985982556) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1297089471254331416) (lf 878297595452440606) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 139101174472885) (lf 8264925063722461151272) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971973) (lf 8781695088973470040072) (lf 59930430971973) (lf 59930430971973)) (lf 17114833089))))) (node (node (node (node (node (lf 155653) (lf 17114603713) (lf 155653) (lf 155653)) (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 1080962877890134056) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918501) (lf 5682263784414951669772) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962468516) (lf 1026927929101942830) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 135802302988339) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 8560136005003482988558) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 167128854790184) (lf 1135024766928781398) (lf 167128854790184) (lf 167128854790184)) (node (lf 64327672045637) (lf 16577151002) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175177961) (lf 990882084149559332) (lf 16175177961) (lf 16175177961))) (node (node (lf 51129237069845) (lf 3441023) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 1080950782456741916) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 15839158380) (lf 123709890928797) (lf 123709890928797)) (lf 16712016057))) (node (node (node (lf 1204359) (lf 1135043461647171776) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 878304193193394216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 8264925065921484406828) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260004) (lf 90169349013516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 147336437276676) (lf 3211569) (lf 147336437276676) (lf 147336437276676)) (node (lf 3020201997) (lf 1135014320561684532) (lf 3020201997) (lf 3020201997)) (node (lf 876635) (lf 1044933528968298504) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 8560289127390813863950) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 1117019164512288870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 1071955128611618852) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 120958896275516) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186381) (lf 954870333587488792) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 9297933718055750565916) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 6936615357632695353352) (lf 69825364418591) (lf 69825364418591)) (lf 16846119099))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 837764098019508268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 9371909854331165917228) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266394310) (lf 122055186694156) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13892837519) (lf 3440955) (lf 13892837519) (lf 13892837519)) (node (lf 130303739076749) (lf 963877535526600768) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1044933529236733964) (lf 7449862223) (lf 7449862223)) (node (lf 1080994218402152620) (lf 8117459186528457113620) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3825410057) (lf 3342701) (lf 3825410057) (lf 3825410057)) (node (lf 319511) (lf 8264843990133075312664) (lf 319511) (lf 319511)) (node (lf 6241869907) (lf 557107) (lf 6241869907) (lf 6241869907)) (node (lf 8121131061) (lf 1044956066809086020) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080563215) (lf 783712106397941788) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860061) (lf 1080989265364287516) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 8707556831907562078216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980549869))) (node (node (node (lf 2617368583) (lf 3227925) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 131954482970668) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 1080973874617188416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404901) (lf 84671925010446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (node (lf 3154436111) (lf 131954818703432) (lf 3154436111) (lf 3154436111)) (node (lf 1974497) (lf 81368424275988) (lf 1974497) (lf 1974497)) (node (lf 131407411994799) (lf 990876586591420442) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404369013426366930962) (lf 3424633) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023575) (lf 7822203197156533583896) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 1112516664597741638) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 8781695123058330501190) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080612377) (lf 1026927927893983260) (lf 2080612377) (lf 2080612377)) (node (lf 106115557187757) (lf 1080969474288910366) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 8781541966586139164680) (lf 15772475619) (lf 15772475619)) (lf 17114816735)))) (node (node (node (node (lf 286727) (lf 16980517089) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1008893187278503966) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 1080973873006575656) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678058756990325784612) (lf 7305577262904345001996) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9740205152083657170950) (lf 3260709) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3959808045) (lf 1135014320159031342) (lf 3959808045) (lf 3959808045)) (node (lf 1477237857281687620) (lf 693629112828510216) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1925227) (lf 990869989521653774) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 1035951072684589152) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 846766893926080548) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974965) (lf 108862657576996) (lf 974965) (lf 974965))) (node (node (lf 1946329101) (lf 702645114081869848) (lf 1946329101) (lf 1946329101)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 1071977664975962163) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8389615723))) (node (node (node (lf 1335435) (lf 3227907) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 963877533915988008) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 846753700323491852) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10537246853) (lf 3375413) (lf 10537246853) (lf 10537246853)) (node (lf 7315234829) (lf 954870335869190202) (lf 7315234829) (lf 7315234829)) (node (lf 1925327) (lf 1071955126732570632) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 738671707312914452) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268893319) (lf 3359079) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 136355549569144) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 12616958003) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 130854501072956) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 1026927927625547800) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126003273486450842) (lf 8412499009715336232988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664121374) (lf 8190993954647226564616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68727329366109))) (node (node (node (lf 10000343173) (lf 3260685) (lf 10000343173) (lf 10000343173)) (node (lf 2751782919) (lf 878307491996762156) (lf 2751782919) (lf 2751782919)) (node (lf 565315) (lf 1080969475362652206) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8560280119092047478796) (lf 1908841) (lf 1908841))) (node (node (lf 1171593) (lf 3309885) (lf 1171593) (lf 1171593)) (node (lf 129753983254668) (lf 1026927930309902400) (lf 129753983254668) (lf 129753983254668)) (node (lf 1827023) (lf 806234502782550030) (lf 1827023) (lf 1827023)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 3309935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 7084261376612771282968) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 135804584968260) (lf 8255168603) (lf 8255168603)) (node (lf 7852564565) (lf 1062971565098647620) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 837755301926486044) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 6346436652957855711262) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 8117306057544056471560) (lf 1843297) (lf 1843297)) (lf 16980484285))) (node (node (node (lf 10134560903) (lf 3227927) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1135014320024813612) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404841) (lf 8781343811501069385742) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 1008922877850550356) (lf 131404458745999) (lf 131404458745999)) (node (lf 102157552558725185994768402) (lf 12013699092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762366017742) (lf 108861986488346) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 3539321) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 1080969473886257176) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 14764703795) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 130856648556636) (lf 974951) (lf 974951))) (node (node (lf 6509813785) (lf 1134992877333479452) (lf 6509813785) (lf 6509813785)) (node (lf 103916399665309) (lf 1144046257351671838) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (lf 17114587327)))) (node (node (node (node (lf 548899) (lf 16712081601) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 131951999672350) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 8707529812508821061644) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 13490135177) (lf 3457321) (lf 13490135177) (lf 13490135177)) (node (lf 1342130966965354530) (lf 954862086377865268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490512009) (lf 98415418048520) (lf 13490512009) (lf 13490512009)) (node (lf 893035) (lf 8560181040999756775438) (lf 893035) (lf 893035))) (node (node (lf 7822122132367603810436) (lf 3293533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417811) (lf 1144037463741677664) (lf 417811) (lf 417811)) (node (lf 134155184283858) (lf 11006271524) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007715) (lf 129753378816036) (lf 1007715) (lf 1007715))) (node (node (lf 6241361933) (lf 878296495538143256) (lf 6241361933) (lf 6241361933)) (node (lf 4228358203) (lf 6420241642551826022428) (lf 4228358203) (lf 4228358203)) (node (lf 1826911) (lf 1071984262045827123) (lf 1826911) (lf 1826911)) (lf 8255266875))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 1035935127954047016) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563297027211302) (lf 9395798028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1215997190170861574) (lf 3522869) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094009357) (lf 1026927929907249210) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 846775145632071692) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517228) (lf 103364025614356) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10671546503) (lf 3506535) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 990895278289027123) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 990900775847247940) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 1135014318682636312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738222026797) (lf 7084387479601361141788) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162911) (lf 81372987424776) (lf 123710025162911) (lf 123710025162911)) (lf 14020088513050675216444))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (node (lf 11745435815) (lf 963864887586111532) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 8707908114877520871436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 9529876494) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538450182190) (lf 738675005847797786) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 101165338624136) (lf 3391859) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 6346436649659320827928) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 135805524607044) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 120959567364166) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592731) (lf 900805696709787676) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810909) (lf 7895981169550786134046) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321437) (lf 7305757404690416893960) (lf 15101321437) (lf 15101321437)) (lf 139104127525053))) (node (node (node (lf 11208351879) (lf 3162395) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 878307492130979886) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 1117024662405972040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 8117306060842591354894) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 130854635823246) (lf 1117009268907638868) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698602707) (lf 1044916484390150164) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 127553684439066) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 1135039057694261272) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 14898937907) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 129757942218856) (lf 2023655) (lf 2023655))) (node (node (lf 6510092317) (lf 774706006654812190) (lf 6510092317) (lf 6510092317)) (node (lf 139100906021021) (lf 8412490009113151242280) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520101) (lf 8560289124092278980616) (lf 59930162520101) (lf 59930162520101)) (lf 17114833145)))) (node (node (node (node (lf 1204357) (lf 1144052860462170304) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1144021518340046878) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 6862972516317008347180) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611234) (lf 7305604284502109274124) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1155211) (lf 3260715) (lf 1155211) (lf 1155211)) (node (lf 499757) (lf 1026927929504596020) (lf 499757) (lf 499757)) (node (lf 745551) (lf 16577003528) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 129751902421006) (lf 1007723) (lf 1007723))) (node (node (lf 7822230220957885309060) (lf 3277151) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 1117018065000661092) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364884) (lf 990882084149420068) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 1044938474622844988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569869) (lf 878304192119652376) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341787) (lf 7379472334386467536924) (lf 4228341787) (lf 4228341787)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (lf 16980598971))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1144021519011135528) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 8117459182130410602508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961593105864873598982) (lf 3473719) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59926403915789) (lf 1135014320964337722) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 9395658764) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 990873288056537108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 6862891440528599253016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 1071960072789655603) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 14898937924) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 878294296783290396) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 1080969474154692636) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 8781316786604770230280) (lf 122610245099679) (lf 122610245099679)) (lf 16980599005))) (node (node (node (lf 1543577607) (lf 3326223) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 1026915282369413164) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910847266882) (lf 1117024661063794740) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66527500738601) (lf 8117234003248553295886) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570256915) (lf 3293509) (lf 5570256915) (lf 5570256915)) (node (lf 909359) (lf 1008916280780783688) (lf 909359) (lf 909359)) (node (lf 16040714383) (lf 1112516660839645198) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090855) (lf 103364428267546) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 32437673615379) (lf 3539315) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564823) (lf 8264916047727113371672) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 13289021510) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 130855172161606) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 963877533110681628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 95509714830349899919622172) (lf 9297933719155262193694) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7181475939) (lf 990866690986770440) (lf 7181475939) (lf 7181475939)) (lf 14093884496544902529086))) (node (node (node (lf 7305658333200028598407) (lf 3293467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 963877534318641198) (lf 128105521160357) (lf 128105521160357)) (node (lf 7896134315035445444742) (lf 1144046261780856928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474212521) (lf 846754799835119630) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371656237074) (lf 3391829) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362461229) (lf 1008923977362178134) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 846761396367941658) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 8707908122574102265882) (lf 16175194349) (lf 16175194349))) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (node (lf 12953526453) (lf 6641539521041959993372) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 15570722920) (lf 123709890978005) (lf 123709890978005)) (node (lf 1693419988264583224) (lf 8781713149551467921500) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1297089473536049180) (lf 878300893987373086) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 106115557073053) (lf 8412499016312405999656) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971941) (lf 8781713103371979554824) (lf 59930430971941) (lf 59930430971941)) (lf 17114800369))))) (node (node (node (node (node (lf 286725) (lf 16980582641) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 900827138461597726) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971869) (lf 7084387486198430908456) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 6051198665889813790732) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740061028098481635332) (lf 3326241) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044928033423917192) (lf 131954482987054) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 806221308240166920) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 8781496933888400261134) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86321931657349) (lf 3473751) (lf 86321931657349) (lf 86321931657349)) (node (lf 167130062766124) (lf 1144031966183538774) (lf 167130062766124) (lf 167130062766124)) (node (lf 51132995510293) (lf 990876586591281178) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177961) (lf 999889283538518052) (lf 16175177961) (lf 16175177961))) (node (node (lf 33537051025421) (lf 3473791) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 9150296715071022415900) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 15972884590) (lf 139103322218653) (lf 139103322218653)) (lf 1121531563521933496))) (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 878307491728326696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 8486285994806401679404) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611172) (lf 8117306059743079727116) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 147337511018500) (lf 3244337) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315234853) (lf 864793392365174842) (lf 7315234853) (lf 7315234853)) (node (lf 1486246157188972610) (lf 1112516660436992008) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 693635711039127572) (lf 16846282987) (lf 16846282987))) (node (node (lf 84023517438318590189256710) (lf 3375461) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 1135033563021803622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 103366106054716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 122058407919676) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230797) (lf 1008889888743620632) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 9371720694350722990108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 639585918440816648) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9372081034554964132026))) (node (node (node (lf 2483200005) (lf 3178765) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 837764093187670060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 9371954890327439704108) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266394278) (lf 127552744914956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574514024582) (lf 3178813) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 1008911878976176192) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 1112516660705427468) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399415980) (lf 120956211920916) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10330428896601853558792) (lf 3162479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 974871) (lf 1080949682676662296) (lf 974871) (lf 974871)) (node (lf 8255152219) (lf 1466436) (lf 8255152219) (lf 8255152219)) (node (lf 8389566565) (lf 1062970465587003460) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375596055) (lf 878297595318222876) (lf 6375596055) (lf 6375596055)) (node (lf 35738221977645) (lf 1117024659453181980) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 8781343808202534502408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980549853))) (node (node (node (lf 4764852231) (lf 3277077) (lf 4764852231) (lf 4764852231)) (node (lf 2751782921) (lf 1116987274916986924) (lf 2751782921) (lf 2751782921)) (node (lf 1630279) (lf 1080980471687053376) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 8117261024846317568014) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 4228243471) (lf 1117002671837872200) (lf 4228243471) (lf 4228243471)) (node (lf 131956429406408) (lf 98416223354900) (lf 131956429406408) (lf 131956429406408)) (node (lf 140203773485231) (lf 1044919782925172762) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9076653869361316282518) (lf 1080959578281459736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 1062958375723958342) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 122060555403356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4362330141) (lf 1035935127148740636) (lf 4362330141) (lf 4362330141)) (node (lf 106115557187741) (lf 1080973872335487006) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331)) (lf 17114816703)))) (node (node (node (node (lf 548871) (lf 16980517057) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 1008913529518686238) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 8265096200508301541416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132963) (lf 81373255860236) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9740205152083657170948) (lf 3309861) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342104577880981538) (lf 878304193998700596) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1477237857281687560) (lf 738665109102297096) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976939) (lf 1044913185855406094) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3195229) (lf 99516339626117) (lf 99516339626117)) (node (lf 434227) (lf 131956429316192) (lf 434227) (lf 434227)) (node (lf 12544308434414017740820) (lf 846775147242684452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007733) (lf 120957285662756) (lf 1007733) (lf 1007733))) (node (node (lf 4093878293) (lf 878287699444989976) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 1112516666208354398) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8389615707))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 1008913530189774888) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 103363488743436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611119757) (lf 3391797) (lf 11611119757) (lf 11611119757)) (node (lf 4094009381) (lf 963877535123947578) (lf 4094009381) (lf 4094009381)) (node (lf 1695883) (lf 806222408020246540) (lf 1695883) (lf 1695883)) (node (lf 68726792429613) (lf 90169885884436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429659287) (lf 3408231) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 138554572824700) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 12617932860) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 8560280145480326545468) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 131951596429336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195735) (lf 8559928836122088685576) (lf 123710025195735) (lf 123710025195735)) (lf 68726792364093))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 900827139401121836) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1080973873409228846) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 8707854071681992327180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155209) (lf 3326269) (lf 1155209) (lf 1155209)) (node (lf 129754989961356) (lf 1035935129564659776) (lf 129754989961356) (lf 129754989961356)) (node (lf 1958095) (lf 846775145766289422) (lf 1958095) (lf 1958095)) (node (lf 69826438324271) (lf 130851816718356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84122707067016) (lf 3342703) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515687) (lf 7822131139562495524888) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 127555362160708) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 1062977062656868420) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 878304192388087836) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 6420241643651337650206) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 8191093033839028895752) (lf 6510338141) (lf 6510338141)) (lf 16980353213))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 3825541129) (lf 1144008872681259052) (lf 3825541129) (lf 3825541129)) (node (lf 56629748359175) (lf 1144046259633373248) (lf 56629748359175) (lf 56629748359175)) (node (lf 136904835915977) (lf 6936714440123032567822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (node (lf 104465350049934) (lf 1026937276360065108) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150867) (lf 9933086740) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 8117459189826991996954) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 3187075) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 8265096191712208519192) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 14765416540) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 127558247841886) (lf 974935) (lf 974935))) (node (node (lf 6510092319) (lf 1135014318951071772) (lf 6510092319) (lf 6510092319)) (node (lf 139100906021045) (lf 6420241649148895789096) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430972003) (lf 130851011411976) (lf 59930430972003) (lf 59930430972003)) (lf 140204578824415)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711950529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 131954482855966) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 1080989266169593896) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 6051225687487578062860) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13490266249) (lf 3162411) (lf 13490266249) (lf 13490266249)) (node (lf 1342130966965370914) (lf 954870335466537012) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128106595147913) (lf 891811141637423112) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255299691) (lf 120955809267726) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957885309074) (lf 3342685) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482931) (lf 1035953271707844708) (lf 1482931) (lf 1482931)) (node (lf 120960574963860) (lf 12013830180) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007699) (lf 130852890460196) (lf 1007699) (lf 1007699))) (node (node (lf 6241624093) (lf 878297595049787416) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 6641602571436743295004) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 1071984266676387944) (lf 69825498701915) (lf 69825498701915)) (lf 17114833147))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130181) (lf 131954482937896) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 990868890010025996) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1216014782356905990) (lf 3359031) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315365933) (lf 1035935129162006586) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 98415686483980) (lf 1794187) (lf 1794187)) (node (lf 13429788191944845590572) (lf 8117414150532183326740) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429708439) (lf 3539303) (lf 14429708439) (lf 14429708439)) (node (lf 134702859460757) (lf 6346382606463792283672) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951430) (lf 999902477677985843) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 1044943972181000260) (lf 1859763) (lf 1859763))) (node (node (lf 990895282651873428) (lf 711654512359882780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025097375) (lf 8191020976244990836744) (lf 123710025097375) (lf 123710025097375)) (lf 14020088513050138345532))) (node (node (node (lf 738671712145571973) (lf 3244303) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11342766215) (lf 963877534184423468) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 8412580087702768582708) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 5682263785514463297550) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 385063) (lf 1144021520621748288) (lf 385063) (lf 385063)) (node (lf 13893165199) (lf 12013649934) (lf 13893165199) (lf 13893165199)) (node (lf 13503516619794991923246) (lf 90170288537626) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 6420241640352802766872) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 130853897093188) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 122059079008326) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570745373) (lf 8264916051025648255006) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 103363220307976) (lf 1843423) (lf 1843423)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3195163) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 900815592314437678) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 1080987070099095636) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 8191093037137563779086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3293515) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 1135023663659057236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1044933529773604884) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 129752707727386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 6198817663272125448220) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 14899634270) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 130857453863016) (lf 2023639) (lf 2023639))) (node (node (lf 6510092313) (lf 878296495940796446) (lf 6510092313) (lf 6510092313)) (node (lf 106115557138605) (lf 1080958479843557416) (lf 106115557138605) (lf 106115557138605)) (node (lf 55531981545509) (lf 8707863076682223829000) (lf 55531981545509) (lf 55531981545509)) (lf 17114833137)))) (node (node (node (node (lf 1335429) (lf 1144052860462039232) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 774711504212951080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 7084333445201925619756) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 84671790792716) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171595) (lf 3309867) (lf 1171595) (lf 1171595)) (node (lf 368653) (lf 1035935128759353396) (lf 368653) (lf 368653)) (node (lf 876623) (lf 990866690986631176) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3318163) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 1135032463510175844) (lf 1482805) (lf 1482805)) (node (lf 134155184283796) (lf 999889283538378788) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023669) (lf 1071960072789721148) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 864774700667502616) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624193450011) (lf 7895981168451274506268) (lf 67624193450011) (lf 67624193450011)) (node (lf 69825498701855) (lf 8559919828922833928200) (lf 69825498701855) (lf 69825498701855)) (lf 17114816747))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 878297596391964716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532543) (lf 9298023798844391161900) (lf 532543) (lf 532543)) (node (lf 128108608413863) (lf 8560181039900245147660) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671480967) (lf 3522871) (lf 10671480967) (lf 10671480967)) (node (lf 59927477723149) (lf 1144021520219095098) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 12013633548) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 1044916484390289428) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910037) (lf 3244397) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 7084252369413516525592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 108863664209988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 15570108484) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080595991) (lf 774704907143184412) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 1080973872201269276) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 84671522357256) (lf 140202699612319) (lf 140202699612319)) (lf 16980598973))) (node (node (node (lf 2617319431) (lf 3391763) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 1026927928967725100) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 9372062981116543303732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139051561) (lf 8781316789903305113614) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 1026930679290298440) (lf 7449468967) (lf 7449468967)) (node (lf 1974479) (lf 1062947927880466446) (lf 1974479) (lf 1974479)) (node (lf 140203907735783) (lf 8117414153830718210074) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023615) (lf 1080958478769815576) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 16577511494) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 8707854103567829532742) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 1008892087766876188) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714816837451367415836) (lf 9371720695450234617886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778806307) (lf 1044909887320522760) (lf 6778806307) (lf 6778806307)) (lf 14093884496544902398014))) (node (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1008901983371526190) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 1080990369707769956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 7305757407988951777294) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980840616371454885892) (lf 3490133) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362461225) (lf 1026938375871692886) (lf 4362461225) (lf 4362461225)) (node (lf 51132995625029) (lf 10335182874) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194345) (lf 846766894463025188) (lf 16175194345) (lf 16175194345))) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (node (lf 12416622761) (lf 6862900449926877265948) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 15570231400) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872496543863466164280) (lf 8707908159957497610334) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089473536032792) (lf 837756401438113822) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139101174472877) (lf 8486285992607378423848) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328477483077) (lf 6051171644292049518604) (lf 64328477483077) (lf 64328477483077)) (lf 17114800353))))) (node (node (node (node (node (lf 548869) (lf 16980582625) (lf 548869) (lf 548869)) (node (lf 319523) (lf 954870333990141982) (lf 319523) (lf 319523)) (node (lf 139100905906333) (lf 8265006128515753967656) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328208785445) (lf 6936642381429482881036) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9740205143286557491204) (lf 3195173) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 1116988374428614702) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 806222407751811080) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579047833768) (lf 891790796243107854) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 99516339658901) (lf 3490135) (lf 99516339658901) (lf 99516339658901)) (node (lf 167130062766120) (lf 1026943869671735392) (lf 167130062766120) (lf 167130062766120)) (node (lf 64327672045589) (lf 1044919782925033498) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974509) (lf 1062939679261229092) (lf 1974509) (lf 1974509))) (node (node (lf 51129237069837) (lf 3506559) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 1044956066809086003) (lf 139103053717661) (lf 139103053717661)) (lf 2056315))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 900827139132686376) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 1080959579623637036) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455))) (node (node (lf 147337511141389) (lf 3309873) (lf 147337511141389) (lf 147337511141389)) (node (lf 4094009357) (lf 878307492936286266) (lf 4094009357) (lf 4094009357)) (node (lf 1695939) (lf 1062947927477813256) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 84672327663636) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (node (lf 93091568007182266614972436) (lf 1144040762276560998) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 891816085010481203) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 127555966140476) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730843) (lf 1008913529116033048) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 7084333436405832597532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 78074452492296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2072701))) (node (node (node (lf 4630683653) (lf 3195149) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855876) (lf 878304193461829676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624304824) (lf 8265006131814288850990) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076843046387410583718) (lf 129751768203276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722761) (lf 3195197) (lf 9597722761) (lf 9597722761)) (node (lf 103365704188044) (lf 1008913531800387648) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731087) (lf 1062947927746248716) (lf 7449731087) (lf 7449731087)) (node (lf 1135037413930598572) (lf 122055723565076) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3211631) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 9371648634557661675544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 974916) (lf 6241869851) (lf 6241869851)) (node (lf 8389566549) (lf 1071977664975962180) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228112399) (lf 810733704162213916) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977629) (lf 1144046257217454108) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 738665110243147784) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980549821))) (node (node (node (lf 4764917767) (lf 3293461) (lf 4764917767) (lf 4764917767)) (node (lf 2751766537) (lf 1116999921515298860) (lf 2751766537) (lf 2751766537)) (node (lf 47834058006599) (lf 1080981571198697536) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608659657) (lf 8191048001141289992206) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161240211) (lf 3375433) (lf 14161240211) (lf 14161240211)) (node (lf 7449468943) (lf 1135017070347386952) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 135799618699284) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 1062934181703090202) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 7822284261949826400280) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1112518863621029958) (lf 68725987057755) (lf 68725987057755)) (node (lf 991351) (lf 127558113624156) (lf 991351) (lf 991351))) (node (node (lf 6509813789) (lf 131954482839580) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472891) (lf 1080981568916996126) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772442787) (lf 122054918258696) (lf 15772442787) (lf 15772442787)) (lf 17114718431)))) (node (node (node (node (lf 286739) (lf 16980385985) (lf 286739) (lf 286739)) (node (lf 1017911383462019235) (lf 1026907585788018718) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 9298113868637915480104) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474425509) (lf 8117234002149041668108) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11342520455) (lf 3326245) (lf 11342520455) (lf 11342520455)) (node (lf 1342130966160048162) (lf 878307492533633076) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1477237857281671176) (lf 806234502379896840) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742819) (lf 1071934784022282254) (lf 7315742819) (lf 7315742819))) (node (node (lf 117110136348821) (lf 3244381) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 1117015865977405536) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 98417297096740) (lf 121510330785941) (lf 121510330785941)) (node (lf 958515) (lf 122056797306916) (lf 958515) (lf 958515))) (node (node (lf 6241361941) (lf 711652313336627224) (lf 6241361941) (lf 6241361941)) (node (lf 9150449853405299277976) (lf 1080956280014962716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 1062977067421630568) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8389615675))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 1026913083346157608) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 8117414146134136815628) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774704907278172292) (lf 3424565) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3020201997) (lf 1008913531397734458) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 1112470481216372748) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517284) (lf 8117306064141126238228) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671546515) (lf 3424615) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025301) (lf 139654084452478) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 12617441340) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 8707908141265799938108) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 131954482806808) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 1080962877084827676) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 8781289765007005958152) (lf 123710025195679) (lf 123710025195679)) (lf 14020088513050675347548))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 954857688331354156) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 1080980470479093806) (lf 680003) (lf 680003)) (node (lf 57731273498697) (lf 8781641047976964751372) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9530605704) (lf 3350935) (lf 9530605704) (lf 9530605704)) (node (lf 1062952877763625100) (lf 131954483134528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695887) (lf 98415820701710) (lf 1695887) (lf 1695887)) (node (lf 69826438291503) (lf 8560280123490093989908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165338640532) (lf 3482023) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515671) (lf 8264852997332330070040) (lf 1515671) (lf 1515671)) (node (lf 6107586587) (lf 135805256138820) (lf 6107586587) (lf 6107586587)) (node (lf 7852433461) (lf 1071984262045827140) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 864776899690758172) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 7084324430306089467934) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556818524) (lf 8707601867903835865096) (lf 193520556818524) (lf 193520556818524)) (lf 139104664527069))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 1144021519279570988) (lf 7046766601) (lf 7046766601)) (node (lf 98530627489893313900199942) (lf 1080989268317077576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 738668408778031118) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 130854635823270) (lf 1035944475614822484) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698586323) (lf 16577101844) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 120956614574106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 3219847) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 1080980469002698776) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 14764925020) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 129757271130206) (lf 2040055) (lf 2040055))) (node (node (lf 4362313753) (lf 1144021518205829148) (lf 4362313753) (lf 4362313753)) (node (lf 103916399599773) (lf 7084324435803647606824) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731139264581) (lf 8560280116893024223240) (lf 57731139264581) (lf 57731139264581)) (lf 140203773386943)))) (node (node (node (node (lf 1106053) (lf 16175079617) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 1116999920575774750) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 1080990365681238056) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644005) (lf 6936669403027247153164) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1008913530995081268) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 12013600776) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 122055320911886) (lf 909419) (lf 909419))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 131956697292900) (lf 1532083) (lf 1532083)) (node (lf 1098999269653364884) (lf 11006828580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811091) (lf 12617023548) (lf 811091) (lf 811091))) (node (node (lf 51129237020685) (lf 878300893584719896) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124059) (lf 6862963500321660567580) (lf 4094124059) (lf 4094124059)) (node (lf 53332690034719) (lf 1071986465699643500) (lf 53332690034719) (lf 53332690034719)) (lf 16980599019))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 1116999921246863400) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 1044912086343778316) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1216014783430647814) (lf 3408183) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315234829) (lf 131954483085370) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 891811141905858572) (lf 1925259) (lf 1925259)) (node (lf 1639378441399468076) (lf 891794094777991188) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 6420169582758764707864) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1044938474622779443) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 1071965570347876420) (lf 1728691) (lf 1728691))) (node (node (lf 990895282651873420) (lf 878288799225069596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311931) (lf 7822284264148849655836) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 8559955857719852957704) (lf 140202833862815) (lf 140202833862815)) (lf 14020088509751603462204))) (node (node (node (lf 1105927) (lf 3260687) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1008900883859898412) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 1080990366486544436) (lf 1859779) (lf 1859779)) (node (lf 57731273269289) (lf 6936642382528994508814) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 954873085252239432) (lf 516143) (lf 516143)) (node (lf 16040845519) (lf 9530433550) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 8707601877799440515098) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 32437673631771) (lf 3473779) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 7084324427007554584600) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 135805658841156) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 127556637229126) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 95507501207548606221221916) (lf 8486276979910565527582) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843421) (lf 8560136001704948105224) (lf 1843421) (lf 1843421)) (lf 2089087))) (node (node (node (lf 13355901063) (lf 3244315) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 900827139535339566) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 1135039061720793172) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 8707601871202370748430) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 1071938082557026324) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 130852219371546) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (node (lf 8120639529) (lf 6346391615862070296604) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 16577708126) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 130857722298476) (lf 2039929) (lf 2039929))) (node (node (lf 1297071879068287000) (lf 783713205909569566) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115557138589) (lf 7379481348182792060968) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745951333) (lf 8781650052977196253192) (lf 64328745951333) (lf 64328745951333)) (lf 17114833121)))) (node (node (node (node (lf 1597573) (lf 1144052859925168320) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 878296496611885096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 7379481350381815316524) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 8117261023746805940236) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3326251) (lf 1269899) (lf 1269899)) (node (lf 892973) (lf 131954483036212) (lf 892973) (lf 892973)) (node (lf 745539) (lf 999873890375589896) (lf 745539) (lf 745539)) (node (lf 15906726115) (lf 8560280120191559106574) (lf 15906726115) (lf 15906726115))) (node (node (lf 1677910023) (lf 3342687) (lf 1677910023) (lf 1677910023)) (node (lf 33538661720085) (lf 1144039662764933220) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1062947929356861476) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 108864268189756) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186389) (lf 900827138058944536) (lf 103914386186389) (lf 103914386186389)) (node (lf 8254873627) (lf 8264916049926136627228) (lf 8254873627) (lf 8254873627)) (node (lf 69825364451415) (lf 5682236760618164142088) (lf 69825364451415) (lf 69825364451415)) (lf 17114816699))) (node (node (node (lf 1409392645) (lf 3260681) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 810742500255236140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 1080973873275011116) (lf 532541) (lf 532541)) (node (lf 131407143526599) (lf 8707754992490189996044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11745222791) (lf 3359035) (lf 11745222791) (lf 11745222791)) (node (lf 103915460010125) (lf 900827140743299136) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9396215820) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590573) (lf 1062930883168206868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910025) (lf 3260781) (lf 1677910025) (lf 1677910025)) (node (lf 9002857884217955877012) (lf 7379400274593406222360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 108859637678148) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 15838576708) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080595983) (lf 774704902311346204) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 1080980469271134236) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 8117261021547782684680) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180253))) (node (node (node (lf 4764803079) (lf 3178773) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 1035935128222482476) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 8265006138411358617658) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 6051225688587089690638) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3162439) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 1035937878545055816) (lf 7449600047) (lf 7449600047)) (node (lf 1843401) (lf 1071955127135223822) (lf 1843401) (lf 1843401)) (node (lf 132507192058031) (lf 8560136011600552755226) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1368215) (lf 7084333434206809341976) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 1044943972181000243) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 8560289158177139441734) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 1008913529384468508) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95509714830349899516968988) (lf 8412499010814847860766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 1062924286098440200) (lf 15504023779) (lf 15504023779)) (lf 115457101795695841518534718))) (node (node (node (lf 22541666164743) (lf 3178785) (lf 22541666164743) (lf 22541666164743)) (node (lf 128105521160329) (lf 1008913530592428078) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489704943750) (lf 1117024664285020260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 103363622961166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371656237060) (lf 3359063) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362444841) (lf 1035945575126450262) (lf 4362444841) (lf 4362444841)) (node (lf 51132995624981) (lf 12013748250) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194345) (lf 103365099356196) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944730714125) (lf 3383707) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 7084261378811794538524) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 16577790056) (lf 139103053766813) (lf 139103053766813)) (node (lf 1693419988264484920) (lf 8781695136252470034526) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1335331) (lf 878304192522305566) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 1080959579355201576) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731139018789) (lf 6936615359831718608908) (lf 57731139018789) (lf 57731139018789)) (lf 17114800321))))))
set_option maxRecDepth 524288 in
private def p36191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220a868c8a30609433e44a896d114143364b7890c925f24bc4b28982a1971dd429c50c9872e0a42863c5530fce430a862c5532187174c2e250c1813e038480550bf81c2157c0b650bd806e029285dc7750ee216fa85cc3550e6a191285bc279013142d601e85ff04d61986330845ea167028c422884712da25bc439883b02be002404450b1806e0222857c11307ee045a856c179211e03548314879929221e2855c185057a029c422896d10e60e5c0b050a98f7a1f1c39c46f585da1bd2853c5fb1e01429615b90a3a1360292850c7ad057a066c3598fa1014d427e35989411225427618d83190069426e7d086b2a133099c10e5097856e3fda84ac44506c93fde01b826f1fed1b8641186e11039424e01b82d304de0a747fb48a7923a229a82dc04320b5424613f81490131423e01f818b014542361268f809f6f00fc7db80a8928324744a045c7871205422e1c5c70952170a1d2c1310a6d0ce618b83e906760ce41d280530452038401a508b87160a1a844c315020e0dfc19d5087813e420e18b9082a10b080c7cf485190a225b441c48f791ee1292841c42f07494206424907f811241f64ae883ca0f713ec2c4507993ee27cc14589fca06f12d425685c5134a16fa4bed03712f941de429893b92de24ea828c1090365282e2568a0b09c92b160d989b49417026c04e8093019d269604f809d0852267609a81d892d325a45628a0b134925a64b49051133925a60fa8968a0eb04240a74ffd805a00ac00c8021095a04b47fe507381360064010809d019e137c04c43a1861e055c1d0507182fa41be18783a0a0db0d3c1a581d892ff25fc4be506b8a9a072c0af506981aa057a833c85311ab25bc46a506591ae117a831c15f20c33e9c422505ba0b6028a82fc13520bb13b429c505b88ba416642788cf11b9415e1af81d8a0ab238c4ae8854915f2594457505381e60c9245fc97f117d41460f6898e941707a40fa8a0aa09f10cc176504d830e3a92825c66b208d412604f83ed2011411e12b8646a07f109c81f50458c1a1ce2821c1df0649410631a8738a07f094c1764e038ece0db470142f7886a1b8412982f6a07710d437750318ece1d04082877d11ff40dc47f4a7d85fa40c453e48b3867a0fd41204871a07621c241ac83511650c961868324a07b027404d80ce91f725d447d503b813e026c81c48339066051281cc18b206b05dc0c78e1e95270c541fc837b0eba0cea4e3ca93206a271a81bc97f12bd224e4a78892a06b03c443845b7813e02742db81daa06703d42b681571d51258e4b28962a0630274817496983d62802419c83312d10cfe18a833ea05f1b84178502d813e408618b9020a0570c541bd833aa0530ddc3b3830d0e860854701c77d0646077e456896083b7076c1ad81de90e3027c04d88711c05409e0fc8847204b25bc4404e03813e026c812487190e2380a812c8711d51408e77c81791c95408621283a492a32414498c94f126120de41b89510e35407e2ef8646915b25d445648b5906e22d41a3492b92fe24aa7dac3471f6a21b280ec7950e71406e3b0833c9c07064c701487182f205f47074833906621c27ccc3171f312a6618b87710f3e1ce251fca3f042e085454c4a3f94b6086451f5019862a0ce219ec3150679405e1988242a02b027416c82db1cf13e663cf8f98a0270aac34986b285e725fc47f42f185e20d641795011a01e03e2130c20b04c1403e46c886592922192806c4ed0a31402e2ac816ca0130c5c3cd83aa98030dcc1b68c00a00f0c5c1d24ffb8ede401a312c76f1ff5187e3b9825b0bca191228bc71f0e5e145a0a9c61f0e4218920a6c153069e0532803c38b0eaa1e1249bc75f0c3520be1c482868cc3236c330882f126d235e49e852992ba235a28ec76d0a5111f6229847c8a2b1454391851ca00b1c7c3978512a0070e24800c12d02a10a263f385d50de212cc2df4285850a0d341444fff87161e127fec129024e170425a80349ff70e343c24ff980820abc7fbc0a51feb0c0c7f9c84712de228a7e2c4871f893fc64b688949fdf112c2fc803d08bd3fb62fc86b09fd7029c2ba8fe990963f9e4a489109fcb112c302845e9fc7112c302804908bd2276417889c9fc31a7425c4fdf88be20b641688d69fbb0124225845f04463f6e46d888d923a22327ecc55b0e713f5e37d869d0d853f5605b8fd39f460a3a44bc96f112d3f460328fcf85c202da7e6c0b71f473e8c44b4fcb8abe12e27cfc0411f3e02927e4c7050d853f1e0248267090a3f1602f8088904f211441388951f871a5c16d828e9f83012413485ff04413efe1c582809f7b149438d89011f7725d44a9482d905a212405248df92da237a7dcc6930d613ede426882f12821ac27dac97f11693ece44a896d10893ec603280b69f5f214c05b4fad816e12741474fab908a3ea64b688509f4f25b44394fa590ea3e8e4b788529f43250448e884c9f3f0884424888992ba22227cec56b0e8e1eca490c9231241041627485248203040408280349f371dcc12b83649f3310c41d64f9788621e7c1d4423589b60312113c227046a00d27cac385029d3e4e1c281508dcf1dc43738f9184ba19227c7cc810ca230627c6c64f18e531561b6837318a93e2e12b86449f1302b40dc4f87815a0b427c2c369061a086c1e283229f0704b429b4f818bb218ba3bcc7670ef1) (ReplayFast.packedGroup 6 0x22e4009828ea347460422f4fcd85b23f3486a51a1890a11728ced19d051d467e4858572a33b227c47b519b80b23f3a8ccc4b30dd543ae10690eaa32f0b9c1475195908a029a8c9c54111ed464626a807505a603128c7c54702c146360cb803f0151462e2828462a313252c36a51098a8e44228c3c62908e145ee070816ca29300dc05151478a9a259288ec0590169440615b90bca1d7183c31a85e8a1d3016405b50e389aa01d406250d58d260b6414850c78b8a42d63cf8431074d42461708fb0a11b072c8359063801202d27efc68d05c21b5a7c6c63908f93e0600580ba9c0702dc005828e92eb0c5c8a34661889619824b9c489216925be0bb910092db010c7ef4965807e418a4aec44b2239256e3a18e028513135c1444959889645ea4abc4db2291255635290d492a7012c848494f89ae43a24a4c4d721d525163b5908c8ef71dac7c046318ed618c2319c76b0c6518be3b5862e88bb112c22e446188961182231c44b08c5116e225845a88bf112c22f452b8eda14aa292c76d0a4904163b681048ecf1d9c3bd477f8ece1dfa3bec7670ef9149e3b685268fbb1da43ee47d98ed21f623efc7690fbd1f6e3b487da88e711342394471889a11c2494c64d1f190ca6186832886430c341904323861a0c8a193c30d064d11be226846e92470c5c87148ef89ae431a467c96511dd21764b2885c9063233c41848cd919e233244fc8cf113d223e467888e90fb233c43e4869919e21a242dc8cf10b522e64b788b8802b25bc00a488792de221a483c923120d23f649188fc924f253c49448eb929e23aa48ec97512a503764ba80dc922f25d44b948f992ea249a460c9751181232e48e88ca89d72524275412592ba0492415c95d1055238e4ae88e290d725b4435482592da209247ac96d128923ce4b689168e37256c38d48f192b21c6a477c9550e3523b64ab871a89d723e427544a591e6129245dc8f1094922e647784a4916f23d4252486b91da12921a3c8bb068d217645c8346905322dc1a3412590d6049206ec85d01b900564148014906320c400a482b90560052412c8250029461604f809d03b545d622584890bf200f48ba4fb189823ec2823c773208d412e3b9904a874b13d41d2501f8ee6407a805c09f201530061bb8c009fff1dbc7ff416f813e05ba0b5c09f02d505c604f817082e7027c0b94fef89123fba23fc45308fd11e62298478846b027411a40c5813a03121d6c31707590eae18b83aa8fe31dc43f8416d813e05b227cc45509f102be04d80ae8f0b1dbc3c240e9863603a219dc3150675191e3b986469f231dcc7c846498ee61922321c7730c853e163a68f849f171dcc7c546458ee6191223dc45308f517a622b85e8841f0c641074f838eea3e0a29ac7750a6914f63ba853c8a6f1dd429b453b8eea14ea85cc72b2171460e27d858a9237252448d506382fe035483180a8a303235441d517f89a612e28b4c55722d1252e48e894a9f6f1a4c1558fb6a2fb014c120517b80860aec3028fde80db01ac0368364a2f31a3436b51778a7e16228bac45f22e7235c3584843919e210a8b8c7ad0ae945be02f90b09f770d1c38d8fbb116d226e24d889aa2db09ec1b24247859a08fe123801d047d45ae0e68364a2d3155439c516784fe0d9288fc01f0971234644e887a917b0d1c46888bca1cb207c872882090eb25bc43a4883a23e220a8b2c02f022d458e1c18446a04b07f4486d0251219458634486870bbe192276ec2cd048d385e76e8e1702fa38ba76ec17903263b728afc26f0115457641d884792de211a8adc2310509456622a84b8a2af00dc89650bf813e42fa7cbc3171f2d2446488894911b145562a9858aa2a71eb43595151806e09bc05291079fe60c22859c037216522568838894a29f0d2c177514d9fe60c128a5c5eb048545263f482eb0de1451e871858ca27b10a489e81e0a28b0e1488b814a87530c5c21783a8a287111c1a781dc9c3f06440bd81951c3d28f650f8a4b05fa28f28a0d0cb0b8544fe18b83a898630e5c618513d869e111a4cec5bf0866267289dc73921f2115c25c5139a1a607da89bc1411d9944d621f8304a26701f406748a9919e22a2898c163001e0a4a897c4ed0e7144b61378fc4a25725d42f8895392a61c6a894c04f033a038408c5127825210cc0ec5125827607da891c025048144867d388c4a1b305ec86c511f929220fa88ec0430bf23f7a88dc4e309be318a430c0f9107602364b7886081170234000808aa2333e4c1c2911786b6111a41ec309107a257445250659fda17e4832511582523e4a889c84b21a607f2888cfa10151417e3ba905ea21f20641c38446a21b1bfc27245398eea04d429c510b81fa218e4ae8862a21303540b1487390e6441e4b688d292072594481510584a60bba1d3c317074d440e38484e4a203050483490ff83ee43f6439896d10fd22164678884a0bb1dd482e50fba00e1e9287cc6a50d461ce287bc43f03f5226e8648397113621e40b050f5802e00941668240a1e70dec22350f1859a2e62877c031097143b609d8112a1d71fbc2e250e98e02439e3f386f0a1cb1d443ea50e38f360e9a870c4570e71231e4b788c6a1bf0e1422350dd863a0892864c49d2191436e7f88938a0d3126c83450d9872e0f6a464c9491191213e467884ea1af061405350d58dfa1f8437850d39292)) (q (ReplayFast.packedGroup 6 0x4d9e00080a2a6cb17ec7cf4891918222429b1c4370fe14d8634587a70d894d7e43589390d654d76103824f051d456634e9159097143b683e90eca58b4b148bd535b8aa64caa9acc5590b154d5e3e48822a6ab12cc2c553538ba646f29a8c04f035602ba925c03924954d3e2af934d833a45ea9a5c0372693064c051534787224d162ac8170a37b135c8de5343a37220e20acc897108e1a4c15588b9014e02940ac800505254d063b78682a67f2a4c11f533d9056212299dc4b30d814ce639986a6802b080c00a5335854a4cd299bc1bf01694cd634985fb0d624cb4447c88f12854cce06e8828a10b0a8c842533180be481601b9204a65f1f242c4532d84060882995c4d90b814ca67d080a4a64f151c45c5325807e0292991cfa9114142de0a490b6a643174c2c64fe5898a072405c4895809222547f2531f86fe053a832c44b20c94c767d492f2a637157c0f05319913a21640595317853e13047e653158d3a1bc2989c85b11ed419e01e84c1090a4474833845ea17f074485f53118952030c8bd52f18ec24bc2987c0df06c94c3622f88db11ba2234421930b84424c260058088a347121401e91a2a5170b4c9455307874e1e8425c52f985b64be289fc79b227d4c1609d8116a5f31a4c47b887d113e4be2981cfdb04414ac614f92b0a43712fc90d5301908602228d1cfc70c0a468a97fc00901094bf62ef8738a5f721d444b92f9a5c2057a97bc0490c0a118a97ac69310d54bce03284c1016943b601e845d010e13ec876528788c613ec94352f184724062977c5a70a3e11ea976c2e101714bae349829f051d4ba616c92e78d260a3a972c39105254b8e0b8925302d94b7696e845ca5c3003c1474fcf898e3f3a96fc50523da4b7648891cca5b70db43be52d986be0bba96bc8d911ba219442192d3a5a603e2964c04700be121496452d58b1a162c3ad87970e714b4e0048086a5a3162c967c4fb08b94b3606a927ca597016402392c9a49646048f652c783c24b162178170a3db011c8f652c3922e1ec2441c88303f14b060e485cd24d521a643488f6a57f214c95ec93b22cd4aee8e6926110b6245295cc1bf098e02e436a894b10b1499602c9264a56f00e402c924b107620e443a8fa924c94ad60df911ca36b113403281bf002a46d2959c60522cf1a34358427784ee459a958c6931fd94abe261886aa55b0dfc19d52aba46202a2954c86912294a9e21683a6a54b116456552a3853a3f0a950c09104854a7e2918fbaa53b0ba41758364a537143c9155299908a237c426889d230e002c7e1529783aa075c1b2529589ea432a8e6c5cd23994a4e17e8bf0a5230684947c0e102e14a3625c81710f420e9a297c5530b1113e629784f8a51706ec062528981c614b427c528781a2003c08c831d04454a161168034a5070704940c54d215949fe1a581dca4fb07042a6815ea40b062c902924aa4f71a5c147527980e201cc1b25187897e461a8b5c1cf22d523c647e88f08a4b13a4292850b11f6240293bc547037e057c87e81f8a4eb151c0df91b702bd49ce0128242a4e31a4c15582931f66029a937c8bd121149b67d180b8a487114c921526ba4c207e4934d0d310ad499e0a38364a4c313149305265837e41a683480b4a4c7035407c5261839202d292fc42f074d456622b9158a4bb019426081bf02f2496e05a8fab014549663e785110b1d495e34e8fcb813e3f2a92ac1bf0165494e2178922a4a30aac4ae524f808617e4926d2310145492e0a080869f1b134c7c6524985b2080c7d6524787360e7c7dd46858c721a12922c2c300a202ba921c69d22fd490682c918aa47f028c432884aa47b0abc052523ba45e3ec291cc4c5039602e291bc1110ec6044a91ac043055e17fc919c0a52463416422f522f90a648b642380a4a4571a8434f8738a453044408987632031489e3b0833ea44b11c416986270ddd488e15191978d2e080c8cb50dd89f6116486e8114a4430a7434b90bd109e23da90fc29d217948768b487390d4212e290dc6971171486645c8918a42f098c0445215a336214404251fd898a47f2909c02f04814806900916ea2fb45f419d521188e241547d8411b863a045608d801b0229483e1578267217a4574858520d8ac21ce2905c92d11f218228acc6c10f7f1f3c3df916922b21ce2904c42d1245481e9009156a40b45740515203855e3f1c900d15d217947fe0cb850520b547f60e580b4a3f721147d491dca3f3141407c51f78f861ce28fac7c90d81380e4268845113a3ea470151f3801602da8f8c0410406209c05451ef8bfe117a8f6c50508b947ae8ee8853108e029a8f4c4f30b7214da8f3c7f1103d47963d386c0a3c7211405450458c2641128f0c5df0c89477e304892711d9477616c8fb0a3b724c41a351d99f660a3a8ebc4ed0a6d466e263919aa3ab21e425251d38d3a1bdc36151d184de1224044918108b9473e2a38162a39b15042b951cb91ba472642780a2a38f17fc244845ea38b237c41c51b1a36246ea8e1c00b016547060278118a37f181410186b521b60a3a8dec7e70b7d46ee06a818302bd04be0978133006946e67d480b4a36f21e442b80b4a36b214c05a4fd39fa602ea8d9c75f0c4546c6439918aa35f080c14751ad8e66188a8d5c63908f13f2e26b8fcaa35301bc01a51a78bd608827d7c2d91f5e469644b869305b2) (q (ReplayFast.packedGroup 6 0x53c1ad835f0252528c04e94a5247e3962a52c179037e26d2a51c09f013a398c753818b05da41e616c89c29ffb0dfc04f809b013a52941f5840120f2398c0a781b306b60d7c0948ffd1de20724a5154a5813e026c0d8507986fe0274a52840107d60dfc04f809b013a053c0d9812920f23ff62e88ffca0f341e4a53c1bf03823a5aa52c14f06b60d7c17654a186fe027c04d809d1c1a380470e94a1029e0d6c1af812902ee06fc4da83eb0802528e1769078a943026c04f8e1d1c1a0dfc19d8e2d0e3e0e5c0c083ab0362272aa4fc7d30d89527625a87cd0b19055ea2780b90016055c146523f807e03540bf923f01ed526e15580a895eb0a748f549eb93d615b42b78af493d7275c2b589eaa933114c22a93f89fe70c247f980a6a92f1d543125055a0aa461a48fc91f0b4d51862a3839728c223449bd549581724c8c18254938326029aa48c30306de0c12a47c1af24d152360d280aea917080c7e15489808248f2a43c7d10e71430e2a984cb2185521613382af0611036606c811d02bd502e02d940aa907016c04254818b1a162c25c87d10f82143c8705477a3360b84a3b496f830206fc21f814112dd4fae26293eaa8ff0b64a3ed44f28ef4c8c181526980a251da4b7c96f03ee49a488e547b85b20c0aa3cc1cf01c24a32a3bc2bf015d07f60a0843f03f94dee34b937aa8eb0e24140547386be0a0285bc04d216d51ae1078034816f51ac05b5471896200d2a37c75721114d0e9a18086a8db48dc2898112a247005c891546b90b2252c36b5469804a187c23e5467897e50c24a6c6d5113e2532a32c4c90926518e037847ca38b177c321491f923e216c05a4fc580be121c7e291c5230d12867fa80a6893f127c00884a128c20e5c43d889d052551861cb818902c5517e0ca90f6a8bb0cc411e545b80ea3e32a2cc19f217d515e139820b0479515606f8147022d514e0c3815ea8a33fa4053544f85b202daa26c6190c221ce2a25c2630bd608faa24c36d064d511e2648498a88b1eb4346909aa8870c3c20e88bca8830934a1fc5d90c6130f60e48c3ca1df027c2b183a321dd170626085c08b63124427285b1235550f63499174a8770a74052522580ca3ea446f9225016d21e634982a9072e129445b8879113a058c0079390a873151c0be815ea86f06542e6854122e150d60c880a8a867010c22e52ef8a8223cc7d485cd24c2072402b92ee8b83237c7d48065273a02d428f85c0a6bb4d743bd46b989661ae42c7543180be11c2a17c2b70149460e0ba9182a85b236c4a086aea85704d429b54298c2a1b22a13c193239315d48e48914a84b175438384e4a847418405154218f961b22a0fc5530ba64cbaa0ec19328374e9c053412382460412a0cc7890fb1505e1b68766a6b306949ac541581220e240a5541385363ca2a08c1d102e5503e049814ca81b017c2428086a817017445a516580a64594122540989024932a03c0ad059950160498150a80719643be540189d2142a9ffc3a702e145fe229917e9673050418f8b38a7fb05e49c453fb80ea135423d51ab89a646aa9bbc327115a25849bb53f9825a432a9fbc35b06960542877d0ef02e149ce00b9272a7eb077c19353f380a6045c9f8c02f04854fbe260939ca7db0b8418153eb839644729f4cf290c0a3c5a9ebc1ad02293cbe3a08766985f06bc05743bb985e0eec5ca83b117310eee61783b5077630aa61ec05926860222619c2ab054e3cba617cb9718520f1c6174c2d985a30cc15393d698670aa4616d3e9187a30b41d88c32a7d34fa461783bd18554fa61db83c9185104ae79f8f59090a37aa093c12b024e00d29f3c04301494f966658059191d470618a831b23814f8e3e68590a11b3e9c7d484c521194f86134831f04494f7e37c936ea7bb18348b4524d808649329edc13100694f6631f847e92e7112c4b953d7855a38a2713ce270c0a394a9eac7c50ebe16429e9c05901654f463c493750f66245c4c053cf8b3204129dbc3490f0902ee03284c101754ece9db93b2a79b12cc9e5c6f90d814b6e3a192daa79320d44bd53c7808620b422e53c5896612a49e1c7730ee21baa9e0c059011101de03b847ca77f014c08853bd91aa228a8e8c03d23a125b6225896ca77703549dcd23920d73e94835530f80a604540898315261d4ede9db8c190cba31fa9dbc65f0cb230529dac06d01314ece6058c6f0cb631ca9d8c84501494ebe266870109c946e602c91b910894eb615b86b28b8306ec2e053ab85a6253a831d06302bd4ea60cb938f274f3fa42b953a5887e0c029d1c68d05c21b528e1c29f05b20c1445188a1112e3ea48e192eaa56f05dc95b52b985c24ae29d0c179056e029a9cfc0432691426e84d80a8a73b019423751bb8a8e46ea9cdc9110aed23364668914a7330e5c47b889f05214e5e22e89110ae54e560a4832b02214e4e14e828ca7231a4c149538f807e065c051538d80be11ba9c5c1872713010c0515265828205dc06a80f910be3ea47d39264a70f1aa416553858cfe3ffa3ccc73f0ef105be2af816e8f2f1e5c3cc84b8a7070e340a85381818207829bfc4210fb54df6326877aa6f70b6c1485379892a01bc7c653778e861df29bac7890fb54dce38e87290a314dc620290888753059c1d4536f8d3a1b129b6c70509c94c4e0e5854d262602d29b5c55309ae12e29b4c2bb0149) (ReplayFast.packedGroup 6 0x41bc76a88c306623a9c172882b01a621741718fac85cb0184031885c828b26e44de89eb132202a40bf809f013602740d881b7021e293c17281451db61c2c0f481f513e6295c387c5d303b51c2e04f884b21a62134465817f063a12d41ef87a70b12172c0fd83dd8392174477841458152211406c814485cb026c04e837506f2287453287571ffe3eec13e80ce81b33e9c7d480d8828b02a4426889d05ca027c4de809b036e15940d880eb131221147d38fa9096e02741ee8145037e4f4c8cd911d13e60b4c24d81db02c20e5c4a78f2a85cb0b941cd828c87bb21bc47d886d015221147d38fa910920f74385870f116a0b8c031925487bb142c38b87110e2a1c6406d83dd00c620aa4dcc9b914c202a44228fa9109a22740bf809f13fa0b0453e8ed493fb52bc4f5817f01522a944228fa9109a227400c802105b247ac146828f072e127478f90e913fa3752552c8451f52213444e809f0032008416c91eb051e3bac24e90e91b7a27f624980989373026c4dc82cc93332a944cc81e913f90cee1c0833a823f0e043c240d9823e03624dcc0a902fe026c1fa8401059608bc4dc89cf109a22744228cd705fa213444e92e699af3ea404f8ef514fb0b64147849d037e02e2530c0a9109a223418e809b0422088c2f58cd722122984165840102fe027453e82f120f129f625b93ca94c302a4426889d02fe488c18e80a9109a223410e822319ae26f48848a6913d626441fb8a4912d2105c3c7817f14fa29845324a7d8cb63ed2530c31d01522134446821d0446335c4de910914d227ac4c8837521ae0fdc5248969082e1e3c4c483af042221147d38fa9113a21240bf8381067a03ac8e989810fb629b40fa87fd14fa29828e9c78f061e1d14460891720de1ec430292e70be6351c17183dc9f6b1d141ba88450eee1df47da895f037e07d4846897f13e6295c3ef85b714d9435e4b4878f0e8a0ebc04f809b0eae0cd4532865b0efa258448b81b30aca1eca66bc0a9109a223418e82230bd60874108817f096e027c66b8fbb14ca196c7da90d723a61c7c3ae83ab0d8e290c1cb93e8a3a717ac108809f20320d2c8038a43072e4fa479391d31e55435e0bf80a9109a22749114fb5909a22748cb8fb49f770e043ab90189f6b027c77b85eb14ca196c77991d31dea18147704cd78422026c16345f5898248921eec3dd00b201847da814487bb20ac06c80db1f75092e2c0811282ff0c7404f809d1cc60a741ee8e71040601040bf8e7f030a0e5c054884d111a2274465821d051a0bf41eb417f813a0f74738804104060a7404f8e6313d60c7400c80210052092c0ba817f1cb2044c27d8e89278e0294240884d111a0874131809904ce369a125c09d07ba39c40208203053a27ac18e80a9221221344228849111a3e9c10e8223049639642fa84fb021e262c66b93c71d11335e13180190042027424080830132369a2fac5eb13d612dc00c8029013a044c2008e890d8e181474d424b90c602741018cd7013e398c669831d01aa03f407b84fb0e960dd486b839b073e3a2422585010bea20ac48e811f049620a21eec09d013e398c1ee8e7f066239640bf831d01aa52cc14e80a91092218c07e84fb108a3e9c9388e950a0a3a22938d109013a027c73184b50b124b342e88e96a213101420189bca1af027404f8e63096a442474a8969137a100c2c7496988020fac52143dd853a027404f8e6313d60c740c2839728123a6c86b9271109a2114002800f11963e9c1ee83d702c605743d6843b0a9a06ec74a8e970ba625a2a04c09d013e398c14e831d28121e9c1ee80431d11502604e809f1cc60614a0484b7296e1b1aa04d03d13d60064010809d0bd608cc04c94091d1152de04e809f1cc60e5c0c2829d096e08e436080a7109a22749bd86f91d39528625b870729410f760c2839701520f74a5ac8c9109552ce01f80411cb20cc4738411d8406087206cc11d01b252c624d80b4a95f026c11782c6a0571d8c087902aa95705e40c98eeea95306440bc8edaa05b0f8481654a382f2062c75354a18f961b127fec2a3054e3b541988eda93d73ff4083810b013e026c04e94a1025227ac7318e1d03b60764a5184331dde064c83c49eba94204a47fe81070216027c04e81db03b210cca5194ab02f2270c16c8e952942027c04e812903b23ff408384330216076ca5194ab02f2270c16c94a913d652b62ea89dca957026c04e8e011c8205f483c54a3896a17442c554a19ffa041c08584b501360274a5094a31c0206fc4da817b02fa38b472083310b1e388c3e984031c8e0a944f954a3a942528c7fe8107013a05e44da85d5294d52a67fe8107013a41244e583971cfe0cc420194a91ce1528e7fe81070216528aa54c2a31379528e25a858b01360274a518e011c8206fc0be89b4a94712d42c584ad013a05e4a5289dd136a3a540f689eb2946529aa50cffd020e042c25a809f013612b470e94a10b163bbc0c989dd136a17340f689eb1de2528e4e787f90b89528604e809f1cc6026c70e8ffd020e528476d8191136a07242ea8ef0a943027c04d8e1d1ffa041c085831d06623b54101804105465284777819313ae028c26f884d13a6223477084590445528604f809b1c3a3ff41988ed5054602747318107021612d42e8858f1de2100c0e489f2a47f41f40424ffd9ffa52841bf813b063a)))) (q (q (ReplayFast.packedGroup 6 0x175c2c649998b0a026c015801914b609144cc8a81162e1c0480a82af0562391a4ccc09d05e21c0458b499193ba26444d481e9141e17548c24991805600644e780b5048a296c2c28991141e27ac4cc8a3f145e024481e4999813e026c04e899893d7027c04e82a305563b5c0df8e7693bb2c1c4e78a5b03da07d450789a91323264417d8a80939f161404d8b17059a0b2c04d802b0032027427180cf160e07cc0fa89e11352100495049cb8e920c922c2c09f096e1c1c36087cb20122ac43e485851592027c04d81b713c20ed470b4585896e1c1c360880f160e16145078a0b03d626a24dec743064526e61bd89a58eba40624cccdfd037e38524c8c09f013a449a4c7c743282d26263c7906e918b1e243ee486f885a0eb228ec42d0de112b604f809b1c923bdc0bc809d1d3a14744378ded118a01947ad809b1c920004054809f1dee21148468f71095a026c724851d118a0004054884d113a002c04e8e9d25d23dda256c4ad09265092462c51d013639248ca8fa9013e3bdc04e8e9d05b24952437c09d013644ca38bd1b92291147604d829d1c910f761528e22849722b419141578cda1baa05ac09f0136027418e80b51c0238741ee815702ea092c1cb82d9052223141ecc43f07ad0a467f88fa705220a34251800f02c5092e4f583dd02ae026c05a8e2d080226441fb8a49013e387404e8e01037e07d44f983d914ad055e1ee809b013e02d470e809d1c0227ac0ab89bd1316092c71683f5139e06fc0fa89b513ba0f662ea81da8497027c1d783971396401c216907882af0f7404d809f016a387404e8e01063a14743d3824b08760fe4716839707b223147d48ff105b243240ab424b8496147404d809f016a387438b83af03120e5c720904907ba290c04d87c905991c5e1ee809b016a38b42018a5703e62922125c51d07ba02d44f5809b0e2e092c7168403132207bc524424b8a3a026c04f80b51c3a27ac00c802903020624706824b1c811c5e28e809b013e02d470e89eb003200a41fc8a931c5a044c0c485811c81147638b809b013e02d470e817b1c5a21bc04d809f016a387404e8e0113d605f40df8e410a3a461450081ef131d21be04d80b5013e38740bd8e2d07ba27ac816881507ea29a44c88a6514860de439e878f02fa1d9c3d98719922e258238bc09b013e02d470e84b50b1a05f4720470b898e49b48cb43dd816a026c1ee829f1c8d02de26380b687bb0f7414b94a087bb026c05a817f853638b20a2c3311c5902d604f80b5294605140bc8ffc828b00a405a8175003227ac04f94a3022613eca548331295605fc18e81450b020f740bc84b7013e3b8476a8043278e080c052884d111a227410e8223232e19742f58ef71de61bdc36043dd805202d40ba801913d6027ca51811309f652a419881791dea3b8476a82e580864da482c92f6828b02d404f94a9295605d4a4e40d985460aac78940b582fe27ac04f814513160b9405a81c903d652b477840b5853a05fc38580d9014e21147d48fa701690b960a283dd05ca0a7438b81bb210e272c06c8719072e3c8a38cc54728a6418405340d9801e000c06c4717828a52940bf4585813e02740ed84b5095a269440787f90b7d0b960a2817f294a05140dd871707ba0a5c1728003007e1614762870fa8724184a494585852e27ac0a2898b07ea273c172804107ba0064014833102263c3427d81f50a8e506a1eec14507ba1c5a28ec4b50f9a4c821eec14502fe12d404f809d07ba100c2c681bf0e1e26d21eec297028a05fc1ee804305c90f7678b94a5072e421c4e5414587ba27ac28e40b5896e027c05a80b3028a131426382d31de2253c77b451d813e026c20081b7295e41cc16687c910dd0f7614e83dd13d60c7404f809b013a264428e83af036e1614521898914921c641db81db14d2174c4fe8a569313203440b886e8b0b27ac81690870e3114760bf851d013e0fac76d9087037e27ca28ec58507ba14744c483f710dd147640b851c8b0b0f742c2880d13110f764f5809f013602741ee8999080a06dc4dc899114ae26240f587f913e640dc0ed49fd813e026c0db89b90f4e029c42688cb03ea0f7a4dcc2a70f920aac794499987ba21bc1fb829d131327ac4c88a5703ea2922437c4b5013e026c0d881b7021e16221eec17f13d612dc04f85850d8a0f741fb83eb0a3a21bc8c282a305563c4c77a8f6f06622664765828b277521be155809f01360a8c2e98f13066206ca436c7910fb914760bf89eb013e02744c88a691492290c20b878f10da27cc0ed85b30b6e164c5298a6d02421f744c1890323d61472436ca4913d607a44c843dd82fe027c04d81b710de21b44f981bf07b925a60e48ef090db21b40df8a1290df027c04e870e90db027c1538eda8e3326444f981e91491161604f809b080a16140db433d86fa1d84119833c8e2f0a744de47118bd64932385c00b00020362295c4911f190b960bf80d901522114171cfa91f4e002c00781bf0289047e3ab811e828b52c40af40d9815221244228fa71f52213444e817f13d6027c04e8a61137226444c489bd028a44241fb896914d2292418784170f1e0dc4171908d01b20b94004806500c606fc4f981db06e206ec0af854f0a5607d452b452b8b6e16cc5368a530ed249bc29542e592d226240bf882b02b60b6405942e3861e0ebc0bf809f1a02) (ReplayFast.packedGroup 6 0x6ec1ec8cfb03a234ec6148d3499130f6464841698086112c188831302c60a5c0528845104a015c42590d311e6213444e888d099e0c3c1608c8920c23ecc7e1828d093a128c34582d3019603140dd8c8d03a205a481b8c8a991b0b4c64690371a423474614c6fb0b9a30a43784c8d8326323464f902d0b9a0bf40fd4c8982c60a5c02180a5109a223468d9037193930a63eb85aa82c743040b18cd2956302a4a5a83d6861b1d7c28c41699a36418467c4163899e02740218163061a30a42f582231562028c926884d119605a430c861107b217ac111830b190634dca129169090612e42298d26956317ac111804303222ac4a224c298e0e5022186c16327260c32558cd370912032c648430d8086028c42688cb07b234aa0b4c3d91a15058e021830d0bd605a43e98ab1014621144248fa70a52118c27d81630fa6474a0b1c4fb06260c3c93e81630a7e16242e88d72956351247d9868b0d2e527c37d81791a1105a618685eb044605a46828d07249a122464e90610196322a0b4c30d0bd6088c267809d061e010ca208849109614a47f3845f08c613ec5588c292132338430a8c89033e33dc14e8fb302d2059c3458a4709713226a2a8cf30912032c6444ce1a1320c342f5822319c2067c85f8d1d0a8217342ba87a7053a3ecc5cf868b09c61b12614cd1b0c2a361c2448c9c95630c342f5804304465104424852919e2118a186d43d2882213444e8ab1032650d4187830d27020fcc202829d18514e0614e93809b170b4c1834ab186220a747d98fc30d162ac46c5545381c2067ca294cf189f605d40c98cf11a365156070945380a60cc408c5381861e0c345ca83ed172d32760658c9ca41b158c9064d079a0e41849c04d379a16185469b5445a88a117a683ccf90c2a341aa24c5eb0fa6010c80484fb08c6511646e884f287533de189830f0622010c225829d28763ecc42688450d2e22744128cf7051a015c1698234a883010ca1d543d8fa650d636394258d163ece187831100863ecaa0bc4b30d8d5026187831100861b0c3458fb3853a3ecaa01c09d20920684a3c4d33808634cc15983d9296a02929f4c01f006608f29f0c0e102e54f663b09018a7771c7c3968620a73b11fc24c4cf18326062c6784cf79b16426467b53958eea04d41b253418ee64d029c9c191032634ca682c19302f234129c1c7590c414e0668d86151b0d4dc6094814ea6d30cc411f4531826214c2524c04914914cf615e94448b6313242d85321808a4f82989c4c5262549d60be9274a363011c8d851bf854a46fa93bc17d24ed46d626091b49f9b0a7c7e651a5853e469250ec29914391c2e173870aa62f0a6ca304c3d898a30f2981c065262d47c614e91f0a0e700e48395037807640da51fc4c1147d21c63a28870893f004c24f53018e7e500a96fc03728694b3614f943ca4cb00e493252b380964e528ffc4332701471e01d91c6a317112c8ff40dd86260372275c44f09d5435614f90d4a24f011c8c5495b861a256a144c7010511179e2f39126a543012ca2a49bd86da26f2938c04d28ad21b620d88c4883f107c436526f8ca25102936c743289149ae2659424a4c7134c9ec5173825a4e0a4a2c651128940ae8b9845e93730fdc81543f987f226e292ac75d26e14926096905ca1d71a8c87543a58eea0e92920c4ab0d8948f61878311244b1a5c14942238086088a8bed17d047d25e64498978a447114c25c4d5f9a0e357c04f855922fd482624191869f6702947d98292a3d704a40f051d3a01233f2860c04321823ecca1d51b9853a4f1a8cac42705e946162eb936ca3071f4c8044223a47a0abc426888d044545260dd8172a24f1e84353510d866a1ce2298c12d0a6251b21ecc2b307b1442e3b0861aa0c3061c9c5906106260c3c8e7510986260c44021933d271140ee81d86eaa1c3177c87040fd86260c3401f819701f943863348f8aa133010c189830d271e141484c50d780a65172864c04324824e3a111c311061a010411150c1861e0c4416c9392a133065c8858848a10f50cc8c19388a0b7112c82d50798e0e1b12839c313061a41560a080f6a0930684860503d8bae139281bc311061a4262816c311061a010410e43d9861e0c340c883d8a02b0ac495950098ab2069c2c74ffd831e4b7a7e8c5cd0a824ea24bac5d112e93ed603284c120aa3f427d6d059231939de31486609c3f132423d4e1789a212e270ac889113137f68ae808a9a0301649304cd78a8215d258bc83712e21eca583c45521c12a962448aa4959313348864ab18df61b0a552c26f14163fba540c177259929f641b897094db0504534c17724c5294e01d8a5294cb17d441c4a61810a002c1104a5b806e455c8ae942e94af11342a084bd10d5294e1359334949f13149774a49a606117a521c2670532016401d8a1d011128fe242939c923f072426285cd0a82247a517c04f015d287641c8fa91076225c9244a0f85b23eb2505d30111b92806276853493fb150495749f3855e02a24f5c1c924d51bce1f892088ddb1bcc25586ec93c303840b546e98dca1ba425c49dd8f1e1eca2c2c7450b09273e70f8e1693331cfc32d899186ee1df2438c3d104360c8a2c2c6ad0f1e0f043d8402b92c61d9a00cc0b513222b242c284b5013600ac00c8029013a266416682cb07fa0fec12180cf13c2024408888711353)) (q (ReplayFast.packedGroup 6 0x76017801d0231102618a831708111a162488684aa7718ec37655399b6633dc6f245c18aa61702a9bc043214548ce2f59232aa6b1dbc3b88820a653010c994553385564f9aa98c4c705ce380e70180a4aa5f48340b951f3814a2134422889d1f5247cc973552d924642d440f533d83364cf2a95d5270eb21a22a94c56910d5549e34486870bbe188aa92c397030a0a448f15087908e2354843460f8c2e183c39c55238bae4ebaa90c07508f54c16a8081c12609547e02185890b1a13ec0ba8d04aa3b15640d3858ca39b0cc48e6551b8bae440a942c1a1250914be2e8852eaa3317fc92654c38bd6530a6fec2671bfa5222a8bd26f10da1b4a2d3c4c30b4d54560c98cd78b9a335aa89c43f07bd5446a17860528062132845c2532115346e2af8d1aaa1f068485f550d9ee617fc78953e3835a4f8aa85c68d1fd95426242916e991b12f46464fc584de3f12a83cfa125615126a24884ca84705e4a119500aa0b0c5408b46958d2a152c43547af8f5e245c41455038ab205caa80c17924f953fe3ac8622a9fb25f43ed54fb89da14f27facff5285d53e631386d4a9ef111441051ef8a5247ba8d8c547236153d62618c8ca9e70e5c9bd54f187221e9c20654ef8d1a1b52a76c32d022953ae86585c8a9d30ad43d686b699e717fc14c8cf2a9cf048408254df884e0bba7eec03d02820c7c0c694df1fb9539622f94e391ae1ad2a70c68d13f953462768f83022143f60bd94d121fa515aa6fc00f01ed43fe0e090ff150153763af8512a6131a3425f886aa5af00f47f186050562099c46e8a4910864c227dec50309fa3ef28f6c03d028247b4282818f25ad403e8f6900f23f152fe45394bea9b7021c04494d98276098c9f948cd919a0f7aa6bc7a107555356320847ea9a705eca68c3971905362e0dd81e91b1540061d2811902260dfc80054cfa6120872a66c20d0bd1532e28f85a69b17362c87154c9887e52faa63c2db23a553161318242a98713ec9f94bb3872e05ec5d954c1835249a2a00c0c10dd923c627488f128011fb63f687a4a97f0b6c14d8304a97b04640178244a51f0674947520b8bb2482c31754bb827e20a24a2c91d125a2512a5cc33127e54c160fc80d1260940ae25f902aa96f500c46d4895912a5152a30c605280505260a49460a433153490c85a6a05718a481551898802090a815c5f90d1a117c815866111b60be48c452d986b64b62a5ac9410d6d52ce7f892eaa96310a41fd8446a37f1a4c8df54af8fce174c41054ad8792256aa52c1af1dfd528618a8319048552761a78282a8f318a47d951ef809247ba291c31506321c9439a861b04850b5e025814701be044a09ec27904e60d92092c2d505ae20a2033c0d300ce04f42918124a8db067c0b84bf985fe0bec5fc5461865a4efa89ac2b52269461e46f9186a8bb051c06f8138a8af0704a0454558d260a948d750db8bf21a4c14f90db000a40aaa24c94b1f6551160ef898ea87b151c43c50dba562436c9755435885a0bba8e9c29b23a53ece34b8fb2a3230c140dd9190a84b0cc49eb540982f643da684c4d51a11500e4a08fb8a3f305f401e814101aa47e28a9c2b522a54f8601e829f04ce181499653d1874a00d27dcc29f1f71223e349932d111e1ad236bc2db0dad4d7e346935ea7270504540887b10ee2986446907d14c14e0617581d704694abe52b890b286d467e2a085cd031e14148cf52918c022c5a130d16b018209828b6c27522d94a162ac858e844301243029015111e088293dc63b04c1430616d829f2181234614d817b072e4dec4688c828b4f07042a685a6a47b484c184509fa86e1eb484f52139276228a43cc17b10f1474e21f817b072e0c1414888a0a2b3063c8ac51cd81c2067c9df51598a0a4732860cce121b6405284cc55f27c1418630282b10d6140de96a84b8a05b14149e84fb385b61b527d6c429088d3aa60ce89e0921b06542e69437121a43da3e8c7d122d137060c881fa9b271564a014d878ab24a42034c06900ea12626b9c18b02f2064c7544d5f84764a1269dc01b242534de18a8319048934d6196823e9a6705cc18d80e72455349e0dc93e1036d34867f480a89a3b151c0c385749a37074411a802302e5342e25986c49a131dcc3ba807508fd1ae636486b90d8d341e27685129a0b02a482c845c99f7151c2a08dc090e747b443991ba99f335b42828cea99ef3eb48f64cf384062922678c77308fd3386101927a993f064c8e64c9d8d8212cc2c44c91897e4e32646c54d10d5322e2a08697255d3226424907d108a237c25e916f0ca250c2641c54d038205821ecc315062e1042185c31b062e05c20b1d0c102c6334a0b4c68b23c9058e267816902c60a5c189830f0622010c22580a1014a21344228849113a232c7d388250a52015c7d9828d247a128c34582d3019603140dd816519160b1c644805f061617ac30a845f0912357c6c9430b899e02741ec830b190633ec69d85590df64562645c30f1f66128c0b18297008602944228fa70626112c188882500ae133c426889d051a0b4c06281bb02ca032c44681690582322c0d38c8c9917322c81b8cf8991b05a43e98fb30d161564a24858d09c61b02614c5eb0d8105a6021844b06220c4c0b18297014a2114412805711e62134465889d099e0c3c0b48d3320c23ecc7e1828d093a128c34582d3018a) (q (ReplayFast.packedGroup 6 0x58f63f086eaac7701943f384d724231bc437582d30c4e4842b1cc7e7237a135c8cc56378baa3c92b1ac68d09861b52984c44d2611283e0008005141d58ce01d82670111573e30695ce8bd3117c4888574841b083431f85e8ac630b0c361503ba0760bb2532cfc7090a29929d6c68d275958be24285f4ac5b124456452ed898e4bb289cd13910ad457e244915eac5711e403b91d6ac530d2c176562780820292b12c6290d1a12fc36a56239d22120c74c5189a3120902aa4c6052a9104f639496030279588639b90caaa1b54f4a86561f88660bd2acec3570e6e14da714c0432b39389e7148e26ab3b567405451cb8086472c2314e298bf217fc714532385b24c8ca27561d831e4b02b0dc5590342162ab0cc6e304ba5702b0bcc9f03264aec48a800128db213c9a450098ac651b21f6c3ed201147ce15b82d923e505be693816eac2b12049354e178abe027c2298e16852b3e8c14a56139f523f3aafec0430896151c43588452bf958463469152ac1f1d543c2560d83a2171297ec55b0aba12cc26b87e70df24f7c36186eb0f864bf2b05c2c52c131f2c9ef53af8baa4ebab03c5d10aa61f4c0d6858ca3bf176c355878b23bd581601b80a8a7ff068c93445e584b617943234945837e4bca1f6c1ad01c20fb46c3432786d603cc193420b8ed617644a2414989c21b12036c51501c2052404f87292c064014026806d27fe042c0a38365027a082c12180350ebe2c1a9ffc51501c2401491b91cd0a2613bc9ff47298e3a1ca2b01c7370e4a144ab00c053066209122f4c69f0bd1417e423943a9c97154c8de905f11dd38467088e4b03163b3a708c18f03263842affc7c927bd57f60c380a2abf713d409880e8a2630a74a49487d90fa227c898415990ea225cabd88b8800f211ca17800702b157e603a84d508f957de43a815e81570d541a495ed0156185414355f5800a3f0aaf9c4d721cd02ae18c8315058649140558244abe314642c455ef86320c54029824299e709a467955ed86320c5402882c3047957ae14e9530abd31a749b555e78f960b1aaf2c2030532099c867cfc305b6433c18155e3853a331aaf0c9610ecd577616d95dcabbf1fc440c5323a6460c02aeec2d919bd515602c944e99670a7414d8cb2977306b43e985530b1d0eee14d83ba96f302b45bc4b699f46515259ecb3d03d6078c5dc4b3d96d2079c59e4ba7815a2e9aaedd32322690f660d683d8a6370d4c1ab8317063605ac98d830aa63b4c7442255d9828233aa1ecc7d307b146a618c831b08a646a2a90c1a72a41575e3a489dcabab05540d955d382a20442ae8c2c5015d54862ac830a880b101411f546b80ea1354229809d2a4211f41d2863d28d5573e309921c9ddb05e477655cd9f42459a9e8c07509aa114c04e952128d24f42ae5c1791b7957260c881791db1571e422939e9107220c045546d81c20e8ca3655c5a1521fae411881f0f061fac1b255c38f4e428a99cc72f267157062f18644ab7f1d8439c55bd831e38d2addc1bb076207da8c3d5532a1600048c38938a7bb184c9ee55b981c206da2f3c0330bce12e28eac54d23aa320aadbc1d101895676ace8848a657157c0e8932aab6b1e9c2bc55b38f923272ac6c7c90d91451eac685908f5f0e440b943998382451a1c9c39307321ebaad8c485266148961509224ab5f147c64855ad81c251b2912c39724493f768ea91ba85733f8c46c88650c0a0ae47ee55ab9916242c66b433f8eba0cfaad4c7230a6d230e461906e99c348acab6494d8d2e253467055a79482086452e40f7808a063418f80f6ab4b04b429d522584064892ad1c2a52659555602482a52aa9568671c84831c89567e34b94f4a707115c25886c527061b0a73bc5ff1ced56762948462ab3705ec71855998d8a1b2434f8620ab2f04a49144d999b2e36641b2514b851e117c0ff914aab2b04a40ee559384323c42a8ec7d32a3956462d985369f6f062c7db54878f9a54723e0c7c1290d563e39086a6973b2e7c5bb859b173956362ac81b0a97b0cc4a5e4c7398e631c432a8c0aa97b014ca5e558b8ebe144c3998620894705740b0800f09460a4aac4c0592495561e98d8170ab0b100408b55838a0a3da2a5ec45f08ba17ac27d94bc9c3f01bc2498e1ea4bf0d7c1a6814ea017497c805558181ce1462abfc69b23bd55f63648d0b0e221632a23c5450ae9488ea2392230931170626585d10b8155ee24d849d226155e62e5936caaef12cc2c755318d2e54c2abac6490d0555ce26293428e2305d438851558ba24552ab8c1bf28710fb61f68118aadf1ee439c556d8fa61b1a394c7290a251ae63e986b8aad707249795569871a053a8a4d14903ed559e21586f0a45b010c91655658316064472b5505863654128bdc19f22f5558e3b9876f0d0d54c60219530aac30c5418c823caabf06ec979555d8922556e264951aa4a741246c392532509536e18e94daaab31e9c1ef53d789f64f5aaabcc9111be21123eec97f0fb901ce039927aaaab1814a2a8e152659554e3469064aaa31e9ca8f554f9bce12147aa554d9bca12147a9554b86b21922aa4d18d20b2449aaa3cf672a8b120c7a9554389123d9aaa0d5412a86120c6f055439bd2550624484851ead4ca699486b0aa7f131443554b5a96a2132252c4a51fce15da652cca519460d929a1c059268554f630285f91e21) (ReplayFast.packedGroup 6 0x573485e4bc5994a148c32587010d5209d41aa835305ea1cd43928cb10c362f12658c64b0e02323c6588cb50bf6348c9f29682996b1c04354864b0e4a1cd430e8c8f2bba2fea658ccdf190e1a348ba8cce8cd71c046588cc91a463554302866a99630b84263868d0daa251c423893b2c4e32c480a8cb4994b1c0438490b88a4709d4380835506a60d241ab85230e121c1c6ca8cd9194a363c17084c723360164a3e885310b2323c423893b114e0c1485e8cc3178a01442f595610d6e3f3415f83b71a71148ea3285230e121c046ca8cd91ac23c44a2e889d10b24242291c275009a59f4ab086bd0e12148a335c7012cee365ca988f3e84eb1c1c38082630e120d241aa82870cd65194b3c96852d023594a8582751286334445493ecad0b0d541a9834906ae36646aa8d690bf2120c4b680cd199159e66ca8cd92cf23582b41c2e1098e51f2b40cccf2cf234f26b2ccdd2cf23592335c66b217159fe8ae9508acfb0134a50567b84220b22b3cc06509820b84a3e54cf87a6533a83bcfb920ee513ab13d42f2c4e010c68756779f7224e44a18fa91fe2213c507942e99270d541a9834906ae32942fc8c92aceb33642fc8ccea0bf417c41d566f914646be44b91aeaa07194c58d4c8fa4f60d541a9834906ae32941348c8e978b0144a504b6985b22da48ee4b8f978a2e3c32f8bbc9abf0a7ca81482d808620b4231423b88aa163428d422d847608b43b083151abe51c4b3796738f4a2c1aaccd59902a559c61ac8282ab7b568471b55778abe56b2aa4c6c50c453bb6abb949e8e331c64acd4e3b9dda38ea81ac0af019d303660695bd1c1135ce6b990348307386471a81831c11304e0be818f1d49303e38c89dc981b064c0c58eba97230aecaa44b8d853e3c1a5c5cb91171a15bc2b58b8a9723303c609856d17212e366068b8ca8e312dca38566f896a12bc01a43dd8d123e6c34040d981b20f747235023a04605f4779566d8a0a3a9a81ad0351c1910761ac8446874310741d0566b8b3a108c462559b878627724bec9cd13b227bc4f4874112f9561e4f180190069274e4e989d5006925c64b889dc9dcf02440a84e538cf2047a5e4c7410e8e2f22718cee71e5130ce6198e53056a38c2637c5590b1125f63bc897d083d24a64948c6eaa4b4bc4362550385b6309a771d503032a05ec77155039e3205f476c54d580164672606cc0d0ae2304a7c9c427088d3cb6153952483bb10a40ee4ef980f2134ca6a4edfa68235fa091c5a30245388676f959b1c413b7e0bc81911dbd32063b78771103131ce30a86889833306476f817d1e5930660ca817b1df1305e60c8c730ca6197c60b4c71885205aa60ccc731902195c60c416b82d60762494c9292b0e31c27c7c0931f2531fe7c78b2a98fb06e4a8181b098df31bc63e865318fd561e32c8c8082d7561c0b54f8f8cb628d260acc151f1e31fab34c5710ade2baab33c425088d59963848e3084ab11d4865425184aa0942b0fc2530182587aa39c389282a0244a3956638f2225fc16d937ea8db51b448a52bb831e4aea524c5ff04d62922b30c059123d597e42d8d00aae70724ab9565d9f564982917c043245e4982644cc8924994fbe26093ef2c76147c25991bcacb71564b235231807a48c485e521180ca13049085113a696064c889565983924bb2b2bc22f0f6d59561d787b084a3094401a46b9835a1ae2b29c5530f92507c2c684fb02ea416a714c6051c5159462258c8aac9f1bec272511180864444a854fe1813a136c7f054a7ab9a029a4b4d4a712d2398aab7c74325b64b0e9618960a99f00ec45188a5110e41f4a674fa39f4648ac3e186130d913e8e36186c50c261834ab742258076021210fc225000a087a05dc0bb1f460a32773c3971dcd59362298498a14f429c79e45e18bc2083ab25c71f0e5a188ab24c7330e42144ab23c4532c8d3056b248c150c9a305ab24c65b0caa31f2b23c4c90971591633790468a77550479e4477874a00d423b81370a75590e03e8150ab271974ac94a2f835228ba9a6c35906960a02552c03d15494c1e2af934d251e074c9ff9306a18f157c84c917b218d590637886eb04ba191a876c8d521d958fe28f92ef898a064c97755d782f2423442293fca04f07040bc902727f9465e1529196a9171744821c4cb09c93f463ad900c9c530aec7144c538a0a3f42228c451040a209211ac2eb0469311627884ef02e128be1628a2e976b4f045d8c83b11aa471a5d6c65b043252b23dbc37d13491ed63da870d0f6d0f5618a837d06c90f3e21481e0877f0efc1dc83d1079e2ed21dfc3bf175a0f5462943bf87820efc5d84c43899e1392620c74320864b6a5e9cbd318822f542d18c4497a7310c5e9859917b9310e2cd859d188552261a6835f02a149ee133826f1e213ad60c9818b1d69461e1de95d684eb120c8c3407384ea01ca342c6ff0d0932362268c8c838b09d493d4067838a019a90dc44d24353f7e2638fdea8bb0a64a45420d8c220832962c0e125890c9e3a78326a513156c944406b80d6517294ac7551a0d47fe09491fe826304c494a5481835a52028c2c497230925d62a98974a51b027c94650dd80924372923c30f248d4b4e01c92d2a5ab12cc96a4faf853e3eba905c50324154d9e2d691aaa47f099c01b94891f3e2124005923e80db0384962806ca5df4bbc48f884526cd))))) (q (q (q (ReplayFast.packedGroup 6 0xde44198766ad4f00c40b683ef02e5348e34e84cd1a455a962c4810f0b195a8e16090d6a41314dc70b90caa09b01949044eb58316413475d4e0f9d6a06440ca818d1c1d5a86b3a901f0dd5305e3b9876f182d5a7e2ae944c9b1349347224cf585b23a3a661c26f18792ca66c48cf51986462c6a64ae180322b8432c8b28ad0713142a08fae9feb0adcb4182e100023fd2b2ed65d211d5a7601c850509124e5a2e3c0910b8d5a6e1a5834d0182554c17a85930d965062b42c0f32d095a6621390dea88b0de40778743288959be3cd87d49d6b3ad4b378e2eac1b157c26c960cad2f13bc28956958e821df2806c75f20195a4e39e8766a7931ed49e48322ad23059c1d65591826a5642b44c0f51d9d4fae34993ea87130e24b44568f815a0b2ab46c167085e23f2b2bc4032cad32ae1f78caa818f06cc06381d8ad170dec1fa8446a6ef05049bb568982523b9ab43c5530b195116a228324a4f349e4062568586d6272ab40c0f501e2265a4ddc9bb139208644f1567f819235cab3ed4a31c6559e63b9825d06c959de8368facaceb1bac12e86f0acdf063c0ca8e068bcb179432384570069594e34e86f70dd544ee2878511227558ae38386c2ab1b1c0cac651f38e061ee43604ff3887e06447f94fd5856e0b648f98693000a00047ea562780924cb25cac3bd1729589634e84db27862c1c8b48fe0ac270b043644d958fa63652a62c1ff298933861608ce09f1b3e348d5801720013bb62ab87970b1d3656a4f8d951dd9104e19882c10825324e27d8c929cef09a473b55f789f64742afac2d91ff140de8b49036abc71dd43b98478ab9f4b6429b5181a302457aae6c70509921244272523f855e48faac2c7cb0e061b22aa9c34f06960782a9fc0f50649461e2b59186aa63561408944b58aaa12d425495cea8ef154c2e98e4b0b1151261bd8383048550ae1609600a823120c8324c4186da31029f6c7b90f862c1a9f5d66f06054c3601e930ca7cb4d348b14befa0320df41bd8bee929b0a644a653db84ce00ec66e53b186b20d2c143523380861f4ca4f86c1052e48ca832c693053e41922ddc5bb28554d8612786cf0ef5248e49190b510394af686688b926c215d293bc5412a7d49662af816c999f0adc66751df8342156482492c503c147262d582d30fae1bc224ac06f092a02628bec2b104ce51da8a9c83b227f225ca2e43a18f1e0e8288fc38304a60a02873c0c1019d436e26584b8a05f03048174baf977e2ebc0798b44a10741ac9f54fcdabee214a7ddc1a7268936660718053035a0cc428781189b2f132c2ad84b89b2b12cc92c929a9b1f174cb294d698e8a477a66fc04319bd359613794769ac301645524d3d85b2436a23ec0790c8211f2691c6fb0de1253616d894c9a3f5124a1d4cdf8bea4ec266ec059278221447e74cd98c7258aa668c127029d332e349915299930a74afa943a998f135c37c90e691ff15bc458c3d301ea22c2091c741024623fc3b34cb78e920f241914cb587021d5c8be8fba8e1b15742df450b8e1a1c542854987871251cc048941504220d7c4ad864b050d241e2d1842302462314483898686771d5c19d4cad82ce03040ed4cab82ce420a09bc13727b5329e3aa900c91fb0fcc89f48b18e8e0c94458883511fa25ec28587150f6532960898117066206da651c4c90926139264ac7a72391324e2f5882c990b160c28945818b02144a612c48528612ff634b84bf11ed2fee06a927697ef098caf74bc58d1a131c47b4735862e0c6c2af941086331f9c872427584ea0a6439a8319178a1c14788473584ea0a7c18c82750532347a18ccbfb063202ac3828bc504ea0a74661431984ea0c640508bf686332fec39a8275052e0c6418a8c250cee2ff41224c2584ea0a5c18c8315047a2ff6028829f198d1cd613a829706aa0d24143873497f709d414b804d2ac209f45e28275053a03346614bc584ea0a745e24bf7856e578a5e2c64b178a1c1c5fb829f04e92fde13a829706aa0d2468f8cc70e6a03341434bc5853209d239ac7350e4a0c5430d823e8e6300dc851466b8ace4c2213ac70704ea360a30ec0432aa509d630e82750e020d541a982ef019613843358cc905b61c246428355069242e41438cc32bf209bc65b848717ed19ae13a84e10e02032c349866b19560b6c38490b91926328cafc86b1192a24e447a96248cd709d4270870101961cc439a86a7099e1c243499101109a250435885eb113a211404e835506920c6418a90b9050e57e45e2866b1ac251749848f110a7e447c1214bc59ad2296c6ca466b85b63fda30ec0c904e9148e01b967f014909d613a87071b0509d63808275194a148c5e2946517fa577430e80cd0d52192c39a872517f6542c30d8d3d2cfa18a43354bfb9272250c47a9613109e589400080a5196d18761aa835305ea1874b3e85eb019a59dc664461d8d52192c39a87250c3a348c13485fb17f52ff66528bc528ca148c13a835506a61c0417a8cd12bba1c0466f862917fa30941348ccb2cfa17ac35e8cdd2c4a4af44a34bc5978a329c3838cdc994f2f14652852306aa0d4c380834906ae329c13780592d061c1c6cc4ca7978a1c1c6534bc5994a148c3258701178a32b465a8cab19263214667c68d0d6224e44a18fa9109e3f3c00080a4996b09bc02c9683199257747fb4cad99be321cb3a8cad1963) (ReplayFast.packedGroup 6 0x5d6635e9734990b11543af8c84aeaf2bccbaacae508b22c6aba9c99f08b226aaba8c6bb0cea186ab8dc45708a65c6aba7c3150eba1ce21e2c3c5148d5d362cc8b00ae971bcc55b574995420f145334abd8836105c55e574594ce29bc52889f514aa0dcc091442d874e03642168a3cae7b115c22a97452e8e1ce41a4973cae8f0d441ae8446ae8b12bc018879b0f7605c44e7458188aa1602ba1c109047b1d6c11e45878eb65b6a11ec4550b0e146a10ac2630066007c11e8457143e1d6431186bb153e0854531501d88ae1154b6c8c7f0ee65d043ac901cae83115c22997290c851b3e59786cf164105ae214812902d55cfe1b0835527d95cf61a98446ae77164c2cc971115fd5ce62b388b8ae6f11543b18512ae6b08e4b7755258962549436057018962115435486c10c265c043da57338d5255ba955c04325555cc63a193f4ad2b5a54596572f87f65cb625886c506655cae5968a9f07922b3ab55d6732d555ca6258801f005a009c253803108a659d42f286ea8c9b115c2298a9f1656256c32590470c995c9e520895b14cd5c9654f8b2b15e20db44de81df1e5d5c8e4b48a14addf115cb7755bf88ae115418a95bead6b42d4b39d6732d695c863b7877110355c7e10896e9045e52b2419cb2b160226bc54f883315e15c76595864d9642193458c54ad96422b3c5958b19295a2a7ab5ec45708a65af2b8dc2570ce2191ab8cc3c913955c5e22986531eda3cf47ab8f670a7611ac236891f0196588ab8ac4af08aa129c22985352e27432c09a85c4906703cc41953f586da4fd44c7571188aa114c09a853cae1f12bc0188fad02e55c361bc8766ae1701f424c57098e921cf455054ad8c9a52b2b83c56b1ec9561ea8196df15be1964591537f8d9e4dfa8cac253232940e6019801f004e00c458d8a9b2b0e40e4620453988aa114c29c564d963a2b2c58d94ad1535025e04b964c87a32cb425886c514c6054c8858211153e0f444ad49ff93fe0ef44fd570582520f3a582c59b16095a565808b2b165e285439e89910f12108c2d187dd12bd59ce1e483b71519593e019801f0486047c63f5645885659ca171c17905c5503601e940ca3e71a848f954f3853653caa9fc74f2a7d365e22a8d96a0a70dac8294bfd889a2ff2b1dc04308bd0f0e1bc969487430f0c1d055d1899a593a039c2e900e516ee27985ba88fb134c23e530582f24c123f5d5350fd54e4e01c939284c302f41305161898258ea884c44b2211392eab191608ba7174c72550558072415234ac4c30d2943fe0bb90fe84430ac41104d33896634ca2d8c6ff0b614c861569320ab4f115c229964485172ae41458a66943f569c5188a210436287a790ca2914f20be45284eb19d622baa71dc01f08a63c8471d95d124d2592a704c455021e160c7045033806212bc0b88b0d153e2adc4f38af12066285233bc6770d7a5c0e1188152ae03159428d422d87c208b2b39c4b1095e0d742129672adff2bdc22c8b1c8cc7198c36e4af995d22c7c22c8af8adfb0bf451a56af94ba116452856819506116453c4a07942211645034ec388ae114c56f904b144d3abe2298ec3003e57449348ed101923abc5b48e5a9d6311645844ea5963238ae22c8af09c331154704c7630a3503beb408a9501de268a0c0ce09031638ac0c08e189c133ac475281851c11060e0ba84af08aa060cb57858eadf71d6c22a8512adf327ec07a8a06a217115c88556f788ae1d4c339861aadeb19dc0a956f388d62c82b78c2ff14cd085e22b8215042e2a8c58e96ef8ec2188ab76c7550a255aee019801f0eb25aeab75c4b1094e559e21395668dbb115c22986dcab2728e45738b1d2b262a8ab74ca631e072c643568b2c98ff31fc58c433388ae00cc00f81530c360ccc11e4c1388a659f4b3f8c1324d23c0c7458f3316d23d1275ac29f1e7d060e75a8182adcf12c4257845506ba10ac21287a520895b9616d8a848dbf115c22986df1f21569ead38215042e2a6ab6ec4b108ae1b1436082c12db95b8e019801f0c2a090a2c0c75b0b011b7636e8642adc3197432f8b1aadbf115c2298b15208e28c2b6bd6d7165519463288a34adb71dc43ca8b06996f0da465b5503adb6540c56e56db8c9e5b6a32ac6550cae2b92b6ac56b13bd355eb6a8a4c9a83114c6a086291aad33d616d8cf4adbb1d4c31056db8c9a2b92145c28b15115b665958b212daf195451a56d594ce194c52f56d3946a086454f56d1872e3ba2b67c3971dc134866908574ad9b0a7429156cb8392496a8fdc29d23f55b262608fd4ad8f0e5c25156c589c62b8a4eac9df09be2752b53c4af003e00c4ad6819f07d204628fdd1fb27cd526625796a6a89f1304a2745c9895e129ca4c85c893cb279423589daad87098c80b56c18a8e4c22b5fc065245d4b7e96f915d22dd5af612b8648ad771d7412156b98532298ab5bc50524c943b642990ed10a95ad654783bd154d4a969528ac08783160c084851487670f041d983b714d50f0652583c115a50ee6b5a8a4b07722a3ab5ac3b307622902b59d6b314822a8c1e08a8cad675acc52383d115755ace1dc83bd14d51bd63b9835d06c21dc437a56b1853e298ab57c7630a315ab61378cdcad572b4c55183b115755aa63a08778976b1d6430d488f93a22a9c1e18ad284d70a94447423784d612245da4229845208dc01a48338242)) (q (ReplayFast.packedGroup 6 0x2a0c58a82f708d2032471f40ed92c222b41b9832501d632dc02489170fea115c2248453175a3e1430282130f621c543c5878f117623fc511904b156a0bcc235846908da2ab447b9249106203b44cd42f392be0bcc4958453287e0d0c0fa85271336492455648bb8426181402484b108ae114c3638a1f2096297c45d87091ec122ee224845308d611a42368a55117620ac92480ed132523fe05683ef03711e3648b88ad02ea2c2454b8f85196e296430280ad0f621e3c3c68aaf28360fbcb32488f922e22b4b8487f50f661ed44ee87870f16198cb268cb70d5a2a34b9383ef075227ec0f68a968cc74bdc46b906087d70ecc19e9709018e043c3fa845708aa0fac22c86630eca3ac4baa8c55153215ac1a08c0f0fb9198e063810f07660cf41f58663111e1fd4257858911fe1c2425785891ecd23fe06384532a89223e2b58505161e2a5c585865318810faeb8482750fea1dc45798a9506e61d9c4b088ad122e32dc10883eb0e0e1e2638481528da34eec381964a87d75c2422b84550eca2bb439c86050f0e1ec219ec3b3018e043c19e86d10f123ac447f8af306e61cf43b38961122e223c3ee879f07d523fe06397550e820dcc3b38961122e223c7ce87dd0f0e0fae1f583a903da281a447c78f0f621aa414f96af10e31004a0347dd95561164559478988aa1d8c48146d1821e123425780c704ea043c3fa858d067a0ecc3b883730e7a0f343be8961122e1e2436887630fba1dfa368c2750ee2115c22a87390f0e1b423eec01f0062044cb3481f31d8a269c0788aea8f131cf4257858d018e115c22a837f02161dfc0f28a072cd204a43d987871e4644340a7477f93b211644f1433d8766031c08787f50ee212bc22a86632b7e1e1c3f1879f067a163424683730e7a1b447c1877f0682258448b8f9d0f6615bc4ec810b821638623bfc73d06e600c425781710f0e2c2c55789df15f6194c20b846b0efa257c45f90711c751b4636889a703de277a368c73d06e60d044b089170f6615bc0fa898c891b2c3c0f989e8867b043c3b083b3091a1b4408392ad067a1004b788a368da32c3c29cc1f5136112363b895bf0f0e0dcc39e876712c2245c3d886a90e12442a1d9c0c7021e1fd43b88b3116220dcc1a0895f12ce258445f88eb115a1b443318b250ca60ecc3c48abb03da07d450c89b3086e14e4581846b091a2a8cadf87870fc61dfa246c9bd1882084407594731472099c24647898fea1dc422b84550f3e2a64adf873b0ebe2a8c57b8c4120a603ac4d9898714720bfc17e8a6b0f122a2a1d9c7f5075e0ecc55d843112450ece1d883b32eb22a8a368c0c704ea1fd45988b1106e60d044b088ad12be22fc3b8845708aa0f3458e845915ee1b44551876315321ce455d87870fc61f943bf83b5120627b23bfc41720de05540f681f5143256544d946d18fea10fc4de8c41043203ac51c81f5130e26ca087c275018e043c56985870efe4a92087cac7018e2b443d3873d11fe2b2c1e684590f322b044af8961115a245c3688aa70fba223c08746d192562b2c22c8ac10e7a115c224845508a61e7c54c84310ec62a3c1b6887114961e2453989d3137a08643028a2506121ec43da904b11461e2c5669739049e1b449be48ff958e1cf43d3877108ae11543318acd0ca61de44b088ad122e258c3cf8a99086256fc3af8a8f15820db42b588ff13a2267c4e9c3af074d267e4de87b504220ac43548a4b07de3e1a4b1cad30e7a2a9c4b1810f2eb20eca087c78f1f3a277456085650ade386408789d092c72a9c3c78a8f2ce65ccc5478aa708ae59cc8c389bd158208448d9488f8ec611544478903821e14623eeca8f154e59cc3c789bd0c0a55ba3c4c79f216a21bc8179498879b192c32f83cc8eff1d64b6d43cd8dba561a1a0c7f526025a4c3bf8b1d0ca6198c59240c795c60d04b6283cb0ff65b141a08ae307962afc56d87f50f12031c019801f004e00c40f981ed13a628140848129282a289c17e83cc818f2b94573873d157e0dcc56d84af0066007c013803115ae16242b58f2f12c223ec48b81f303da10fc4e98a051f3a277421b81290a162aa40758167018e05323c4cabf0f122b6a1e6d02f14ed0f2e55f8adb15d20f2c572881d079a1e260fa899e879b2b6c5748033003e009c01883cd15ae5d0c0f989d2879b0dcc019801f004e00c479781f312be274c4bf81ed140a5a345549663083e29dc2c991fe879700cc00f8027006220145738789075e0f2c1e683c9076e29344e98a91155251bc4cf81eb195628123c4c80515ce1f744c089170f1200cc00f802700623e7456b81f303da07d44e98a05133e0e3409490748fbb21b4b3585930b322814b888ad886830d044068ae286830d044008ae286832b9cb628adb095e007c01384a715d21e241a08a272e2a16fc56c85990fba2b7c4818ae50caa1cf43bc895f12fe4dfcbae88c5083e29dc5028415155247fcb4d8cad0182111c04c83e320691f76b8a87dd1207204c57147dd95d22b6c56c859915ce1e24572881906ee1b7cb498a7712be10843ee434195ce2ba4b628adb04c62b8c4098ec32e2a2b9439e8ad90b3250644c1896312065a4c3bc898f2e1a0d04a818a91133e4f3c19e810b15ad50663c4937f2eba506453b8a050d96587abaec4230b462312badc4570c361a1c176863b05e100ae39e802b1305) (q (ReplayFast.packedGroup 6 0x43c1c182572dd60a042238211075e1932368c4530e125502363c033003e580470c82448b53287c788458595a22a9c54783b91881160e22b84530c965b84a8195872dbe411c32c8a36821700cc00f80910216090a29cc53916262c1450d45398a7228342cc8a088a7316742d18afa8a4f044428a451b951226545389445138912360d4851488cf40fc37843c18d9e2a121c4c0c701da2be41a183c107125d5c233865908b25bfc22b845309c61c2475886430f322bbc4af892b12fe4d84b359681140e03041784467818e0e24b7f8343095e114c57684e30e121624758856b2a8d10c625784a7079b5c542df4389818e0d0c40692a510163ac413a83cd08624fb40638eb1018e4a94019801f03ea07cc0f682cf0efe281c92a968d07121f7412182c90772287c77f4431887e34c21e6c4af08ae115425390a90f9a42ec6bb85cd1ae10f063808342821f1a24b5e868081db043c07683cc859f5d4c4d140ed81da129c16784e485ef2c240f38a10859f031c076810f05ee0fbc27d84b10d821dc425784570066007c22a803108a6200c1678359086210dc3f287e902e61ce4324873b0ec61a0449495411ee6175c06696e920461454ad082cb01d638a4121971f08d909de13b8688859f043c17b84b101da1b0406382cf08a60f04aa0812b0d1209ec233968f2dd10f06167801f004e123404c83c108cd123608784b101da0bdc36080c704c609fc13c950d2dbe175c2ea971716350b3e16784679006043c25880ed05ee1b0406384af08ae007c22a8027094e00c422985d70baa5cdc28990050a2a1fc439d80eb246e119c34486810c7602441b983890dce5534108816d018a033ca608f9908da59cc2348f2888db2cc49fa8aa288d31eb43264467821e12c407682f70d82031c2578033003e00c422995472a8203340658091028e31fc12181e11ee6564ca9e816d0f5a40e2167c803018e03b408782f707de172c27d84b10d82115c00f802708a605d470483c10b06401428a85d514021fc416795472a82033404c95a1208e4e24494884b1ee63f9c71494ad0af10b3e0ba82f7021e03b43eb80c70066007c013803108a61a2434083dd0c7604e40dd816705025534aa782450a820a5c056941b0ae6242c47985a90b56119c71c416789621b0425780cd019609f40ed81672b5a0b3cb748c2d1e510fbe39284550bae144a1e6c0ed06873a94063432588ae1154ba7410f821e0bde07684a70fee1392087c45708aa043c18e82f710060d0c19283cd15e61d7c54c8c8508190f361928343075e03b4063810f08aa0cf462083cd01d60c3457b433d88ae114c325865f0ca60cf451a43cd81da043c17b880306860ebc1928acf08ae4b6c4ad8c4112c20844075891707de0f34311875f15e10fbe1d785eb0962054c35486c5058a1ed48648e4487d7030482743cd88ae115435486132e020bec54c878f15550c9607682f710062b3c076810f06862cb43a783af06d22cac4c78961115a245c65b83252a7e14144f389dd0f6a2adc1f782b114c50dce0489474868703b4063810f05ee200c2f5837316622b4c1a183b1216a2aea1b9c80306e62caa1d9c45529b90dce18e85eb2d6a0d0e2eb84531e3e3c8c24284831baa310406690c91c590d0614f8a3c867b411c59042f781da08ee25384e4843312bc11d410f894e03b4087880309c9043e0768219153e03b43b8845708a656fc3b087e1021e08e4978833d0c41043e07682f7021d0cf61a6837d1c9508660768219153e0ebc076877108ae56fc3b0878705ee043cb9a82390d5218843258acf16560bee39e837325861df217bc7712b7e1f8422b84530dce5af4179cacf2dfa2a1210cc0ed1659043e3b084b108ae1b14aa4861b04661a1a076c80109c6043c21f80ec842708c4b7a40ed8766031c08787f5067a5c24076848d06e608644ef8a97042659a417995e1095e22b448b8cb7064a1ec430280eb161208ee3af823a85e759a413a877108ae11543c387390ebe0f340c78c4084270dcc4c788b112c222b448b82128433043c19e80ed043207cc4e44219818e043c1d9833d01da12341b9834112c222b425787f52e1232dc192821101d608642b7856b13b208ec3af89bb03ea51cc4c6421984220d044b089172e121fd413a877108ae11543d987b50f0e1e2c35487390cc613ec3c48764842732dc3d987b50f16198a076c3b3067a5c24087877107d603b45878aa104262ae43cf843103da5a4450b4213882e1e3c1098b1b05e608643d889dd0b0a18142b28a67196e02b445588bf2baa41ba10cc977115e32dc0fa8211043226c4a398a3685e7042429c421384ea115c22a875f0e721b441088cb7106a25ec0fa89dd13621594084851a81db0ecc19e9709021e0dcc3b383eb07660cf4b848275021e1dc422b845512c222b448b80ed0ebe1ce43c386d10f6608442b28cb70a362a5c08481f5132d03b64b0891712ce249c08783eb09f60ecc19e9709018e1fd41e6888f0f1a03b454d82f70f621c4c3c78609151a0bcc50f8a4105f629c4370961f04250bde2b2895f117e1ea430286ad2e4e02b41798a8d082e41bc0fa815520a2265a179c79f07de0ea4109c1ed13f503b62b3856512c2245c4568373196e0c9407580ed2192449c46d88d328061fd425884570892114c3d8878b0f1e21ac55988ff0d8e297450f82fb2096) (ReplayFast.packedGroup 6 0x27944e08f1f056638e21d0d163103509ee087864b061608b408580ed018e114c10886170c2a09f4119827b07420e2441085d707665534b37841d07a22caa20ecac10a0a16121e8ca9f12b60ec41e243a19036111c09ec3532c89043e185810b018e12c422b810f0d8a186c1e88152821f0c2c116810b01da115c00f8455094e114c3ac861b0c421f2408793ed06ae0d241a983552ac20a1c27285d5019a032c40790cb027a078465997451495043e0878c171afd043e22b810b0eb21884185822d018e129c119810f1afe114c241833d1a525d24568430b81da042c22b830b0eb21afc31182310c3612c4253845307420d6c1ac8e4b0de210cc20e85c9895e1154253845329d510262048a28883b03b4085830b0d7e115c3ac862304620e8425384b10c36114c1ac8e4b0de210cc22a8031095e558c1a987390f3605cc175972282472b445608ac315aa048c5014409946e28ac51d89f10247300409143eb94522b0417e8a7887430fac185810b0eb2115c35f86230462186cab1845508a61a1c32483550e721e6c01884af045a0b340568171019203b41d088210baa1b1a1f5c0ed02160c2c35f8759045a12c425386f107d6032416643eb88ae188c118975a87430e24185c22d021603b440d830b0742458c11883532dce0b221d0c22d01da206c40c83ef06165d1c08584b1003e129c01884530d0e0e8472586f12dd6111cb4583490812045c20e83eb096212bc22b8455200e1e9439c90450c2e0b221f5c4af00620fac0b6441d8bae3e22204c44706920fbcba384b1095e115c22a80310ebe1ce43d2900705da0304642816c87df0d3420e43a18962115c25384532d32437c378954a861703b440d822d0216031c3b183a106162caa1d0c38322c608c4b38430b867a5ca440d84af003e009c018809921be10a421285c902e63c9c7ba8ef311a23db2116c10b01da031c25884af08ae00c4204881b1032110c11683ef04620fecb4583e3061605c43d283a10e2a18821d0c3fb003e08c4221968b0da20f8c01884af02e2111422a864b208a0d8c773811126e60e82368c3e3006212bc1fd817108ae188c0a9875f0c960e861d086d087df206c1d784b1094e1b141f7873b0ec21d7c1e881530c9619a43758b2b0e322bc45968b2f153e2a1462086cf084240b238cd1950196447a1e8c61707a20cf459543d187a22caa1f7c4b10d8a115caa4861b042208cc3258a9f12b62caa116c0ed0812206440d810b018e12c422b801f0e3208b4392830b2ac25522185c315095e0fec18583ef0da20cf41d0c3a10e7a1d0457b471988ae1c74ab186210c360b04b96422d81da102440d84430216031c25884af08ae1154018822d07f65a2c1f181710f4a1ce438ac73b0ebe1b4419e83a08da3007c0188119095e163c59889e915422bcc6b9853d81ea15c475743a187c60fec1248a9515462a344e496a90ae21c62124c3fb003e00c408c84af0b1e0f8c0b883af18824b6c1b6895f12c222fc4568917049254fc077967f15562bdc0b583a12df109264e689d913da14144ee422d81da102440d844508860ebc08580c70962115c00f84552e5a3e8c3258687045a5bbcaa4873b0ebe09241f280af01b20a2e5288a671482270407a8c408493192c22a8fa3103212c422b84a708a609241af86490de20bb406580c90182175406c85352a9e29bc52a85a313e9092622983652cf209241458a3506ee26444b388930a7a5ae4138453d890a099c785422d805a009c018822d27d11026085875908ae1f2c30d86230f9a17ac00f84552df614f4204956321525584a828297057e33e44168cbc8a7b1f34b7d853d0eb2115c3e5861b0c461ef400f84550062171cab190a92b7e0d24ab0814f080e046229ec45708aa0d5c1b190a888131f34063810b0eb2115c3e5861b0c4603b41c4882108a609f4aa685d52a9e15041198211075e192c11897272df6172c3d385eb003e00c408b840902ea15d448789150a52213c89393890a7a03249ff86c783b65c8a29ec29f1c2510263e696fb003e1e9c22b8455015e1024854853d0b07010ca13453d803e00c408b8caf079b03bc5d74389894e043e40784e482170f3436880cd0196031c2c1838901da007c22a8027094e00c4229853d09ca1754b7d83ef0a2a144c500881b02161a24087895301225bac1ee9237088e01ac0cf81da821712c4b7d86c12e6e14542e584fb0062114cb9495472b423dcc3c485411e0620b4a0d953d02ea042c9df453d879a1b4406680cb018e160c1c480ed003e1154018845304ea138c38087090e0e1c543c687890a7a5c54b7d85150a2614e440e955308525c14223819f246d14f600f8455004e114c81181db0a72492429e8099069e0d7c141877f0422115c22a83af21521b1c40e822f07f627244ad89e88eff408c3bf478d89c610c23bfcc33059a06dc4e043cd8da2033406580c70b0603b425784a708a6175c27287010e121c1c3bf83cd0f133d7c7bf8f7d1d46394415b82e1008648ea3bfc7070e121c0406680cb08a61dfc7b18f611c7a3a4c15b96591f564f9a3bfc0cb019a1c2438384532b7a3dcc021942f108a3ea4ab58e988e2b12bc2538453217636446b18cdb198a363403282b7245d1b4625387150da240f23b1c4532a811b4636880c68e2b031c368838901da031c22996fb2a825cdc40d86890d02)))) (q (q (ReplayFast.packedGroup 6 0x1a1c24b8c9725ae34542298d5b00be00f400f94a11a6e098c14b80890a4620e465e8fa90192513c66a468788a60d5400f802d004e00c43bf85e52e3a35ea1e7c6d101da137c270827b096212bc22b8455005a129c22987f92e2a16fc1e797412e52488c3bf971d0196025406687891dbe14e46bd90a922790f3e36880ed09be1fe4b8a84e1090209ec2588457094e114c24b83cf02ea0ffc3c68687249a17ac3ca853921ce3eb4378834d070655d23cac0430146212483e884d11961b44076848120b613ec92685eb04f6137c25787f9094e5c542df843b0f4e114c6f38f6f1eaa3c9490195b100be0adc1ef8f0f29b63b1a3c6c4af094e5c542df80c9015a44f429c8f6f1e4a0ad453146878da203b426f87f92e2a0f3c0ba8497095e129c2df84e10f4e12c42248cbd1c86330429c8b0721ce1eec3788e412b5639221e7c6d101da125c32584df0ff212043ca87990da203b426f84af0ff2129cb8a85bf0f1a14e421491150d0e1eec3e6853d160e0d8c66080c9079d1a1e3fc86d101da137c2408457003e115401896fb0d0e044c54980ef19de42a41d0478d895e115c22a80311aea390c6bb80c921522c1c89e8f250f7605b43c64799895e129cb8a85bf13de27544ed85991aea35dc583879b0f765bec4be47958da203b427089e701425cf4257803107ce1f340b894aa8eff115c5da46d190121fcc368471d82e235cc4f346d18e3a1d443b7845708aa129c40388050f9a42a4272834909021b443c2471d900e129c40287f3095e5c542df871d0efe1e547928b0d2e9a2cba3cac4af00621af40b889e70f1b06540bd8eee8eff1d4440384a7100a13949c2827b0c361af401986bb10e232d235dc27b0066007c12183b50d751c763a8827b100e129c40284e50c361af43b7801f0f760f1419283490f0a19fca50871d076a287c1dc8d0c8e3b1d4413d8807094e2014272861b0f760f1400f83490f0a19fca50849706ae12bc22a80310b1614640a892288e3303bc753817b1d651c562e68e4088135cec585427b84f6137c40380ec875328f42048a3484f70ea43ca8771064a115c22a84a70fea1fe43f987c90f861f2cb9f93ed09ca2a6438a96fb0b0a0ee435f87190e3a33e413d838915811c761ab801f0b8e541238cc45708a65b8c34186e707d60b1c67c80ad238116163e585848e2b120400f802d004e00c422985e50e32024c04a80cd2df6541438a4719803e00c4013802d08a617941a482872db234e41dc86bf2942323c5118a25076228821d4c7b90f860ea41e283490f0a1ee41d483c5094e1c1c27284810f921b4624b8687895e129cb8a85bf2df60d241ab801f02a254146b68d751ffa33aa1d4c70710421f2c1d486d10d0d1c56b6c8b288da35d1c41046c7812a0a1a30dc4570cf2186a35ec3170f360f1220ec75908391aee50f83b91dfd1a1e29e93ec8cd3277c4d381ef158d17263e583a90a7a5d1c9f6453d8692111a20ec4572ea1102617f82f914e50f163b78751160d0ee61dc8aa7078a2a321f7c45729fd0f4652c8a97145a40a458743c7951e288417e8a70876b101ca0343a181de3acc0ca8ec487130e244e483b515190e261e383b113990b26b5d82c886175b4c58c427b880e3e22139c4af094e1f8c2df42138c2a47ca087c01f015e00c408c82bf2a7a2bb429e8a9a821712c42538d7321de383a076c4570216043c07687590d761c2430d412382a6442c9f440ed821e042c13986bd0426043c384810f01da031c257801f004e129c22984e32a822074b8a85bf0132032cb82812284e7043c076830b04f6043c13a810b0bd603b406384b1095e115c00f80270062114c21d881708861114b8a90790e120e24b7a861b221624dcaa082730e3a162404880cb019a0d94aa381172c46568409c90c90376470c7654389896241e43848332824714e4091427b821e03b413d830b89c6207213dc10f01da031c25784a708a6205cb8a85bf024614e407684af094e043c40b97150b7e031c229913d0e12032caa041239eaa1c242418f6c821f03b4258845708aa129c229822d021e192c13d86870246206c40c83ef0c921bc4b7584470baa0d3c29a8a352d2a03041e7412388aa129c27285d5021e09ec343838904ba558c085875908ae007c18581232ac21ce43dd879b045a12bc01883a1209e05ccb9143a1895e00c406480c102e6349c4e789e68713043c13d810b0eb2115c1858123096231cc343822d01da031c25384530de219241af835909ca203c1c48a3d053e04aa1c4c4a709ca1754ab1845708aa007cab0873927d21e6c257802700620264065908903c205c4b914123821e09ec34395630616042c07684b108ae129c229952b0f921ee41d493ed2b7e0d5432486f105da03041ab845508a60ecc865823b101e048c20482ff2e8909ee087830b045a042c06384570cd209ec1c4827f27b20e843ac86230f920ecc048801f0062045c3e483d127da33e457843d18122007c01881170f921dd406681b907a10ea61ae835327d90e86116838901da12bc018881b0742032c1ad8429084a05cc2e49722871309ec085810f0cd20c2c11680ed018e4d341d087b70712208422b87590c46114c3e484550766175429a83d10f72114c20e858507720ab45258a4707525d122c2cd2d1a624fb220ecdc9090a3c2a1e8c01f0062114c05781191c1e) (q (ReplayFast.packedGroup 6 0x1154223834f06f60e0c86593e90d06552439d821700fa20ca10bd3e9043612c436284af0b1203b4240827b042e077c7b48f231d8a0ae46f2421794d6085c51c41df843612c436284af0b122bc438c87ad03bd036608585a901da0f3c2158771003e00c41c290df01260f340a8835701b2046419a8b070fc24b6206cc5a901da024c1c280f504360d0425883cf0856437c1e686690d8a05441ab83af021612bc2c484810c961dc40ba81a907ee4b643f08b070eca185c2f5867b01b249341e88a6b14a215ac720410b8b5203b41e7842b003e009c253810b21be024c1e68669222a031481a81a9019d19a600f80312d160fec08c43cd8b52503c076410b8216086c1a084af0b120f3c21587992d160f341f2c3fb1f110f3610d84af0b120f343ee8b11136607c44f643cd879a3b12085c21b068212bc2c483cf085612c4362879902161c64578410b8f660f3c215821b068212bc2c485a90cd21e6407680f50c961dc400f96e9165619ec379873d0ef2258448b83e507ee56fc057810b13cd0f962d4821b06822cac39e80f501da5ba433d864b1e42077c14f89dd05160f9452347b384360d041e784b10cd21b14b588f288cd310ac1d790b521e65aca2d4c7ff079d0d0640083ce81eb0f3c3ff80ed09c203d43d983cf0856086c257801f005a009c01884530ffe437c22388030f320d341bd83830b121794b6c856d1f1216a410886691c2227644f4898d06822722334c21b079e1ecc07a87ff0856111c1bd8383095e200c2c4801f0062009c0168453069a1794b6c90df0f3215b47c4834f019242d463890328b5312bc22b84550062054c788876513762a640b88c188adb4fa40a985a881eb0f3c22980f50cd21ffc07683338126126207ac3cf10060ebc3d983cf043620043ff80f507ee0ccc59683f707f61ffc4008b2b075e2a7c4c78961115a245c4de87b50422054cb744333845a2bc40efc56b0a0a2c3c54b898f06da077c4e5422d84362cb207ac21b01ea043e3ee8af713da15b458840f5879e1ecc3ff8801043612bc2c4810f15ee27b4598822d2216054c551821101ea5cc2116c21b13da0f1c58e8e111ef249a4a9e410f879e20044f387b7079e1ecc3ff8801045a086c25785890962129c018810f02a649a46b9817102da0f8c199971b012a439c377410f879e1ecc3ff8801043612bc2c4842b003e0f1c7088f79015e5a2c08747b7879e1ecc3ff8801043612bc2c483af0856115c2298643165a1f744f38b210f7a1edcb7483c72d16043c70847ddacd25b544ec47bda216054c10897248f6f3de47ae86291ef51ece1e7842b043612c43ff80ed0f6e1ecc0a487ff085612bc00f802d004e00c422988012d16200c16280ad0b12437c22390b502320d340b885e52db230644f689c9131a27644ef80f30ad63b3a3dbc4b1012a0e0c14281490582111a3d9c3cf0ffe03b427083cf0ffe03b4240842b043612c4257801f00621b04362968b1006162438e87b3022e0464b9790de8f6717ac7088d888e3b5a2c2578457003e00c422996d90c8e0d34223972f07c6046438e43cf879e1e7e40a84df01d91e6600f8031022e19a48794719ab063b2a379ca3915160be453543cf894e0f3c076881309c91b461a791168d7712c4b6e83eb8cf21b021e7c3cf0436138440c84af0b120e1c2588033003e00b41f5811f0f0a488cb6e8753012a090ca868b1887d7086c24083eb0cd20e1c3b78033003e19e424b867f0f0222cc33486bb043612c42578033003e090c13d8a1f13760f8c07787a519d62c1a35dc033003e46241fb83fb143e09ea334c01f006242ba1f5c76f096212bc00f803108a6024c0a68f8f09320d5c3c08b070f4a0f841f28118879f0f3c0499118879f086c25785890902138440c8387079e0fac0da96672e1d0fae1c3801f0062541408b87572c8a111a1e7c21b10320e1c7d68031003e044c257816d079e0cec38c43cf936e26340f589d4878f115c229971d208e31fa1b5c77f0066007c1218f11143e12bc0188b0d076a04644f38c1902e21bcc1f583c70ada5a221a0c0f32e61086e01883cf0eba1d6c00f845308aa086c9fc81170da203b426f9715219604d41ad87f90f8a1f1c27084af068206d4a968172868300c400f8117074226dc33481eb1319086e36880ed079e1d6c3e287c70eba120400f803108a60d0408b86bb019a1264325821b015a0e844ea89e913b626344e4836b13b1086e35d80cd00620f3c3ae875b003e0d0408b86d101da1f143ac84810066091410d827b9b923ab48f68f0c8437007c1e787590eba00cc12286bb019a00c43ad8341022e1b4407684df0f8e09ec50f821b27ca1e2430287959bd61e360a08eca8f132c240fa8aca8437265c4c9821b13551aee01883cf0eba1d6c00f8341022e1b4407687c50f8e13840dc842d9c1e279a1b5c12106d603cc81885cd1d890d0636880ed079e1d6c3e3875d0eb209ec0499119068210b43e382cc885b007c1e787590eba00cc122827b0eb61f1c36880ed012644641a0871f00620534a44811906e610b435d43418066007c01880c9029a52249fb9129023223f405683b9048a3ca41b982ed06810f3e36880ed09be13841e788212db61b44076827b09c21a1c24b84810f4e007c64b8d83007a4b5c68a87890bd619ecab082970d2653923c4c6d101da120413d8d8309c2) (ReplayFast.packedGroup 6 0x1ac23684691e71036625886c1003e00c4142868104ae0dccb479236818f00cc00f845304864ecc3448f110a765b4c56e409188aa144c3aa83b300d602449d986891e79024627d96fb0766580c28a973708aa144c3aa801f0062024491b84b108aa129c22984e5019a032c2ea8535018e5af406c880308cd03662298457208e09fcb5e8091004e00c440d81670fd204e47cd40c780d61a044948e8d1e9238dcb0b8f4280d71154116806b01b20254076823b0bae5bb4116806b01b2025406382451d490366122822d08aa036406380ed04761d8c2eb878107c1036626f806b045a086c06c84530476208c083c0950cfe1262035c2b9045a041c10d80d905e61e0440f806b096209143609721095e360c58381090fc616247b78f690b9a2c32084c4570436036415c82f30f0211541168107103e2a6403584b1048a1b04b9084af005a129c28985192d4a520413d8f28820f042c0838108821708b412284df06850426035821b0962091411686c1003e009c22984df018e026409540bb8fc6432c1ab8b0680d70ae41798783045a02ec083806b07a22bc422c9405018d01ae05d810708a60ae410d80d905e611549fc8781045a5c84122835702522c1c0358b1d15fa2844576810909be1ff44838af8821309145768afd04362c742578b0904e616242cd9706820f0ae410d82f30f0212bc22a85130a3204244d4406b80d6181410d80d905720bcc3c0822d2e420d5c58380bb0252114c22a93f902760914b7484af08ae00cc00f803115e2116406384df103e09cc2c48a9902e605340858341015a041c1218f0d1c463c3c76a85cd204d042e116810a80d7086c06c82b905e61e04116972106ae2c1c05d812908a611549fc84a7012601ac063951b0a2e38aa05dc22d0436115422982b901b20bcc05d90cb0f025c841ab8b070a6a1f8c1a3c5d5103d02ee122822d04363c0c15c80d905e61e0422a84a7135e0f4451a8605159e2c0417e83cf01760dd41a3824d164219b4063951b07c3144c752437588ae115420d8417165e2a6455b40bb83d202ea1a3c1210eda08b406c8acf06ea0ae43258347112609c404180c709be07d458640bb942a03042298311061e356405d8cd287a309141168b1885e7114c22b822d0436036440d82b9048a1a0c37382f2879b0f3456743cf845a0f3617e8a84868308b44f342cf9632194459042b9859e09141168033003e0ae408f8243045a00b425884af018e488c04984df048a086c360950d048a03643c489aa859f08b4122801f004e120407687630132525c752422d86820b3c06c822d102209141e684e1018e4a940fa8eb0879b1c247fd822c87432c7c3278b26859f1c2411683411ff60d04384845309c2031c12282cf012255021a0c709045a20443fd8245095e115c019801f004e129c22984e10e0e1c0406386432e2a047caa085bf04860264a4b8af91d6254342298a3115fa2c5423585990cae3d7a122c245068219cc33a80ec86830914253834107660ae433c951a8683086c596824505721994253867904761ff42ea951b018e0d0422a84530a6a12c425386eb15e22cbc5808b2108d6241c7ad8f53142a1b3c2b88a85195a279a1a0c4b1048a0ae433284a70436036433c823b0ffa1baca8d87810f065c84257801f00621e94adf8b0706ae0d4c1aa8af119f2045c0a880cb05ea577454242b984360364076828b89be208a13dc0d904365aaa124c065123d091600f802708a6091406380ed2a821d4c3128fff01310916122821b01b212c4257801f005a00c426f84e1244616244118093019a1d4c30d86bb023e052408b8f890859091622a875f0a32144c22b893709f6086c06c84b1095e129c2eb870709ca05242c696a510465b742408297015a4f1cb958e2c81b30364409822d89c203b2078c4af0b1a007c01880f10a4d03d6258845707ea0cc4aa440d984361e7c11d80d9095e007c01880f101ea163428a8111012644544f3810b961a079c50a40f58962086c06c80f50ebe1b043cf80f10476042c40c842b090213ec0ba905b03be5ba40ef822d1c8e007c617848c845b007c0198245088e0e0c50f8f1283bf0feca0340f5843603643cf80f101ea08ec085881908561dc424084fb095e115c22a8a990a2614646c3858d035a06ac0ba853d20b62c1c3f18e2d1c8638740e0914313fd042e3cf80d9043612c425784550ede1d543ff813d0a2614642c681ad034214f487d8b0681eb086c07a8b3110262cb207ac77701da138411640f1895e26e42c6973681b30f3c40185a901ea192c1e7821b0216043c0ef80d915ee2bcc4ec873d0ef2258448b959b15560f8485a40d9879e0d0410d84af0b12036421587990216043c76289e701e226ba0efc10b079e10ac06c8799043612bc2c481df075e3b141d0821793b203bc4c680f31391077e07a83410b52086c257858901b2042c0ef83cf08561e643258ec51e4603bc4ec89e9179209244e441df8c96086c258801f0d8a02bc1458e4105563da2085c3cf085603643cc85a902160b4c10d8341095e1624076848101ea192c25883e50d8a085c1d783f703be3da444a829f2e4d077e10d84af0b120f3c21580d90f320f9410b83f7075e03d42d483410c96077c10d8af716622a8c2828c40842f03d42d4821b068212c42578589079e10ac06c879907ca114c22b810b0dce))) (q (ReplayFast.packedGroup 6 0x1ac16882191e7e08b601584e10466192c015822d2dae0c2e04a915a85a300ac035801f0062046426f84e11e7e12bc22a82170a261f242c64219830601ac25882d1066633946738ebf27da1c0c18582188667060c0358f3f08aa1c0c18580ef0a32085e258875b0ebe1b02077c0ef042d0c2ea07802a85a300ac2298333030601ac7a68d4d1a9e4fb401584b109c2086610c86c0830700ac27081830d5204e401584571656298cb9a8a9f05a25b5c96d8961115a0c2c1f78623165a1d7c57883432d0a31044d780eb281d0d0e5968a9f075e0f4c7c389e686171aa40c18b2b0272298cb9a82d12dae28d4126830b153e4b6c4af897f125617ac108861712b60d0c3d386b7128622a41b38acf079a0ec4ba543678c4e10ec3fc8305165e1b3c9bf87130c5d0d0e54f802b08ae115459683bd156e2a64193c4df10310c2e54f92db12c222b44b38893146a0db422b877f02a624dc1088af112b609c49368327075e5cac03e80eb228a26ba168c02b0cf65c0a145c0950931094e015806b095e137c24b85891e723c046ec8267147228b42b58a28845f12bc2c4879907c9086601584df00d612bc00f80310b1a044410c810f1e71060e1298233005601ac13d96e916562c6439f85d90306182c47c896113324b6c3be8a35153e0d9c1bc8095045e0a04a4489ae8307094c13d8b2d2dd2060c11986a90c4e01ac257821105a202b414586831e360d043d6858d1e850a2e13d82532dd2060c354821105a202b44f38b2d027200ac240806b095e098c04a834110462c342c6843b0ade3c646ed94cf0611094e01584e1030608cc35481390c4e01ac5958b1914c6176439f82530d0628d46a683411332259c493860b04220c2c1fc827f8eba5b6c41042538e7e01acb2b8a9f25b6259c493967b0c15024601584b1095e00b4048410b88aa1d6c085851283bf01ac6a2418384661aa40c1827b00d61f341d78139095e00c45958a630806101c1f88a9f13ce05c462080eb1825060e01586270466060c10884e100d612bc01896e903be094c1a0882307f605c42c68ee51e8605f44f3425380560f8c14541dfadd2094c341802b012a0ebc354806b0962129c13f838303be447c14086ef06be0b2c06485c719ea146a1a0c4df005509fe145802a84a700ac1fa828a83070ebc1198627005601ac25884a704f6060c7888683012a19341be828104a61bbcb728f08830709ecb7483af046604e431381830d0608bc3264183add20afc015848100d6114c79a8e370306098c04a92011bb9060e15f806b095e00cc00f8031048646241f4833102e2060c4f3413980560a5c09c821504fe0ae42708f02867b01ac15882b51df90bce03582a517190ae60358f3e84ff04e414b821500d6115c22a829f1aa2354c8549412848b01ac22b84551a1e3bf468890a88467189c01584e12e390856258962a82730a5c258824520f2091409c8263052e00ac035801f08aa10743dc82152dae558430a8d4f289908562c2806b0f961ee4015841d052e11549c18233208a0d4468889a5042909ee270802a827304e4122c06b1d6908ee1548f1c827304e414b802b00d612c438386c5146a19ec6a68d4f27d908ce03582a11a1d04e614b81390e0e08b6325806b0962115c22a84a72dae1b149c187590f9608cc11693c32e524fb43fc8a9907723492116c06b2e7e192c0158d4127da0d2436341398c960a5c01584b1095e00b40918091812a488a015c06b08ae114c04881390c961c1c3808f3f0c8608b401582632b0e19dc14f8d56845b024403588130ff604e4325845708a61c0432184e307961c1cb7b83a108625c547a08f3b1e6214e43148408805700ac09c822d0cbe1954591422d946e194c519402b8272192c0488453144e2b9432a83770cb62b7c56e86df0dba471453b8ae90d961be4210877f15ce00ac9ba421380d638ca0b3c06b08a63cc209cc09100d61c2479e40c780d63cea048c23b15c601ac09c81670ffa201c2eb85d51e723cec04880c71bb105460c996ca818f12c4257806b1a8a35242298f31090e3cf43c08b070f4a0e4425e8449165a031c79f87ad1e2e0e8c770817d0d264752063c06b08a63cc42438f3d018e35146a48781160e084c78082671469031e229806b018e3cc2048c09100d6059c09c84531e622b8c00f80270132031ead380c6812308ec0b38ae30122054210dc0cd1c6505460a8813b0baa01ac79d806b0bae086c79c415180d60e3409d88070ffa114c7988d451a92172c25884af1bb205340a885d70baa121c02f81291e723cec79e822d0f0227ac5838e890f4a03241c88e332696444c422843f1f4e3c5c641917b1dc1059e229806b1e6208ec2e5809102ce04ec2eb85d51e723cec10d8dd9029a017c11689eb1d120324719934b222600dc4228849109610fc7d3907d21a63c5c042824504ce3c02122c06b003e0cc4a2993051dc108b6035801f02ea064c0ca817d1c663c5c77096a7015d086e229806b1e62032c0668e891c6601940c992c082cf04e4571809100d62bc45958b01135e0cf43a096a909d2259c4b088eb11f614340a0848e8273114c11d84550baa14d2085c7bb160d031eb798b008123031c0484109a4ce4ed2076c24301b30c2c78040c7894e40f2048c06b09621154b7d83b30a261454b9b86c10eaa024479f80c72dd2036410880eb0e76) (q (ReplayFast.packedGroup 6 0x114c29a80bb2e29009e048802b08a6041a00fc01f012200ac03580270cfa2b3c40a87ff161a10c4b8a8b2f2e9a3cea013c09104f6009c1c387ff2e8202443c2871f0061009e00f827b159d007e00f836f06e20da40138091005619fc33e8a34804f0244013811f1441009e01584e1012e26ba00fc43b012200ac03580270fe6201404980c701b25d04b94801f1a9a02546aa401f804e1154048876f00d6115c85493ed0876031c06c80930ea21af4019801f023e3ffc78b82431f0e0e2206cc29700d6024440388050fe61e9c3b7802b09621124253866d1a8a10c437593ed078a3cec7a08f3f0f76130c79c854126bd031e04980910d7a01ac3b7802b08ae00cc22a81df2152031c33f8cb507723c5a063c06b0122201425880930d861fcc01597412e52031c7a68f51012b0b3c1e080952115031e04887f3100a5d04049802b0066007c0638241012a422c0788a62818f024440284b101261b0c1798a62812702443a886bd0ede00ac30d87b90b0a1afc19283b8804f02440158027012619f408f4093804e0c54048876f0eae2c1c015806b08a6031c3368f311a86351c0498f4101b23cec3f184df0861036622a84530b2614d418a80910ede1d5c583878716420dd4580862d0c56148494f40c7823e0242013c02b09c20364048802b004e1d4c30d96dd018d009e01584530516009c03580ed859e3cf206cc091005601ac019801f0cf219fc33e80ec818f10ec035972b1e2d024e25884a72c7900c6048876f005601ac25884af005a488c79e8d45012a0b3c3a98b06804f02443b7802b00d6115c00f802d004e00c4229971b2e82179432183550fc22c1c3a98f3d2c9e0362048c0c7012602441a087071045031e049809101ea16140638acd01de0c5418b8a9d07622ad2077c0f5018e03bc585809100d61f0c25784a727da5b6c3ba90bb164e2bfc2cc8d4a81df03d4063880b1641031e0488773018d024e04985c90121031e0ef93ec8127024401584b1018e200436286c1024604e409e809306165b62049c0c70962024403588010d82048c09c86c50856200c3b886a9005612bc22b801f005a009c01884532e36190c2f287e106be0d541a68b07042e16240b3810f05a23aec0778093029504f606384b1012201ac40086c1024604e4362842b10061dc401584af08ae114c6a6813d2e36190c3f08b07042e16247a1810f02cf5cbc86f822e827b03d40638801164104e604886a901ea00ac22b84550c96184c3338a9916462c9454e8ab50f1e0ef4ab7412386f612c436283f52a49031e01584e1064d024613d80f500560244b8d8b208123024407a802b018e199c59040f18962129c375806b078208ea063c0c700d600cc00f824101e25ba4b5c8f0681e3031c00f8033048202449a0806b08ae11540788d511e0e42a479482a114c503c6063809126821a0c078801f00660904325845708aa114c0918315064a1d741fc90a90f0e1e6c80c813d069a0dfc2c082f30c92264c5288a6714de292c36583c3157a53f2091c0c7003e00cc1208a1f048a0ebc19e8a6281e3115c22987f90dce0ea2048c0c700d6115c2298091024631fc09c80f11a9e15b4b7486432e821f8419240f181ea2c82063c02b00d612bc22b84df018e025424b80cd01e2059c3bf893710321624215871d1e79059e06380cb0056033424b809500d6114c63f81391e6a38dcb648e8c81e3031c0158497012a137c22b84552a6a04f441088230d0e407485485872db61f141b540c781ea2c84015806b094e059c26f84810962115c22980c71f221b9c908882110320ff416680c91d11031e1a184a7018e12c422b8453042602b44f3818301e20d6432487e90de1060e05680c90ee600ac26f806b096212bc22b84a70062114c1a4834d0c92253c4aa9553160e05b40c188230b1a1114771418380565c6c3b9845708aa42a416440f18056137c1a1971b0306279c0788215161a0f340f98a24842b0ff422340f18056199c035971b09be00cc00f88232d16090c12980f1222a0bdcb698f00830700ac25384df004e02b406780c529620ed441140c780d6114c7988297018e01ac6ec40c78056137c07a848100d612bc02f90bd108a237ca18946708e612f428f80c7237a3d0209ec31504fe208a09cc06b078e3d3207ac233027a00ac258814900561384116813d027212c422b84550d821d8411c80f52b7e1e1c10a952506f6206c54c8b2d159e2adc1db8182842b04e4258813d0d8208e407a95bf0f0e08b41d783f5030704f40c18b2b165a0bec56740f589621b043b083512e42549407a901a827b04e418a862700d608cc11687cb27da0d446a789a50e06185410a96570d0504e6119813906821f2c38381df27da5d1ca9a41398056138410c823d015a08cc116813902ea01ac229813d1e6a38dc1a18af501963a321a1c453093200aa09ec4b10d8200ac00f80310c260d0c08b84df10460fec09e90de868712c43608c8509621b0430a80ad10460fec163433380be0c3601b90812c0908f6119802b0962052209cc02b09c208cc1168219005601ac22a813919ca3af467393ed1f46137c25886c10c2612bc22a88232be20f9209cc233043212c4257845502721b04362834110460f9418685888273086411e82330f961f2409c802b037202b45208a5101e6503c4c9423380d6060c79f42198306) (ReplayFast.packedGroup 6 0x301a361c469277d19deab386768d7f1a7429b84f322fd1af62ad969e8d77122491846b78da23e52357c69d27951a1eafd80348a3b42d428e9006803f02d400f467d8086341211ac55d0fd9073e0e782348cf71dd46784677acea0bb43784675886e10cc37843bf877e2e8c5ca8b9680db0384029806d023119ce14c96268b5f17fc2d7416585360592335c397180919a60c7861a8ccb1e8c1d3465f82823ada32dc14100b2587232ad0b50a3a0e9a329c0790a351946027819d015d193e1af85371df1193614b930c8c93061c323c5472165190e02c815086fb469c1be462fa9a647bc43b462d82fa06fc26285cd0c56515a2d7c5af224d18ae440887f10ea3ea483146298096149a312c34d088d188e16c81c92929186e8938911043117f613495f48bf75b3c78b45f78ea61e122c7c2c70d9114d650085350aaa163a17ac6c10f4e0bd20e5c55904fd060e2608065030502ae0e5908d0006478a047c051013657b4055808f0489179614d8bce8b930c6c18a83570692574a2dec72f188a039c80545af9fb64c822d4c0d1268d166e162949e8b2f1b0464985888b0f09fc2ab837d0df2184430c96248b0b1a64abf42f787820bda2c0c5610ac641120c1c1bf030515ce241918a8ae31734a2f456f85820cc48b2456d863a0f7a29ec0b1019d14e6070819f0231149e04f80e10069146e81d86ee8a2f173487e450d8e323cfa1e5c053022e56e41e544eb9c8238cc2828e0c89731f9c2ea85c4896b00f4505845e896300fca1744af830e36f209ec4090279129e3148d1e893f064c0c58ed0891f1f4cb09448da83e11de288929a88db0b04ab6446b8f5617dc35743278a960c9a22dc5fd0a06116a1bec6f906f911a600d93f0878f1a841e344678d3e533222bc6970dad1156381942888a70a5c95e44498bd658ea218cfcd25e510b62ab823288432114a49412f825e078220ec84d113a517220dd5b50d81102642388971991100e34595c287fb1a4c64643f98b2e21aa1fbc69d198d0fbeac092e287d71fbc37843e59072503211bc03d046d0f8621f829b21b10f4e14d83cc86330f0418c43d19b8e17ec6ef4015808a00521e7d2f511a5072e03281ca87430e8442943cd837e0e5c0bd84a2879753b498743c994863c4a1e0c4d707810f1e2ae8232821f062408743c589b256da17cc2f9188d0f0e1609368878315743528232877b098c89143b9858256121dac1411c190ece0a08e5886db0db48ee43a98fce500447743a190ea225c251438989ae154c85d809b047a1a940d5913b26a90df634e91f482671a7437b813309b64f0a1bcc43f21fd0dde89f8852849f093c08289510c5d0dd62a984d904650db614c82d9235e214a1b5c19d06d30384962823a86cf135c9e290ba868717149ca85be86830504ab9433da1220b84aed433985b64baa193c69b11710c960a08ec4862341148f2430b912e3924a2e8e2285f751747b542f789ae4f0c7ec823285eb06544668cd685e71f0c82042d1887e4362114c5af0b7a208200fc01f04510b3e00f8eec8593007c81b42b9803e436a097c01f025d04de00f8136851b007c668428b803e4c1a128c01f04a1049e00f812684ff007c7f0427b803e11da139c01f24ad097e00f95e884b7007c90e4253803e1ba2122c01f2139090600f8796847b007c9b5423b803e4a3211cc01f1f95089e00f82268467007c25c4101803e040201ac01f006908be851866b108908b615893ea84270b04a1440c3803e364c0619048806300c432341cba0d647f20b2c2d9072e15340e5923910a621d444b821302c90866282857282af0ad40ab42178d2e0b6c14d93170a8e127c007919c8427003c14641df8866415c17a4183a36e463a07dc5fb04d203ea0b3c7a30755055e24f943c8297012473b413d928e3eca09cc70323e904ce00f869d1fc21bdc25a91f4824717ac8f2411f8d160a4a087c6970a8e0e5c43e8bfc82174a5c93c41078aa64d4a07fc19b22e103ee35b821f07920c2207ac31106262092078ca6d1dc103be59e81ed03d207945a140ed8ebe44ba06cc5472159031e0d593510136156405dc01f01c2013c947816d258a0784aa98129026648dc19c8110812f1484275409581fe000c07d409380ca130493a800324b9024600f81a10ab2038497192c52092013c946858d262216d4035d5532b2e0782019d2530fa64a12018c01f04b6097c01a402d8cca407a015c3692e31009e04e82f0803f00ac270801f0e76024401580270d52186c58c802d012201ac40480c701b2009c00f85f71a9a024a016cb2d003e1cec0158091004e1aa430d87451631009e035809100661ff43ff8027005a00ac25880311e961b0435d8e532e563c92018c01f0e7600c4048876f00d609cc6a28b06806700ac26f8027005a007c39d8091005601ac258881f08620e1c7a583eb0f0900b60358091100e1fcc2188f3a804f024401584b1094e009c01687f302ae5ca2016c0270962025400f873b01221dbc01584b1094e114c33c96a10fc24edc5834027812201ac22b8453005a00cc40480c701b2190c01380ec806700b401940958d820ae2016c02b09be164c00f873b012201ac25884af08aa00b422986790a6a488c3c280cb2aa60bc467a89f914fe166c53d4093803e02443b787450e962cb40858af0806701ac25886c11e7d00c6048876f08aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa560d2870b052a0a5c1c8948d00364d12312c4270c49264e21f82f111f1077e0df81771666077c59b498d807601641339214852b131c34b82e704060a5405c48f9875e06fc0bd89292cee201229ad2fb10a5123e247948f0a6a3a2474c8e7f019a369c47c8e9b248a0694a638e6291f31a3415a917491a32d942708b6090c309bc06a88608a6b523c06685351bd23c9c3bed19b087e52fc42c4535819a523c028877d11a20694a469245052e14d2468d48f11a114d629a8d651bd523463be88d111ef00f424496ac91a33754a638dbc8a6b0b8429a8d611ba91df66ec88f91e2d179e06384cb06d114d615a91352426542a27cd13925d9123e24780cd11ee369a247c0cd091e3c444b38de8891f23fc6e48f0124f600f42448cdc86173b2c77a8f3f1bd6122495b40b79c8202dc185412f91b22374432884325a502de05b80ce8203027c2ac812f0bce361a05bce01020202dc24784c92309123e0808497016e1854382827d18e6123c170948b098e013471c8e431c5a019434b81c9053623447e98e1d03fe04bc27c40b78202125caad8101092e38cc7238e3905c2112c3468065067a1df405b8e2d1326265472193130b2a38740d387cd0a6a26324cac4cb2a35264e3eb853f0a3e167c72184cb0ba216fa30fc5d7290d0406700804d0d963304719861f1c3e519403784930c4e1a5c080461f9c8a0d6671c95a11f69040608092b9013e3872080c61f006a09ec27a810085731b2c01382e114e904062e885530c3e42e415c95c10bc60d341ac825725aa4ed4080925e86170c2c067499191fe3672185c30b1c01263638485d718f10c2e4c684972ab60b843658e391f620c2c429498f892e556a4c6ce45130f23fc711497d8ba25a1a4b3c3772335258e6cd8e33090a38e24adc03d2336214c46a895b0e85258671984891b35256e29f92d089a313442a9823292ab50d40b943b98c2a0ee24a8c27d18e523f66848cb885f30be447e49399e2e474c7704937a8d218a2211c7cb084524a65bc8bcc92470b8497681ed0609245e2ac891690171414405491f8a0a3ab2404c19f10111fa624087e8922f06942c64911815a4902486c54d1b791e6616c87991f71218601c8861011523f647e8c2290fb0e5c43e4907abca388a481c55f046523fe13488fe919b0b6446648ff84060a6486748fda52630da47cc29b1ac923deaf28e7091e30b6c74e48eb8fce57cc37684b308ea46f246bd2d90189233614d8397183522fe31c84d3235601dc29b46fd89ae1bf245dc89721a902460d29245012122cea648dd490670a6c34b8832916346440fb485190a25152457ce0d0a0a390244ad05929790da62ac81a106d1224e1cb8b7c911f59448cf46fd8fce1bf437548779df617fc76b4871872e0aa4abd48338a9a4e62418c17502fa42fc70d42a38546080c8ec93e6904b36f440ec1bf0e1500561528014902f0504756425984b20bba409d3b122091e961d285370ac205b23d1cde703921e923d0c1bf01b10fae3d087a2874f0e9c3d083ea90230504760480f8d16323207fc2bd01fd0dae2af836a8f471e8c119480d80924a1a405c0d5008e151c0be861b224e46c40f5901090130cc40364805974e3072401d61105c2250c454913482df157c0b74801a5ea2114a4d44b190b6557a030c0610961061e2a38187274e4e2a3ffc2b710590ace1598f168ff757ac76647f591ae53a23f7c29f2825044e91b96970225018642680611089052e241814a8fdb0acc8a680a688a7114c42947e98c4e518a3f2d42d224d1f8e8fb86c08d0f54d4ae2447b88f651a43434495809a12523eec4750dd51d062fc87408f7b01044f9400185c2131c34b829d0812380c42980008f731dfcaef4757a63a029a15dc2bb0eae1c3a3dbc1411d711ed62ce8b8280c3229c4a58fa900c10fbe0d2855926b216343e283ee8f674e84770412f825e41223d2c1c11b3d04be2ac809f00a60684962812e8c5713142a6817b0c55125613e84948c5718aca04479f8c0a52dc97b46638d1a198a3cdc35706aa01ec1224799a0ee24e400594b2800300047e7474388961d0c8cd479782ee4ee23c4c44b0e8659623c3c85301711dfe411842b10311df63a190908eef1314321c0370c8503ee15a80fa8eeb134c32a477184d24cd23b1c29d28f51d861d294d1023108b616c822c81ff066ca2880fe8ebb0724486475b8a82064c2e6941a8b530164b414015912e080c00a85a92721094612882808eb3554c9b84757801e3e7a3a8c4c51fa91d2615b826926c90b26288850f05911b563e6842387f6208a030c2b70d1a0b842638ccf1fea3f3c7ef909125da524436a824d24de018421191da8e87216c5e2474180860adca5a942e8e7f0b6c14e840921a10a9e15396c68e7b131c95a473b82fa086495491f88e3b02a4b2888448e275944ae346df8bd658c21ebd12107ad168e63d8be90b4631e22abc4b30aae1554a2686c087d71994803809f04650bae26d82eb07d51476a6b851c830705f40c1462d8a8e18b236ec7430dbd0f661ec86dc81db1dd407642358d4a08d237cc74f20a503962ad80e488cf184423346f78eda23c2379c05319491bbe18993328dd31db47de46e78e924f2236fc14326ed1b760d68d948daf0acc7f946cf89122922145c09f05151b1ea9e90a689f30cec12140e581ca13e217ccbf905f2) (ReplayFast.packedGroup 6 0x1d4479d46e585524de43728f731d96423c0c5884d114e0fd4ac1905b239619743b146e589264de415493af0c4754cc42689411faa4ac42628f6c855327141548dd91bd613462b68de70baa4ebcb1684811a7a37a2154c9c51bca27146cd82d91bd6523c6ea82a9013602c421f862309a2266437288f91b79188e21f82a91bce131431149c59396086c4e69379019a15947228e0d115e27124e6c0cd1c8d272e24980cd2a4639024e4ca4f233d27162fc804708c6236c4a092b08cef1fe433b47f38fe619b42a749c18f86133437d869d0fe61e1469196752c51059ea6b8167046526f604d823c93771a4c16c86408fbb0a7c3ee49b9872e0dca4dbc29f28fd26ce34990a48fbb0b643ee49b1917e1c8c8d64681892211f431c86ff0d0a3efc34049af8562080cad18e1525d112c638084cd0fce175425849ab84d242124d3c6ff099a18e424884790dd601dc8f447dd8606228c45088a5112e3ea483e8a0f2781194e26686390ca614aa2e4c2550631146e9bc80ce871306ac0278389019a172209cc04f0a36175c09c89a68a37175c28d47bf813e1564119479b8aa221123afc31d156107860f0875e8c9f124ca3486748b7316e43ee413981361e6c266869d04661bec9e193dd0271146e266869d013608cc02786fb278606ac2aa85c90c9e146c31f87bf05921642310c6771035100637d869d1c3e519431f87cb20f21b0420082c12b164a84ad486209353012c37d869d1c3e51943b0863f066a0cc43e586210d81195638387c90bae163432a933a8aff1a74266809b04661bec2bf80ad26dd269e24c95d0918b03bc59988c516fd269626685d5134a265406749a5a4d617543f385f70f961f0c34e86fb019e1f9c2ea84cd1946590412a873310421e141a7906d228117de266869d0df61bac360881f1032199c1c385f68ceb387c13d94648cab16342c893d509de1462019c559013e08cc23b803280d71a7404f84cd0466158c13986fb01c2067432a806a8aa3131437d8fa911e602e42d582d30fae1542035cea90cea01aa4d1c5d109961fe449785be92eb15640d08d8723be4b144ba42778e1209da462c13b03ea267a18cc7010baa0c6212ac4cd0da259dc38087e70baa4ebc2e185c509e609548cc47ef8fde43c23b9c04f02d91d7e26683688db70724527887f28bd05b62f3819d02da40d22b6c2d9039213142a080b9234a214a289c0590ad90f460d4804f015e0334a6080e12aee496411c839107d206ec35181112912083ca38805706e70b6498c90d482d706a402780af019a530405880e102d602ec089856127ee52241b991eb05da27841f491292c92144c107875f00f61a1436d953d07a11b6e16c8bdf189207945d54641898a1534a6a931287a30f446ee4147892611f426695e31c3e03840cf931b2566051c320836503a64962320c04b28ca387c3b986410a6214dc1b2856125890fd6249952283c313342ac952103c21b6c46243e391460c0a0b5c19d01c20fd41f1811102d63aa22b6c267143a089216bc56d047d051e025814705ae48dc683499f969e2f840f78b80933b027cb2d45d38162026c11e86e5053e0b6449b85d28dcb17442a984cd0dca267486145d38ba6455249bc0ad16a924be8aa8fd112f91f062e886308db7174485d43898ba20e221d1c1ad1b321f044be423b892223d47c641e1899a15640d080e12092361c962823b03c20e8c1b185d70db523d6266849119b123162e884cd013e2312472cd990f81135e1cb8182896345849f784b311ca12c42e2436b89ae0daa462c3c10db7156404f913b2c351ace26585d1047a124ca3286db09c918c624b8ac8868f1c043f3834682e756ec0b945b58e0a09f424a8c73025a55a219ec4c9092601bc49b40918ca2024451780cd02da132c4c6416d81c2067402780bb02264fdc8f5816c838f16d406340638d1a0b84263843f056a0cf489a9495114622840e481c712763ea447a86b322ce3f3ca778fdf0be2018c462892f0c61266e15a8b58917722ec4294997932e2db24ccc5d1291e0fba2dac1ab291e154c9a780e105164b8c2da8916932f138c5b74995892e4db24c9c4972a352636517836a92cf064c21f87ec9207132c14548258996240a40ec4fb22a919961788b6282db0674070816d0cca3aa239ed54d1bb51ae690696468a4f55b423b86b880f7027c03d85268e774c9c42993368177067405d470b890640aa153c5470e7506160c282a68b0b12fca3c4091945e02422a8c4cd2629153e266965286ef1a4c2c240bb813e02ea085c4d9021501ee093807a86db41147e44295968a138459f415d816e123c066815d06ee259c1bb869706da0a546ec8de10392430426484911bce37ac2e8936c879b10fc156830086ef15640d2870b1b92466c42a907d1d5a56242408f01090a556c785415d819a05749a8829706ee0f34517882522fa207477a43cd85c24d4414b84c7079a0164133947c879b0b849a882970d9637544c98dbc86ef4d4414b8d171a263b546e48f010e7a214c49d8875112e0f3477f8a2f1e261a343a1833904121acc2a7855125223ee20aec15d06ee259c6d94377876236f40df837725d90ec60a0898c82bb3b547568dc9037e1cf40a080d524ca05dc4298857210613ec046887521a63c3c82a815d03ee45541d894a48e174d44063928f258a1744b4383f112e9)) (q (ReplayFast.packedGroup 6 0x550c1a045d39eaa196c7a945c1802a1f041f2c57f0ca9048e26686fb0d3a0f9203bc077002a170413985d30142048a2faccdf0bea0a5c46984491fad170603b80150d66170476387411d891d262e6879a8e8317340e485410f364e7a2e0c6b3008601dc00a84cd0d3a1efc3a08ea724ba17023a0cdb52bae36c2359c0770ba727146d945798a0a462c9d485518b961204ae840fb8142522c240923320b606c440e4077802a01dc13980fb083603346f28dbd037e5854439441b84e6048e05889a481f70054139869d016226f44d24077802a048c2bc80770df613342e980a10d3a423c0c5884510963f9c07d8f651eaa14148648ca30bd6172c20d40fb91e63ea426686fb0d3a03ec3728ca31ea501de37d869d1bce37940e485cd031e15042a880768ba703347218e411c72124c4e4457982460054266869d0f7e15e42e08de72bae36f22e0c015099a1a743df83f50b6f3d54aeb8eea8af30054266869d0f7e1bec2bc8d9b1bce36f42cd81651ba915e606683f51c71048e00a8065024615e43a08065099a1bec34e965d211e3d94422857321923ea47b685eb1f62265436082d30fee348a2bcc0650d66019406683c99c8622bc95d8e40824701942608047099a1a7405887bf12d2048c0c5925a824702c4266869d0f7e25a4979885310ea048c04d80cd046636f429f84308247390c5408e1c81f73ea42e584cd0d3a07247f2855105a614fc6918233013e16dc56240778a0a234c4859127024615e200ac0771e7e005407d8077079216a679e826f275e12043ee43c98baa4ebcb16848109623cc2185c26f136d03ee03b8eb9002a01dc01c8f3b0682196c24095231e7101de03b8ecb0b5201dc00a805901f61e7c7b940fb8b5203ec03b801500fa391c7b9830b09124b2c7b48999079116a603b8ecb002a01f405880cf01f601dc00a807d0f2a05342d49589256e4b2c41c8ef51ed217044cc89b11eb116a637f84812086522c2e585152b06265a07dc0771d9603ec03b8015007a3dbc3a48f7281f701dc765807701f60052127d1fb1eb103ee01e80fb049e3dbc32d8f68849f1334a8d40fb89020d047b7407781f601dc00a824f1ac23b22127c24f096216a476040fb802a214407d801500fa05342e985650a0a14543d2848925951e967228141031e2d04056829f16b1174e07d8077002a174c7f7848911ba210cac445d3802a39147b381410a263c44a4789991e4e25bc77940fb80ee005407d92cb049f12049d740fb802a01dc3e086ff0c9603ec12785a989224eba127c01500fa053403b8f530282522c24092d70ba6266478540fb8b261b2c07d41c38722435207dc485098200f40a09589268620ec41c81c311aa3ea446f845f08ba3ec451f8c250be2093a03bc0771d8e01dc07d80150b523b1203bc01510a201da0d1c48923d901de00a80fb00ee3d94282807d0a2a390c0a68141031e49945a08ef1034602b44cd8f2487cb58bc1f2407781f6005403b865b1ac23d9a03bc01501f616a403b8d0110a621d45408eee80ef00f44d78077090a0d0203bc6ff099a13942e5805901623d4c0a086390a5622fc8d589eb00ee008c2798175258e1e924d7c4810681214605087c08f3f122490240fb802a35843cf80fb1d9226bc76040fb802a1e7c24284c10aca00f42258ce901f63b1a3cfc0151ac21e7c4288f6c8f3f00543cf8851135e3d52428c03d10a126be248952290a30d043ffc4812a451f0603e853c8f3f0054260848510a256223a8c60104151d2624483408a0303540bb908281f70724680906710a6215430085f111aa238c22e8a3f064e1bda00ac5011bb214046f5850101f600548fd8de08e8359746f340158a0203ec6f08015275e120425840158a0203ec6f080150a0236ca00ac0650a020054359cde51bce141495d401580ca1acc22585011bce49844298875150236f40d280151b92523c2eb83ee886303540bb81bf08611ace6cd85018a023cfc07d850104365b24798450181f6140435991fb1d811b9626281c90b9a15048e48fe48d6703ec28086b31eb2423c4258fe7109a25043728f532316456424093af1ea91b963a88f550f824ac47ab46b3a3f6140607d80cd1c1a14047208e391c8e22bc35995a11a7a3912359c0652576390c284c497275d14060668e0d019a391c71c8047099a50444c98e4485530ad421f87ad07b508b6302880a840b151c0df8fdc81f703ec6ec80fb040a37aa111c5eb0d0254f2102c2a90dca03ec1028db31b922e446f2420581f6376407d8deb0dca03ec1548dc90c0a26c44d58de881f70aa407d8f3f26f23cf47808269045903ee15486e501f64de4789950d13563dca07dd379055254f437280fb1d5a26ac76440fba6f20aa4a9e86e502a61acc3cf9533056e1ffc11190c9109a14242808d6f1ece2504453888d0e921d0435880fb040a1a4458b46b3a6f254f400c86b30c451e7e78690c91d591b9615489af1bb20aa44d78deb055226bc6d982a9135e1b946e48de50a0a1e7a372c0471b92181437289b18dfe1a04248948b13611b963728de8935f033471980cd1c8e03344d789c5819a38324d7c04726f254f47228e230dcb09a44d742a985521b943b1c0a10a791b9615486e51c3e3ae479f803f285e21344a088a7113a271429982b7092601bc02692e91f721d8c0ff85eb04c6026498f8242938b) (q (ReplayFast.packedGroup 6 0x2ae0e1957680f700b4058801503c2001c2af91fb1e7202ac78b87ad057a3c5c01680b1002a078479c8193000e09cc04f807b292606ec426909911960e441ed843b063102ae8bd81bb055601ea003c007005a02c407d896902564bcc4298847015652ac9c48150815702c44b492f310a6211c00a81571e7e3cec770817901560a5caff4157a7fa4e249f38ef51a06064414b86fb07b23b6a07dc007005a133400a80b103c203ec7988f591eaa3d4c37d841a81f7027c2668151008603ec34e86fb08a64f0c1198481090614fc2b185612ba2172c0ab841b0b0635d41888f6c82af3d946b695472d7e0a5c1b641519e7e3cec79c8535086103ee03284c11ede05447b44007816203ec4b4802d000e04ae2db8f30800f13049798853108e54cc0038ee081f7005405881e1005a5b242668f311eaa3d4c380841a80f71d5c979819310a648b479c407785564bd4210402d805a03ec00a838900f601dc00a812b02ca3d4c7758f1f037e05f40ab416581360f040b2869d1b2e05c412489450306215447183970df6164cb1b95d109024fba124c4cd01621a7437a86fb1dc233fc10d8ed514ca03346de41719dde3c8c0df894502f60e5c14d83a082cb3bd47b484d71e5101ee03b802d002a02c4139807b1c8d01de01680fb0162005403d838900ee3d4c775854702fa06fc14f82d90d260f240668de080ef00541c4809b0d5202c42e494c1019a01dc5b48f0080ef130422685f5037e01dc6f291a31e1901ee027809b099a0674070855f051620941b580cd015e05c435183e902225224107807a81f703ec01640778a8e01da07dce391c6612c4ad0850912c500b601680fb064e005405881651e7e3cec79c8091145e07242e68ee10c563c5a0b2c327002a02c409585ab02ca3c7c7aa8f530c5a3baa0b2c0b112d2005409592f310a621d444b81651e4a0f4c7784165816225a4979885721a60054095809b099a170434e86fb046614fc06682490ae205947774249a5e6215483e8853219a216c2608f231db634bc6958dd50b9a092406c817d007a2994833912d0aea14846b445c19ed23ca428b8ef48b57013c066816c825728bca6080cd1e2637ac0958a42864f005405880c7019a04e47b78deb1e7e04ac77a803d187a099c789948f02ca3ca2016c0fb099a02c47218e391c8e13140e4869d0df64bcc42b90d312360c9c72085410b9a517c2d58e2d0fae59d437587cb0d8200b43104327899a330400a8cbd006638740e492f310a6235444386fb0d3a38cc0b28e2d035a1f4c1ec86c1052e0b042f58e23009229941018d9b236a012c40640fb8b820c9c32a80fb1e7615b479c46559eaa15b47a945519dde1d7476d40fb8b820c9c00a80fb00ca13047b293031f5e0e4429f8547251e3bc207dc06509820c9c0e4926110a603ec2a8856d1ddd03ee1938015009e1aa4058819d01c2033407d816b0ee5190e42d80d8864f005405880c7064e3cc479d8ee102ca2da478b948f1e010c9e00a9351052e02c4063844b064e3d544dd8eea864f02c400a80c712d24d4406686cb064d17d66de91a31da90c9e979885311aa019414b83272a9e3bc47f189b91e1e0afc7924327a5e62154471907d10a6225c03284c1089626ec7d792e9064e33f46de8549000a1214a1893c10ea2419a2e0ce430b8215b472045c19c8638e4032926110a6131400a80b103c238742a8c54d2349106e225841a8a6b1bec79f44318b9a10c2229c4cd0d3a17d2218c19300ca130422681c90a82498422987568837571c4798fa924ee1a2c37242e585ca256413390dc879314d49e9421ba89a58c20abc2d905360e5c44d83a10171048e438815681f7016424290ed25e50366225919280d728bc0278651058601aa03bc693053e0b648d2919d10a63e0200ac0d910a2005407d827300ee3b8475c80d90d3a38cc4de8f390f6e4adc2a88bfa81f701dc79d8eb901b2170432d8f3881b3005407d827300ee3b8475c8dd90df606fc091803f01b2497479c8f310926522a091c0770436376207dc0771bb201dc0668e331e763ae400a81c9024603ec79c412380ee3cec75c8015099a1a743df8ee10a9a10c41fa8f3081f715043a4938e80ef01dc05080150836048a03bc0fb002a048c03b8ceb0d3a1bec26693c31c1a026c119864309623b044d38ec9046e0f2475646438902122424295d11d924d9c76043c98d7a58c207dc015024601dc02c83c904e6062c050807d099a1bec34e814d01f614540d986550466190c9024655816a275c4c580f3138d0f2600a8077024609cc266869d0792106c04d82330c864adc8f68eee8c871a742408489090a57442e58643134e3bcc1538f668c873d4c1538eea879309cc37d869d137a522c70e8481256d048e09180150d3a133403b83c91d8e131432195d71d8a1efc75345d3852e58221e4c12300ee00f400a84cd0df61a747638e0d098a026c119853f1a02072442a885711c6246c1e48ec50b9a16ac3eb86eb0c4e309476089a71d920f962448cc287930f9400a43419ad2335a091c077002a0d041e4851500b201f4266869d029a59747b28141024614144d08232879301dc1a08059002a133434e87bf03164e244228fa91f4e02c44b4926120d23bc21a0c07700b20054266869d0b820f2404d823302471a740a081230ba6269c1a08f6503463db21a0c03d0cb6) (ReplayFast.packedGroup 6 0x3d040a78f6b06960e3486485eb04ed09260e1898f004f001c0138137803212b2013c1c328ca124c2649469009a01bc07580270bc657047c5834d051a0262013c1c31c3e124c2649469009a01bc01a84f501d600640134061813e1ae2013d469095a04dc904847a803301340e19465092601bc26480eb014202c4365818b00c20bc412495eb19ea093c013809921c23e2c13c864f1e7a1c843c282b9150e196400c4027838603ac030824f0142062c12495eb0d96013426480b11e76193c3ac81c9004d093e24985b51c3d0926a3284931c3e13242998249092a09f4382956918e5092605886cb05e2013403782371c2e11ec05a82e1138606cc0d882c108da49c48f042378d3e57047c5925f01310186af58060804f009c17089f6844f3dac3d08ef68387070c798818b15e9074e244958883870b6484788451f523ec402795eb1eb501860038f3f1e82351c6a18060805700ac41a897b0f1e4e1c3d8419d875e0e5c0b38b3a830714fc64a8d0a8227044c41d416d860a21b48bc416b814e051c426415796821adc5db4151916e051e16d8941114e22748b383031f8617aca62412b85b60aac39f80a7087621344228941052253c49d64113811a225c97080f8800b09bc0898005219d044e16d826f0606433c452800b20fd02ee83e886325a5000e16d931700063cb2059c267007641f4444930a815f584490994c88127584421f923c80f705dc0e08b3280270a7401b84c30a824884a1d8013104d01e66808f64802b0ad4184400780f202c403d8273000e02844d24007809e001c03c807b01663cf41398ee10df61a743548d491a8a00540588e330256026c5178dd90782365c78b825504de1dd410d843f050a19aa03dc04f000e134c79d807b1c66024c79c87771bb2124cb1f8e1e812702ec03dc04f1e7601e400a80b1019a024451781391dc23c5c3168f3880f3013c058807b00f23cfc71980cf009e0adc0498ee10f662134422889d015d024e0278015000e02c40f081471e723c5c0c9843f21421fb434593aa80f301ec0278f3f019a37642d48015000e0334049807880f7013c79f801501623cec26281c900f638cc0898dd90eee1c5c79c817903c23b82089c04f1e7e01ec7198f3b000e134c2498e1f0a3e4bbc1fa8f3880f7013c79d84c5019a376402c807b06163cf203dc04f1e7607242628007019a376400a911d10ae246c2698639092258b411d809308f2172c0d481ab29961542027c07b009e1d8a059c639016503ee13989a4809f001c0278493275d02ee05880bb019d013e03d876300f6028400380150162012c24993791c3e519431f804f017603ec08981db12d252ac0db89b50a621afa089c6fb0d3a56741d2847d09a601bc33d9379013e490c2b0920d0a6e3e0c3e1834f01321b041138282809f001c0278e1f0a3e124c03d84d3002a02c47b795d725de3bd40f08f6880f7013c00384d3002a02c403d81130256054404d83890782055c34e86fb131a28bc9e18d9704aa1bec34e816b02da00f413784892782210441c88a71f5205c40df82d927a505c676d82d905364e920b6c3ab192e36f46ea821b087e0e5c14280ab180905ae6f48d7b1de630647938059043606fc21f82d9053649ec0b2c89b2645055e00a8113009e01ec0a8812b000e134c6f58f73007a09bc244823727823c4c41d94c1051621d444b8f2907a63bd20a8c53d0257001c2498e1f019a391c37d82732ba238742d685b3037e284c921411380f6013c00a80b1022604ac0a8869d0df60244517813902ae016401e816502d609bc2448237096a30f436f8f0e82d73db4779862d1e4d059601e8f6707ca3d920abcde71b7a37543168de482a337ac7b78f73007a0f92095cd9b1c86391401e89611985044e00384d3002a124c0668e471c8657442e580bb1c821b6c71680fb880226a205dc3f5000d01ee027800709224ebc03d40b38b62153a03dc007092246ac28f852b0042005c9bc8015117e13b427990012486391c6f58f6f035659847b4404f80f61d8c027407b800e124c9d7807a815f0b8c974407b809e028400380b10a36188a032d2f702764372027c065009e01ea055d27b1bd209a46e4404f802a013c03c829f01560e24057829f05b21a4c0df80b31ac24f4c7b388530a8e05f497d40b3800e13446f240af9b7a358477940ab88961a4c16c80ab1ac23bcc3208f6c815736f43208de680f3001c24893af0162001c37f86530d4a12cc295807900ae124431c86a9002a08ec45f88f503b625a40ba81ab035202b427387230faa026c36580b105b20a7c1b9892901662f445eb8bdb061e094c17688530ed61e3c3a38bdd082a225c3ed92e91302082448e404f809e00541e8836a809f00540038093009e067405780b103c20384354816d017605aca6081131ac23c4409d851281270674248962d047646ac2d9934e80f714f4032c0cd000e4de472285f909261e6426293af1c8500b6262965f01b1001e058802d0142001c03d80ab00ca26947ac406580ca130400a91fb1e7e3b840df8093266e3ce4429960710ea225c0c28f16815701ec01696c91e623bac9fe884d108a227417182ab25d101ee003802d04e601ec1278f3e80f702c400a81e1000e157c139802d099a01ec7988f53273e213444e80ab0e0217543f391bd0b8a04d486581d30e461cbc3ea910f21c9)))) (q (q (ReplayFast.packedGroup 6 0x10fc09b414b81aa1e5a048c00d1d8a0004706814b0122523c141c06d1d7205c4759864b00c5024600380911d9909de2a687428297001c766413785c25252036c06d09ba052c09b80f904ee1f2425489110b1901b6003827701f203340a5813700da08440068001016205746f68f4114861204244936d1ee909de2eb814b829603e4006824f819a37920a5c00700da00340a5824f07623b12127c24f1a022164453814b026e03e4036800d145e3c8c170804e849f052c036800d1eca093c24093da849f49ac09b414b801a3daa09bc06d0422003400080b11ed205740038f76812302c4006800102b901b603680f9026e001c006824f1ed600340668de501223d9c47b8f38812300341618615012256147914091801a1c1405886cb05e20b0ca148615019a37948cd8853112e131c02c814b29e60244777424fa48a03341618051291e4d44a46857f038605c410cc6152b19070e6f68f2b1d9a25bc77b41718162123a09bc0f9001a040c6f58f69291e3ca4003877d1eed040e06680f9801a000405880b7000e392205cc7330e421844670406d800e00b6006800101623c340ae8f148023050407c400d80da00340038011019a37b2008c007001a00b47bb80111e2a099c16c9555025900b6036802d001a001c05c8ef70162024205cc00d000e004478a826700b205f40df810301723caa081c1bf02fa151c006806d005a001c0088f15145e3ddc158869305b20f2205cc43f026d00b60038103001a37b476681410022144c78a400d801a00b2027c267079900b6008802d009e466c429889728ba3c02027c02d00da03346ec402d81621b2c17882e1002201b42b2802d009e040c6e48dbd11fe02446f485151b661c142828c4e809f03346e490c11bd500b605886cb05e21a5c17084c7002201b48cd802d10a6225ca2e8f0f1daa013c04880b91e25013e03e8565123e145440b814d16c50046036804f0022530408181c304323b846de8edb11ee466c0ca843f10063bcc42988591dea1c1430a88c7114e0b0ca1481710f4e0a6c13182d68433070c006c2e1098e1a5c00641c380da0044a608007009e026c0588ef71e5618b47b884cb03860b0c1e383ab05e223320e1c00700da013c77b801129823cac0df81031bda01644dc8f76802301b406685650a2a001c02780b1029a08640088ee11d4e36f4b36814105c21992008c219037e004400481c28023086426392750022093a10cc007009e04b47668ded2d6e3bda102c72f0aba0814b8985be840b15743ce823282cb1ccc3538d96826f0b6414d8164809f01b49ff8137040a013c05880071e2e04b41788cf5087e0a6c40188051e7e1adc9228937019a1edc6ec41d39d9205046f4413780da02c4124404f809e01b49ff856501620bc412485150432074c06684c71d9a05346f682d9026d09269ff89030b550866058804f05e201b42b2851505b2081410c850d0a0a3b340578eb284332ea406680ad029a30845b1829f0f2908160ca818f1d65074e058806d27fe02442b2851500da0b0c06680b1009e0bc416c81d31baa36cc14d85051841074e16c806d019a05342b285150162013c1788059026e3acc14d81d31d9a359476441d380da0b0c30a845502970b6421f829b26463074131933e820703340364035806a0b2c0299016806b102c207810d020600d2036c00100da390c0a5856d1c8d01b60008e3300da00040a580071c92391c0e98e230896131c34682e7237e080c152824883a701b427d800103a638340a580071c92131c723868d05ce200c0068e2d28a63872036c00103a638340a580071c92131c723868d0aca02c417088030cc600347168e231c3a067c198855f00da033a0e9c44b0002052c0038e49098e391c346818f0a0a074c5e2886b1152216c469890b224e15dc10c86ad1245074e00081d31c8a159407585150896052c0038e491c8e1a342638205031e32ec65f85450a86141407585650baa1c2463a8bbf0ace06e43f28c77075e0fcc30085f107fe31844678c65082e230a0e9c4cb0002052c0038e49098e391c2fc912711b6234c46e894b11be210c82681d31c72366c24994630c4e4e8a134d2bf2335052e003814a846f1244935414b800202c413b8e430296391413482f10e0a0b840589615189a125c067414b800209a43258e3306b2000413482831b3609dc72184cb1c66052c711804d0d2e192c17084c70926518c037800d1c3a027c412833d046d052e26380010296253467987e91c710a0e00088f71c6509e62138435103d09de1348277000238ca13bc4c72cb21a5c321426980023922127c6970e7509262b4919c838755c47d292ec801b070c006801124e902e616c855f269e4a3c0dd8391117602e2113c48508bd070e0df93270f0d04de0a0850516c500660538fa1275900063b18001003204dc021804f053a50ec8fd82d9109a21147ad889d1f5201bc70f8fe503863dc414785330a5a12743459209017206fc77b4019826e013c00c87fa838707fc17186291ded04de000812d800e3d02013c2b705c90066050853d000e009c0e1898f000200647ba85fd1e29009e01384c703865194313803f1a3d009e1138f6b0386124c2648e1f0a3e4bbc7b885330a5a006478a8f4124121a2c16c82a28033070c264806f0cf6124c70f80eb009a0064013849526f204b409b91a90492) (ReplayFast.packedGroup 6 0x491415f84ad098206d410c848e89830ee416d86cb05e203341de80790632050425a814d11a112d624482a4895b491415f807927fe069428a82db0d960bc4256829b05d912b661083190a0a00b223dc09b013a0daa213c4850951085e14d8217072e12ec0b38c1a877b033413b42bf819a09dc15f945d1fe2228416d829704ce0c0416280b0857f0b0c1b9411d8912001207bc0f702390146256805085730114133814125fe0042028c4b509820dcc066827700f2103401e844b24d205d4a6082bf00a2071c34686cb0136151c262814110160a9c2828a6d259247b42f585f90b96109c433885f10c6120425d88a71f4e243c27291bb0aee1c240f686ad05720c241de847a898b530418c44c1a7fe0dca25ac1c7015e0bb2258d1811fdd071e0668277005a123c2568373019a523c17681c7029a0ecc18c818d096a069425844b58e122d120e3d48f05da071c258d4c7081912b606695e504ed12ae02f803d0955024e15a8092895710fc41e80888953017c25a44a1a00a4a54076868884631a7437d936f04621b0224ec5f90fea3fba23ed159049d11e68ac8102854300b41b5807921920c6208ec2a1023911b6a368c9e88af18d437e425b8172149c6cc861904b5114e31294de86eb02741ba4431853a0012213c54710d229a2210c29f028d05ce1c88172809f517416d8ff11142013a04ac31f031a01141568267028203dc04a821d10ca002c41f808481ef0504445888d10ca210407b80090449106e0b38bb28003000447843b380020eca20bc0012c4510360008e62880b00046d74401800239921ffc0011cb50fd60008e5487e7000472b43ef80023a121f4c0011cc10f960008e6a87b300046cf43d78002397a1e9c0011cd10f460008e66879b000474043c980023a421e0c0011b510ec60008da28757000473743a1800239b21c6c0011b410dce0008e7086d70004700435980023a7a193c0011cb90c660008e588623000474e430b80023a82176c0011cfd0b9e0008e7c85cb000474142e3800239ea170c0011d1d0b660008da485af00046d542b980023a4a152c0011d310a360008dac8517000473c4283800239ca13bc0011b4d09a60008e8a849f000473a41df800233320e4c001190d070e0008cd4837f0f5c8e741859e5a4a2c0c24171898620ca074c72308d20cdc074415d86c60d7c1ad834f25b2042a09bc43b081904b614e84a0822302cc42440f98046005c08840b789fa140c41b403983a2431a008c039002102462b280cd016e139407c809100ca01e2048c5650bae0242081c0011d2d03e6000948b1d2d024606680f9016e139425485892916033425d809102ea328c03682b7014e2134422894b025a040c5008c790b3e115a096c0010d1a4c24435844b1d0d040e27284bb0b2a115a00cc2b7003103e606687a70f9a02dc06680f9087e1cfa07cc0011bfe3ca473d829d0d1a54da048c58d0b161eec3e68ca30d96024407c810303ce07c4096913d26c631b45b585992492319a096cbe316a21fe49248beb0b322f9a081cc690ff244f436894fb0b4503e6000843f03e607940f78dff17d22dc4ab281db025225d2048c7cd178202445dd80b1800210fc73f40918ff244f43da8bc680f30004744406d80023a6a032c7c9095612a492082970b2d018e6f280cb005901662d086d8805b000474a400d8e121e0c3444007880e1012000c0f9001a000403680071ed600b479181031bca01648cd917d10aa3c3483e94c124d24ffc76281751dde00e40a09589037e499404284f91e72116417f8268805b00040368007001a3dac17084c701f244d44508fa921d2093a000c0f9019a03e401680b1001a00040ae948f00f20b84036806500c6466c42c88a7226a3c944cc809080c703e401681710c960034058800102ba523c0368dd500c63762048c0b1001a00040168079029a03e40ae948f05060b8403681710c96001c178893900c6375476d8141053e24dc0ef407981f200b4058800d00020b8403681710c960574a478065035603342f3893900c63c946ea84cb0ba2256c240951a805b01b400380f900f200b4a478f2b087e0ad405882d905e2024447c8ef6812302c400382f105b2040c6f680f900f200b4a478f2b087e01947b885530ba2132c0d28369122e268c0a6913716bd01e600380f900f206ac0d281af019a070a03cc06d0562001c0328f71099603e404d855304661a2c4be91550f4e13ec096860529c64bda032c06d000e1314048828b00b203e403c81ab26a2072414b911d10a6215444388d520fa04dc13b802d04ce58cc01d808500ca3d0213bc06d000e024407c8593016201e406381371dee07241458059291e26e47954137812203e403c9351052e164c05880c703920a2c262806d001a00040ae8137291e3c5c13b8eda80f3024407c828b0b2601b4003800d1ed601e4170917d10b23c3445394c1226a3c8a145c0f9019a03e4048859300da001c00680b11bca37646f680c7121a1e22048c0f90516175c048814b8c3e0fba048c0f90122001c066814b1dee14046f6414b81f203340a681c90162164c0ed828b012205c438482e116a2052c0a08dbc8517001c0068f6b01f202440368007001a596417088590296229c77791351e460a2c9ff917d00590a2e08180f9012201b4006965905c2214c0a588971b7e4ffc8cb8dca826f)) (q (ReplayFast.packedGroup 6 0x113404782bd05ea033c2e587050d52058c0218c991bce379425e829d0e2644c40c98541283a37b442280f710d6140c27e869d04fe1e9c3c5869903061b04467861512ee5954163408f857a05a46f082f5019e02740478705039237642408d8f06161a7413f93c504e60bac6cb95cb249a17ac7eb86c1064e1a7410a834905e61bf2193c7e70fe62082185c4cf00c6462c6f68db30d2e12fc01c95fd1b7905a638281c91bb2120415e8169036b1f240da41699bc2376424087051bca064c9cf924d1bce21142f585410b9a295c0b48582829707840a5419b9bca37ac0cd8dd4857b0bd46cd419b85ea366c0cd82bd0f5a1a4c15f909a85eb032413b42c3853a0b6c1614279853a3f0ca6481ff2d46375212cc25905ea09e2183cf4111fe3c0217ac26f04b2424c9a5884920fa00dc17384d90912022402b83c5018a06ec19f427985ce0c9c935425984de0964173826f0192032c4b0808b107623542ea8707061638747248e33007a117c2f5811d298e0a5ca108e2c84b30b9c0648e491c7201d406584d90c96050470682f512c238cc01e82592bf251a4313831f0cc225cc70e85eb1c4650aca638e2c84b315940648e33019625840a08e0d0276192c26f84e1061638742a3827904b2034400495f70de509e606489871c91096609d80c91c92136412c80c50376057c16d887b18a2229c0fa830684b3032406580c106b21f2c160881304f2096486b4359836e114c462412d825a366a19fc26f0c9210c477b43278c9601f424c84812696212483e884d114e09bc04587b70dae362c78b864928b23b82185c4d9007238cc8f68e0c85eb0b9c325819302fa011447e830b00ea387417a831f813a2094b0c83c48617064c0c788311c150bd60c9804502fa027404784d900ea57e423f84df09c214b470e81d1078a01140be819305ea157c70e42f58c96204c0ba92230b8a1a7c21a82ef06aa48ac3e1826f17161d540768c1485cf0b9c13b83c9092649aa173c07d037d0b96139840c85b3122421840318fce1c044a782890dda12dc351813100610b1601e939b23410b0e20483e2857f010c01b8dd8854f154c26590bb22aa13b496a428d856e5544851428b889621242948845006e12fca9491a0849b00f42428c9108e645bc896845d08be0934905428389125462127d38922ba457a11cc7a70b0508be06395e71fad086e3ad8de4843337cc3ad8dee842f513416341df8e02041c1d495230f9a11d4a3b41c9988606fe00080ce836b55f414b93e72a3e2124259852908921b020cec1a7074d05ee267855f03a212e207bd4931fd2335a06acfed1f4250ea063d3cd04fd026e15b868d006e026a058c4cf0996173408140ad8a824c2204dc22f2201025603e814c811f13641e3407b90de0eb421780c480d7070476c40458192000604d8001019a085c34e84cd0df64f0c119853f016201ec11c87bf0ac6158402283b103be3c941e682e3043617340c78ffd2d3a186c24282e50bd61a041734045842e133404d869d046601ec2b0856300d6085c266869d00f61efc0668001008a0f0407b8282808b10fc000818d042e1a7403d8239019a01141c6824f075611f40a085cd204901160668001008a0c7c04780c705b1023e1568001063e10fc10b84cd01361a74119807b0ac2158c11c86fb2786033428285af012a0a340e482d7208a0bd203dc0b1042e133404d869d019a000403d823d011e0ec41f483cd015a0b8a047c001019a085c26680b100f603ac04d869d047a06d4922808f031a0c7c0bd83d90782035421f82ad072e06fa0bdc001019a085c26680b100f603ac04d869d047a06d4922808f01ef0c7c02280c784ce03da047c0eb01360e341eb83a1028205dc21f819d228a106a03dc0b1042e1bec066800101d6031c03d9245244e023c1c683d7049e0e8409cc14106f1023e0ed80eb011e063418f8b7b029a2ce43d1408f83b60fa4792817703822e0a03dc0c703b602c410b86fb0d3a033400080eb1fae58c4047814d06e604e41d883e91e4a050403d413983b6063418f896916f5031e0588217000203ac2bf81b48163582c10b40ada3da0a9c24095790969023e37d869d058a0b0c19f92270d81000604780010205023e04782170df61a7404d8d9704e613341e393c3063210340e18a2f06da0954176843f015a106a047c2170d3a026c6cb84cd078e01ac03c808f019a12d413b408f86e633cc152406b899a1a7437d93c3011e086a000c0b100021bec266869d0b2601ac1ff857f0f7e166c1fa81db07e614740bd80c680d701ac066859302720f02035ca2f0b2601f4185828b057e01f4035817b04310c2e2c9806b03b628bc37d84cd0d3a4dbc9a883cd080210fc0e086770bc90a2e03e8593145e0a2c15fc13907990a2e05686fb099a28bc035851d00fa164c0ed80c7043304e420040c78382224a000c59300020c2c1939351145e031c0d582c3019a0fbc0ed83e50516101421f817b0382099c5bf93e516e902c600083112c160c642e6821700d602c210bc001062102c620690fd05d9000600082db06e60ef400086cb05e20afc066826705322fb41428705184d000615f80cd077a026c10c865126a228bc000861505da3f24a6b86cb05e20b6c14d8c1b072e1032000c6cb0162000436582f10e0e312c2568bff04de0b941ac821707a512b69d891628433) (q (ReplayFast.packedGroup 6 0x37320b9cb9f09c62e8206dc0db01ab03540cd40db81b608a2086c0df025a37d4a308dd881b736f41d780f301be33ec15e84af01ce0a7404e812d05ea17340e08173059644c43ad8281109a2114425870f0f4e1d1c44e8fa721a60344007831301b6128c0fd8391073e10ec205840f0656043412881bd25ce0a3c65487b10d3229f20dec43b05a60bf417c84e317e905ce6de82bd01e6039c10c8053066203f62e69131108a212c7d390d32609039e6ec80d5057a0a7409680e71be236e428281d481e703546f240e781aa37946d982bd0a0a0a748c6884910c603f44258fe7109a250467b8481032e039c06f91592a9e037c650864b057a0a74a2d95f91bee189c0de93ac81cf36cc15e80d5053a037c992884d109625047f392b11bde45646f940d581ce36cc06a821904350356267809d0432494c0b382f5025a0b3415e827901aa0a7406f95cb1b7a029c4268845113a232c7d385d72a46120434981731e4a32346e9962d01e6375a0b9c39707c22914abd87a722ee21e206ac0e7057a0a74267821901be04b406a8df51bf636e416d86971bb2112c9f382a3108a373ca7a8053064e370a06ac2bd057e50ec0b98219099e039c6dd82ab01aa376415e82bf040e374402983271b8a037c6fb8845191a378c248951a840f544415e4173855637640b98dd90c02181415e82bf01aa192c2b2829d05861cfc9f389b306de10fc426889d1f864dec10389dd12f209c20b9c2bd053a4ca206ac2bd053a03540b983590c3a37621acc0d5057a039c6db821906b105ce15e80e7043205cc6db83598e7e10fc10d8dd682e70af414e80df05b61024161873f128e197432b843f294e58d4792861f2b95035615582bd053a37e46ec82bf01a903ce6ec82bf20c9039e06f8de7057a00fc14e818b0152213445380e702e603cc6f64173857a0a741cc8dbc81e7187c45940e7857a00fc14e84cf0432037c09685d72a4612040c580a9109a212442588cb0a52434c6ec867d2c76379c6f58c9b192e18142fc83991b9237a46de90eb0c3e15643df8c6f1baa1a943d387c5087e0f6c1ef873901e6039c0b9432787da0da20cdc12d0335086e2eb93e284330af427d8dd904f20adc9e382771bb20864240821b08ca133c16bd51b2a810aae3468dec8433378426482bd0432037c09682ab05ae37d403a82b7064e4fec2768360864f0af427d832685570d64155432789020c9a1acc3591bb10d8629b813511ad0d6613b82bd098613ec14e82db0d2e10249e38947090253e4afc42ab843237b20a8c29f02a10a462a084c30d1a112c02180d929c2129442788d301521ab4231422981be379a10dc0df1bce0af427d829d0435086613b82bd053a13ec06f8dd9045207549e3882d090217e410c945b2a9e1d6c39e42299bb20af427d9523090246e20eac0df025a37d43ad8df082171c7cac740df85ea366c13c82ab04ee0d646ec848101be54e41ac8dd909024f1c27d82bf021609e206fc3591bb212049e384fb04f20afc06f810b86ea03a6201852e81c7154c26585d12176124403988ef020e0ea406081d703aa0b34b1086711a6a042a06fc3611b7a0a441ac8dd909024f1c27d82792a6625b42f5884512b21244265812d05ea37942a38c970336326c6f08dc926121754384833100a637b43f380df0de60464071900322e608fc203881881c71f9c8de96390b8619b488a822881bf43ac01180df01c604c49c0870d22da03a439c4361825a543ca2c819a86b30a4419fc4cb0baa440a0dec0a7109a22744a588a7299206f47e1820702bd0a466ec82791bd2541ca9941bd8e7e0b0c8f8937b1f86110421e8989040e2244138415f8e7e10f422082db0d2e0a747d986d30936029c4268845113a3e9c1488fc3083e003c4c1815f037a217213cc12d1bd50726350816883070744b0690b502dd04b609683591b9104b615e833f05b6060c0e480632262102442688a3113a064c17a8dd92c2a462c0968db304c609e20c1c1831bda37640e4806305ea112c6f38c8b108a44c46cd41c99bb2175c38381c909020af40dac70703690d7614e871c86b3023c15e8359067e018c0c991f086b30cfc17a899104ee175c26787c906b212cc2c6817523e10d663df95cb23e10cfe0c18dec864f4f1c6ec428183263faa0c1c2f5030609cc15e95cb045709cc266869d0df617549d787e707ee033c2fb80c1013a09fc1ba87cb0b86365c0db85b921964fe436888c48307023c13b82bd1bb209fc29f809d0d3a1bec021830b1bca37a46f385cd03260a042bc939f03061e9c6d988490d8214a42f589ab08be3724240954100a608ac9fd827b2bf10c2e37d9523042b12040dac5d70369023e17a808f09220854a2d80ce842b023c18582f5019e376424895f90c6e18f49fd959d013a0af4ae685cb0e0a0854264833f037616ecac882330e5e1a2c9b1835900c6064c9cf8327109636f48698fe722d6517c0fd87830876206c3d387cb19ae3c921acc08f0bae573219fc3a52b3a027426490e325b250d429b872309e654bc1198dbd0d160c9c2eb8062864f57f46f384c31bd90c2e11b808e85e71244a2d93fb2c8e16ec27995cf21c50bae8f987e285034e7c4258fe70326335c2c182d70a7e05a604e84cf0465023e04785d502d108561b1835106ba0d84395876f2ac60f7430a828082d3023c2eb8dd91bc2) (ReplayFast.packedGroup 6 0x18f424880a300de254c01d926b1c3e567426495e32b9a172c382800106d6064c9cf884d1096227486980b503fe083c4a8827d092a20543fe8807015e04ec22a86c103f20a5c34581bb25ca10e205ace1f074a01bc01d80a300961324000836b28e2041c11c86c08133519431e806f1c3e028c025803b00020dac02195cd0b96184c30a85e11a0e18a433a9349108a212c7d390d3081a081c05a930480c309a401d800106d6064c1708cf512ce47c417183b9075500a603c803b013200041b5830b00520c4403c803b00020dac03083730bfe26aa066c5eb052e1aea030c02d099a00ec37d869d2786192c000836b0146033424084b5082e57440e180a7041a172c0c9806f216e4e244258fe7019e1e9c36086c50462186416080610f0a06dc5c740cf807600041b5819319ae34741728102819b00ec000802d0792033c01d800106d6064c37d869d0c96124c65185cb249a17ac36087a71382160c570853f24850266188802980da00b41e484c900da1b2c325803b00020dac35480a301ce0b9c025864f1c3e01bca328493067a00a404c835f23ae040c05a80fd08190266051804b0076000432287332c923e0c29b80990de65272036c03b00020f24899803b00020dac053849300ca01e2028c2b7196100ee01d802d00da01e4066836b00a2040415287ff24a1040602884cd007600b44c9810880a300ec016806d00f203341b5810900860c4402883c90e160244152405180da0c44346803b00f203341b5802d02120adc22580a3099254cc42688451282542c80a82a506e60144080810329ea1032084c07900da00ec06780cd805a028c0d580cd038e029c188803d07120784081840d02120f2411d82a5096a4192084c54d0146112c8d184bd06e6530443c82ec815f012c08440518996264a01dc0a3015e0dac23d856500da01441888135054a00ec1b994c105da092420685170b92040a01dc0a300a20c4406680a70076099c09c826b0f5a0bb40d4807923464b5c1e48481275e08ea09cc60500f104d6057836b00da0334053813514a60dca09ac0a3019a029c13794c105da10fc00a9213199502be03c804303260a74054828f0326010c05488490a5241f442688cb111a028409a82cd015e029c06d851b00da0bb41e493e10f5a10fc1ef9509044e0dcc18e944a815f04d40c980430152212c7f3849700da0bb4057943706224ebc08141358326010c0548139092e028c0258135108a2134036840d0d265184afe83730e1212ec198814706224de41e48a57040e139209cc8490a5241f4426888d0086028405180a701b6146c03683c927c25424a06822723420dcc131813b0bd613eca5c41358142033c0518193008602a4426856500da51841b99453101213ec2af875b0205041e29f85410a8e08cc04f83d081df2314077899f03e207cc5a540a3814600b409c80a7019a0dac09a8107014601e418c82a10ae617e4173806c826b04d41524139826a0a9418c81a300f104d63848135092e041c26585d509c904d618c81070996029c06d86ff026a139424091ed00f104d62ea8107826a041c03c831902060f2422580470a0a150425e8c5306d6000403680cd014e0f3c8d04135820e040c2a0831900f204e423c85cd031e314c334890b122a0dac7d3888500020334540806d014e103411181fd026904e6051802d020604e418c8079062201b4282805106d6065c148413982060c64000836b007e065c03c835d062104d69ff82ec820f00b4051c3190146041c2b28311038e033a083c0a3014e05040a68079020e040c09a81db12d210342a68177166642b41b581af02720bb209ac4cd014e050402387bf0d3a01b409a836b031656c4a4d83c9109241f413c84b50a56015c7db80850bd6098c34241358bae052a051c079020e028c09a806d019a0dac266818b271221344a092b113260a9209ac103099a000434e836b0f7e25a4940840c814701e4023813500020dac0c580a3109a252c03283110926125c1e48585054904d603c81350622024624b85d70e12024209ac13506d6062c188806d054a0adc8884135891e0c42083c07905020dac066828106d6174406d82a315921bfc14681a5035e095408387e711de52bc09a866d03b210cc376428d814e0ecc146940d10762354242803d259e4552151c0db051a119424c9522851b0a041b580cd01b61744146962d07910a36152828106d60004036828106d6033496680a685030a0405384cb13260a9418c828d211e21344a08481256249ac036428d9b1e0a32147c84d12820a94958806c851b062c92682a50bf201b2140c0a1226509e6021808700ae50340c583c90a56093c1524277996e0c8c3a686b480cb175c383806509c909c62c587d10b21094639987210a3108a617e8c0a84371a341464219917a151c2a285430dde114438d42078baa040a0eac7ab0c061ad2096c92b12fe04b20dec2dd04ca0c0a0cdc2fd02e71104414816d827e520a096c68d02da0c1418184bf2a2d043601b8837123a2494305826f1fee454404282df05ba0dc4a5d40f391ce122a058c5cb01624db2073c1bf00d9036e06d80ce81bf1b347fc40db86220144000806c81ab122401b934903263222053c27701aa03cc15e80e701b6064c14e8219025a0bd4a29819f0596029c2e68172814f03cc15e8193053a029c42680df021a))))) (q (q (q (ReplayFast.packedGroup 6 0x53247ba403580023b2479e859300621aa401d80a703a656c47ab80350902548c9e8403583164e24424886320fa02849269205011617ac004826320aa0c7430f8edc80633d9c0168e4500623db401a8ec918a63cf201ac17b005a39147b380351ee60adca49884b21a621147d380311eda1d6c27d85cd0a8203fc793945300a60cc49828ef282f700b47228f67006a3dcc15b949302072134063c6c7280500d600080311eda3d9c0168e45032600d4a4980f7109a1e9c44681031e2201048f88f75018e17ac99680cb0155040e0818f27005a39140188f6d1ece064c01a80f70f4e0b049ef8f3d0e263dd2081c001005a39147b38035292621147d380311eda064c07b87a70e0e35fc6bd83af29a63bcc08180cb014e004c7ba827f26de031c2b08216806b00b414e8e44806300047b3802d1c8a064c26780cb0baa00d40bd822b0e023bcc7b993af0a8e0adc0cb819d00021c049d785d5037603044b288eb00de014c018419d8fce17142e184b30b7212620cbc001006a4ebc240802d1c8a032c7b3819304563dcc15b817b1de617540538f11050a02ac1658dfd0c9207ac5f84035800200b472280cb014e3dd40ce8f7300a21b1c0108001005a391406580a7006e3dd40ce8f731ece4cf4793819300321eac3d380510d1a0adc0cb934b1092218c426889d1296229c4a0859304220b0c16d937b06721cfc131826d025a0e4400781ff041210ec455892504ee182c82a828b00de3d5c03a8034833b3dd40ce80010196065c9358481034a098c2ea8f67005a3914053934b109a2274267829d1f86002c007920500de00e41e18ef3262e3c9a0d2cf67005a3914053934b109241f4426889d2162002c951419d9eea3d9c0168e45032647c4788419780023d9c0168e450196029c0c985eb00a23dcc9358481249a3cf2064c0c91c89063e000837508ee2ee20b2c34f24fd057601087f10f3a10b20a5c03708d904e600084db0fc21a94378413580be11ca098c001069e0d6c0e69278820700042b181c881b700dc69040b5816a1f244be40b5800213642e8855321760dd406d81d1019e5834a8e90b518fa34cc01181310f9e0f1405a852f08a61384080cca71045036e00081750ba20dd403e806f03621f4c29784fb0e0e522c24080db26b602f4080960f0846040c083957d08623d02083ce1d076a2182081ce452afa3cf2080c00109b20d34ae0939c81b71f4c80686c9194e1b5204ed1f11ee901be00080cb0192029c706806f06ea04243458ec9013a3b2c15b91751d710276000802100de042476480c91c1a032c053825f1d9a0b6475c406f800201bc24080c91c1a032c0538ec52696211446f810309223b0404e809f020e033a04ec0010196029c03781031d7203247068ec52696212483e84911d82503409f848122de09941368529006e117427e85030326493422588451f4e213444e8ced1d4e04042a38ecb013a17c440092472af501be00080c91c1a3b1426c8eb900de036c2ea926b1d9617e48818ec88213000426c951b000217442a980c91c1a032c053848109223ae47609203210e3ab441d88e122de098c003809f2656041ead78ecc800f528c926905b0bd613ec2979155000e06c2081c00100c23b24762802d1c1a064c240807d1d72126492784651d96096413981018002032c0a680a7005a35cc0d9926b090208ac08080010196029c0168ec51c1a3a9c76680372692151c424884f20fa040c764915704b1040e2488bfd1d8104060a0829481b700040219349109214a40168d7303664934864848101b600ec053822709123b04764945b1d9a014476587050c2a2f0a06dc0010196029c08080da81f703ec7194101800200b46b980cb014e5854073924d1c1a403c70e40e79c663c043db8dfc81b700b46b980db01ce03ee78087b7247d039e92691cb2192120428693af00a23b3206dce331c8e38347118e41045a3872037c06f019f00042ea932a80df0cfc05a926b00dd02d60008075063e57e2037c001013e1cd4037815d219502be00085150196053405384eb1c66390470681a31c8a1c241da8b6e81472d345b681ed16cd027e0bd8000813b0adc3ca4099804200042af873503a213642e890c3047a4cac4a482530d46346c0ce82a68123110c84a40798fa61c14109406f80421cbc0b2406d8f9a25f2031c00100c3032c053403b81960002016c0c9000100a629194d92819008604e800180c200a4010803b00c618c42e584cd0d3a1c149e180a300020dac0e1807900da103404f81e1046600b429f85610ac6160c82287a7279901b601d800106d6028c0108079008600a403184970c62172c02593fd204e508c425813b01a201948698fe7005a515c64f82ed09f654c4b044063862200a403e806d00c6018401d800106d61c4c03c406d8042024401440618052008424b803b24d6040a010c03b00c21bec152800106d601e40218021062212fc2534061804201e4152848300c200ec000836b00da00b408194410a8212f40c985cd109e160c06c924d0f4e1a2c614406d804201e41528483007600041b59441053a4a6407d831080c301e401d800106d6018410a807900760004032836a80c31c1c01d4029837e00ea010c029054a0f2401d80610d3a269c2958021248501861e4806d00520a9406d806100761244935807d00c60bc404c94650c6e) (ReplayFast.packedGroup 6 0x3440708e1d02fa051471681b7087e059c1cb8bb3095a2e220a2c1a31c1a09bc01e81450bd612a422f8e3911b6234c46e88a71f4e210ca1c822322bd0516a158131a59a391a019c565005a38cc01d80a70062051c00d81a31c1a00cc0988175032a05149df41318aca00b4719803b014e00c40a3801b03463834019803d04924734716849d1c8e094c721829b023a39240ec869d0261094e04f8e491f8a0962124c1a31c1a00f42b28e1d0a8e1bcc27d845d23a24e5c46988dd00123e9c421943903d6457a019c03b014e006c137802d1c6600c401e813b291220bc045883b11aa3fbc22f8e470bd60f0c88c803282631734016803b014e15947198031003609bc0a381a31c1a0924029803d197a330496e84fb04a6158ca298e2d093a391ca2680330536446408e81170e0e58ac72481312d15094e70e86f3038204ec44142498aca156c27784f70ac2390c3798e1d0b9a04ec0be81c11105051e0168e330076029c711826725ae391c0a38e391f8e12a441d85eb112e388ca2e80651c91051e0168e2300ea051c29582459c9200ecaf280a6828f38cc7118cf3003501c62e8807500e2417405e814684831e341da82b712ba1eda085c10b26721462018c4890061007e00f811681ab4d2c4258fe7108a03541a08a56847b3e9c3a584bd191a320c23785db0f261bda11dc74b00be12f4a18846f10d617642a586f6847306b4036419d89220672000c1a50922073c12e80010966255205acbb122bd0106020802d1c7101060318f31008201f405d8dfd09020b5a020c2391bfa1204133807d00820abc9a580b51e62181422c8f59029649acaa7423980fa3cccaa68dfc84671a8c22b42318386170a117c5d7265e1f248a3422d80de3b1a010c02107d50006000802105e5088e6c5800082d305a400041df83be000203dc07b0001060e0c18000842f0dd400040e381c6000201cc039000108160108204830b061400041678042059a10ac3c50001083e4588000841b00841644209a7020002099c1330001081e2c380008397072c00041f980420bda061c0c3000107ce01082ce83c3008489d41db8e6a0002093c021024d076613f800083af008413d41d3988600020e8d32b0001073eafc8000839b008412f41c9a8d600020e3d459000101ce039800083874a5c00041bfa7f600020d7d29d000106ae684800083530984000406980d200020d2d0e300010676a2d8000832f0084122418f804209020a3d35b000104c64ab8000818b031400040bf817e0002038c071000104b626d80008207008411940ff85d20002065c1d1000103260eb8000817b02f400040c181820002063c4d5000102ee267800080eb01d400040b5909a298442440abae8e111c1a490f8813b2d5c59a81f316b500ce00d8e41006638b204cc32502821d6c7634065845e0002030d2d9026100d65c38b9b01062cd2019c07d12c200040ca8565087e0ebc267911b0e0e2eec63481b9036e173401c8e42803700040648001006a006c78882af008200c40198f6d2a1e3bcc0bc80a9109a01840638f7280c30004010801b1e220abc0208035006200cc7b6950f1de605e4054884d113a35fc6bd818f04be3c9c9128f7480670004065801b014e02ac0308f7500663dcc3638050806700040308f75006a006c7888031099e35fc6bd80331de605e48f84061800200d400d8f11055e010401884cf1afe35ec0308f7300663bcc0bc80a9109a21144468fa724fa003c1be406180363c4415780410206029201ac00100363c4415780a11d9200d416580cb050a02ac0a681d316a500d6010801b1e220abc018818b006a3bcc1cc8f6d04be027201ac00100363c4401881cb0139006e00080210062133c6bf8d7b003600d47b980331e7a3bcc9fe884d108a22747d380611e4e534ca798f6d04be3dd2030c0210582096a01ac035056e006c0298099109a21140328fa71eea01840a383311e4d026615b93e71e79019600080210d2600d400d80530062133c6bf8d7b108a3e9c0308f27035a0cc40328ef328a61564804913a80cb000401085930ec23e9c01884cf1afe35eca808c8d01a23d5c08c85d700ea498c1644061800200c426783af29a60da477940358002008415b801b006215942678d7f1af63db42a983752a1e3bcc0bc93a1109a2504453894b113a232c0268f750d4a1a8c89d83a30a5e3c9c3d382d08037028400d8f6d006a3dcc15b8ec9264a2124431884d113a252c4538941031600fc0188565009a3dd401d8099014e3bcc53684fb22aa14bc3e681b0809b0adc8b3801905b64dec09694c90e8a25c201ac0010062154c13f80b500c1006e764801b25063bca00dc031003613ec01a8f731e7a0a749e3848100c900d601d8001056e3b2499280351eea212400d84fb0062133c3df868b031615946be8d79014e074c05d8f3d02f614ea01ac2b7003613ec0188f3d0ffe4f1a00dc0010062133c3df868b0ab23b240c585651afa35e401a801b002e013405381d31e7a56c422593891eae211442590d301fe3dcc0bd8f75039e187c79383a7087e45220bdc001056e4e2442590d3109a229c4a088450896130c8b380190d2a21ac2f886011162152421f8b1681ff000401884cf0f7e1a2c8c181cb1e4e3dd421f81fd09860fe40fb4035800200c4764818b1e7a4e2442688a7006a3dcc8c181cb1e4e)) (q (ReplayFast.packedGroup 6 0xe3a01dc0630076009472382b11c66181402480151c8232fc65d8267084e38e40ce8e4922ce08843318093127a250c005820120fa22244548225043e0c0c18486f9083222b40cd403b804a391c71980490ee2006a012c0251c4600ec1224025804a005472083b9005d00ee012803b1c46011e16096088077076471982110532080c03186cf0036092471c8485028d009671980151c8232f46608e2d004a388c15682c7007639249ef8fd70f4e17ac1298e43032a335c489888d2c4e099c031403b804a388c1018e2d055a38cca2e889911123f0400d804f0075009671680151c820094706851509d606640dc843f02ae05040314025802a390401780251c920b6c34b8e2d002a39040ca829b1c66112c30a8705008e390c26181710e2a27f4ad580d91c3a21fc3d3889f01c243dc360937b037612cc3d74047808e08dc71c40479c9238b414d80151c8202ec0878e1d0baa00e2012c0151c8238b40ca82111c6632f466081d90d3a14fc012864b007606748758615007a38e435784850f4e0b1428184fd008e1734721855b04b1011e14d8e33002a390465f8cbb0bd215d41bb890b122a295c43e8e43013e3872012c015005e390200ace33197a175c031804701720054723813303960734030801b1c3a390c716862f040e388a00ace330bae018c02380b9007a02ec65e8cc125ae388c0468e2d053e10fc00a801b033a43ac71c8693004a17ac30b845f29ca45a446e87a70206210c2c486a5281a04b41da4025808e38cc2eb806301724b5c71186a9011a0b340838263008e38cc03185d701724b5c711808d1c5a10fc00a801b0dfe0a7c05d8d3b004a0da470e82471861009671980631c5a10fc00a801b076a02540128b56820f018c0238e330bae02e496b8e23011a38b421f80150036067471c829f03c100561378fef277a005205cc48109122b2400d406180c602347118267008e175c7198cbd0266072cae887d3039a006c70e970b27be390c2ff8061052e16449c981ad1c1902360238cbd1982023472386fb0fa6155c0ec408d808e38cc03185d7197a3304966869300362b240ce90eb090238e402f808d01723834925883904e2069c70e8c8d03be390a05cc1ad11ca1642046ce3300c600f42eb80bb197a330427d845d11ba210ca0683b5035a0832023ce3300c6011c00d8131020e38cc031803d1c92011c00d8fc51c7202342eb8cbd198201843e980b9058216248b48619282d041e03189071c91011e0468e4900c638cc3e687090456124471c80471c8e084c71191531f8d011e046861f1c3a39240318e330d52041c7218239008d041e14f82db0d2e12fc225854d038253d412e88a110720c140f7940c811b39240bf8107011a006a083c17f00c60474719408d8e1239240468e491c8e38b421f82cd1abe114c61c408d80c608ac2488e3900be1204384808d1c6600f42eb8cbd198218543e495b323ea155c2c6869705b613ec23b81751c1a0ed4089924a811b38b4031804f1c45018605d8cc1020e072c0468061015e54748eb84df037d041e2eb95cd00c6006c27d8cbd1982041c23b81690afa04bc38381d2825f05a4ae68063003609bc7198489197a330427085570d82052471185eb0c99041e71984891c3a38340bb8106811b072c7248e331c5a0a6c2eb95cd00c6047400d40479c6638340578e1d1c8e023400d85f9008e13ec0e34047808e118c46c886514da018a046ce331c8e02bc70e8e0d02ee011c0468e39038e13ec0318485076a04bc8d041c78f9a14ba046c5d10aa638cc02380af1c3a01f4031808d14da1f3483d40af838e02bc0d3806c84c312440ce80bb037e39247198cc11c86098470e806123ae14dca298e0d111e39048c19339133909860ce8e490986124434b81bf0a3e098448c807d0b4e391c2e595cc84c31534719844b117101f6248806300fa0ed404a8709045613ac28a8b6e80fb251c4518491039e18dc31e8627033a39240df8cbd05b60a7c03e83030876098c384822b2c6a096c72192890a661754343407d85b60a7c182405580fa015212fc07d050d029e03e82848097012c05340e38e02038a0afc17902bd0936901824c81ab064c06a425d853e4be20b5c29d02d500ae1db802a84b7592425042598e060baa0f0c485095504b609681e08313132c1a140f7832603da091c18902450956a9e887684a74bf40ec406186ae0182102c4cb040902e639380b8849312cc4d34247825a1472115c0bb2a35071607f81c4844702ec9b640c981922522047c4cb0b8900ee01d808e83fb132c85d41a3825a4f0a0c6c07524c505360d58d66818f01d4063847e817b06ac6ae40258876383401d80a7076a38cc716818d056a009441d8881114650341078e38804b3834716818d087638cc01d80a7076a053401e80bb11aa068c00b802500ae01d405e896323da117c0438e410bd620fca2490d3088e07f40fb8425085631f48628b470b3a390a0d1c8d5127638b421d8e330d5200ec053803d0176068c4b18e3908be50342f5883f21a607dc0dd80c51f260dec1c18246834702ec248852b2a363924b088e40806700b470e817d0aca38b40db843f006605167168e47056a387416687ef072e40845cb4033805a38b470e817d0076145c98b8e4304563922017c02d1c66159401d80a70176006c018826f0346051c7068033005e) (q (ReplayFast.packedGroup 6 0x18c0e98481036a00fc0308079026657347848ee91e6e099c0bc833280c3175c0e98481036a018c01b802f0c3e005c3e98f4f1dca1abc10381790bd63c4408880a8807f175c0e98481036a00bc3e9829d00c2084401f85eb0d5e0c1a030c06304de175c0e98481036a00bc30f8f41036a018c01b8017039a081c7698f0502f202a4186884500123e9ca80403f80c6175c0e98481036a00bc30f829d016621243de81791dc1003e3658017017600bc3e9800f00c6175c30f81d3190212040da8431007e08e49f181ad08ee143c10691f50e5a177c30687b9018e583a01fc02f008a59f475e91f100f23aaa007c29d007e062c8f880a9109a212444e907d10c63f0c005800f00c603ac01787d3075e1aa42b28141010a415413686e7012a2dca017c7c9002e00b403885d1042e154c0e6948b0a5e25f40fe810908ee01840d88069019e00bc10a4071805a005c05d87c90bae01c440c877f02ba4f7c10382c680e31f2408b802d00e204ba063c34f0a6e031cb8540718bae320400b82070aae05a409386a100e104be2c782c70ea65662093cc810aae583c2c44117805a005c05d87c900c21dbc2eb822b0f061e0433c866d0cfe1b042c791f3193a119c259922b08ee13c42c6833b036249cc0d4952f254e0312089c1270b8d043e0a0822c8213005c3b785d10a5e25f423b8ca703a206c2038c34b070e479a01ace210069018605d80170266175c3e48c81005a1dfc9ab8819088e05740308217283e25f42468071042a06c2083d0f902d1040611694e11d9903b6131813b2985012e2f593f2802f03b40ed82750096018c0e9802d1a8a005467f8179002e01a400d81970506093c68a80532bb1005e13a80170096074c240802d002a351407681db19fe05e492685eb0aa6421c41d80630922356cad8920322de04245fb8d1481db09d400b804b03a60d2439280ed0f0a124433c9385005a018c2408737062a040428c95b3021e08fc08382cc821f01ec1a483572c8609d416595d916b90406af7810081db09d400b804b005a018c1a481d309020d4c0768447020f0c6c18b8fbb06920d5cb2183151a8a35d400a8cff053a07042a690ad278e4f5c67540ed84ea005c025802d00c60d241ab964303a6120418a88230f9a1f24166807b1a8a00546968d8312ba10fc96b8c3b16ae1b74615404b8bae005e0168063002e012c2e58d451ada00540a581871aea076c67f404b821e005c016804b02ea120400a905b1a89005e1a4806306ae590c016804b02ea580c18a831b01da045c0298107002e12446a28d15002a0a0c00d4017802e043e13a81d2802f00b4031810706920d5407683572c860c6cb018315022e005c1a987370176137c0df81cf2b3a56442d680c502d21b8c177410781da0d241ab96430636580c18a811700a604066a28d151ab6480c00a40ed99f23512025c31b062a0d5c1a49603009600b40318ceb06920d5c18d83152c06012c0a78d4519f200540c595d91681012e08a81192c86012a06cc02d002902fe77090ab1e2d01ee016807a8087010c242916f2896089a05bc2170ba2081435387cd04720944297407b853a0052010c02100f5001e0038014812707ac0a08b7b18822e12027cbe50182013a046c19d003501f68b78f58807719bc01d404f989a08a4631403b84ae0e2c12f4033a4a2127a017c5d1045e1f2438384530201009636883852c85005671980151c820094723803b1c46018c0118e2d0f5a0ad40ca843f005e39243469611213e24f449f8e4310c6434c46482a907be0e4418e80491c3a06dc01991f901a2056c7069125277d0126065816e805f0054720802f033a38e40118e2d087e06540128e470d264abc721809f036e0512011c0151c8200bc7198063007a00ec71180251c8e112c65e808d23da38340298331009e38e402f807d1076022404382630276473470e85470e12024c72480b7009243ac7218023017e49cc379813901da0a22049c693097e0542024c03b1c46018c71980151c8202348f68e0d009e38e402f803d00fa20ec0448263010e04ec024802f197a39240e280b71c864ebc2ea8093015d02de00a8e410076388c0318e33011a47b4706803d009e38e402f807d1076021c09d91cd1c3a05f40128e4701121a4c470844b197612f438a921914ae4b7423891d50a42234c281839f0416117a057c2090fce1bf425981888127137c01d8e2300c638cc00a8e41011a47b4706804f1c72017c01e807d10760224131808702762384198802f0c4e199c3368c2508e608fc36184bd0a3e101c1fd8e430dc20a2203ec04f1c7200ec71180631c660054720808d23da38341988053075e00bc325803d004a391c2258cbf1976225c46a845f08ba18042f884fb09fa14e470e829f0d26151c0be932702b2486c25e839f0736392472180b7123a4ebc3f388ab12be260449683290ef21f7c9ae8c590cda3172027c03b1c46018c71980151c8202348f68e0d0662014c017803d004a391c0ce807d1c92225c346829f05b60ce4210804f0016210490b408d802a390401780630076388c0128e471c6602ec65e8481090a38e403a819d039e06fc03e8e490c7a18dc43a889704c20ce429980af0a5a003c70e94390e1217540dd868729be0312030c34d229d013e44b88d522950126222803b1c460cb403180251c8e38cc966801b0f06) (ReplayFast.packedGroup 6 0x5400e8175249a17ac00781ad0bae00f42a9821b01c63d6a01fc02d00c6005400e817500d208ac240924d0be201c40d6829d00c21d2c2f587090c9606849c4884b21a6211446f8141027e050c2eb803d0896159402f852301ea098c132803f0a4a324423986270ed61dec341892d126624d4498878311f6248445e89850a16173c20a843d0fb207ec2238c6b28863e5c62f403f8e96237c0318565097a08ec01f938c80e301a40168063003a05d400a9389109214a442288df0282112c00785650f1a043c67482b71fde018400d955d0456204424084bd249a08ec9c686010be200fa034c06900d700b47194069801e3cfc0318037003a0adc880884510923e9c4318069035a069c7708eb9150229b479d84fb01d2085a034c06300e23c5c21f806d003a01ac0d082b71e62006c02f85d70456120496f920f04c63c040348ee11e7615340e080be80d3018c01b80a1042e154c345806880e3018c78b843f00da557400d406d856e4542035ceb900c601ac7988a5b266201c400d406b80c61edc78b80632202212c869884d114e0adc00e8175087e083a034c05300c642f44268941001e1ac485185eb0f4e5a9476e404d88de00fe34886f6805f18dc0e7402582f2058200ec01d004a00b400a8063005e1edc01f84e300c6025401780691d7100fe0318095017600743df868b0ab201ec00b858d0b161e9c9b9825125aa16f462280d907e20f9c01b804d013900be05d801d0f7e1564007807b00c6036401785d70b1613ec01f810a80d3062c5a2404d80c6003c851878c805f0074012c61f01850076007807b005a018c00e802f059a01340348025002901a600e800f042e154c2e89155125e46f4085404d812a06043db8b34805f00b400a802d003a00bcb3e806300f600dcb02884910c6013400e807b1e763b841cc8eb8809b018c8aa84fb01e201ba017c0d900da0096007807b27ce213444e894b114e250400e80630aca528c012822d1ede56c4966804d1eaa006c0ce8f70804b003c03d93e7109214a442288df00c600f42258565005e3fbc00d8025006a017cad88485234203d4b1d8693047500d676083991dd500960ce8491004a189c0e7402f9d960e6477a4025804a130c09e40259dee0e64766401d805a007400a402186c60d44b21401d805a003c01282cb00a60b34198807b00424f9c4268845003a00bc00d849100da1d840df402fa7ce212483e806322be122409d93c709f6509200ec44b005a003c01282cb00a60b341988063005e0074b859522805f003c05b802f1eee3bd4acf8f6e805f108477b8f5b07fa3dc200ed0eb0dfe00bc00e81a31a0602f44078d76803b43ac0298d990662005c05d88e5006a01a40f99425003a183c089824280d3005c288857b020d00d600b80bb041a1642017c0170aa617440fe83a28043018c01b800f005a009416682cb0662005c79f8d491dc21a4ca178179025621344228f41114e00847988a5b191a01ac00d4021801e00b401282cd05960cc403d80bb00c601d40ce8021003609bc18487cd026d009603d8063005e0094aae801b04de2e1c03480a6804b00b400a802f00c6003c03d9605109214a44268025006a3cc47ac8fef28c2006c785833100a610847ad86ff174100d6017806300f65814424907d006e017c896801b006a58cc038c481045500d60318037005e003c03d9605109241f4896801b108a21340128017006a3cfc6a48ee11e021a4c1988053084232347a0806b9e7643ac1d1403580c658144228037137e017c07a88490a52237c0758565090a4684955806b09f63b548aa823d1e1d00be012807b00c600bc01e803501b205e4775848524063b54035c89527cd00d6017807b005a01a4aae803480d302ec03a8021004a0cc43e68410806b018c007815324f6029c5f9825502f2389a017cee1005a05e400a4025804a00b4a548014804b00bc03d806301b2581442688cb006a175c8aa8063173e162c2c885550f4e01a45cc80250da207747928537173901a60fa81ed166a008c5bb402597320f7c012811a806b13ec01a85d700c601ec05d8167172e03642fd803f81724f1a01ac4fb005a005403d806100c6003c03d9605109a22744a588a71282211405d8167172e26fc2b280351c62006434687a71742138c2c6853f10d6130c026402f8176059c03d802d002e0d441a6834b005e154c4be801522aa063c27d812d05de0184ae48b97007e2e4a030c063278e1204244822b003500fe16d8035ada23c72017c34b069a0d441a780bb02ce01ec00b806302ca00bc01a837b070e175c07c8115018a144428791d7041a537c055818d2a46040cb85857d0c9600fc59a83bf01262e7a01fc03f1692079c5ad403f83c607c45ea4035805e0d2c1a68351069e01ec031803f07aa0cb4197803504de2e1c5a981ef17dd00d601f832f07020cb41a8834d069e0d2c1ea802f02ca003c03d802d00c603bc27184df2a4e00d201fc02f02ca0d2c1a683510176005c07c8115018a144428782ef21f2040c2bd80ee805f05941a5834d069e02ec0b3800f00f600b4031813b0b8e437c1bf83bb1e523c9401f802f05de05740d295a50bae2f4a01fc26f096201ac5e5402f80f600fc61c802f0fdd00fe3808ba103ca2f62017c6ff1c41008e0949642801f1c1c007802f008a008a007c00f053a005c01785d70c3e)))) (q (q (ReplayFast.packedGroup 6 0x54157843f000a480c9f3884d111a22740158f1f008207a40138f590f9619cca2e85eb0d5e3d6a013c0072406010409d8f53055e4f9c426888d04ce181401382bb033e3baa015c02d002a018c15793e7109214a48e3801b109a0674015803f28c23dda01fc02d010a0052017c491039e18f40df802f002e14b4854807c8057001c016801500c60abc9f388490a52471c00d819d109a227417d802d002a018c15793e7109214a48e3801b2b9a172c24881bf0a3e0674422844b04ce10fc0158f2b007e58da015c02d002a018c15793e7109214a48e3801b092249ac0ce8709109a22744468267042200dc00280eb0f9602147b88673040603dc2f58607043a1b24360802b023d0216157841d27cd020601b96cd044e503407691a080ab067435793df019a3c4201fc8f30a8227f426180df0b4900d6226805f01ea1a3498481bd03aa0862004c00901822fa2004cc5105fa3042002c007005a018c21d8515012a00d42c985d500de043c00a818b000a028c5a080cb036500160038009005a00d400a806300de56c42ea80050e12005c21d8505087e3c8c7a98491005e06fc0e7852d0a6618f43434035800e018c28a8009007a0014384802d002a00fc02a8719056e0294424907d00d6503403380071d8a35bc7b28d6b1ea6062c0ce80351ed5019e15b803d014a212483e806b281a2114225850500ce0402035c007056e00f4052884508960504192810f19da33a4080806900cf06747604055800e01543c682b70131015604a8b6e807f0024002802d00c6058c033843f00d63acc676822d077201a402a803f1d8101aea20884910c641f40c9850518a60ae479283b91e1d019e0048005005a018c21f80071d8a3c8cad883b91ea6015401fc491007d002600380091e7100fe01781c88013018c0358009005a001421f803f1e7e3c5c79d87cb077203ec009805b8bd61abc7a0403f8baa3cfc78b83b9044612040734009800e018c002870900d60adc01b80a5016a00240ce8491039e02a431e81bf108a00b4606843b012a3d0400c87a7135a01f4008d4e11e7500260038f39000e016c03582b700c600dc052884920fa02d40168c0d088210fc21e8863000a192c055803f0012021c13380671d6e034c82a801109161d3c12588e880cf001c02d834500d60adc0318037014a212483e80b5005a3034220843f087a218c002864b015600fc004808709020bf41338845109a252c0538eb900ce020202dceb9000e3ce46a3800700c601ac15b8037014a212483e884b016a00b46068441087e10f443180050c9602ac01f8009010e099404e848105fa099c426894b108a20a4053805b01033cec9d78f4080b73f9c0a585cd14ae024c28380330d1e2472004c00704ca099c055800900be016c0408f331d6e34fc45a92d320aa22ac2838322807f05b401f80b3010902d63db80628167017c02e809d9a7e22d40794005805a005400380630036001421f802d181a00dc04e80b32692212483e912d1e6102ce003803704de3c64799805f14b6121c7e28f45061a174c7a3409d800a0274054c0071e7102760038063006e006c1378005087a10fc220802d181a4d244268849113a41f443180ab0152351c3db8f3f1d723c5c04287cb00160024a059055002222ac14e8fc30e9e0c8c7a0809d135502a60038063000a00b460680372692212443180ab1a8e02a2055d07319c502a600282b70036018c7fb82d3034a06ec13780372692212483e80a90f6e0212054c2b7006e4d24424907d109a22744a0843d087e002c004805d0e1e066c460901313124e42053c05f056e00640289309097e1eac3d4854329de176408640338f52511a002c01b005a018c21f8033076a001204ec5eb0d5d00160538707091200f48af883b11aa00148f680b508be381c70285eb0139001600388d5110e1c1c244826f007a38bc3e580a91c9e001414b86c90bd622bc23040a9800e1f2cb0486af052e0b042f5932d1c49029e0038489076a12c472691ed1c2500ce0038063091200b405380330482093a053c063087e00f405381ef20be457a053c707091248d4127924d0bd6050440b8eb3013b1f2cb0940978f8e1d92049c54109fe035c04b407d8e12005c2ea85330fd501e60038f6a80e3112c46f8037090a56c411d91a080d34d2c4248529029600dc27e920301aa089a030d11b16d6020c6044057805a0b3201fc0890116017c32f40358d1a05ea00ec0d9001f0a748a84007807e00b4034801d02ea018c00780152712093c424801b20fa5574115940d09023d640458dfd056e098c78580571e3e06b40d38035000e3d5202bc06300d200f4016801d02ea00549c4884920fa00fc127801b04561204043805700165034aae800f1eb2212c869884d113a02ec21f81f70376031416992ea807f01a40168063003a05d400a9389109214a44228fa7109a227401e80bb001e01c40d081ad053a00fc00d826f09123fbc1868ef51e52015c0c2403f805a018c00a8069001e007403881ad053a018427d81a102ea4e24424907d108a237c42688cb028204ec2b2955d0456120492685eb007e3bd47ac8d811e5201f402f9203087e098c11e8f1327e63dbc18e95590a5d00feaae801d00e206b40d08069005a05d400a9389108a3e9c01f8eeb1e3e01e4a698f5480f308ac240802d00c601a496b955d1e16) (q (ReplayFast.packedGroup 6 0x1c0db4035800a07ea018c00518c500be0038e348057001c6b54027800e3d92010c0170e71007e00b8364803b00141824013800a0c22008c0071e19003e02280148003001c001801100023ce40038f5300ea487c426889d001e12440ce95cd24d6073c7b585cb1eca189c009945d1e19004e00380050986487c42590d3109a252c22583b91e460b6c34b922100b23702007c0bb000e487c424852920fa21147d3884d113a00dc018801b08be50cc91a915f0bd613ec786813b064a15bc0298f23030a10c47778f6b01c2007c7eb4001800a001c0008003002251044248529053a003c137801b04ce098c383884b21a6213446580370142004c8f6845f286617ac27d801d09223b0478583b900a63c7c01093f308d2046409d81b72226172c2e681831ea900860028193017a0c7419b83df15621e9c2b58391072e1b040fd8eeb037634ca00ec0050bd6000c38382230d12205488d4013800a120404180b12225003e002910728810006002800300223cc40c9934b108a212c47990d30002003c00d4001800a12440ce926b016206fc7a08f3b03f6147c1d285a7037600047704011800e017c22680370142000c008934b108a212446f80f520fa14a48ab8013090a480cad8940d049a089c8d0813b027e1db427485eb0e9613ec034822d020a241448089270c1217742ec882b28ce034406e81550de6019478a4013800a02ec00b934b109241f48ab801b0e0a212c7f390d3108a064c6a480131e76173452b951503f61a2c3d381c102061b042c08ee0802702ec003800522ae006c02f8037014249ac2ea8481241e48148b780871e0201bc131813b0772185401c8f17056606dc2fd875f0d8500460038005006e000c79c8d6f1ad6121490195b11e1a3b1490f884d1092232c83e852922ae5424a0691a108be006c131826504da04ec09f84fb0bd61d2c1dc93f31e460a7418e819115620e4c1ef4003800e3da400280d900063cfc242805f241e112c01b96cd2882098c132826d108a212446f80f520fa14a4a06824d2342089c09d878d0a3e1db40908f1309f617ac9f98069032601ec18e83311ede041479485d512122ac40e888bd072a3bd2001cf59003a0234003801d029a036479f8011090200c40e781bf1ed23ddc31e80030042004c7b74021802e14cc048802e8007001c06c8f3f1ed25104426889d01420a7479480030e264dec77a8f6f07220122008c011000a036414e80571eee006c24882db039e30d460f863d29bd0046003800500f6036479f90bd24624f1c42685eb0e32229c44e80111eee064c8f88fc305b63c4c0ff830100a65b0a00ec005003900460038f688017001c7a94009a7ce2124294907d006e1214a068523234203b49184005800e018c0168015006e00140758441087e10f400880091e723c5c6a38d431e02064c9a5805306622134424894120fa0a740058f410e02011c79f86930042006c13792070d6211ac0b690970bda0b5409288bd115a24d44b583210c661d9c6018c570076316a010c00700120014031802d002a10fc78b80111e023ce40c980530662002c7a080471e7e1a4c380934b1096434c4228fa7002e10ec027807314ae012c79d400b853a0b6c0b58ff71e7e0ee400d400980c600b400a803700120a749f3884d1296002c1378265003600d421f800501763c7c0ce84911e56073c31380071e46064c6978d2b06ba057c792963700723b6a005c007005a0054031843f00120a749f388490a5241f4426889d087a00dc0108d2b1e3e3c8c6978193004e00c400d905b0112022c926845b0bde13f4005805d03ea05cc48e85450d36036c3c78292804f00b400a819d05863caa010c007005a00540028063087e00440108009053a4f9c424907d004e00ac01a80310036022c92881e903de001c7b4905b09f6514c3238ef4806b001c0028063005a0054008843f00420024013802b0662014c14e93e7109a00d47a98f69033a10847b5403580c600b400a8011000a10fc0108009004e00ac14e93e71096434c4228fa7109a00dc01a804f8e1200141988063005a005401b8017087601cc0ce80411eaa012e2ea87e7275e208433c87830cfe19b493980ae80830cc402985cd08da13eca2993051dd500d6002833100a6227401a8f5908423d6a01ac0050662014c21d8491005e06fc0e7876103ae067c0ff8fc31ee23bdc23684fb01f900ae003803708763c347858f1303264b3400d819d005e3c541ae8f0e804f001c0028063005a005421f80110042002414e803708761f2c0138f0d1e16064c02a8f1506ba0474787802f0035009e00387cb000a10ec16083b90826009c0188710804f1c1ca104009805a005403196cd00c6121401680150876098c13782ff00364f9c384884920fa50340fa81e90012137c0274021800e1ca405e8d711a3235246988021090a064cb668331249a098c0254011805a00540318011017a480c6a4401180c6099c0168015210a001c0138063005a005401b82af04ce10fc78b8f3926962134446889d00563cfc424907d02da229c4a088450326350c6a38211087a110400280eb08761b1c30185f300823d0400c87a9037a00d40b98f31123a00bc22780108083001c031802d002a3ce49a5884920fa21140ce8f3122de12049d78f3b007f03dc3558a5680571f2c996945d00b5009e0318267005a) (ReplayFast.packedGroup 5 0x156c27d80c901ca0194024953a801f1c243c194f6801b1f9c2ea82330e120d1c40c8235088611143c08069003e014c072802080170014798844d000200b400a8003097a150403b4007800e00b400280010006002c00a9101108a003c22584850019002e00a80050002440442280030016003e7a08f31015a3cea005c0012202212429482b70006112c7f193c7246213f40068193001500360028001220221140018f5b29c23d52005c00300be44240058f711b0a0352005c001220221344a080030d1a0a2c9d640078e12001400080030b2600b42ea800b03a2004400a9101056e064c422800d04ca09b40098007278e48c42f8800f0eda000488088450026212c7f3884920fa3e9c001805f281a442409f94e70dd224243d48545006622f400c81eb1dee0e740124013800a00040018ee11e825b0479840118902074a005c0050b26000c000851f0022002c00a9101056e3d04798884d0136229c02780830025004628f8005000e121400a800f80b63d6a003c0050006000496b91ed002a08b488082b703264f1c003884d109225b427d850309fa232c83e85eb001a003c2b580191eb63c54014831d0662544c795400f800244044258fe7108a237c2ec876b0006064c01e844b009e00cc03f80f511da082c4988c9124dd00360009101109a229c15b8012800f0004880884511be016c003400b802a001400091011e82555c7984007800a3d047ad84850269001600080051102211c88080d8800b01ec0048491039e18f40df819d0356000c000802d01b244040c9884d114e0114009801d00ba098c04182d3027606940dd80350b9a043c3848005177a30fc01880071e2a0feca58842906f60162004c00901b1000e016801500060026000806d0035000e00480030015002603d819d005a005403c800580021a3424881cf0c7a06fc384910100a21cc442685eb0f4e229c009801d04c60b4c00681a50046011c21b8429000a207a001c0a90006006c0078027005a005424280010d52003c01680110baa017c88082b72b624f1c422884912da148c3a588df20fa17ac131940d00de04fc004852506620cb4648847300f2189c03990f5002d004600092d70021003e01680a9090a000425e805f0056005488082b72b624f1c422884912da1d2c46f85290be201340384003800201b4001802d005d000e02f8aa50003000c000800e800b0014030406d800a01b200bc017015d01a600b823080cb005c0c44007802e001c12d405d800a083a02dc0050e7d016600383ca80ab005c0fc4053800e341a027c0052225012e00b81c28093005c0d74047802e4e52022c005290900ee00b90a88073))) (q (ReplayFast.packedGroup 3 0x14a483e884d11960adc0018f551e4a3c3c02187ad063a544a003c00b00021aa4003802d002a000c0c99101109214a415b87090b26027c3f3800d0072015c1238ba5172e1da420f93af061e1e444c08481286625b428184fd2255003638480070fce004c2ea83670466002c000802d002a44044248529056e000c007804b2086023c24084b3286625b437e805509f6019c2f5866d066a025a005c001000e00b400a800303260014880884b1fce21147d3884d113a0adc3848d491e6211340058f3b013e1f9c770854700ee048cabd8f170722004400680138c7603fc37640118baa1f9c00782330e12000c3d3803b0aee) (q (ReplayFast.packedGroup 2 0xcc404040038002440442282b7007e000a002c00d000a0004880884b21a621147d3884d006e000c7aa814b28c2019c0208f0a801b0014000910110963f9c00186a900ae00342428f55286e3c7a006c00303260014000910110963f9c42282b712b225b400680f7286e1aac52b8f1e801b001400091011092) (ReplayFast.packedGroup 1 0x18c004802d002a002c003800122022124294907d006e003400291a3281a089c03580031e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36191 : (runProg 6 (evenMask 217) (s36191,get4 s36191 0) p36191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h72 h80 h85 h98 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3299 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z833 1),Z4210,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1543,Z5341,Z1543,Z1543⟩,⟨Z2558,(R (R Z6894 u44 44) u108 108),Z2558,Z2558⟩⟩,⟨⟨Z151,Z3470,Z151,Z151⟩,⟨(R Z1036 u88 88),Z4398,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,(R Z5863 u56 56),Z1818,Z1818⟩,⟨Z2694,Z7122,Z2694,Z2694⟩⟩,⟨⟨Z486,Z3718,Z486,Z486⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4636 u56 56),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2126,(R (R Z6267 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u128 (R u104 Z2893 104) 128),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨Z677,Z3882,Z677,Z677⟩,⟨(R u91 Z1424 91),Z5066,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6641 u44 44) u108 108),Z2367,Z2367⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u128 Z3315 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z4264,Z906,Z906⟩,⟨(R u27 Z1571 27),Z5422,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2591 u98 98),Z6928,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z247,Z3545,Z247,Z247⟩,⟨(R u21 Z1100 21),Z4460,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1883 37),Z6011,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2734 101),Z7161,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3762,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1328,(R Z4696 u56 56),Z1328,Z1328⟩,⟨Z2181,Z6393,Z2181,Z2181⟩,⟨(R u121 Z2932 121),Z7699,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z704,Z4086,Z704,Z704⟩,⟨Z1470,(R Z5098 u56 56),Z1470,Z1470⟩,⟨Z2398,Z6734,Z2398,Z2398⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4320,Z932,Z932⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5481,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2639,(R (R Z7016 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z334 72),Z3591,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1139,Z4520,Z1139,Z1139⟩,⟨(R u37 Z1971 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2800 u102 102),(R (R Z7258 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u16 Z576 16),Z3816,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1365 27),Z4912,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2278 37),(R Z6536 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4132,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1509,(R Z5174 u56 56),Z1509,Z1509⟩,⟨Z2430,Z6774,Z2430,Z2430⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,(R Z4354 u56 56),Z985,Z985⟩,⟨Z1736,(R Z5676 u56 56),Z1736,Z1736⟩,⟨(R Z2670 u56 56),Z7057,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1158 24),(R Z4574 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6177,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2841,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z642 u5 5),Z3859,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1391 91),Z4969,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),Z6586,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7791,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4166,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1527,Z5261,Z1527,Z1527⟩,⟨(R u121 Z2523 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3303 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4224,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1547,(R Z5369 u56 56),Z1547,Z1547⟩,⟨Z2563,(R Z6907 u98 98),Z2563,Z2563⟩⟩,⟨⟨(R Z164 u8 8),Z3491,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1041 u88 88),Z4412,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5961,Z1834,Z1834⟩,⟨Z2699,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2699,Z2699⟩⟩,⟨⟨Z498,Z3724,Z498,Z498⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4652,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2137,Z6285,Z2137,Z2137⟩,⟨(R u128 (R u104 Z2902 104) 128),(R Z7529 u98 98),(R u128 (R u104 Z2902 104) 128),(R u128 (R u104 Z2902 104) 128)⟩⟩,⟨⟨Z681,Z3915,Z681,Z681⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),Z6658,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,Z4280,Z914,Z914⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z6956,Z2600,Z2600⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3551,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1104 21),Z4476,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1895 101),Z6019,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z7182,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3780,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1332,(R Z4710 u56 56),Z1332,Z1332⟩,⟨(R Z2195 u44 44),Z6500,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,Z4098,Z714,Z714⟩,⟨Z1496,Z5106,Z1496,Z1496⟩,⟨Z2405,Z6742,Z2405,Z2405⟩,Z3166⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z4326,Z936,Z936⟩,⟨Z1659,Z5536,Z1659,Z1659⟩,⟨Z2646,(R (R Z7020 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3602,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4530,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6094,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2805 u102 102),(R (R Z7274 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z605,Z3823,Z605,Z605⟩,⟨(R u91 Z1378 91),Z4922,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2953 57),(R Z7759 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4140,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1513,Z5190,Z1513,Z1513⟩,⟨Z2434,(R (R Z6799 u44 44) u108 108),Z2434,Z2434⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z4362,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1771,(R Z5734 u56 56),Z1771,Z1771⟩,⟨Z2677,Z7064,Z2677,Z2677⟩⟩,⟨⟨Z455,Z3653,Z455,Z455⟩,⟨Z1193,Z4588,Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R (R Z6205 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2852,(R Z7360 u98 98),Z2852,Z2852⟩⟩,⟨⟨Z648,Z3863,Z648,Z648⟩,⟨(R u27 Z1395 27),Z5005,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2335,Z6594,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7820 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4180,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1531,(R Z5294 u56 56),Z1531,Z1531⟩,⟨Z2537,(R (R Z6865 u44 44) u108 108),Z2537,Z2537⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3307 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z4232,Z883,Z883⟩,⟨Z1551,(R Z5399 u56 56),Z1551,Z1551⟩,⟨Z2574,Z6913,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z184 72),Z3509,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4432,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 Z1850 104),Z5985,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u37 Z2708 37),(R (R Z7138 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z506,Z3746,Z506,Z506⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4668,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2162,(R Z6364 u98 98),Z2162,Z2162⟩,⟨(R u57 Z2921 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4062,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨(R Z2381 u102 102),Z6692,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z4292,Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z5450 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2618,Z6988,Z2618,Z2618⟩⟩,⟨⟨Z300,Z3569,Z300,Z300⟩,⟨(R u24 Z1108 24),Z4490,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1899 101),Z6046,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7238 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3789,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1350,Z4724,Z1350,Z1350⟩,⟨Z2211,(R (R Z6508 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4112,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1501,Z5125,Z1501,Z1501⟩,⟨Z2414,Z6748,Z2414,Z2414⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z4336,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5568 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2651,Z7027,Z2651,Z2651⟩⟩,⟨⟨Z406,Z3620,Z406,Z406⟩,⟨(R Z1147 u88 88),Z4544,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1995 101),Z6134,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2825,Z7280,Z2825,Z2825⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3833,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1382 91),(R Z4933 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2296 37),(R Z6558 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2973 121),(R Z7766 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨Z1518,Z5213,Z1518,Z1518⟩,⟨(R u104 Z2463 104),Z6804,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3437,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1013,Z4372,Z1013,Z1013⟩,⟨Z1788,(R Z5779 u56 56),Z1788,Z1788⟩,⟨Z2683,(R (R Z7088 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4608 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6209,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,(R (R Z7378 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z669,Z3873,Z669,Z669⟩,⟨(R u27 Z1400 27),(R Z5038 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R Z6632 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7825 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4192,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1535,Z5320,Z1535,Z1535⟩,⟨Z2547,Z6871,Z2547,Z2547⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3311 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z898,Z4248,Z898,Z898⟩,⟨(R u27 Z1558 27),(R Z5412 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,(R Z6922 u98 98),Z2585,Z2585⟩⟩,⟨⟨Z191,Z3521,Z191,Z191⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4446,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6003 u44 44) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7154 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z510,Z3752,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4680 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6376 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2928 57),(R Z7691 u98 98),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,⟨(R u21 Z1456 21),Z5091,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2388,Z6704,Z2388,Z2388⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z4308,Z927,Z927⟩,⟨Z1603,(R Z5460 u56 56),Z1603,Z1603⟩,⟨Z2626,(R (R Z7002 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3575,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1113,Z4504,Z1113,Z1113⟩,⟨(R (R u101 Z1904 101) u102 102),Z6068,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2781,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨Z1355,Z4908,Z1355,Z1355⟩,⟨(R Z2220 u108 108),Z6518,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4126,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1505,Z5141,Z1505,Z1505⟩,⟨Z2420,Z6761,Z2420,Z2420⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),Z4344,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,Z5646,Z1726,Z1726⟩,⟨Z2661,(R (R Z7046 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z417 1),Z3637,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4560,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1999 101),Z6154,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2832,(R Z7343 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z628,Z3840,Z628,Z628⟩,⟨(R u91 Z1387 91),Z4957,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R (R Z6573 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4156,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1522,(R Z5218 u56 56),Z1522,Z1522⟩,⟨(R u57 Z2490 57),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z4388,Z1029,Z1029⟩,⟨Z1812,(R Z5819 u56 56),Z1812,Z1812⟩,⟨Z2687,Z7093,Z2687,Z2687⟩⟩,⟨⟨Z481,Z3703,Z481,Z481⟩,⟨(R u24 Z1202 24),Z4620,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2112,Z6237,Z2112,Z2112⟩,⟨(R u128 Z2887 128),Z7384,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u16 Z673 16),Z3877,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1404 27),Z5059,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),(R (R Z6637 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7837,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4200,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1539,Z5333,Z1539,Z1539⟩,⟨Z2553,Z6879,Z2553,Z2553⟩,(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3300 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4212,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1544,(R Z5348 u56 56),Z1544,Z1544⟩,⟨Z2559,Z6901,Z2559,Z2559⟩⟩,⟨⟨Z161,Z3472,Z161,Z161⟩,⟨(R Z1037 u88 88),Z4400,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1821,Z5910,Z1821,Z1821⟩,⟨Z2695,Z7124,Z2695,Z2695⟩⟩,⟨⟨Z491,Z3719,Z491,Z491⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4644,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2134,(R (R Z6268 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u128 Z2896 128),(R Z7525 u98 98),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z678,Z3883,Z678,Z678⟩,⟨(R u91 Z1425 91),(R Z5069 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R (R Z6642 u44 44) u108 108),Z2368,Z2368⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3316 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4268,Z908,Z908⟩,⟨(R u27 Z1572 27),Z5424,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u98 98),(R (R Z6952 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3546,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z4464,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1885 37),Z6014,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z7163,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z4700,Z1329,Z1329⟩,⟨Z2188,Z6394,Z2188,Z2188⟩,⟨(R u121 Z2933 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,⟨Z1483,Z5100,Z1483,Z1483⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4322,Z933,Z933⟩,⟨(R u128 Z1636 128),Z5487,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2641,(R (R Z7017 u44 44) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z335 72),Z3593,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1140,Z4524,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z6086,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2802 u102 102),Z7259,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u16 Z582 16),Z3817,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1374 27),Z4914,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2281 37),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2950 57),(R Z7755 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4134,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1510,(R Z5179 u56 56),Z1510,Z1510⟩,⟨Z2431,Z6776,Z2431,Z2431⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z4356 u56 56),Z989,Z989⟩,⟨(R Z1737 u38 38),(R Z5713 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2674,(R (R Z7061 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),(R Z4576 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z6193 u98 98),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2845,(R Z7356 u98 98),Z2845,Z2845⟩⟩,⟨⟨(R Z643 u5 5),Z3860,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1392 91),Z4970,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z6588,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7792,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4168,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1528,(R Z5264 u56 56),Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z6854,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3304 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4226,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,(R Z5378 u56 56),Z1548,Z1548⟩,⟨Z2565,Z6908,Z2565,Z2565⟩⟩,⟨⟨(R Z166 u8 8),Z3493,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1044 21),Z4416,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5965,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2700,(R Z7131 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨(R Z2140 u44 44),Z6357,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2914 57),(R (R Z7532 u44 44) u108 108),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 Z682 16),Z4050,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1429 91),Z5079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),Z6665,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z916,Z4284,Z916,Z916⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,(R Z6982 u98 98),Z2606,Z2606⟩⟩,⟨⟨(R u72 Z284 72),Z3563,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u21 Z1105 21),Z4480,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1896 101),Z6022,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,(R Z7205 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z546 91),Z3784,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,(R Z4712 u56 56),Z1345,Z1345⟩,⟨Z2196,(R (R Z6505 u44 44) u108 108),Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4100,Z715,Z715⟩,⟨(R Z1498 u85 85),Z5109,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,Z6743,Z2406,Z2406⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z944 27),Z4328,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5538 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,Z7023,Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3603,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4532,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6114,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2806,(R (R Z7275 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z612 u80 80),Z3824,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1379 91),Z4926,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),(R Z6552 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2954 57),(R Z7760 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,⟨Z1515,Z5193,Z1515,Z1515⟩,⟨Z2435,Z6800,Z2435,Z2435⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3425,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z4364,Z1005,Z1005⟩,⟨Z1773,Z5737,Z1773,Z1773⟩,⟨Z2680,Z7066,Z2680,Z2680⟩⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨Z1194,Z4596,Z1194,Z1194⟩,⟨Z2086,(R (R Z6206 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2853,(R (R Z7363 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z665,Z3864,Z665,Z665⟩,⟨(R u27 Z1397 27),(R Z5008 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R Z6629 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7821 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4182,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1532,(R Z5309 u56 56),Z1532,Z1532⟩,⟨Z2541,(R (R Z6866 u44 44) u108 108),Z2541,Z2541⟩,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3308 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z4238 u56 56),Z892,Z892⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨Z2578,Z6914,Z2578,Z2578⟩⟩,⟨⟨(R u72 Z185 72),Z3512,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4434,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 Z1851 104),(R Z5990 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7141,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z507,Z3747,Z507,Z507⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4672,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6373 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4064,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u21 Z1449 21),Z5088,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2382,Z6693,Z2382,Z2382⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z4296,Z924,Z924⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2620,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3570,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1109 24),Z4492,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1901 101),Z6058,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7241 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3791,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨Z2214,Z6509,Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R Z7735 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4116,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1502,Z5127,Z1502,Z1502⟩,⟨Z2415,(R (R Z6757 u44 44) u108 108),Z2415,Z2415⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z967 91),Z4338,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2655,Z7031,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z408 1),Z3632,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2828 u56 56),(R Z7310 u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3835,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1383 91),Z4937,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),(R Z6560 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z766,Z4150,Z766,Z766⟩,⟨Z1519,Z5214,Z1519,Z1519⟩,⟨(R u128 Z2464 128),Z6830,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z4380,Z1018,Z1018⟩,⟨Z1789,(R Z5783 u56 56),Z1789,Z1789⟩,⟨Z2684,Z7089,Z2684,Z2684⟩⟩,⟨⟨Z475,Z3666,Z475,Z475⟩,⟨(R (R Z1198 u85 85) u88 88),Z4612,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6217,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,(R (R Z7379 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z670,Z3874,Z670,Z670⟩,⟨(R u27 Z1401 27),(R Z5052 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R (R Z6633 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7827 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4194,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1536,Z5321,Z1536,Z1536⟩,⟨Z2548,Z6874,Z2548,Z2548⟩,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3312 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4252,Z901,Z901⟩,⟨(R u27 Z1560 27),Z5419,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u98 98),Z6923,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3522,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4448,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1879 37),(R (R Z6004 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7155 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z511,Z3754,Z511,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4684,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2168 u98 98),Z6377,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2929 57),(R Z7693 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z691,Z4076,Z691,Z691⟩,⟨(R u21 Z1461 21),Z5092,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2389,(R (R Z6724 u44 44) u108 108),Z2389,Z2389⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z4312,Z929,Z929⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨Z2627,Z7003,Z2627,Z2627⟩⟩,⟨⟨(R Z326 u5 5),Z3577,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1114,Z4508,Z1114,Z1114⟩,⟨Z1958,(R (R Z6073 u44 44) u108 108),Z1958,Z1958⟩,⟨Z2790,(R Z7251 u98 98),Z2790,Z2790⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨Z1356,Z4909,Z1356,Z1356⟩,⟨(R Z2221 u108 108),Z6525,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4128,Z724,Z724⟩,⟨Z1506,(R Z5144 u56 56),Z1506,Z1506⟩,⟨Z2421,Z6762,Z2421,Z2421⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),Z4346,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1733 u38 38),(R Z5647 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2662,Z7047,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z424 1),Z3639,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4564,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z2000 101),Z6156,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2833,(R (R Z7346 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z630,Z3841,Z630,Z630⟩,⟨(R u91 Z1388 91),Z4959,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4160,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1524,Z5220,Z1524,Z1524⟩,⟨(R u57 Z2493 57),(R Z6842 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z139,Z3447,Z139,Z139⟩,⟨Z1030,Z4392,Z1030,Z1030⟩,⟨Z1813,(R Z5849 u56 56),Z1813,Z1813⟩,⟨Z2689,(R Z7118 u98 98),Z2689,Z2689⟩⟩,⟨⟨Z482,Z3708,Z482,Z482⟩,⟨(R u24 Z1203 24),Z4624,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2117,Z6249,Z2117,Z2117⟩,⟨(R u104 Z2888 104),Z7392,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u16 Z674 16),Z3879,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1421 91),Z5060,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,(R (R Z6638 u44 44) u108 108),Z2356,Z2356⟩,⟨(R (R Z3075 u44 44) u64 64),Z7840,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4204,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1540,Z5334,Z1540,Z1540⟩,⟨Z2554,Z6881,Z2554,Z2554⟩,(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3301 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z840 1),Z4216,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1545,Z5352,Z1545,Z1545⟩,⟨Z2560,Z6903,Z2560,Z2560⟩⟩,⟨⟨(R Z162 u8 8),Z3475,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1038 u88 88),(R Z4408 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨Z2696,Z7126,Z2696,Z2696⟩⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4648,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2135,Z6269,Z2135,Z2135⟩,⟨(R u104 Z2897 104),(R Z7526 u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z679,Z3884,Z679,Z679⟩,⟨(R u91 Z1426 91),Z5070,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R Z6647 u44 44) u108 108),Z2371,Z2371⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4272,Z909,Z909⟩,⟨(R u91 Z1580 91),Z5426,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u98 98),Z6953,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3547,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4470,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6016,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),(R Z7178 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z534,Z3775,Z534,Z534⟩,⟨Z1330,Z4704,Z1330,Z1330⟩,⟨(R Z2193 u44 44),(R Z6494 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,Z4094,Z706,Z706⟩,⟨(R Z1494 u85 85),Z5101,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,(R Z6738 u98 98),Z2403,Z2403⟩,Z3155⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4323,Z934,Z934⟩,⟨(R u128 Z1645 128),Z5493,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2642,(R (R Z7018 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z352,Z3598,Z352,Z352⟩,⟨Z1141,Z4526,Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z6088,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2803 u102 102),(R (R Z7272 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z589 u44 44),Z3818,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1376 27),(R Z4917 u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2284 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2951 57),(R Z7756 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4136,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1511,(R Z5187 u56 56),Z1511,Z1511⟩,⟨Z2432,Z6777,Z2432,Z2432⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z995 24),Z4358,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1765,(R Z5721 u56 56),Z1765,Z1765⟩,⟨Z2675,Z7062,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3651,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1162 21),Z4580,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6194 u98 98),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2847,(R Z7358 u98 98),Z2847,Z2847⟩⟩,⟨⟨(R Z644 u5 5),Z3861,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1393 91),(R Z4975 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨Z2998,(R (R Z7818 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z780 16),Z4172,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1529,(R Z5273 u56 56),Z1529,Z1529⟩,⟨(R u121 Z2529 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3305 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z866 65),Z4228,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1549,Z5383,Z1549,Z1549⟩,⟨Z2568,(R (R Z6910 u44 44) u108 108),Z2568,Z2568⟩⟩,⟨⟨(R Z167 u8 8),Z3495,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4424,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5973,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u37 Z2703 37),(R Z7133 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z502,Z3743,Z502,Z502⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4660 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2141 u44 44),Z6358,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z7546 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z683 16),Z4052,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),Z6676,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z918,Z4288,Z918,Z918⟩,⟨(R u91 Z1590 91),Z5441,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,(R (R Z6985 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u72 Z287 72),Z3564,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1106 24),Z4484,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1897 101),Z6030,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2771,(R (R Z7208 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z548 91),Z3786,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,(R Z4716 u56 56),Z1347,Z1347⟩,⟨Z2207,(R (R Z6506 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z7719,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,(R Z4107 u56 56),Z716,Z716⟩,⟨(R Z1499 u85 85),Z5115,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2409,Z6744,Z2409,Z2409⟩,Z3178⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z4332,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5547 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,Z7024,Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3604,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4536,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6126,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2821,(R (R Z7276 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3825,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1380 91),Z4928,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R Z6554 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2955 57),(R Z7763 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4144,Z761,Z761⟩,⟨Z1516,Z5208,Z1516,Z1516⟩,⟨(R u16 Z2439 16),Z6801,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1006 24),Z4366,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1775,(R Z5749 u56 56),Z1775,Z1775⟩,⟨Z2681,Z7084,Z2681,Z2681⟩⟩,⟨⟨Z462,Z3661,Z462,Z462⟩,⟨(R (R Z1195 u85 85) u88 88),Z4600,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z6207 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,Z7364,Z2854,Z2854⟩⟩,⟨⟨Z666,Z3866,Z666,Z666⟩,⟨(R u27 Z1398 27),Z5022,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z6630 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7823 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4184,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1533,Z5313,Z1533,Z1533⟩,⟨Z2542,(R (R Z6867 u44 44) u108 108),Z2542,Z2542⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3309 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,(R Z4240 u56 56),Z894,Z894⟩,⟨Z1553,(R Z5404 u56 56),Z1553,Z1553⟩,⟨Z2580,Z6918,Z2580,Z2580⟩⟩,⟨⟨(R u72 Z186 72),Z3517,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4436,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨(R u37 Z2714 37),(R (R Z7152 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z508,Z3749,Z508,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6374 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2924 57),(R (R Z7550 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4068,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1450,Z5089,Z1450,Z1450⟩,⟨Z2385,Z6694,Z2385,Z2385⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z925,(R Z4300 u56 56),Z925,Z925⟩,⟨(R u91 Z1597 91),Z5454,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,(R Z6995 u98 98),Z2621,Z2621⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3572,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1110 24),Z4496,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1902 101),(R Z6062 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2778 u38 38),Z7242,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3792,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1352,Z4906,Z1352,Z1352⟩,⟨(R Z2217 u108 108),Z6513,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7737 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4122,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨Z2417,Z6759,Z2417,Z2417⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3385,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z970 91),Z4340,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5602,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,Z7037,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3633,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4552,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1997 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2829 u56 56),(R (R Z7313 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z618,Z3837,Z618,Z618⟩,⟨(R u91 Z1384 91),Z4952,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),(R Z6562 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,⟨Z1520,Z5215,Z1520,Z1520⟩,⟨(R u128 (R u104 Z2469 104) 128),(R (R Z6832 u44 44) u108 108),(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4382,Z1019,Z1019⟩,⟨Z1799,(R Z5798 u56 56),Z1799,Z1799⟩,⟨Z2685,Z7090,Z2685,Z2685⟩⟩,⟨⟨Z478,Z3668,Z478,Z478⟩,⟨(R Z1199 u88 88),Z4614,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2106 121),Z6218,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R Z7380 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨(R u27 Z1402 27),Z5057,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),(R (R Z6634 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7828 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4196,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1537,(R Z5323 u56 56),Z1537,Z1537⟩,⟨Z2551,Z6875,Z2551,Z2551⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3313 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z4254,Z904,Z904⟩,⟨(R u27 Z1565 27),Z5420,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2589,(R (R Z6925 u44 44) u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3524,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4452,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1880 37),Z6005,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z7156 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3756,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z4688,Z1307,Z1307⟩,⟨(R (R Z2169 u98 98) u108 108),Z6381,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7695 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z702,Z4078,Z702,Z702⟩,⟨Z1463,Z5094,Z1463,Z1463⟩,⟨Z2392,Z6727,Z2392,Z2392⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4316,Z930,Z930⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5462,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2630,Z7005,Z2630,Z2630⟩⟩,⟨⟨(R u72 Z331 72),Z3579,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1115,Z4512,Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R Z7253 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u16 Z566 16),Z3813,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1357,Z4910,Z1357,Z1357⟩,⟨Z2222,(R Z6534 u98 98),Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4130,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1507,(R Z5153 u56 56),Z1507,Z1507⟩,⟨Z2424,(R (R Z6772 u44 44) u108 108),Z2424,Z2424⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3403,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z4348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z5651,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,Z7051,Z2663,Z2663⟩⟩,⟨⟨Z429,Z3641,Z429,Z429⟩,⟨(R u24 Z1155 24),Z4568,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u72 Z2047 72) 104),Z6158,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2837,Z7347,Z2837,Z2837⟩⟩,⟨⟨(R Z639 u5 5),Z3854,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),(R Z4962 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R (R Z6576 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7784,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4162,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1525,Z5221,Z1525,Z1525⟩,⟨(R u57 Z2497 57),(R Z6844 u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z141,Z3449,Z141,Z141⟩,⟨Z1031,Z4394,Z1031,Z1031⟩,⟨Z1814,(R Z5853 u56 56),Z1814,Z1814⟩,⟨Z2690,Z7119,Z2690,Z2690⟩⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨(R u24 Z1206 24),Z4628,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2122,(R (R Z6265 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u128 Z2890 128),(R Z7512 u98 98),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u16 Z675 16),Z3880,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1422 91),Z5061,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R (R Z6639 u44 44) u108 108),Z2361,Z2361⟩,⟨(R Z3076 u44 44),Z7843,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4206,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1541,Z5335,Z1541,Z1541⟩,⟨Z2555,Z6887,Z2555,Z2555⟩,(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3302 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4220,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1546,Z5366,Z1546,Z1546⟩,⟨Z2561,Z6906,Z2561,Z2561⟩⟩,⟨⟨(R Z163 u8 8),Z3489,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1040 u88 88),Z4410,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨Z2698,(R Z7128 u98 98),Z2698,Z2698⟩⟩,⟨⟨Z497,Z3722,Z497,Z497⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4650,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2136,Z6277,Z2136,Z2136⟩,⟨(R u128 (R u104 Z2899 104) 128),(R Z7528 u98 98),(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨Z680,Z3885,Z680,Z680⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6657,Z2374,Z2374⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4276,Z913,Z913⟩,⟨(R u91 Z1584 91),(R Z5427 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6955,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3550,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z4472,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1894 101),Z6018,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),(R (R Z7181 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z541 91),Z3776,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1331,Z4708,Z1331,Z1331⟩,⟨(R Z2194 u44 44),Z6497,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z707,Z4096,Z707,Z707⟩,⟨(R Z1495 u85 85),Z5104,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R (R Z6741 u44 44) u108 108),Z2404,Z2404⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z4324,Z935,Z935⟩,⟨(R (R Z1653 u80 80) u88 88),Z5535,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2644,(R (R Z7019 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z380 72),Z3599,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4528,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z6090,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2804 u102 102),(R (R Z7273 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z593,Z3820,Z593,Z593⟩,⟨(R u27 Z1377 27),Z4920,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2952 57),(R Z7757 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4138,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1512,(R Z5189 u56 56),Z1512,Z1512⟩,⟨Z2433,(R Z6796 u98 98),Z2433,Z2433⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),Z4360,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1770,(R Z5728 u56 56),Z1770,Z1770⟩,⟨Z2676,Z7063,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z450 65),Z3652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1164 21),Z4584,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2064,(R Z6196 u98 98),Z2064,Z2064⟩,⟨Z2850,(R Z7359 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,⟨Z1394,Z5003,Z1394,Z1394⟩,⟨Z2332,Z6592,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7819 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4176 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1530,(R Z5288 u56 56),Z1530,Z1530⟩,⟨(R u121 Z2532 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3306 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z878 u85 85),Z4230,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1550,Z5388,Z1550,Z1550⟩,⟨Z2571,Z6911,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z173 72),Z3496,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4428,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5974,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u37 Z2706 37),(R Z7135 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z504,Z3745,Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4664,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,(R Z6362 u98 98),Z2150,Z2150⟩,⟨(R u57 Z2918 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4054,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1446,(R Z5084 u56 56),Z1446,Z1446⟩,⟨(R Z2380 u102 102),Z6690,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4290,Z920,Z920⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2616,Z6986,Z2616,Z2616⟩⟩,⟨⟨(R Z298 u102 102),Z3566,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1107 24),Z4488,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1898 101),Z6036,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7209,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3787,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1349,(R Z4720 u56 56),Z1349,Z1349⟩,⟨Z2209,(R (R Z6507 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u121 Z2940 121),Z7727,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,(R Z4108 u56 56),Z717,Z717⟩,⟨Z1500,(R Z5123 u56 56),Z1500,Z1500⟩,⟨Z2412,Z6746,Z2412,Z2412⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z954 27),Z4334,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5555 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2650,Z7025,Z2650,Z2650⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3613,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1146 u85 85),(R Z4540 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6130 u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2824,Z7279,Z2824,Z2824⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3830,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1381 91),Z4930,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2294 37),(R Z6556 u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2956 57),(R Z7764 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,⟨Z1517,Z5211,Z1517,Z1517⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6803,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1008 24),Z4368,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1787,(R Z5775 u56 56),Z1787,Z1787⟩,⟨Z2682,(R Z7085 u98 98),Z2682,Z2682⟩⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨(R (R Z1196 u85 85) u88 88),Z4604,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),(R (R Z6208 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,(R (R Z7377 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z668,Z3868,Z668,Z668⟩,⟨(R u27 Z1399 27),(R Z5025 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R (R Z6631 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7824 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4188,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1534,Z5316,Z1534,Z1534⟩,⟨Z2544,Z6870,Z2544,Z2544⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3310 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z896,Z4244,Z896,Z896⟩,⟨(R u27 Z1554 27),(R Z5408 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2582,Z6921,Z2582,Z2582⟩⟩,⟨⟨Z187,Z3519,Z187,Z187⟩,⟨Z1095,Z4444,Z1095,Z1095⟩,⟨(R u104 Z1863 104),(R (R Z6002 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7153 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z509,Z3750,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4678 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2166 u108 108),(R (R Z6375 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2926 57),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z689,Z4072,Z689,Z689⟩,⟨(R u21 Z1455 21),Z5090,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2386,Z6702,Z2386,Z2386⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4304,Z926,Z926⟩,⟨(R u91 Z1598 91),Z5457,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z6997 u98 98),Z2623,Z2623⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3574,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1111 24),(R Z4500 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1903 101),Z6066,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7248 u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,Z4907,Z1353,Z1353⟩,⟨(R Z2219 u108 108),Z6517,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7739 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4124,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1504,Z5139,Z1504,Z1504⟩,⟨Z2418,Z6760,Z2418,Z2418⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z88,Z3386,Z88,Z88⟩,⟨(R u91 Z971 91),Z4342,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5643 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2657,Z7042,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z415 1),Z3635,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4556,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1998 101),(R (R Z6143 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),Z7317,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z621,Z3839,Z621,Z621⟩,⟨(R u91 Z1385 91),Z4955,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),(R Z6564 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨Z1521,Z5217,Z1521,Z1521⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6835,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z4384,Z1025,Z1025⟩,⟨Z1811,(R Z5812 u56 56),Z1811,Z1811⟩,⟨Z2686,Z7092,Z2686,Z2686⟩⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,⟨(R Z1200 u85 85),Z4616,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),Z6225,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2886,(R (R Z7381 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z672 16),Z3876,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1403 27),Z5058,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),(R (R Z6636 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,(R (R Z7830 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4198,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1538,Z5330,Z1538,Z1538⟩,⟨Z2552,Z6876,Z2552,Z2552⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3314 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4256,Z905,Z905⟩,⟨(R u27 Z1566 27),Z5421,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2590 u98 98),Z6926,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3525,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R Z4456 u56 56),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1882 37),Z6009,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2732 101),Z7159,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z520 27),Z3757,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1324,Z4692,Z1324,Z1324⟩,⟨Z2170,Z6390,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z703,Z4084,Z703,Z703⟩,⟨(R u21 Z1467 21),Z5095,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2394,Z6732,Z2394,Z2394⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z4318,Z931,Z931⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5469 u56 56),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2632,Z7006,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z332 72),Z3589,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1138,Z4516,Z1138,Z1138⟩,⟨(R u37 Z1970 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2797,(R Z7254 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z570 16),Z3814,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1358,Z4911,Z1358,Z1358⟩,⟨Z2276,(R Z6535 u98 98),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4131,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1508,(R Z5161 u56 56),Z1508,Z1508⟩,⟨Z2429,Z6773,Z2429,Z2429⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z4352,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z5656,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z7054,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z434 65),Z3642,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1157 24),Z4572,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6162,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2839,Z7349,Z2839,Z2839⟩⟩,⟨⟨(R Z640 u5 5),Z3858,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1390 91),Z4968,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),Z6585,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7787,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4164,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1526,Z5229,Z1526,Z1526⟩,⟨(R u121 Z2516 121),(R Z6845 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3237⟩⟩,⟨⟨⟨Z149,Z3469,Z149,Z149⟩,⟨Z1035,Z4396,Z1035,Z1035⟩,⟨Z1817,(R Z5857 u56 56),Z1817,Z1817⟩,⟨Z2693,(R (R Z7121 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z485,Z3716,Z485,Z485⟩,⟨(R u24 Z1212 24),Z4632,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2124,(R (R Z6266 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u104 Z2891 104),(R (R Z7515 u44 44) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z676,Z3881,Z676,Z676⟩,⟨(R u91 Z1423 91),Z5062,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R (R Z6640 u44 44) u108 108),Z2365,Z2365⟩,⟨(R (R Z3077 u44 44) u64 64),Z7844,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z830,Z4208,Z830,Z830⟩,⟨Z1542,(R Z5336 u56 56),Z1542,Z1542⟩,⟨Z2557,Z6890,Z2557,Z2557⟩,(R u128 Z3297 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36191 ok36191)
