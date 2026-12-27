import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296514854936) (lf 8117504248913009967172) (lf 57349)) (node (lf 1941677) (lf 139651063988320) (lf 1941677) (lf 1941677)) (node (lf 14295916741) (lf 1080980470881746996) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8191047997842755108872) (lf 2040055) (lf 2040055))) (node (node (lf 11342651529) (lf 810734803673841694) (lf 11342651529) (lf 11342651529)) (node (lf 1515577) (lf 963880281621315608) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1144050653250650208) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358756543) (lf 108861181181966) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 8486529180390187106332) (lf 4228243487) (lf 4228243487)) (node (lf 7449927779) (lf 98416625844250) (lf 7449927779) (lf 7449927779)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077))) (node (node (lf 14966579343) (lf 1116999922857476160) (lf 14966579343) (lf 14966579343)) (node (lf 13490512009) (lf 1134999473396383784) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 999906881429028932) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244369) (lf 13288128560) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 107212585041944) (lf 8707800060372300988486) (lf 1335435)) (node (lf 1071961176664227982) (lf 136355549110392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232641470535) (lf 131954818678848) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599019) (lf 1062924286098276360) (lf 16980599019) (lf 16980599019))) (node (node (lf 783713206178758790) (lf 774711504212951080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526441) (lf 7895918118056491204636) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 12013600776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590881) (lf 8117450176030667472910) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12416393365) (lf 864790093830291508) (lf 12416393365) (lf 12416393365)) (node (lf 11806492703664705568816) (lf 6641611579735509680158) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8121016361) (lf 1062947928685772826) (lf 8121016361) (lf 8121016361)) (node (lf 3359023) (lf 8781587009179482718228) (lf 3359023) (lf 3359023))) (node (node (lf 1335331) (lf 16107765955) (lf 1335331) (lf 1335331)) (node (lf 1925315) (lf 864785692898099244) (lf 1925315) (lf 1925315)) (node (lf 141303419347153) (lf 1112519963132674118) (lf 141303419347153) (lf 141303419347153)) (node (lf 3408225) (lf 122059079008326) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1220741) (lf 756690508633669660) (lf 8707863116264642429008) (lf 1220741)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 116561655103572) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227553884) (lf 8191345235418162102280) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 1035920282600914984) (lf 1220629) (lf 1220629)) (node (lf 12953542829) (lf 1080959578549895196) (lf 12953542829) (lf 12953542829)) (node (lf 122610177982622) (lf 882783596854009870) (lf 122610177982622) (lf 122610177982622)) (node (lf 1157564759124410608) (lf 8781641049076476379150) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8043492070650799079562) (lf 1144013270727770164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 9150422816960100646942) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 14898937907) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 140747824168986) (lf 3506487) (lf 3506487))) (node (node (lf 810742502202294404) (lf 131955624009812) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 6375989319) (lf 1135039059036438572) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 1153043562411065438) (lf 2056419) (lf 2056419)) (node (lf 3309935) (lf 130857722298476) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13355786375) (lf 107212853477404) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 9297933715856727310360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 136355549610104) (lf 6376104027) (lf 6376104027)) (node (lf 16980549869) (lf 8117234003248553295886) (lf 16980549869) (lf 16980549869))) (node (node (lf 7822230218758660702340) (lf 1026915282369413164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980025501) (lf 1026930676673052700) (lf 16980025501) (lf 16980025501)) (node (lf 15504007331) (lf 16577101844) (lf 15504007331) (lf 15504007331)) (node (lf 3178761) (lf 9932505108) (lf 3178761) (lf 3178761))) (node (node (lf 14832345237) (lf 109964048818240) (lf 14832345237) (lf 14832345237)) (node (lf 12027736550504854511682) (lf 1080959579355201576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127590605) (lf 120954265763888) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 8191246166121964421146) (lf 3227973) (lf 3227973))) (node (node (lf 11745419427) (lf 1135024766928781398) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 1144009971320225838) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 5682263782215928414216) (lf 7852433461) (lf 7852433461)) (node (lf 3416479) (lf 999913472794427440) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 878300893584719896) (lf 9445669822222513602628) (lf 548871)) (node (lf 34637904994319) (lf 1117018061242564708) (lf 34637904994319) (lf 34637904994319)) (node (lf 117112149942421) (lf 9298194940028278063156) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929))) (node (node (lf 1171595) (lf 954870333990141982) (lf 1171595) (lf 1171595)) (node (lf 8120639541) (lf 1144024266716463128) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 1117024664419237990) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445881521099734106334) (lf 129751902421006) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10330428896601853558792) (lf 954870335063883822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575599) (lf 9298194926834138529820) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 882790197346467866) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 8707745989688981749780) (lf 3490073) (lf 3490073))) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 14027399305) (lf 1117024660258488360) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 1071964470836232243) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391829) (lf 15838576688) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 1035935126880305176) (lf 8707854103567829532742) (lf 1597603)) (node (lf 35737416605737) (lf 139654083993726) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248573974) (lf 1080980471687053376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114816731) (lf 8191237149027105013768) (lf 17114816731) (lf 17114816731))) (node (node (lf 1712265) (lf 878300894658461736) (lf 1712265) (lf 1712265)) (node (lf 16711622825) (lf 6641584557038233780252) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 891787497708085256) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238421270592) (lf 9445615749340171108366) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 12416393353) (lf 954870335466537012) (lf 12416393353) (lf 12416393353)) (node (lf 1441222253865271344) (lf 1080959578684112926) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 197918938923048) (lf 974896) (lf 197918938923048) (lf 197918938923048)) (node (lf 3211569) (lf 8781641052375011262484) (lf 3211569) (lf 3211569))) (node (node (lf 11611218083) (lf 138551888470140) (lf 11611218083) (lf 11611218083)) (node (lf 1053962173263921290) (lf 9371810775139363586092) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140753663541456) (lf 1062963873282097232) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539297) (lf 120960238452816) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 878297595318222876) (lf 8707863122861712195676) (lf 1006706695)) (node (lf 1387172460663054386) (lf 1080949682676662296) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711868569) (lf 126457259802720) (lf 16711868569) (lf 16711868569)) (node (lf 141304224768221) (lf 8707863076682223829000) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 46731190542357) (lf 1116985075893731368) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980074677) (lf 8486313007608072929308) (lf 16980074677) (lf 16980074677)) (node (lf 53332690051153) (lf 891811142040076302) (lf 53332690051153) (lf 53332690051153)) (node (lf 1157564758855909568) (lf 9445732842930482954254) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1286173) (lf 109963646165050) (lf 1286173) (lf 1286173)) (node (lf 1459212463387459588) (lf 109961766764574) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639370194860933164) (lf 16577822828) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391803) (lf 990876586591256602) (lf 3391803) (lf 3391803))) (node (node (lf 1026919682631024772) (lf 1135023667417153620) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 1153052358504087662) (lf 1859763) (lf 1859763)) (node (lf 3539315) (lf 936856480001851440) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13355901063) (lf 1035935127148740636) (lf 13355901063) (lf 13355901063)) (node (lf 1515671) (lf 7896017195049270280216) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 1144052857240010876) (lf 14832853203) (lf 14832853203)) (node (lf 2089087) (lf 9445399576558056931342) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 131952939196460) (lf 2080579607) (lf 2080579607)) (node (lf 1135012671697354908) (lf 954848889352650780) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852630117) (lf 891794094777851924) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 120956211920916) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915343) (lf 963875882702389312) (lf 52228882915343) (lf 52228882915343)) (node (lf 98531217821735768159698950) (lf 864783493874843688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167084) (lf 135805524607024) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162439) (lf 8117504225823265783834) (lf 3162439) (lf 3162439))) (node (node (lf 15503515783) (lf 125357412614240) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 7822257255745224917044) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 7305577260705321746440) (lf 16712114357) (lf 16712114357)) (node (lf 3383707) (lf 1062970465587003440) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 9445723865418042146884) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1144039659006836836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 1026930678686318650) (lf 16443416773) (lf 16443416773)) (node (lf 17249018041) (lf 122054918258696) (lf 17249018041) (lf 17249018041))) (node (node (lf 17985536028) (lf 1026907585788018718) (lf 17985536028) (lf 17985536028)) (node (lf 3825541145) (lf 131951596666904) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 1144052859924365436) (lf 139103053766869) (lf 139103053766869)) (node (lf 9408965512754617893054) (lf 891790796242944014) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1261038683667218440) (lf 1026916381881040942) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325087) (lf 9298275991627431346204) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1112497969947000858) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440925) (lf 8117459186528457113620) (lf 3440925) (lf 3440925))) (node (node (lf 1302681) (lf 117661167542358) (lf 1302681) (lf 1302681)) (node (lf 876623) (lf 9372062974519473537064) (lf 876623) (lf 876623)) (node (lf 1144046262788374758) (lf 1153057307447263300) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3424599) (lf 114362363281476) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 1116976279800709144) (lf 8781650087062056714310) (lf 1409359877)) (node (lf 1369129474381414440) (lf 1144050654123114616) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967038151) (lf 1135012667535917120) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 8117459179931387346952) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 109962438205480) (lf 1812127763) (lf 1812127763)) (node (lf 1414197357364863026) (lf 8486258964412544385052) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364451359) (lf 999873890375589896) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304359002305) (lf 8707754993589701623822) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269787) (lf 1026919680415924276) (lf 1269787) (lf 1269787)) (node (lf 2105537) (lf 1080962877219045406) (lf 2105537) (lf 2105537)) (node (lf 7449960547) (lf 13288128563) (lf 7449960547) (lf 7449960547)) (node (lf 3391797) (lf 8781713109969049321492) (lf 3391797) (lf 3391797))) (node (node (lf 12148121769) (lf 963886881576763476) (lf 12148121769) (lf 12148121769)) (node (lf 14832738501) (lf 9298113870836938735660) (lf 14832738501) (lf 14832738501)) (node (lf 1007699) (lf 999920075568562268) (lf 1007699) (lf 1007699)) (node (lf 3539307) (lf 140751448047696) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1543626759) (lf 864776894858919964) (lf 9445795936206219739228) (lf 1543626759)) (node (lf 12416622741) (lf 6641539518842936737816) (lf 12416622741) (lf 12416622741)) (node (lf 16711753881) (lf 139651399532640) (lf 16711753881) (lf 16711753881)) (node (lf 16980599005) (lf 9445795890026731372552) (lf 16980599005) (lf 16980599005))) (node (node (lf 46732801187861) (lf 1144006673658003496) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953493677) (lf 900822190524940316) (lf 12953493677) (lf 12953493677)) (node (lf 1585320401457348688) (lf 1112510063769780238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 693635709696950292) (lf 3227907) (lf 3227907))) (node (node (lf 6241361941) (lf 102263910301754) (lf 6241361941) (lf 6241361941)) (node (lf 125908377247941) (lf 9150548917749667250206) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091627) (lf 17181335680) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 7674728324857902694426) (lf 3350935) (lf 3350935))) (node (node (lf 6912548903) (lf 117660831187030) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 109962840506414) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131109) (lf 639585917098639368) (lf 8121131109) (lf 8121131109)) (node (lf 3424633) (lf 1071964470836232240) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740061028098481635332) (lf 1134992877333479452) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466519) (lf 900822190256504856) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 1144046260975550548) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747998) (lf 7305604285601620901902) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10268893331) (lf 1135001673426501676) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1080981568782778396) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 1112503467102568468) (lf 15906676963) (lf 15906676963)) (node (lf 3293453) (lf 140747421515796) (lf 3293453) (lf 3293453))) (node (node (lf 10551960982613777367054) (lf 1026926277485690944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1035937878814244998) (lf 109962437853224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007367613317292) (lf 891820486345408580) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342663) (lf 9445669799132769419290) (lf 3342663) (lf 3342663))) (node (node (lf 3825606697) (lf 16106913859) (lf 3825606697) (lf 3825606697)) (node (lf 51132995625029) (lf 9150422829054728552500) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 8707529810309797806088) (lf 16443547861) (lf 16443547861)) (node (lf 3539327) (lf 1153043558988234800) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 954870333587488792) (lf 8781713136357328388164) (lf 1204359)) (node (lf 130854635823270) (lf 1117019164512288870) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330671253) (lf 9150620990736868098106) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 882780298319101960) (lf 8389615675) (lf 8389615675))) (node (node (lf 1216014783430647814) (lf 1134993976845107230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526453) (lf 9298275989428408090648) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 806225706286743560) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70927023841345) (lf 1062927584633159694) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10268893333) (lf 1116999921649516590) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 774706003769131038) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 990876586591281178) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440927) (lf 9445624759837960749076) (lf 3440927) (lf 3440927))) (node (node (lf 12953297049) (lf 125357748936804) (lf 12953297049) (lf 12953297049)) (node (lf 1794253) (lf 1080959579623637036) (lf 1794253) (lf 1794253)) (node (lf 1144045712696983726) (lf 1112510067527876678) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342685) (lf 130855037943876) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4630683653) (lf 1143997877564981272) (lf 8191345275000580702288) (lf 4630683653)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 122609976631447) (lf 1144046259633373248) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366109) (lf 8117504215927661133832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403111059) (lf 92368305651752) (lf 10403111059) (lf 10403111059)) (node (lf 16845856923) (lf 6641611578635998052380) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424395685918) (lf 1112473779885522958) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224751857) (lf 8191291195521168441358) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10404369013426501156891) (lf 1116991672963498036) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 680003) (lf 7822257243650597011486) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 13960110160) (lf 15906726115) (lf 15906726115)) (node (lf 3359031) (lf 114359544709146) (lf 3359031) (lf 3359031))) (node (node (lf 15369412777) (lf 1026937276360065108) (lf 15369412777) (lf 15369412777)) (node (lf 5436465223) (lf 1116987273641721900) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 1062971565836959838) (lf 2007219) (lf 2007219)) (node (lf 3309933) (lf 140752253354076) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4765048839) (lf 954848892238331932) (lf 4765048839) (lf 4765048839)) (node (lf 516153) (lf 711652310450946072) (lf 516153) (lf 516153)) (node (lf 1117010369560772760) (lf 1144039663100477540) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224653533) (lf 666610813397794830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123821) (lf 9297996768450533867548) (lf 16980123821) (lf 16980123821)) (node (lf 6913040483) (lf 693635709898276884) (lf 6913040483) (lf 6913040483)) (node (lf 3449251) (lf 8117261028144852451348) (lf 3449251) (lf 3449251))) (node (node (lf 14832345243) (lf 1116994971498381370) (lf 14832345243) (lf 14832345243)) (node (lf 8412634141899923931268) (lf 1134993975838244894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823917) (lf 114354578415664) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522881) (lf 8781532969282489057306) (lf 3522881) (lf 3522881))) (node (node (lf 11342766243) (lf 131955758227542) (lf 11342766243) (lf 11342766243)) (node (lf 16174948557) (lf 1144024268192858158) (lf 16174948557) (lf 16174948557)) (node (lf 8389566549) (lf 8190993954647226564616) (lf 8389566549) (lf 8389566549)) (node (lf 3187075) (lf 1062958370958917680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188972293469052932) (lf 756691608145297438) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1368215) (lf 9150422813661565763608) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 136355548954720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358985951) (lf 8781343811501069385742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671546515) (lf 810743599766863918) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 131951865102364) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1112519959777230868) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 990873288056373268) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 131954281373760) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 1117002670025932840) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 990899676335603763) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260747) (lf 9445723842328297963546) (lf 3260747) (lf 3260747))) (node (node (lf 101166412513416) (lf 138547794247776) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544308438262509879364) (lf 109963243159604) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991351) (lf 693629112627183624) (lf 991351) (lf 991351)) (node (lf 878287699444989976) (lf 8191246189211708604484) (lf 878287699444989976) (lf 878287699444989976)))))) (node (node (node (node (node (lf 155653) (lf 878296495538143256) (lf 8191291225207982391364) (lf 155653)) (node (lf 1433647) (lf 1035953271707844708) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 9298122882434240004148) (lf 14295916693) (lf 14295916693)) (node (lf 2089207) (lf 8707556831907562078216) (lf 2089207) (lf 2089207))) (node (node (lf 13490135177) (lf 878307491057238046) (lf 13490135177) (lf 13490135177)) (node (lf 4362543157) (lf 109961364111384) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1144052852273938528) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204578824415) (lf 114358739402766) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1253401) (lf 109962840858670) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 9150611967044938924060) (lf 8523341871) (lf 8523341871)) (node (lf 6913024071) (lf 135800021188634) (lf 6913024071) (lf 6913024071)) (node (lf 3375385) (lf 7674728321559367811092) (lf 3375385) (lf 3375385))) (node (node (lf 14966841503) (lf 1135012668542779456) (lf 14966841503) (lf 14966841503)) (node (lf 14027399365) (lf 1144006672785342504) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735787) (lf 999906877402497092) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293521) (lf 13959299120) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597579) (lf 1026904287253135384) (lf 8781587036667273412678) (lf 1597579)) (node (lf 26941189365801) (lf 136355549569144) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1117002671636545600) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599003) (lf 7305793433487435923464) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171593) (lf 878296496611885096) (lf 1171593) (lf 1171593)) (node (lf 12953526425) (lf 711654509474201628) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616360984732) (lf 16577003528) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70926889590849) (lf 8191237152325639897102) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1253525) (lf 878307492533633076) (lf 1253525) (lf 1253525)) (node (lf 1441222253865320504) (lf 6862972508620426952734) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8120999977) (lf 1112518860668239898) (lf 8120999977) (lf 8120999977)) (node (lf 3408175) (lf 9445669795834234535956) (lf 3408175) (lf 3408175))) (node (node (lf 1306097771362959395) (lf 136352864755832) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1925339) (lf 1080969475228434476) (lf 1925339) (lf 1925339)) (node (lf 140753663541484) (lf 1153030368271532102) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440993) (lf 129755660517446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 878296495806578716) (lf 8781650092559614853200) (lf 13221666949)) (node (lf 1466515) (lf 7895909108658213191704) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 131955624050772) (lf 14430150809) (lf 14430150809)) (node (lf 14020088513050675347548) (lf 8707854069482969071624) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496403) (lf 1035935127954047016) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980123835) (lf 9297942725255005323292) (lf 16980123835) (lf 16980123835)) (node (lf 139652943790238) (lf 882803942785318926) (lf 139652943790238) (lf 139652943790238)) (node (lf 9482770506747171700928) (lf 9445723835731228196878) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8043618172539944263818) (lf 1144021519816441908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1859779) (lf 9297996769550045495326) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 14899634270) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522871) (lf 882790193923751962) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682631073954) (lf 1117009265149542484) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7449731143) (lf 1144046258291195948) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1071986465699643500) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 140753327095916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 1026906486276390940) (lf 10134610055) (lf 10134610055)) (node (lf 1515699) (lf 900815593186639896) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 138554572865660) (lf 6241869851) (lf 6241869851)) (node (lf 16980549853) (lf 8191020979543525720078) (lf 16980549853) (lf 16980549853))) (node (node (lf 7822230220957683957892) (lf 1026927928967725100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16979959965) (lf 131954818383900) (lf 16979959965) (lf 16979959965)) (node (lf 8634112179769926238370) (lf 98416223191060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 1810589) (lf 109964250579008) (lf 1810589) (lf 1810589)) (node (lf 12027664488512300269574) (lf 9150368779262130241576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127590573) (lf 135804450734128) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 8707755000186771390490) (lf 3260741) (lf 3260741))) (node (node (lf 15503515811) (lf 1144031962425442390) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 8486529190285791756334) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 81372987424776) (lf 16980582645) (lf 16980582645)) (node (lf 3441021) (lf 1062963868517138480) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 9518817198302440767492) (lf 837753102903230488) (lf 8191345268403510935620) (lf 9518817198302440767492)) (node (lf 61027123601455) (lf 1117018065000661092) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804037) (lf 1135039059573309492) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 108860778528776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 4362543145) (lf 9298113859841822457880) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 1144046262183510118) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445881521099734106302) (lf 130851414065166) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1261021641035644936) (lf 963865987097739310) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575583) (lf 1117024659453181980) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563297027211302) (lf 1112496870435356698) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522841) (lf 8781532965983954173972) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140077751713934) (lf 116561655455828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 936859236700815496) (lf 1135039058768003112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994799) (lf 1071964475467087940) (lf 131407411994799) (lf 131407411994799)) (node (lf 3490133) (lf 15972810800) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 131951597019160) (lf 8781641079862801956934) (lf 7158066364012550996100)) (node (lf 1369121227842879528) (lf 139654084452478) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038163) (lf 1026926274868412480) (lf 14967038163) (lf 14967038163)) (node (lf 17114816699) (lf 8707745983091911983112) (lf 17114816699) (lf 17114816699))) (node (node (lf 13959807112) (lf 837761898996252712) (lf 13959807112) (lf 13959807112)) (node (lf 16711622809) (lf 900812294920142876) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1112497968739041288) (lf 53332690001951) (lf 53332690001951)) (node (lf 14167680481138641207360) (lf 7674737325460087685134) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1253513) (lf 963869285632622644) (lf 1253513) (lf 1253513)) (node (lf 1581247) (lf 6862999530218191224862) (lf 1581247) (lf 1581247)) (node (lf 197920146898984) (lf 2023472) (lf 197920146898984) (lf 197920146898984)) (node (lf 3309873) (lf 9445723839029763080212) (lf 3309873) (lf 3309873))) (node (node (lf 12148088995) (lf 139651399639166) (lf 12148088995) (lf 12148088995)) (node (lf 14027432133) (lf 109962706288684) (lf 14027432133) (lf 14027432133)) (node (lf 140753663525072) (lf 1071971072536854608) (lf 140753663525072) (lf 140753663525072)) (node (lf 3359079) (lf 122059750096976) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1543577607) (lf 810733704162213916) (lf 8781650099156684619868) (lf 1543577607)) (node (lf 11363716797751741530132) (lf 9297861658262689251352) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711852233) (lf 16107765856) (lf 16711852233) (lf 16711852233)) (node (lf 17249050875) (lf 8781650052977196253192) (lf 17249050875) (lf 17249050875))) (node (node (lf 29138736029701) (lf 1116999921246863400) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550774941) (lf 1080962877084827676) (lf 12550774941) (lf 12550774941)) (node (lf 70925010329693) (lf 1112497969141694478) (lf 70925010329693) (lf 70925010329693)) (node (lf 1157563659344281792) (lf 9445795893325266255886) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1946378261) (lf 954865384912748602) (lf 1946378261) (lf 1946378261)) (node (lf 1459221259480481796) (lf 1144024267119116318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517228) (lf 15972810803) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3440955) (lf 999883785980215322) (lf 3440955) (lf 3440955))) (node (node (lf 1026919682631073924) (lf 1144030862913814612) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 7449731087) (lf 9297969756748374245422) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 1153057310265835630) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3252619) (lf 990899676335603760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 131954482839580) (lf 13356032135) (lf 13356032135)) (node (lf 2023609) (lf 810731502253277208) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 131955623198804) (lf 16846135515) (lf 16846135515)) (node (lf 70927023824991) (lf 84671925010446) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 1677910023) (lf 131954482970668) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671697289372) (lf 1080980469271134236) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7315693637) (lf 1112497969544347668) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 122055723565076) (lf 3195149) (lf 3195149))) (node (node (lf 52228882882575) (lf 963877535526600768) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023060679) (lf 1080969474959999016) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855504637150434525356) (lf 130853897093168) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211591) (lf 8191291202118238208026) (lf 3211591) (lf 3211591))) (node (node (lf 8486285992611741450374) (lf 126453166162016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 7896044232040197341236) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 7674512142180183867400) (lf 16980549861) (lf 16980549861)) (node (lf 3408255) (lf 1071977664975962160) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 109961364463640) (lf 8707863109667572662340) (lf 1335429)) (node (lf 131403384938639) (lf 1144039662764933220) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 1144024268998164538) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315284664) (lf 129751499767816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 147337511141380) (lf 1035935127282958366) (lf 147337511141380) (lf 147337511141380)) (node (lf 8120639529) (lf 1116976278525444120) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 135798813253640) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 936826793187737614) (lf 2105473) (lf 2105473))) (node (node (lf 1261038683667202056) (lf 1035935128356700206) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 17114325179) (lf 9372062967922403770396) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 936833390257528858) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490077) (lf 8191246162823429537812) (lf 3490077) (lf 3490077))) (node (node (lf 12953313433) (lf 13422911584) (lf 12953313433) (lf 12953313433)) (node (lf 876635) (lf 9372080988917983051816) (lf 876635) (lf 876635)) (node (lf 1080995317913796782) (lf 936857579513495603) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3490135) (lf 120959433146436) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 9445732873716808532038) (lf 4630585349)) (node (lf 1466419) (lf 1144050657881211000) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1144019866924875840) (lf 14967038103) (lf 14967038103)) (node (lf 70926889607277) (lf 8191246156226359771144) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10134659219) (lf 954855489308098600) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1080956280014962716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 1062947927477813256) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969585) (lf 8781541969884674048014) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 32437673631771) (lf 1035926879670681652) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559289) (lf 9150395795362336374814) (lf 17248559289) (lf 17248559289)) (node (lf 8255299691) (lf 13289021510) (lf 8255299691) (lf 8255299691)) (node (lf 3424565) (lf 10335158298) (lf 3424565) (lf 3424565))) (node (node (lf 11611218053) (lf 116557561462868) (lf 11611218053) (lf 11611218053)) (node (lf 15906480325) (lf 963864884700430380) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 1062970470351863900) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3178861) (lf 122060555403356) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 8781713150650979549278) (lf 2617368583)) (node (lf 1482901) (lf 6862900447727854010392) (lf 1482901) (lf 1482901)) (node (lf 136353804878024) (lf 1035953272043389028) (lf 136353804878024) (lf 136353804878024)) (node (lf 141304224719085) (lf 9445804897225986129928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980732527781374738436) (lf 1144021519011135528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953493661) (lf 837755299040804892) (lf 12953493661) (lf 12953493661)) (node (lf 1585337444088922204) (lf 1062947927880466446) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873654468628) (lf 107214866743354) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 9298122870339612098590) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639781) (lf 107764152565808) (lf 139104127639781) (lf 139104127639781)) (node (lf 3375425) (lf 8117450182627737239578) (lf 3375425) (lf 3375425))) (node (node (lf 6912532515) (lf 1026938372113596502) (lf 6912532515) (lf 6912532515)) (node (lf 22549241934) (lf 1026930677881012270) (lf 22549241934) (lf 22549241934)) (node (lf 8121131093) (lf 7231763262812585050120) (lf 8121131093) (lf 8121131093)) (node (lf 3449251) (lf 936857579513495600) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188963496369373188) (lf 1135014318951071772) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564839) (lf 7822257240352062128152) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 9298276022413756923988) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747966) (lf 7674539167076483022862) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 4362592315) (lf 9298122869240100470812) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 1112511163684077588) (lf 15369789637) (lf 15369789637)) (node (lf 3326221) (lf 882786895388868628) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 1026927930309902400) (lf 10671579287) (lf 10671579287)) (node (lf 8486466154191170060422) (lf 1026930677478359080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 1112497972765573188) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 8191345245313766752282) (lf 3162443) (lf 3162443))) (node (node (lf 3288670217) (lf 16107724896) (lf 3288670217) (lf 3288670217)) (node (lf 64327672045637) (lf 9297996781644673400884) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547829) (lf 8781316786604770230280) (lf 16443547829) (lf 16443547829)) (node (lf 3309953) (lf 1071986461069115440) (lf 3309953) (lf 3309953))))) (node (node (node (node (lf 1335431) (lf 963853892469833752) (lf 9445804930211334963268) (lf 1335431)) (node (lf 130853629116558) (lf 1135033559263707238) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470204565) (lf 9298276008120105762874) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 891787497708060680) (lf 8523833403) (lf 8523833403))) (node (node (lf 1216014783430770703) (lf 1135014319085289502) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 6420178592157042720796) (lf 12416622761) (lf 12416622761)) (node (lf 995415378645057692) (lf 1112470480947937288) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 70927023808609) (lf 1071934784022118414) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10268893321) (lf 1135002772938129454) (lf 10268893321) (lf 10268893321)) (node (lf 9371810785588751483038) (lf 1080958479172468766) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 990876588403556378) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490079) (lf 8117504222524730900500) (lf 3490079) (lf 3490079))) (node (node (lf 1581213) (lf 126457260105830) (lf 1581213) (lf 1581213)) (node (lf 1925325) (lf 7822230229749414133804) (lf 1925325) (lf 1925325)) (node (lf 141303419363565) (lf 999907975236206643) (lf 141303419363565) (lf 141303419363565)) (node (lf 3162463) (lf 140750642741316) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 1144021517937393688) (lf 8707854109065387671632) (lf 10000343173)) (node (lf 417811) (lf 6198808653873847435288) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 9298276011418640646208) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 8707800026287440527368) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 107213658783784) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610971) (lf 7895990175650529263644) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612375) (lf 9529876494) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224751809) (lf 8781587005880947834894) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10404369013426366930962) (lf 1116999922052169780) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 811075) (lf 837756398552432670) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 16577593424) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 120956614574106) (lf 3408183) (lf 3408183))) (node (node (lf 15369314437) (lf 1035944471856726100) (lf 15369314437) (lf 15369314437)) (node (lf 6376005711) (lf 1135001672419639340) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1112518865231642718) (lf 2056439) (lf 2056439)) (node (lf 3342701) (lf 129757271130206) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9597689991) (lf 954870333855924252) (lf 9597689991) (lf 9597689991)) (node (lf 466967) (lf 9150296712871999160344) (lf 466967) (lf 466967)) (node (lf 136353804779672) (lf 131956832010342) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249050861) (lf 7231790287708884205582) (lf 17249050861) (lf 17249050861))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980123805) (lf 1080969474154692636) (lf 16980123805) (lf 16980123805)) (node (lf 6778806307) (lf 693635714461679636) (lf 6778806307) (lf 6778806307)) (node (lf 3514795) (lf 8191048004439824875540) (lf 3514795) (lf 3514795))) (node (node (lf 10537361557) (lf 1116999922454822970) (lf 10537361557) (lf 10537361557)) (node (lf 8412670170696942895236) (lf 1080958479843557416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091597) (lf 135803645329456) (lf 139104396091597) (lf 139104396091597)) (node (lf 3547567) (lf 9445615755937240875034) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 1117010364661170262) (lf 11745435815) (lf 11745435815)) (node (lf 16174948553) (lf 131953073061934) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 8707502788712033533960) (lf 8389566517) (lf 8389566517)) (node (lf 3219847) (lf 1071965570347876400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 878296495940796446) (lf 10268778631) (lf 10268778631)) (node (lf 2023591) (lf 9297996766251510611992) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 138554572243040) (lf 1810525) (lf 1810525)) (node (lf 141304358985919) (lf 9445426598155821203470) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14429642899) (lf 878300895061114926) (lf 14429642899) (lf 14429642899)) (node (lf 4228341807) (lf 1116978477548699676) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 1153019920830693396) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 999880487445331988) (lf 3293455) (lf 3293455))) (node (node (lf 10671546511) (lf 131954280783936) (lf 10671546511) (lf 10671546511)) (node (lf 110514274869385) (lf 1144024267790204968) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538450182222) (lf 990899682174271556) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342667) (lf 8707863086577828479002) (lf 3342667) (lf 3342667))) (node (node (lf 1417261) (lf 138546787385411) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 131954818580532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040503) (lf 7231817306008113594376) (lf 1040503) (lf 1040503)) (node (lf 711652313336627224) (lf 8707755023276515573828) (lf 711652313336627224) (lf 711652313336627224)))))) (node (node (node (node (node (lf 548869) (lf 783709907374686232) (lf 8707800059272789360708) (lf 548869)) (node (lf 26941189316623) (lf 131956697292900) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 131953475715124) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023655) (lf 9445426594857286320136) (lf 2023655) (lf 2023655))) (node (node (lf 13490266249) (lf 109961767116830) (lf 13490266249) (lf 13490266249)) (node (lf 3825639465) (lf 131954818351128) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 1080990369707769956) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824383) (lf 120955809267726) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 13745439023113) (lf 109964250431534) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 1080990364875931676) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 882790193923776538) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 8117450179329202356244) (lf 3408153) (lf 3408153))) (node (node (lf 122606218076303) (lf 1135014321366990912) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912455598217) (lf 1080989266169593896) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 1062957276212330564) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342673) (lf 14764703792) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 1026927927625547800) (lf 9445669823322025230406) (lf 1335443)) (node (lf 35737416622125) (lf 138554572365948) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1144024269400817728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 7674728314962298044424) (lf 16980598971) (lf 16980598971))) (node (node (lf 14026924169) (lf 783718703467708456) (lf 14026924169) (lf 14026924169)) (node (lf 16711688377) (lf 8486213928416270598172) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 882803942382665736) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 8707745986390446866446) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 109963243511860) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441222253865320496) (lf 7895990176750040891422) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 197920146899044) (lf 417840) (lf 197920146899044) (lf 197920146899044)) (node (lf 3440943) (lf 8191345242015231868948) (lf 3440943) (lf 3440943))) (node (node (lf 1368227) (lf 136352865214584) (lf 1368227) (lf 1368227)) (node (lf 1794187) (lf 9150449846254446313516) (lf 1794187) (lf 1794187)) (node (lf 132507124990160) (lf 1153057307581481030) (lf 132507124990160) (lf 132507124990160)) (node (lf 3490145) (lf 130855172161606) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 783712106397941788) (lf 8781713142954398154832) (lf 1613957)) (node (lf 1482805) (lf 702645111196188696) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 1135023667752697940) (lf 16711868617) (lf 16711868617)) (node (lf 14020102025498824900700) (lf 8781641045777941495816) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 46731190509587) (lf 131952670761000) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840493) (lf 6862999529118679597084) (lf 12550840493) (lf 12550840493)) (node (lf 139652943757470) (lf 882783600276701198) (lf 139652943757470) (lf 139652943757470)) (node (lf 1157564759124410560) (lf 8707863079980758712334) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8043618171440365453450) (lf 864793392365174842) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 900825489194090526) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 16577708126) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309881) (lf 891797393312710682) (lf 3309881) (lf 3309881))) (node (node (lf 1026915284316078212) (lf 1117009268907638868) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 1112519965682810988) (lf 2056371) (lf 2056371)) (node (lf 3359091) (lf 140753461313646) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11208351879) (lf 1026927927893983260) (lf 11208351879) (lf 11208351879)) (node (lf 1564857) (lf 1080959578281459736) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 139654084493438) (lf 6376087579) (lf 6376087579)) (node (lf 16980484317) (lf 8707529813608332689422) (lf 16980484317) (lf 16980484317))) (node (node (lf 7822230220957885309060) (lf 1035922481624170540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864793395117523100) (lf 1117002669220626460) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1876069) (lf 135799618535444) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913))) (node (node (lf 14832345237) (lf 954868683447631936) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 9371729708147047514152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497500845) (lf 122057803939888) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293509) (lf 8781541976481743814682) (lf 3293509) (lf 3293509))) (node (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 9150620984139798331438) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 666607514862911496) (lf 16712114405) (lf 16712114405)) (node (lf 3539325) (lf 1071971067906097200) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 878304192119652376) (lf 8707854102468317904964) (lf 1106053)) (node (lf 61026184060943) (lf 1135032459752079460) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 1144046258828066868) (lf 16443482325) (lf 16443482325)) (node (lf 17249018101) (lf 114358336749576) (lf 17249018101) (lf 17249018101))) (node (node (lf 17985404932) (lf 86870747512862) (lf 17985404932) (lf 17985404932)) (node (lf 4362543129) (lf 963853889584152600) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 1135043461646352504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099733975230) (lf 140747018862606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1261038683667218452) (lf 95666840535086) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 17114341567) (lf 1135039057962696732) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 891797393312735258) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162395) (lf 9445615752638705991700) (lf 3162395) (lf 3162395))) (node (node (lf 1302685) (lf 116561655914580) (lf 1302685) (lf 1302685)) (node (lf 647235) (lf 1144046258022760488) (lf 647235) (lf 647235)) (node (lf 140203773485231) (lf 1112519962998456388) (lf 140203773485231) (lf 140203773485231)) (node (lf 3359063) (lf 17180917808) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 131951596429336) (lf 9445723866517553774662) (lf 1089541)) (node (lf 1369129474381430828) (lf 1135043454868357240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134471) (lf 131954281021504) (lf 14430134471) (lf 14430134471)) (node (lf 16846119099) (lf 8781532959386884407304) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 864783496760524840) (lf 1204243) (lf 1204243)) (node (lf 9150449853405299277976) (lf 756690505747988508) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 936823494652878856) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 8117459183229922230286) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1515673) (lf 98965375418420) (lf 1515673) (lf 1515673)) (node (lf 17248559295) (lf 900818892124225566) (lf 17248559295) (lf 17248559295)) (node (lf 1925227) (lf 13154803780) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 8781650059574266019860) (lf 3326257) (lf 3326257))) (node (node (lf 15369314467) (lf 139651400097918) (lf 15369314467) (lf 15369314467)) (node (lf 14832771277) (lf 131954818514988) (lf 14832771277) (lf 14832771277)) (node (lf 1007733) (lf 1112519963803762768) (lf 1007733) (lf 1007733)) (node (lf 3228009) (lf 129756331606096) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617319431) (lf 878300893853155356) (lf 9445732885811436437596) (lf 2617319431)) (node (lf 11363716797751741530132) (lf 6198817661073102192664) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295834777) (lf 136352864600160) (lf 14295834777) (lf 14295834777)) (node (lf 139105067180253) (lf 9445732839631948070920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46730922074117) (lf 1134999474403246120) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980074669) (lf 9150395794262824747036) (lf 16980074669) (lf 16980074669)) (node (lf 70925010329681) (lf 936826793187762190) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162371) (lf 9445804900524521013262) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 963872584167505978) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 954849988864278558) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 15973376110) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 1062934181702926362) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 9150422825756193669166) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 5460875831733246869512) (lf 2007157) (lf 2007157)) (node (lf 3375481) (lf 999906875724562480) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7305658333200028598407) (lf 1116978478823964700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564851) (lf 9150395792063801491480) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 1117009263874277460) (lf 14832853147) (lf 14832853147)) (node (lf 70927023726687) (lf 693632411162066958) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 5838675991) (lf 1116987274916986924) (lf 5838675991) (lf 5838675991)) (node (lf 1135009372759752860) (lf 9150539909450900865052) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7852564549) (lf 936830091722645524) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 129752305074196) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 105562445185088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035945575462789314) (lf 9150449844055423057960) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368015970476) (lf 891820483057057843) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227975) (lf 8707800036183045177370) (lf 3227975) (lf 3227975))) (node (node (lf 1384489) (lf 126456924258400) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 837768493180338228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 8117233999950018412552) (lf 16980549845) (lf 16980549845)) (node (lf 3441023) (lf 1062971565098647600) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 109964250251288) (lf 8781650085962545086532) (lf 1597573)) (node (lf 131404458745999) (lf 131956831969382) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416725) (lf 8486457139288823463994) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 130851011411976) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 1116979578335592478) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 1134990677303361560) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 806222407751811080) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841401) (lf 990869989521489934) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10268893333) (lf 131954482987054) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 936847139119169562) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359007) (lf 8707754996888236507156) (lf 3359007) (lf 3359007))) (node (node (lf 1581215) (lf 13423370336) (lf 1581215) (lf 1581215)) (node (lf 1486246157188972610) (lf 900815594528817196) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144046262788374702) (lf 936857586157355078) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3195229) (lf 122058944790596) (lf 3195229) (lf 3195229)))) (node (node (node (lf 172037) (lf 1134990678310223896) (lf 9445795924111591833670) (lf 172037)) (node (lf 434227) (lf 1144052853146370172) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 1117024661869101120) (lf 14430036119) (lf 14430036119)) (node (lf 68727732019293) (lf 8707754990291166740488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10403094675) (lf 954870334661230632) (lf 10403094675) (lf 10403094675)) (node (lf 12819325083) (lf 9150341751067296202780) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664186958) (lf 1071955126732570632) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358969537) (lf 9445624756539425865742) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 32437673615379) (lf 131953476067380) (lf 32437673615379) (lf 32437673615379)) (node (lf 565315) (lf 9297969747952281223198) (lf 565315) (lf 565315)) (node (lf 13355992209000642732130) (lf 16577511494) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3506485) (lf 107762474844186) (lf 3506485) (lf 3506485))) (node (node (lf 15369347241) (lf 116561319559252) (lf 15369347241) (lf 15369347241)) (node (lf 15906611405) (lf 9371909854331165917228) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 1062971565098647603) (lf 2056437) (lf 2056437)) (node (lf 3195245) (lf 129757136912476) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764852231) (lf 109961632899100) (lf 9445795937305731367006) (lf 4764852231)) (node (lf 2007221) (lf 900806797093486616) (lf 2007221) (lf 2007221)) (node (lf 117661972889752) (lf 131956697792612) (lf 117661972889752) (lf 117661972889752)) (node (lf 141304224719069) (lf 5682263785514463297550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371454885892) (lf 783720902490964012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980123829) (lf 1080966175619760156) (lf 16980123829) (lf 16980123829)) (node (lf 1585337444088922192) (lf 1071955127135223822) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 1026922978950807610) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172896167502018) (lf 1035914782559698974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091621) (lf 108863664209968) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 8191237158922709663770) (lf 3408193) (lf 3408193))) (node (node (lf 6912598055) (lf 1035945575126450262) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 1035937877135769646) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 7305550239107557474312) (lf 8121131061) (lf 8121131061)) (node (lf 3506553) (lf 990900775847247920) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188972292462395396) (lf 1144000076588236828) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564823) (lf 7896044216647034552344) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 131955757416534) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634616894) (lf 8117261024846317568014) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10268893319) (lf 1144008872681259052) (lf 10268893319) (lf 10268893319)) (node (lf 4362592303) (lf 1026906483659112476) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 1062930883168067604) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162383) (lf 891794094777827348) (lf 3162383) (lf 3162383))) (node (node (lf 10671579279) (lf 1035933476740448320) (lf 10671579279) (lf 10671579279)) (node (lf 1035945575395639430) (lf 1035937876733116456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324327) (lf 936856486645727300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3195211) (lf 8707854079378573721626) (lf 3195211) (lf 3195211))) (node (node (lf 11342766217) (lf 136348770959456) (lf 11342766217) (lf 11342766217)) (node (lf 51132995510293) (lf 864790090944610356) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 9445399573259522048008) (lf 16443416757) (lf 16443416757)) (node (lf 3342721) (lf 7674737355146901635140) (lf 3342721) (lf 3342721))))) (node (node (node (node (lf 1597575) (lf 963877532842246168) (lf 8117504250012521594950) (lf 1597575)) (node (lf 130854635823246) (lf 1135033563021803622) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002017000365523092) (lf 954873085050912832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266875) (lf 936823494652854280) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222791) (lf 1144001176099864606) (lf 11745222791) (lf 11745222791)) (node (lf 12416622745) (lf 6641539521041959993372) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 693629112828510216) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023808577) (lf 7305793436785970806798) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1253527) (lf 1135014320159031342) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 9297933719155262193694) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 999883785980239898) (lf 8121016421) (lf 8121016421)) (node (lf 3457315) (lf 8191291198819703324692) (lf 3457315) (lf 3457315))) (node (node (lf 1581209) (lf 126457260564582) (lf 1581209) (lf 1581209)) (node (lf 1679499) (lf 1080962878158569516) (lf 1679499) (lf 1679499)) (node (lf 132507192107217) (lf 1112511167039520838) (lf 132507192107217) (lf 132507192107217)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 711654512359882780) (lf 8781641085360360095824) (lf 1122437)) (node (lf 1482931) (lf 6420169582758764707864) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 9372062987713613070400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 8781587002582412951560) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 1026913083346157608) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 783712103512260636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 12013649934) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224686273) (lf 8191345238716696985614) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10404369013426501148690) (lf 1135006071473012788) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1614019) (lf 8412553054010376405022) (lf 1614019) (lf 1614019)) (node (lf 16040943843) (lf 14764703795) (lf 16040943843) (lf 16040943843)) (node (lf 3424567) (lf 129752707727386) (lf 3424567) (lf 3424567))) (node (node (lf 15369412781) (lf 1035944475614822484) (lf 15369412781) (lf 15369412781)) (node (lf 7449747535) (lf 1144008871808598060) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 1071978769118249054) (lf 2023635) (lf 2023635)) (node (lf 3211631) (lf 130856782774366) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 417815) (lf 9297870665461944008728) (lf 417815) (lf 417815)) (node (lf 136353670561944) (lf 1117019164847833190) (lf 136353670561944) (lf 136353670561944)) (node (lf 17249050845) (lf 7305577264003856629774) (lf 17249050845) (lf 17249050845))) (node (node (lf 7822122132367603810436) (lf 963877534184423468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148121757) (lf 954873082634993692) (lf 12148121757) (lf 12148121757)) (node (lf 15504023779) (lf 9932529684) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8781343814799604269076) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1135009370007896122) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 783718700582027304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091565) (lf 120952453488688) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 7674737332057157451802) (lf 3178821) (lf 3178821))) (node (node (lf 11342766215) (lf 1117010368419266646) (lf 11342766215) (lf 11342766215)) (node (lf 131955422757064) (lf 1116988373153349678) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852564565) (lf 8781289765007005958152) (lf 7852564565) (lf 7852564565)) (node (lf 3375485) (lf 1153030364848504880) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11342520455) (lf 783713205909569566) (lf 11342520455) (lf 11342520455)) (node (lf 2023575) (lf 900825488791437336) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 139654083887200) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304358887647) (lf 9529851918) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429708439) (lf 837765197531136046) (lf 14429708439) (lf 14429708439)) (node (lf 4228341791) (lf 1134992876326617116) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260036) (lf 1153057304226037780) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326223) (lf 1062930883168043028) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 131954483134528) (lf 14966579351) (lf 14966579351)) (node (lf 14027399367) (lf 131952670408744) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 1112510067393658948) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178833) (lf 9445732849527552720922) (lf 3178833) (lf 3178833))) (node (node (lf 7315267629) (lf 138551552344160) (lf 7315267629) (lf 7315267629)) (node (lf 12544308434414017740820) (lf 1135017069340753972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 7305604282303086018568) (lf 974951) (lf 974951)) (node (lf 878288798956634136) (lf 8781541999571487998020) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 8781587035567761784900) (lf 155655)) (node (lf 61026184060967) (lf 131956697751652) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785941) (lf 1135006070466150452) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 9127198728) (lf 2023639) (lf 2023639))) (node (node (lf 7379454317793297612932) (lf 109964250300446) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639449) (lf 1135017067461705752) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 1117024664285020260) (lf 68725718556701) (lf 68725718556701)) (node (lf 140203773386943) (lf 122055320911886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 31337759285257) (lf 954858787842981934) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575611) (lf 9150620974244193681436) (lf 12953575611) (lf 12953575611)) (node (lf 7449927719) (lf 882803943590625306) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 8191237155624174780436) (lf 3424537) (lf 3424537))) (node (node (lf 122606218043535) (lf 1144019867797536832) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495625) (lf 1080990365681238056) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 1112518863486812228) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375445) (lf 14898937904) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 1035911486507892760) (lf 8191345269503022563398) (lf 1597587)) (node (lf 35737416622121) (lf 138554572824700) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 954868680561950784) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114816747) (lf 8117450172732132589576) (lf 17114816747) (lf 17114816747))) (node (node (lf 1712271) (lf 810740301231980584) (lf 1712271) (lf 1712271)) (node (lf 12416524441) (lf 1080950782456741916) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 1112496869227397128) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926620958785) (lf 8781532962685419290638) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10268876937) (lf 954862086377865268) (lf 10268876937) (lf 10268876937)) (node (lf 11806492703664705568816) (lf 783713203023888414) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1621361843396968488) (lf 1466416) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3178801) (lf 8707854076080038838292) (lf 3178801) (lf 3178801))) (node (node (lf 1859747) (lf 138551888011388) (lf 1859747) (lf 1859747)) (node (lf 1925259) (lf 9298023798844391161900) (lf 1925259) (lf 1925259)) (node (lf 1153054011731837136) (lf 990906279244038224) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3514795) (lf 140750776959046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 783712101566103580) (lf 9445804936808404729936) (lf 1105927)) (node (lf 1387139475112869908) (lf 8486204919017992585240) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430052505) (lf 125357748158560) (lf 14430052505) (lf 14430052505)) (node (lf 141304224768237) (lf 9445723832432693313544) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29139004497941) (lf 131954482937896) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840477) (lf 810733701276532764) (lf 12550840477) (lf 12550840477)) (node (lf 1144036915530088606) (lf 1112496869630050318) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1157564759124345024) (lf 8781650056275731136526) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 8043618172539877081226) (lf 878307492936286266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1459221260487139394) (lf 864777996316704798) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 15839158380) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 936833390257504282) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682362589316) (lf 1135023663659057236) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1153057310131617900) (lf 1859795) (lf 1859795)) (node (lf 3391859) (lf 891820483057057840) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13355835527) (lf 1035913685531148316) (lf 13355835527) (lf 13355835527)) (node (lf 1515687) (lf 6862999526919656341528) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 1144050658216755320) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345131228) (lf 8781316789903305113614) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 1035935128222482476) (lf 1237015) (lf 1237015)) (node (lf 1135012671697354924) (lf 1135017067730141212) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 6778806341) (lf 1112496870032703508) (lf 6778806341) (lf 6778806341)) (node (lf 3326217) (lf 114359142055956) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 837761896110571560) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167116) (lf 129754385449008) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342661) (lf 9445624763136495632410) (lf 3342661) (lf 3342661))) (node (node (lf 15503581351) (lf 125353654517856) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 900822192135553076) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 7231790284410349322248) (lf 16712114389) (lf 16712114389)) (node (lf 3359103) (lf 999920069864292400) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 864774700667502616) (lf 8781641078763290329156) (lf 1138821)) (node (lf 11142328850567662002214) (lf 1135032463510175844) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832803989) (lf 9298276004821570879540) (lf 14832803989) (lf 14832803989)) (node (lf 16712114361) (lf 120955406614536) (lf 16712114361) (lf 16712114361))) (node (node (lf 17985536004) (lf 107212987695134) (lf 17985536004) (lf 17985536004)) (node (lf 8120705081) (lf 9298122867041077215256) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 1144050660901109880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881518900173848766) (lf 882783596853985294) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10330428896601853558792) (lf 107214061436974) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325103) (lf 1144046257217454108) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 891811142845382682) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163))) (node (node (lf 12953313437) (lf 117661167083606) (lf 12953313437) (lf 12953313437)) (node (lf 745551) (lf 9298275998224501112872) (lf 745551) (lf 745551)) (node (lf 140203773452463) (lf 1153029268759904324) (lf 140203773452463) (lf 140203773452463)) (node (lf 3408215) (lf 108864805060676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73733) (lf 131954482806808) (lf 8707863110767084290118) (lf 73733)) (node (lf 1369129474381430824) (lf 1135043458626453624) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134423) (lf 1116998268757999680) (lf 14430134423) (lf 14430134423)) (node (lf 9372081034554964132026) (lf 9445615746041636225032) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1812111379) (lf 878307491728326696) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 8412471988117571960860) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 1112510063367127048) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304359002353) (lf 8191246159524894654478) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12416393353) (lf 107214464090164) (lf 12416393353) (lf 12416393353)) (node (lf 1581241) (lf 810734800788160542) (lf 1581241) (lf 1581241)) (node (lf 7449976939) (lf 16577495108) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 9445732846229017837588) (lf 3375413) (lf 3375413))) (node (node (lf 15369412771) (lf 963886877818667092) (lf 15369412771) (lf 15369412771)) (node (lf 15906513101) (lf 1144024268058640428) (lf 15906513101) (lf 15906513101)) (node (lf 958547) (lf 1153035865829670992) (lf 958547) (lf 958547)) (node (lf 3309929) (lf 130855843250256) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 8781713149551467921500) (lf 4764803079)) (node (lf 1515701) (lf 6420178589958019465240) (lf 1515701) (lf 1515701)) (node (lf 16711852185) (lf 138551887888480) (lf 16711852185) (lf 16711852185)) (node (lf 16980599021) (lf 8781713103371979554824) (lf 16980599021) (lf 16980599021))) (node (node (lf 46732801155093) (lf 1135014319756378152) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980074653) (lf 9297969746852769595420) (lf 16980074653) (lf 16980074653)) (node (lf 70925010313297) (lf 990890333842407438) (lf 70925010313297) (lf 70925010313297)) (node (lf 3195139) (lf 84672327663636) (lf 3195139) (lf 3195139))) (node (node (lf 6241361947) (lf 963877535123947578) (lf 6241361947) (lf 6241361947)) (node (lf 125908377215173) (lf 963857188119035934) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441399468076) (lf 15972884590) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3522875) (lf 7305793443383040573466) (lf 3522875) (lf 3522875))) (node (node (lf 3154452519) (lf 117657073090646) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 1080969475362652206) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 78074452492296) (lf 8389599349) (lf 8389599349)) (node (lf 3408249) (lf 1062957271447273520) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 1116999920441557020) (lf 1122313) (lf 1122313)) (node (lf 1466535) (lf 9297969744653746339864) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 1135039061720793172) (lf 14967070931) (lf 14967070931)) (node (lf 69826438225983) (lf 7231817309306648477710) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5838725143) (lf 1116999921515298860) (lf 5838725143) (lf 5838725143)) (node (lf 1135012671294636188) (lf 8486466129995403804700) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 130307497681093) (lf 936847138716516372) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260685) (lf 130851816718356) (lf 3260685) (lf 3260685))) (node (node (lf 10551960982613777399830) (lf 107215269396544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 963880284776317062) (lf 9371810772940340330536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298226494919463764140) (lf 891820490371940420) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293511) (lf 8781587012478017601562) (lf 3293511) (lf 3293511))) (node (node (lf 2751782921) (lf 16107266144) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 8486340042399976734772) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8191020976244990836744) (lf 16980549813) (lf 16980549813)) (node (lf 3506559) (lf 1071978764487606320) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 954846693215076376) (lf 9445732872617296904260) (lf 1138823)) (node (lf 104465350049934) (lf 1117019160754192486) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 131953878368314) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523849851) (lf 140746616209416) (lf 8523849851) (lf 8523849851))) (node (node (lf 1216014782356905990) (lf 1116999920575774750) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 94300641436780481642561560) (lf 1135039057694261272) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053717661) (lf 666607515064238088) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841377) (lf 999877188910448654) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 84122774184073) (lf 1116988374428614702) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 7895981169550786134046) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 1112503467505221658) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408159) (lf 8781541973183208931348) (lf 3408159) (lf 3408159))) (node (node (lf 1286297) (lf 125357748478052) (lf 1286297) (lf 1286297)) (node (lf 1679555) (lf 8486285994806401679404) (lf 1679555) (lf 1679555)) (node (lf 1144046262788341934) (lf 1112503470458011718) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3277149) (lf 129755526299716) (lf 3277149) (lf 3277149)))) (node (node (node (lf 565253) (lf 1135014318682636312) (lf 9445804931310846591046) (lf 565253)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 1135039060378615872) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926889492573) (lf 9445624753240890982408) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161191059) (lf 963862688562855976) (lf 14161191059) (lf 14161191059)) (node (lf 16845889723) (lf 1080958479038251036) (lf 16845889723) (lf 16845889723)) (node (lf 105785658228184424664121374) (lf 806229005224329230) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358904001) (lf 8117504219226196017166) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10404368998033204142098) (lf 131954483036212) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 581699) (lf 900822190659158046) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 13959299123) (lf 16040960235) (lf 16040960235)) (node (lf 3522869) (lf 108861986488346) (lf 3522869) (lf 3522869))) (node (node (lf 12148088965) (lf 1026937272601968724) (lf 12148088965) (lf 12148088965)) (node (lf 1062970472298815684) (lf 131952938844204) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2007267) (lf 1062971569863491678) (lf 2007267) (lf 2007267)) (node (lf 3260781) (lf 130856648556636) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4764917767) (lf 109964250284060) (lf 9445804952201567518828) (lf 4764917767)) (node (lf 16443154581) (lf 7822131139562495524888) (lf 16443154581) (lf 16443154581)) (node (lf 136353804877976) (lf 1117018065336205412) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249050869) (lf 81373390077966) (lf 17249050869) (lf 17249050869))) (node (node (lf 117110136283283) (lf 864785695783780396) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953428125) (lf 9150422815860589019164) (lf 12953428125) (lf 12953428125)) (node (lf 1585337444088905808) (lf 1153019920428040206) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3416479) (lf 7674539170375017906196) (lf 3416479) (lf 3416479))) (node (node (lf 1286299) (lf 131954483085370) (lf 1286299) (lf 1286299)) (node (lf 7822338331541218279556) (lf 131951999320094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057823949) (lf 135802974158896) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440961) (lf 8707745992987516633114) (lf 3440961) (lf 3440961))) (node (node (lf 6912532487) (lf 131955757768790) (lf 6912532487) (lf 6912532487)) (node (lf 22549364817) (lf 1117002670428586030) (lf 22549364817) (lf 22549364817)) (node (lf 8389566565) (lf 8117206978352254140424) (lf 8389566565) (lf 8389566565)) (node (lf 3539321) (lf 999907975236206640) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188972293469052934) (lf 1144021518205829148) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2023615) (lf 837753100017549336) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 131956696973408) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985967) (lf 8707556835206096961550) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14429659287) (lf 1144021519279570988) (lf 14429659287) (lf 14429659287)) (node (lf 4362592287) (lf 1035913683048071196) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1062947928283119636) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 936830091722620948) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1035935129564659776) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 131954818482216) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324271) (lf 1112503470323793988) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244363) (lf 8781641055673546145818) (lf 3244363) (lf 3244363))) (node (node (lf 12416524425) (lf 136352529055840) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045589) (lf 954873084245606452) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040562678857908) (lf 84671522357256) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 702645114081869848) (lf 8117459212916736180292) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1204363) (lf 83572212629528) (lf 8191291226307494019142) (lf 1204363)) (node (lf 1071961176664227982) (lf 1144040762276560998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 109964048465984) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 990866690986606600) (lf 17114833147) (lf 17114833147))) (node (node (lf 11745353871) (lf 1144021518340046878) (lf 11745353871) (lf 11745353871)) (node (lf 16711622837) (lf 6862900449926877265948) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 9127223304) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70927023611969) (lf 7674728318260832927758) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10268876937) (lf 1144021519413788718) (lf 10268876937) (lf 10268876937)) (node (lf 1441187619047669808) (lf 9371720695450234617886) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6913040425) (lf 1112511164086730778) (lf 6913040425) (lf 6913040425)) (node (lf 3375405) (lf 8707800032884510294036) (lf 3375405) (lf 3375405))) (node (node (lf 105563720745112) (lf 16107765899) (lf 105563720745112) (lf 105563720745112)) (node (lf 1794243) (lf 9297969755648862617644) (lf 1794243) (lf 1794243)) (node (lf 141303419363537) (lf 1062958375723958342) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375457) (lf 120959567364166) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 9445723872015111913552) (lf 13221568645)) (node (lf 1532083) (lf 6641530511643681980440) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 9372081002112122585152) (lf 14430150857) (lf 14430150857)) (node (lf 14020102025499227619420) (lf 9445669789237164769288) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 1026927928699289640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953542837) (lf 8486285986010308657180) (lf 12953542837) (lf 12953542837)) (node (lf 139652943790294) (lf 98415820537870) (lf 139652943790294) (lf 139652943790294)) (node (lf 141303956250817) (lf 8707854072781503954958) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6862900449933387776138) (lf 1135014320561684532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630403) (lf 8486340030305348829214) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 14765416540) (lf 16846282987) (lf 16846282987)) (node (lf 3473719) (lf 130852219371546) (lf 3473719) (lf 3473719))) (node (node (lf 15369412741) (lf 131955623551060) (lf 15369412741) (lf 15369412741)) (node (lf 5436465167) (lf 1117024660526923820) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 1071978765091717214) (lf 2023603) (lf 2023603)) (node (lf 3285391) (lf 140752387571806) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 85771235885084) (lf 11208302727) (lf 11208302727)) (node (lf 516119) (lf 1080958478769815576) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 1144040762612105318) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 7674512145478718750734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7822230220957885309074) (lf 94567328907308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980025517) (lf 109961632546844) (lf 16980025517) (lf 16980025517)) (node (lf 15772475619) (lf 12013699092) (lf 15772475619) (lf 15772475619)) (node (lf 3383707) (lf 9445426601454356086804) (lf 3383707) (lf 3383707))) (node (node (lf 1286293) (lf 1144016569262653498) (lf 1286293) (lf 1286293)) (node (lf 1630279) (lf 8486285992607378423848) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 120958292295728) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195205) (lf 8117459189826991996954) (lf 3195205) (lf 3195205))) (node (node (lf 15503532199) (lf 1135024763170685014) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 1135002771931267118) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 9445372551661757775880) (lf 7852564533) (lf 7852564533)) (node (lf 3391869) (lf 990906273405468720) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490004103) (lf 878297595452440606) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361316282518) (lf 864774697781821464) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 1135043453861691488) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304358887615) (lf 107761669537806) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14429642887) (lf 864786795295408174) (lf 14429642887) (lf 14429642887)) (node (lf 8523341883) (lf 1144000075715575836) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 10335182874) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 1071938082557001748) (lf 3227925) (lf 3227925))) (node (node (lf 12819095695) (lf 1116998270033264704) (lf 12819095695) (lf 12819095695)) (node (lf 114912455614601) (lf 1116985074618466344) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 999906875724562483) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211601) (lf 13153894448) (lf 3211601) (lf 3211601))) (node (node (lf 164933992316973) (lf 139647305891936) (lf 164933992316973) (lf 164933992316973)) (node (lf 14832804051) (lf 1144024268595511348) (lf 14832804051) (lf 14832804051)) (node (lf 974935) (lf 7674539163777948139528) (lf 974935) (lf 974935)) (node (lf 756688309610414104) (lf 9445624786226239815748) (lf 756688309610414104) (lf 756688309610414104)))))))
set_option maxRecDepth 524288 in
private def p34571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ce381810c85ff25944b683a5073a12644c184811dd107be2ff82ff03dd20e604582bd0c4a18ac4c18697130d20ae20f8023003e0e941f6826504c617fc41580ed107226cc2f080cf1336170445989510c4a436c4fc869913fd22ce2f085ff1165266e04582bd12a222ce17981ee8f8b1b7c3e285b2907303b41328263050a17fc20f869f107222cc4df89cb0b0a25a2459c0ed135520e634f8839116643fc30f89ca91670a144d5483980461a7c00f83a507da0a141d3808b00420af42e584e31072130434689ae90731a94122883912ba43fc17985e1019e07ba41cc8270cce158c0c682e4904f0e941ce88269057008c00f83a507da0e9c1ce802121ae207c459882a8db7097420f8023003e0e94481844b07da0aac30782a504c61d041428601074e0e74010801713360dd44eb86db21ae207c415c69f105620e430f85cb09c61554333882782c6126a36dc26504c60a1411a85ff011603b436d89b3104e43fc34f811113961c0c30f86df057a1ce44a582f304c11b6e07682350bc2033c36d810e93af17fc4b2896d101e0f7c2f080cf01da043c38187050dbe1b5c3c6878920d2132c1fd499b9206183c1528267048a1804010800f1336071a4ddc8c50e0926be4e589ab8bc2033c460499b8042003c4b084dd06f213f40e085630ab22894872897892d3099c132868b0b821452481c2ab054a0994131825d0bfe18043a0881301da240a4b0c4dd0a2d24ae2c2851892070a1411a808b12c2264c352869f134e267c4d5861f057a1a2c4a485850b120bcc4cd890303a2089c13090bd063d241e3aa88c58fc21cc2453c62b0d19209e0e881cf1376241c87e89be83df0a1411a81ef049b41fc126481b8dbe1ce4130425d8c02420c309882704be097414f82ab054a0a041328741118a112c22289af125625a440d89cf0bc2033c352869f13be275c4f1824b0c3e1cc434586d70b121d5445348c58c02420c3098827118a264c300861305561154152826904ca44043008613054a2584300861304ca1a7c88182ab10251eae3f487aaa20703a44d5861f0d1a12f444251018116022486b80e92202260c44c869f031612f451a51018d4a258287fc9c70d4a259286cc93d0d4a2482841c0210bd2003c4c7c5e5038d253601080170d161a342c485850866439a413c82708962316220898e914f23144854827914e209c4d7844513152316113831e914f0a7c49584451249209e2f088a70bfa209c06788c491a31cc436b87050219232627e85590381229e3a088a7104e033c2f088c58502230611a88b7821a1b6e384824b0db61cd2413c2ab054a0994300880f104e22ce40f90d70d3e20ac41c861f0b0a1a2a453c1d11166229c45b826504c6022c4a682bd0c5618944f1869913bd22de1328263011611144c989490d3e0af431589aa91670a944b4844512c1229e2f0823505020bcc13087390dbe1cbc12447418116232430088c51172420c45690d90d3e178c46886130c3e098c132828105560a7c346868b057a1ffc45384a50b1216144558235114a230417985fd03aa1d0445b8441097a22cc43c80cf01d241f608688b184c241f438147418bfa03b413087410db61e4c83488b3089622c2841c8b9118a18040458021002e0a9430985b50b7217342f285e30bce17a445e88cd1166229c34b823511a20c34346868b057a12942c48585115623040f586190bfa136413f80e7086622dc1ef908320d143f60f385870a3143ee38387d30ead43e62f18612a1ef171413f50f3803e005c21990f2a1eb09fc21590f382fa0402878c61f0b9543be1d28193098143b60958086a1d70e940c88449098143a6080827ea1cf07ac13f50e58d4a27ba871c6db0e11438625e818aa1bf111c86ec9f5074a25fc85586a50c064372866c23f21994376516861f0d121a2c18c84c0a1b708fc301862b0b95436646688ad0d4a22e286bc81f106a1a9440750d59f9e18dc7e550d3824e021a868c2fb219f186415850cd8c564192865c021001e0712864c021001e071c16882df12fe1a9451650c78112431609580aaa1871fa43c6421d8c3e1a2a10dc21b04e60872860c1a503d51c063df8700a17f11b40a0432785ea0c9c13090bda0fa1d4a85dc60503c6138428a4b6d96de2da434d8b6ca17330d46468699191d42de2f884fca16b0a9c0fc50b388620dba3d7c7650a521b5636a87ae8ec31f2c3b044298bfe10a2858c725215f1f4c39e50ad867e0dc2855ca3113ea1a7c4bf50a9848603e483350a783be1462852c1e709ba1452472c8e50a422282851c08f214308ac84fc6eb0fb61ca284ec33509d600cc1a546d3811e1bb436987610695426e2758548a133123484bc6ef212b1efc3cb50938a6e0ea2848c11f01b5423e23785caa11b167429b856aa117083404c508988e60ea2843c04f00e9421621290838b661e3c840c7e10f8d1da63ec8768a0ff0984397907d8fd21ce283dc055013141e637490778fb21bd208dc11b04fd41d63ec870ca0e71c3c3ed86f6a0e31ee43ce86f0a0df096c12f8322a0db12042ec863e8f4b1e9c3d2506b85e60ac611b82b0a0d30f7c21250678c0a077c13f506586260af2831c1ad037600aa830c1e70a353226644851f1711417e0ef851481ef10f407b845ca0bb077c1b58516a0b70a0c82cc235049106ce0d481b3005529b6141828d14d9) (ReplayFast.packedGroup 6 0x63c51290d9049a07bc186819321ae180c1d28021002e07ac841868f0d1613042e084310a25243618686030546047447a90ef0d1a1a3c2e2908304fd23d61ce8023001e110c223835691e3217c350887091d3180c1d285b50b721a344a684c08e6f0c4c24b46dd8dba1cda125c23504952396301861f0d11237e3f08788916f1b7c3a382b0907318144b0481f8fd21f3224bc08b04bb08fc31582bc849b063c41c88b704ba22e440f88df052623944e788e9144a435c48681cf13f2173c0f785f905a20b5c160849710be254411a80c705f60932474c8df11ca0084007861f13de1574333893313ad239686c89ff05b225b212ec8b7031e1a8434d898711ca097486582d911e9239646682d9114109764c3818f0d4222dc2fc829311ca23c4512883521ae246c0e788e904ba277c08887030dbe1ce413082fb058225724efc23505a2125a12ec08900de09744d348e981da03a44ef8903113123964c388b711ca0b6447448e5930e0c34301861f0d1622dc0c7858505b2239286fc0d1090604cc76c4987831e1a9c34d88b7107218240f788d712f2261c2ae861f0cce0b8c2f684571206067a45bc18f116e25b486f90e1930e1a9c4ff50df831e22dc0f788390c12438445c89ef0a46437c4c989e708ae0d3c51850e58fa61f42870c18f03de187c3538979219322b430185210a4625d44b890658b0a137428a82730d1522de41c818f20ca436487086a1116e0b4c8648870a1c3063c83290d9144a1d0441c860921c2148c86f899313ce115c2f8834f03a1438686c82d32192217a86fc6030a42148c4c989eb13ce161426e836b0a25273e07680e9139e240c44650d9a19627fc34a89f8a1971a8434d8a34a19328943a090cb0d42435c864891aa1af022449a50cb8112432449a890ca193022c1118f85217b053c79950838042005c2c2858903d528964f786a1144941960fd8021001e0b540e04f738bde275e2f581c6907320e441349838222232687187d4916f07ec010800f038120e60c7840b081a058c41c86511306067c4b688c90d4e22b44bc89870c060c643458585116d23260c7896d117227fc301831913de1a2c2c288c892db1a6c34e896c93470f6c2d549838042003c16a82d9038124d62c4821a92670b5416f88d70d4e237a464c52113d522de290897490730e941ce849f03de1d0416981d08e8322e435088cc892f24b4350893c848f23143e741ef83de27e4351896c83df1a84353898283a3148429181d10d42279c4f788c913d507465128a0d1192286a0c7c74103de074449c82471072065c4fa8831031e033c4e18497116d063e4fa818f116f28b4352819b12fd063e4188285046a125c4e184570bc2063c44a80e9116d20e6123874103de074449c8285074a0e74436849b107220c406389d70e621b5c382810d01da24d241cc247073a0e9424d81ef1071232626e8021001e2322123c1ef048e24cc22389a2946317ac2aa84fd13c717043334933848e04ac0f789f50046005c0ce897f215643743528a21145a161430f83751072114c49986670bd643248654933873a008c00785550b3a0d741c5424783de1d040e88a3110da091c22b819b13ea25fc85590dd0d4a28842c28a2d142e187c2f686670aaa147c504424783de1d040e88a3110da20c44fa8939031e22540cd897f0d4a0bdc5168285046a0b8c4768229063e1d5436b8731048e033c49989c2831f063c4f14a31906224e414280c713ae1cc436b8705021a03b407489db112a06544f1d0ab12070c6448149d7850a26fe11a824683a307bc0e889bf10d90a7636e875883a3074400f800f02920a744e5c12301b90a760a481d1074a0e7424d81ef03a2270c14e848313e90a760f789a303a2270c11e8021002e272c418829d088e04744eb819321be42ac5108603063216142c490e693af276c4fa83a50116225426084ab1e4a052c7b949cb81923ba24dfc2d305c225fc4d7ca2d13571a944fa498f89ba13f24b2d0fb022125063e9870683a307bc0e8893593b624ce21f89a29207022c04480fd21c107460f78a2113ea0e9420f81d10c0612fc51884a91a8907460f789f50e8207444818a310d2e0b5451649218aaa15740e249038bfe02241868839106203b4490868b0c562564481821b122d240e11b8291039e0bec130873b0dae1d24481492193ea0e941ce8589122e0b5416882d3145a23b4436849f044612147c2490385f60b548678a2c83a3107c4fa823d12fe42ac86e86a5145a07444188839889a268a0e8c589122e0bd42c28a1703a2187c20f828b0bfe022c08180ed08b620e408887030dbe1ce48328261046e256241cc08900de09761ed80aa83df07bc407825d0896249212ec80f03de09743008741125a20e42f28613054a248486c869f126a25042aa861f104e199a41cc80f125a107c011801f074a0fb430083a7004224c441c861304c60994152892121b21a7c49a89410c3e172c345858509c520e630085b50bc6436449e8697126a2504186868b0b0a147c499482b8c0217944b082670c25203e30085e9053e184a0f7c021048a003c30081ef131e184a36dc0cf02190bfe3f0870483df1d04142824504ba17fc300801f001e098c13282a50c1e0aac481844b01c21b6c415896512da203c2f080cf01da20e44a281ef130e0bfc30f868d094a41a44cdc78d0dbe)) (q (ReplayFast.packedGroup 6 0x674007801f06620cbc7c682cf10be21c447887f710da207c2f385e901ba21644258481019e3be2167c61306623e34195832f073a0e940cd849f032a067404588750c060b3c7c28483099612144e38835113225740998d011e9643cc260827f0882073436f8a2c859f022c44682cf12a121d630983311f1a0e741d2819b093e06540ce808b001e007c86c8875113a22344fa895102663d240a88ed111fb203c06d489d81161a5c242889d12be04cc7a44875874a0654261808b13f222644ae8a35026612b47a5461386623e34195832f073a0e940cd849f032a0674045800f003e08fc39b82bd057e130c86c85bb0b6a036c47e861313f221c441a893d0996031c77d46139f1a21d4242861313e923f604580891d2a3d247f38ef902d2052c41e48f981121c8a372c7cb0dc923b610b81e70b2123363ed87b4841f1a4c107487590be1a5c43a48b98d66116a455c45b08aa1acc43ec5e711d10ace11b8133056521e611b82b28fcf1fa43f34841920e0c82418c1ef12fd205e2328169026d204e124808e900b1bdc3afc7db0ebd1d6609b8747a0ea1ba2398c73101191cce207849a8e630d24124c6f30ea21d9a110c221031e09247c647078f361f643be42498442063c86b87310e6e20c43ac88fd114a08dc30c828b04520c8c46a87570ea61f4c3f487330e0e1d1c1598249108a04cc43e89031216064440280ed02960432124c73721ae23f411b82488fff0f34055424985ba23e42ed82488eb3089c45586190eb221e440981331082065c3ff828d064622dc3a9481381163d023acc3a5073a063424f8841117212147dc4731919a089c48d47098eb21d6c3f24221844202241ed80850155088638482210c060aa430985e7001e203c00f8731218e03844c58813124a033c77847318442180c15486130bce1c241ce800f0b6a17344078737074a007c1e680a9093207e4139868d094a43ac07088ed1366252c40b892709aa08dc146873091eb1f4c39948ed9326269c40989250902033c79547098e120f6c47689928e13088430182a90c26179c2e6880f0112431c055806f010a204c38488ed8d4a269a384c28d139e044438487a70e6a26cc496880b819e092a110c73710162564516861913560882413c7e90e8d08860448221122e1cdc4ac88311f1a0ac4112874911da1f843aa8323050606c449c480b8e6e02241108831104e202c1ed89a7051e17e42e7860b0fa31f443e98757064520c617982f511f9202e413828f0e6e022486380ab00de021441887d10faa1f4c3d387570e1223d440582f3064523d68378110906317e430585cf134d209e18e81ee8f430c5410b4741829e3b4a36cc73305621b643a5473983be145a18fc755063d1c8e1848a248daf031c460420f831e083c36b897912991b5e107818f05421b5c2f5881f1442243415083a70112008c00b86030c3e0c34346821d144a164c0ef896121660e040fc46d785b2003c16a80210391093630090f8841f008400786d705b20b54107824d0b45083e36b82d505b20084007824d0dae0b6c161818f0542083c1d385ab065602a40fc81cd04f6076c0ef85990c3e1a3425283db0e451cc612488c50f411c8e0ce81951292215440988850dbf08dc17e81330bf20a5407487408daf083c0c7897905461b7c13983190e461b5c30183a50b0a24ac472872588621302391c2e1033e42d4390c12b033d1b7e0c789790546187c301820f074e0e94044802300421a2c34685850e4613040be86d7047a0a6c2f782e10dbe09fc4eb86670b3a07d405546d792f20a8c39b861f0e420b940da86d68e47063c4bc82a30c3e180c3458585041e240c390819f088623d44138a310dad1c860b189c30dad1b7e30f8603047a17bc2e581b909c51b5e36b86a712e214744ba46d793ce14744f54497871207e2153c3ff0b95083e0c78979011227fc1518221122e187c4bf808b054e0b8416f82c910da23b44a28225041e2254167c1331e65083e4bf822505ea0a8c3018903063243744ed868d0ae616142ff84a5142e075410787210e461c9436f86d70db21d4c3a48791063e41ac12d85b108490a9e0c7897913fe25fc04482a30442245c17a861f127208d414182cf054e240c18c90dd13b6125c2c285ff05ca285c0ea81b51412177c124872f0dbe1ce413080ed032220c2167c97f05060bd417182cf11da2514112831f0ea61d5436f86d70e8e1cc483585ad20b5270e2f585550ccd0a9e44a89390546180c4fa818f074a0e74045886d13de067c153812b03f209bc13982bd0d1a251426084430936437c4e149ff831e25e416182db05aa27fc4ac4a2583b6085a4ffc979127221b404589ef033a20c40638ecf0266065444a49ef803e003c3c649d7874a0e744eb49df88b6114c093841c93af0ffc24d4221862e16240ed8220928b25644a286a712a1261e0b0849a92f3180415490f892db0c5c2c9494d93de28843538978926709cc13281f885470a8c855490d93de1a6c51448e98c020aa4309481f8c02184a3c6c12301b509362aa81c883a3207c3c6418f83a2063c12682a30c3e23a445c89ef0c06148429189eb20ca279a474c18f0d4e09340e882a312f2187c864474182de09848578718854725b4870424d833a09320e8c24d031e07bc3a08a2521b20a8c301830d121a04740c988e9126609fc11e81d09267) (q (ReplayFast.packedGroup 6 0x18a4346509f805e07cc047909f04610d4e0178352971f2e3c5c0869b172543e633f82150b2943ce2e0853f0a2e1662877c40f093143ae0f98033210d1cb63a8872ca1cf1bac3ed86e321bd43861f085caa1bf07cc84347c78f8e16ca86ec01b038942c600d81c08e371e9c38d421184c242c410850d989ca1522369c03709d61b4a865c48b0f2a1dfa3dac7b50fb61dfa03cc3ef094101de03c800100ed43262cf90aea18f01246d850af87060f72855c0d50dff1f2c37f47a3a1ca1e8a3c8c7d30f21428e0ed8218a107119c24f5055875240c629f853d0b953fc60c08a248f731ee40474fdd867a00fc1c383589ecf1e2481183c7203d1e261de83bb20610bfe17f87888f731bc43ce87b921353d2e01383a89da7040c06e4ecd8d0e130a764c83f032a214a75ec3430b953a86265848c9cf7106406e4125824a09fa379c7510de53706205849a8f2b1f6c3ca4db183e601d2668c4670985333e26783d69443022c05a90be93af00bc4a64975816a11cc0a04961805e023a4a6c39112a1252e1cc87af8c0e180c25f472b84de172428a470d8f5e0d2a1a9c08d0dd21bac3ec87db0e1a1b8c09b800700e909161a9894b07621cac12283bd077e0e641cb89611442333c668843106f2253426084bf06da01ac03481831d42161413f812d031a11545718413029639824b0c35312960914033894d872e276a1a9c94b07621cac1228353129a0eec1df83cd072e0e7475e90491b62019c1bc85ab06de3f9c216843503fa028c5d68e41134e07cc4eb494b8e5609141a9894d07760ef41df83cd1f2a252c0338e7e92970edc1cc83970862130425f837502fa06040c186031442330c341850d0a2209fc096894b09fa172c1ff83ed08ae0044012880f0552071a4a5c40d0c1e115a395c24506a625341dd83bd077e0f3423d84cf0e5625d44b0472b92961caa4edc3792165252e0338397073a252c6e0905506f20dbc216843501463fc42d58e4d03fa07cc5d689a713af2ddc10181b50142249c0d98175082602fa4a5c39912951cae1cc83971d9a3b242188379098212fc1b681790b0a39ec0a7818d15c509161a9894d07720eec1de83910732276c39584cf206a40dc6d290331b46060426184c10d0e10cc4eb800d0036011c02d80651c6e09fc017812d065e067c0a4815702be02347b38f191fba1bc437586ed015e07f43ce87db0f9624f43dc86e30dfe13942a58075090207b406a8245038d275e1ce80a10146080c7ee89d71c6d1cae4ed8353129a0ee41dd83bd07220e641ce8ed31ff63fe47fe8fff0302130c260868708663d2c05080a304063f1c71181fd005e023c378879d0f721cac2a586a504593d2e6b78d73001a006c023805b00ca388c13f8fc7005e07f404786f10dd61e743ed87b90dc6152403a84e503da3d2a832c02f00e93d2e12781c693b70d4c1dc83bf1d3a3ad41d884cf1d590d4e1a989db07720ef41df8fa5073219f426181811d013b4e1d883b91f3d3a860c081791ce9289633e84c293b70d4c4a683bd077e276c5124e63807e021a325c64b0cae172a51ac06106f642b2514c2170b3128961cc8431098212fc33e818114433a9c1d88ec093b70ef41df83cd07320e5c23d83b708620de425f836d06de180c33e868103d2019c0348cd504fe04b44d7c61108b526ae0fe895193b6023a1a9c94d07720eec1de83bf07220e3c1e6895107620d4c00c800d008e3e841bc806100ce37647628ebd005e26ac4d7814902a2398c0918a17882603724d7c397011a1bc4379879d0ea21ee43cc8547091e13941f7835a935700bc1d88ebd090a023437587db0dc601d40f98e9686a70d4c7d04371a0e202421a9c3b1072e0de41b783710c0e10b421a89ab07de0d4c2208413082226bc286851113fe172c33b83330c961b12199c32d066609fa4ffc397073a27d61218241005527ae04689dba0e2152a4d7d04b1e5a00d40a8808d0de61d443cc848f0c620cc42d286ca93570e5c1bc836f0c0e0dc41d889ab1d8e412c82989af03be028c7258fef0b4a07cc5bb49af9b7a0e744d7845d0c2205ec05080a30406392c7f789d783fa269a4d7c1231e5a00d40a88197011a3fbc56e86f103fa12043ce87b90a9526ae1cb837906de10d4216860706e20e7428685111356090c1208045005526ae1ce89ab135e1844306827f0b960cb44eb864b0d8d275e1cd83990d72273e15b862e935f1174096812b04fe0cb43648587015605ec05049ab8cee19fc2e5827f0c1a04b422e49a7805e07cc851498b83da08c24bfc6cb0b121b124a8c3bb1f2925361dd83b31f2a25fc1d983b9077e0e6c1cc894d12a2166c33e84c30b2a027c2188e9c92ff0ed41d983b907760efc1cc896112ea3a844a58ff692eb0ee41df8399099e3aa44a58ffe92c3405c267900a92bf184422b495d8f3a1caa4a8c3b9077a10c47fe494d87660ef41df8399098212fc33e81811d4d252e218894983021302398c0370e61251602183b108320d5a0bdc17b02fe09fa49ec035012624e6838854892571e743dc4927808a0d6a492c3a30981245e2c183a8914f180c18988a68d1b180c346490d807e0e1c1ad490b855207e2418c0730deb1bd43ec86e083df20c40f789ae920f09a4132818a8ef71dec1ca49038ebe1dfa478c037113b023c43ac3d10c271bcc3a88784859f0e741d2819b093e) (ReplayFast.packedGroup 6 0xf1404b473f8eda1cfa906c43506dd3b4e019834900e60fbc769520b901e115a8f7c41323dd4826106809aa40f018419f83812165422e1e5908aa40b083483d92038df21db489c520184f20862315c49f093617b431085ca862718ac189868aa3ff0c440a2518b8072462a8fec06b0a2a0db28fdc47708ea47e627784f50b9547de37091f58ed244e28f9c8cd23d947c620591ef86f20d5a8f6c52f0a9147ae1e3873aa3d346bc04942138426085413f51e788ce12628f2c6e323c71bac88c51e18dda1d8484e51df835e00aa8eec72f20b1476e0d2827ea3b3018c032827ea3af01141cc847708ea45041ae51d587be10941fd88df0f1d474e1d9841306ad47468a09128a39f006c0e35089a06242228e6c33f21251f6e09387daa1a700ec86951cb80d609fa8e4c0b50076103c09380dca38f10ac1f651c5812e41e404651c38a6e42260459088a383012403951bf806e13ac8ded1af011946ee124913ca37305a43ac51ada35a41ea8dbc08b016a036c0d5802aa36b13fc1ba51b3878614141b051b1811e46be124834aa35b1bdc375808ea35714ec29c85caa34b0ed48d251a9815e052c40b51a786ca080c27f8592a34b15ac2b786590b51468e1e487e8a34307b403a4a178086285a072c3b301c9463e1e4918ea33f00940e240e589f2441206fc0e50022037a8cec961220e41928cac3b509ee13c48ca519b82ea02828ccc4750b95465e0ba914ea32b443c24f849b0c9a0a9a8c9d103220e25828c8c15107ea1cc28c7c169012d449602284f9224946361d9837b09f244a28c5c3f5069146263748092a30f011427c835ca30b1b2c364861f0d21460e0c680a0a3030c4c3158690a2ff137428a5139878644e28bec41306b9454e1e59152a2f713942b5517983e601d48958348a2ef100420885caa2eb118c09d411b8252046a8b9c6f3011945c63b4875ca2df10d4080516d8ed20d928b5d1130ed545a61f280bea2cf19f425f5165815e053409b5163a0ee025a8b0c5f10839457e31b854ea2bb150c247515b89ca0d628acc0610055436686c8358a2af18dc2a5515588620db28a9c049211545460a78090a29f055489b514d8e921d528a5c599098a0da627f841f06d14526230877aa28f069401544098812172a8a2c151006a024a8a1c1550fb5450627984fb0b9544fe2398a24a27b0fd41a65131808244c289dc463015e04ea89cc50506c91d3e3a782b0a26f02d40a05119805e0232879c3b1008610641ae506988ca1d627b3c049012d25a60fe89608fe70454090827e8fd3012404c47e18e1218fa3efc06701411f6e05a80dc8fb3023c00080988fa7068c13047cb841a41ea3e4c169102e001c04b47c7804a036a2bfc52f041a15fa3e1c0490dd241dc04c470d866a1c323d8c5bb21e503de30380f68eb300d43ac47ad877244623d3c3b907a51b4e19a86d28f3b07f44eb479b8c0625a2285c5fd0a150d2619a8348869b0cd41a64347866a0d1a1a5c335069510962ff84248f1317fc834460b8bf2182a213c5ff084d19d62fd86748ce317ec33846738bf619ca1b4c33706d10d8619b836086cf0cdc1b34365866e0d923adc51d18c10d8e19b83628ea33d9c1dc87888e9f1d6c3a7470b8eb61c2a38ec7d30e391bf63a886fc8e7b1f6c39e400b8fb6002a3c9c7a70f251e2e3d3878a8e271e9c38941a38f86068a3bcc7e10f8d1dde3f087de8e931f843a447158fd21c5214bc79d052d1dd63ce87f28da31f2c36847738f961eb23b6c7cb0ed91cee3ec873a8d9b1f6436647458fb21e6a2d9c7c90b6514d63d88534872b1de41ca473f8eee0e5239ec77507291cee3b98394852f1d1414b42618e7e098238ec73d04c11b3e39d826083471c740d1400b8d9e002a368c6d100151b36366800aa0f70f1483d5129807e0d62486c33d12191ce63028738843b180c10e4927867a249a87ec60521f942fe04590bea14b181485250a78c0a429a0a1c08b028504fe045813e828b022c0a241478116051a1bac33f06e90db619f836c8143022405046898c061a22536c28f14d90af611f82bc8d23180c348468b8c061a2a0a0c08b02810fb61a083ec86af0cf41ab468f8c061a3a05fc243017d145e3028516a0c31814830451b8c0a146a289c6050a25416e2ef905aa0bf181482f45158c0a145228cc6050a310dce19f837286df0cfc1b744e38686138a1aac33d06a90d7619e835c86b70cf41ad4359867a0d6282ec60720b910f6303843c8e570cf489445bf8b7e1caa89ac6b912f1063e349818ea2670fbc24d4759829602bc3ac8092a26309fc897c121225b094406d512b8ebe1b8a894c0450762105c27d835ca21f11ac887512783da13940e24945867e0de44a24dc1876237023e0c79d0f8144961d8833d08160d72891c66d0afd448601f83b1067a102c1c38356a23f017402f827ea23b13942a7511b88ce130288cc02f222d1b9e3a886e6a22f0f4c88ac77f22271bac0465111867a0ec4205804506ad42060279064839709842d990810e75070e0e580130385443e23485ca9ecf3d9c1e083c320851d0e130875b0e851c3e3ed870ea21b0094070510b867a0eac1ab510983e601da883c6e30dd71f6c3755105867a01141ac5103805e437a880c6eb009e00bc3ed86e31b6125d604589748f7f25bc4c4869b13011e5e3cb87bf0ec543fe233849aa1f7)))) (q (q (ReplayFast.packedGroup 6 0x192c36251e588c64d143a38090a34f197424f4e7b801e007c73d49f9805e01248f28074938f13948de405391fe066c422405180a2014c38e40eb91620442058c0eb016126ce1e291a6816303a4058838f012d216642c89f9090e26ca438c6650ad9216642c8483090a271a42cc859090221c29bcc6810306130a9bbc5e511d14dd69038ffaa6e700f412781f70381492e92587a6a6e308ac145822ca6df0efc02481f326a54db633185ca816302c40748136a6d7019c0155369886a144413f52ed87924bb2393c72704554d9e2e59031068649429b2c3a10b314d5602793550f4d4cfe0338783267e1f041c9857aa60b10c4982536380aa44e29b0c3a1005548ee91d807298471a7c61150dd801a43729afc01b217642b29aec37f26b70184856535989ba144a9abc3bf00920f4c9aad22f00e94d4e1e9922f20c947de3d3922f2101421e02791f7210d4d463759282a69f02e40b98140a69b094c0e0497582b625d29a5c15f06620bba9a4c1f5034a07029a3c0b3022e03829a2c14f026d4d0e27b84f10b951496304880f0a5614940f684e503854d0643a9282a67f1e0c3be87c10e8a12dc25a8167083e02841ba820309fe160299ec181086202841ba84c5040613fc3348580a67713241dd83d4a6730f4c12283d6a66f0cc42d4523f873248fa99ac03f06b54cce033850d21594cc6019877f0efa1e043af87690dca48741a5532f877a0f527a5c08b08ee0ae47a54363878a0d8a996c3af0cca058c2b7849f09ee13c4887510587564412995c7ed0ce94ca695e92d0a34f015483b8769234e0262993c1c50386069c12a85caa64b00cc1a45323806e0d221b1c76920ee01541b18097083e4a6a990c3ad07b94c7e1da83a30aa2128298ec04f06c94c6e0fe808ea2670524899531983fa25323cbc3490f2e12228b9d07f24d1123624691730f31276e19f89daa62f019c98ac33f21654c4e32d8568a623119c916c3b524591b6e14386da822703bc3c4410b8226096c085530f8512182a8e5c06923954c3601a808d2617184c3d3530984f207e2983c7c90dd14c1623384bea607049c22e5301804a004c070510d808244340e452ff90ea023297ec33f075108460268210a5f7019c1b74f4b9e96051297cc00d239d091e123824aa5ef0ec41ae52f5804a071a979c3c506c54bc6106822aa5df0efc1e852ed82d23d9a975c3b106a94ba60b280dea5cf174c30552e58bf20a54074871ca5c74504970c04506b94b7e024923b00e92e6e96f8bb10bb62e6a96fc5e10bb22e7a07ac16305d503c607a80f100554b760198072a5b700dc0474831809220c404c52d982c64b5e32e849c8f9341d483b83c90f914b5637592d38efe0f4a968c4eb06954b3e2cd9256a25744ac84351bd806e46f2966c0fb00554b2e1d192c98c0a180c2cc45b38dba16ca963c4a90f114b163f3879e864f089c0e78326a58700ec05552c1a00605a474f52bf877e0f4a95ec90307a54aee0fe92b6a5730e8c1cc859b0acd2c162908b04a56f00dc4098348a56b0e8c959c6050c061642958c0550092386a957c04900e94ab602080daa55702cc06d5179806e45e2954c6d31d1d205e8398816a42b010406f80dd047a4852953d11f010d4a965bb8c550a463182951c6e9011d4a862cf83dca53f14bc1de873aa2c701248b186e88973059c20f84b8a53b07f42a5529b82ce130294cc15f0662067a94bc14f08c604da94ac6eb25014a4e0a89283212e122a948c46107761cf2947c44106dd4a36376876106920fbc24e44a380aa0d9224ec49d0732128a942c6eb20ee4a1404650bf82b242fa1b1c05506c54a2e2398179098145962319164a5131e5c24752878f2e122a942c001012d4a0e01a815101194a060a7927f806e023293ec381010e11241b7527b849626ec0874571901e07022b4c569073615c293cc58724ef079c28a470b8222135438587a8a4eb03b4143810d0e061c1486188c5084a16bc125527388e6050a0f0c02b13ea078413f527181d20442310c6210c460ea28e9c04306f2474a937c3030ce549b6006801b039149ae30b8672a4d31764146880a9193174c08688c90c15499e34c926585f20c8a62ec5850d1d315e17b832298a7245c3454b79875644a25bac0e90db52dce6298b7916ea14745b94c5398ae148c2908c5298af317428f8c56a4c71c54381526187760f3c38384b4a4bf0bdc92ec6a3051e1f44305525b8f020f4a92cc3bf07a61e1404c52578a6e15b292ac61f0d19494e1d783dc9d431184750521782d2119490b8096a4a3119c1d4524f87221522926c3bd07a51cfe19b873ea4971e1483d524989920f3a923c04f248b44e43b687a6a4870c643485241899e0f3a8ffc925097e0c643455137a3fe44da91fc3a30ad548f60ac846d0935106e1d1849a8813106c204411d825a047413f523ba2c61b8291cc14f08c6122a1cac395246f4254244523582aa05e489b52338da21bb220bc53b0a72105c918c4050b951e1637e87848e7f44e4297873ea45f1b9c3c2521da43a0d92916c65909311db63b68780a45700bc2a49071011d48a601792278f4e4896309808ea447118c39e52218302130a90fc035011d487628f90868e4f41dc3935055867e415290dc019010d48663ae8ed2a42f1bf43bd4975830a25d290ac0b304fd484e3738074a4231d0c3eb520f80aa) (ReplayFast.packedGroup 6 0x344a656cc9d024e00dc1a492bf07de1dfc375927f02924e4a3edc06107020cfc3ed4ca98da21be264ec2331a9600dc19a823b0472327c02486d10df2454c6924c978da21be48454c9380824b72398c14f273508ce3a390ab0e620cd46569233008e01540248ce919520df41198ca91926327464b836f011602d421a80410ce6055409191311a1b05540bb86d9060e067a674c0a90e6132b68558731006e32b419a823b047233a41a5875d0d9a01240548c9699eb17cc27e4ce989ca13ac67a859d0a6e0ebc66cc2010ad532b60a487470e6200dc19a823b047202a40208cd9193a012465686cd004a1ba4370875d011e01d41a581fb224d336605a8149006e327c656c335047608e402486cd0dc24862398c0370e6242ac3a38d37195a33a47698d0d19b20cfc03090b3024e347499d877f0dd61d7c93f834902924e92769d0ab1da63372674c3bf006e0cd411d823900aa1b34919875d0efa33a41a44ed3995a34dc1df80372746366e1f78ceda57a0d22656cd3719da1d1c8558c97195a3272676c3bf006e0cd411d823900921b34919875d0efa4c94674c48307a132c63bf933a995b34dc3988037195a055405a91eb0466011c02a80491952324c1b790ad086a14448984cad91f20efc19a823b04721b343be92491a811f6e01d811f02aa46dc0434747829e4a043a3939a8e631cc4656814f02a2052401b8335047608e469b8cb126460fbc24192ef0efe002c02a8ce9274200ec3ed4cb1847608e43ae87610d9a1e0402a933b19d24e8405a838123c2366a656c14f02a2052401b8335047608e465886cd0dc21d743be932309064bbc6768d13195a02d40208ed2996301246568c97193a23e4658812326761dfc3af9323274b0fbc9c9c25301bd1cc619a8731246649fc85580490dd21bac6568c9720ea1dfc99d939b196223e464e4731a7260cd4398927f21560fbc374907527364e849d18ce9870233a29d1c03b023e450a9d0c3811a194e6e11d823722e94e4e19a8055246708ec11c8037246649fa4b6c96d0b214dfe26e905ea69b08ec11a803502a20352896c7f32259434e1c090d2a15700dc11d823525060fd4855530f80824d328ddc03723764a0a96ec2530ce61fcc95650ab82a242ac3765133a64644cc93f5235866a1cc2909c5a10ad928860ae8a20a40b0dec8944b79870a2de28f8c04f25b947ae0ab82b502ee04fa8f0c17908e6461e0ab8140a2fb118494947998f321bcc941514780aa481275ed07925d9284637686e51b6128361f792b693cf00cc4f34a0983fa1b4a502c3411d79279e8f0808e93a707cc39b909c936f26cc370499789ca44124b8c06713b525560179103220e4c6a498c4e506a92446021917c91f311cc91a48ed88da05646e048e188c2123a45ec3b3230d22461d891f090c710c422a48238792025a39bd2130ecd1c2623091ea83a303b498781d108511b6605a813e8ce70cfc03591468ce310cc260435186a213f41da841c8c371a3c453830d05d516362c683a88893185c384926684b7186431f42218bbe092a103c67112e2096c4aa82f308921d4c413861b0ce225c412d895508921d4c413875721ca0bcc1108207141a1a4c3568a09051e4e4c305461b9422186c15846718442081c50686bd140911261798207141a08843498323051e282435c8a0484b7081c5068021001e0b3416481c8840f0884103825b12e21adc502425b840e1cdc4aa82f304b64974504425b840e08843598a04840f088410386310d8a279c4b88a110c2e1a4c338825b051a208c2278449136e274c83692c721861f72338c671040e25c49338a108ce3088410386310d8a279c508897105f21d4c33887e7136e4e0c22084a913a519c6508861704421a4c223c75506171ddc83642078616081c488430b9422185c11086930116022447c8309117a0c2c35f8a090436085c2e782930ae609e430587cd0fce19cc3388305094a4dfa185c309074e0224476821a840f284450283030c2e18c411086930116022435f89e71412173c10388bd0526182c3e687e70cea129425684a91122274c18582cf81fa062a103c2210d7e28244f38693059e081c49886d924de1fb487287910c16096c14a8823132e113422389b7258e274a36cc3a7073a022410681b111c215bc0fe8e88840f0c0c2fd82210d26022c044823505124c3c3e687e70ce619d410384a5095a206c44880e70616062a110c6d9041e2834110939b1421088636c820f0e6e25541108a0d074a0e74045819b032a218c44889e7093e04cc9cec4851e75088636c820f12e20884502539b8d2e279a4b2c0e9051a259462b5399889e036a9cac827219d1b669cd88e1272a25549cc8931273a218c16b82e312e2283417982830bb6186436c9058a73f209c397539d81163d040a4814b13de3bc29ccc08b1e824e6c47082dd04a64e629cdc3a7073a022c010800f03f63d040e48f8d03fa3f0c129856f05c24e66778814b10c54e5e0a78ed0a72b1cdc50882cd141a0b04162897112620be414185db26f94e4e2d682b0a723176c125538f851e173c30c83230e131c2431e538d8baa41629c5cf6902963c6a8d3c163234d4e262ea930ea70f23d41255385862e1a3a9c1c6992703185c33a537da6fa41628b1d16322314dfe0c58890a6fb23143aa8322a6f7182c31f87770f9d49762e7925ca68b)) (q (ReplayFast.packedGroup 6 0x46c2a21c6010c061b22a20c3bf24494da636586c70c2219fc8e5836f26d242b2a1fd1cb262950f631886caa87700dc1df9328a873112c3655243a486067aa1bc14f13f144ce375875f226550d624c82a7881a0a9aa19c5fb0bfa15ea9d5c253275543be1d690eea8634e6c6cc542f82960232a16c3bd244950ae3188db4a5af076c485416582ca4b5aa14c52f2135508e01b92d09a833504a118f82a84f41a47b753a982b24ea2a12c33102ae067a0e5c2f30395508e01b8d4101463eb498d86ed0ec242747065421881e1272a0fc15908da4e3aa0ec0b308794ff6091840f27f927ae0a8863713d5506e16c819ea83307cc84354178686069c0155415847a0382a08c7591eb94fe60f38518a58b0f8421e46758cea4b1426950a1a1424c6a6dcc1270ca935066a08f8927f236e41de8f8aa7f300dc9eb8f8126520eec9ff8f869c9f05ec3ef4db99a8250247c44d41941235026dac1630939350605194111a8236d4375877f249a3f026a0cdb51c2607cc6dc8037011a07ec7e08d41249936e603380371c9e49ec10183bd077650148294db59c2636d40fd81f31b721dfc6a091e29b73019c1e983bb27f23eea6a0c0370efe1e043af86e526460d2c03b83ef09ca03246a08eec9b6b00dc047927b0dda0e3c1dd86e500ce07cc84f89a720ca01dc17a828d0406012c02694050fbe36e46da816702ea206c7bd87030eb20432a08c0a32821504e21785caa823384c9988fa2a81f0a6413f4e4f811e1bac3bf924d134e393aa06c3bb20a5502e304845ca81300dc99453d7806e4f5aa03c4671d9950160c080a0a25700cc84e81f32255500e12880dea803181c30184c4a7ff019c9fc53fd82c203729fdc1232727057c9c9521d809e48729fcc431030213141ba858f01414876019921ca7ef0ccc0cf53f58d6208729f9c60108b54fc62978708a7df18c424e53ed804a4ab29b3c52f07861cea842c3f307e24212974c30d0d1d1cc620187308cab103c97446498c9219549b353eb8eba42729f4c49908821b029f3c51106e91cc605b8730a7cb0b7c06f53e3834e138a998c3b926614f862159166a7bf019c21883748a9714bc2a553dd89ca0d1a9edc0e327b300940e453d787724ca29eac3df03954cc602793310f4d4f4e16e81c6a7a3118c94f520184ea48029e7c92b0a9d4f3605c802aa79708f412081c6a7930ee41dd8fd6a78f19f436453c5847a09042dc85c909fa071a9e1c03b022e02cc06e53c183ee07d413f53bf82b605129dec229044a2d728b6c77d000245b29ddc50518b54ee608b80b302014ede1878218a76b12f436253b3804a0702974c25325d14ec610a87dea75f02e40a353ad919a1ca29d5c0b502b64ab29d4c46d0285198e9d3849b0cc6443a9d3c49f093a103488751df837e477a8cfc011233d4e9611e82410391468602391a121b9131e30186070302131a9d0c399074615b29cdc6050c0e019c1ba538f82ea050a98fc3b50ad24c7c2b7528787ea4a1c8c5538d81264e0e1248348a6930ef41dd904aa68f13242678e4ca57b13347d9527b806e489691283d2830f12f422b411980c6061c21980b3023204028ccc60506e93dae1da8567074612626a0c253221a070c08181ed00ed34f61de83b9205534de23184611ed533fe11e823f05d903e6121823f028903ce07c80f3255932ee0a4928c8aef13341e84079840201e465d80a70aed272e05a815b0082272a2bbc5771a6d1d1e23b91988aef4af427280370aee0ed433281632106344c1dd8d408aef4af4272803706961d843c0857719fe1d1c69e45778aee23e493d8d3ca5df0fbc1a452bda57a0ed4332816325bb15bc1d1849e9207240c1eb52bda57a15de2bb8d3ca57b057c02082530392009409192aca4fb0e641d1856ea4f74cec6a0525fa12a3a82924c42d0b9548ce00a80290381486612781c2a42f055c15e51ef8c0e03f413f51e58cb649528e4c3b50cca471e0b19082a2470f1c8914c8b8a0a19b46454cdd806e33743d351b98696240c99d51b784a6070a25bc391096d112634c8448864f0a2c1935191850e49ea89fc3c9242d07462ea81d08c37239430d47d9877e1f6289ec14f23c944ee351938ea24f018493e50b388ca46e2464c29511912dd61438b74a157173c92f48598292216211cc3352321068e11c81a29da700e489e4d9380764d1a6acc289271934c601e9348993f0be49c144a3878a128a398c46f238d1b4602191ee847705e489f4233829a44ea0c4c189062e028203cc037066a08ec11c8079046607ec0478c9f0dd20124366423380f200dc19a8233076a199464f80490da2352c29b92570ade1674272873080f3080403c84e501521cc601b8d311a6d01e61198665076a15bc29b8d4b074608cc33283b500f20f3439840799a6e49343bf86eb0ebe49fc991814900f11b463688d249a630efc6894d1d89ca1c1a689ccdd07a521c61da887099d31ba43ae913299bb240c1a54cad82ba472264ec1fb09ca15ba119c2331a79325e2368159093d1cc60548d368e0f0d2c481924c846715dc119875d20ea1cc467f8c9d04660cd401b823b04721d7436680550fb634c2368c23b0472325a119c23301523272119c2330aef42ac66e44b788c213242bb933b0e0e12da119ccad193a08cc6a58037066a08ec11c8ce91b26015436886f921163562674c7470fb6) (q (ReplayFast.packedGroup 6 0x4d9e19b9366a62f0df498b55258dd61dfc1eb5523806e489aa90c67f0d8d537e0d3850d29bd48be1e9922f2381547e01794ccaa3b0de4072551b92da085aa8cc59112da43eaa65c3892a2d4a76297929c8a9b44a401f84e506ae15341f794caaa2f1684929498b863a262aa58c043296148268a986f5221131c61e5920898df161c852447d89d614bc19a88cd0ebe1cf423e8546985331bc614869918e1545687b868ca133054484c9144aa2707f47c3551194123f52a87c5050a5e0f0c2be53d3a7a60712a86c589062e1a2aa85d0b92a16542634e9508aa171a5461b55098d463242a83c31523dd541634b8c2e98631a5434d8c308e4f1c9c04c54b1870652c2a81c16922ca41cc907550180ea41f48e054b18826442a2c5c58b03ce52c29dfc477277d53fe2cc85930cfa16aaa7ecd41015553ee2728568a9ef00dc19a846329ed53e620c9474a9ef1cec3748dbca7d30034035917f06b1192623391670cfa10ac32493e8830b061426154f58246218aa79c65b259d53c60a7911889c3078c2708516a9db1afc40f54eb850e202aa74c04104a60722a6fc53909c54a3e225928ea39f00f48e78086a9b708a419054d789f201140e2541f807a071414d93c1223e4f329aac3b50cb24b3a6dec14f011903ee1f480fb017d208e02488229acb14dc7cc4d5f80ce42b211fc161024608fa09bc70f026d0d261a494db1a59347611e82430f19340601d9090847f103c06f414788e608fc121814699c719946da4349a9be351c1a4826f04c607e4120823d008208040e04349a9be0d246a34cbf83e64d5a1a4c34929d609bc13181f9197e53a491294411b7a0ef466a4cbf847a07ec0e18d1d1a990d26a75834919c6340411c8cbf1abe51040fd94d6869332846b2826f04c607e49b781f319be53ac65093551a6632f411e87df031a0654a7686ed0dca1d8403b83490192033c5544d65a9d609bc1368203042e3404a788ca09a0308fc67182391abe507c680814b011a4c343758d550efe0f4c9ff83bb1ac953c64d381fb29ae337c11c8d3ea9df0804a6b4dbda9d609bc13680670432460c3ef9405032a53b4375877f07a649341dd8dbca9db08fc11e808f03f60b92a75c03300723262a74c037244e34ca9b5c0890482090c19f936aa9bf00f4a6f54e782b252e2a72c537076a4942a6fd4df29c903ae14380eaa9cb028c65e54e3829253861f79234a9bf351c1df8241047a08040e484e5006e344aa6dcd47008a537402280e5010a536aa6ec26f04c607e4a6dc241047a13e40e354cf84de098c12094ce828f05e40a354d9847e090c0ba8157027d535e11f823d0cca058c176517d899245f2a5dcd2d011252ea3ecc77f0efa1bac83b87d8a9ab35341068cbca9a7080417354d18a2e166265dc037237a32ec04754cf847a07e40e054cd83e64d52a65c393091d53263bf87a6a98f00bc91254c5a0f249fa942c77f250a1df2a61c77d265d5306120823d09f20722a5fc67d0d8d52f601a92fea2b30904121833f22b152ee02d8dc4a82b00ec0939414a97311b407c54b7a0e247b2a5ac009253d4efe05a82b9277d52ce0228890a963137c28a51f586321f7a85dc02f28591ee63dc9429000247d43d9476fa14e4d6485d81c48af715ec3b754af89f20ecc4885291805e094c020804f210201cc0f681030f8f1f1c9874cb1a52232c2a56d171294952ae02283b106b152a60178073220e487aa53c473030a1302992c77f0f021bac3af86e522324c9406491f0a94b013c89c54a3816a4efaa50c4630e7f013c1e1873ea93f013c89c91712139527615e82eaa93746aca354dc5867a00fc4fa447d88fa0d1a3b9c7730f01370e6e18dc504fd52663038456a92b0ed4a4a531f806e1bac3af808d06960d240a4931ea92f1964363457b8f8215ea916c40f245952563328c96a6db197464b46518ca24db287bc5bb21ed524e0af825305c9101e20380b701b94f6e12993da98c3318462d852116ed52461da8986a7b701049ed548f82be1994a105445806e5102674c3ad288a33a2a46c52508b948ee08183cb2475522e2338724a91305dc15a93a8a90f0df498a53db86960d2427283ef27b5445e01b9116a90b048c32a4165881e0592a41c3ad08da1ccaa40c37d10c50dfe030837f06dd4c7e27283ef263d51fe1dc83d0a8fb02f40a241e583c2079413f4f6b8cb23daaa3dc3b50ad24e844e3849ea8f303241a45477829e1f229a3c0610702021c474845ca0fb0a4402487e9012e073c83e4e47a68e39042668e46a8eb119c4c3521d87724872a39ccc91996172aa38c3a309413b1e1de8ec6a0fb03a4180907c938f05244e3546f816a055406d546d84a64c3c01290909207240c1a5546b8cca0ed42b75469829e3db2a33d0770fd1434e03090d2a8cb0c342ca541584865052a31c2bd05cd518611e82410381517e1be9320a8bb0df41ee540f847a503a3dcc52f0f7151260aa9448a8b70df48564249a28a0924769545982f21c9218fc8c5063d497e92f86eea8af0f2439d454b8c6e152aa2ac80f038d4f3e9e786f0a8a74254247437380c20dcaa28c5c30ccd50ae1f7942aa89f18c4a26c3ad093d151e2978546a477012491d4e739ce6052c72f544784a6511a009c0250026038aa25c3bf257e1e1404d448987261222a24c0b52261511e9f6930ea88b119c1b151b189ca) (ReplayFast.packedGroup 6 0x4d9c3dc8b5d0f7a35342a085c90b721ecc5b184fd2add2d8e297956a8f7b4d9c5ea8b5d26ba1ee4137826d1aa2087c66494d51aa233542828b972ade13942ac8cd32a1e47cc3de4b5d8f7209bc1368d51043e4d9c2e285b904c62f5c5ca8cd3192a16840f9868b103e335c5e98b6516c61a6c5ae4b9597ae2f54137826d1aa2087c9b385b904c609c465a81f300921c9c6e185a1103e2f4c5ca4cb597ae2f54137826d1aa2087c9b385b904c632d4659820d1aa7168440f8b9587b62e525ebc7b91aa22f5c6a98cb52ad21eee29785490f671ecc3dd90770de6422c000808e9aa753544d34bd799aa3254ab694b712c12f566a885be97a7535469347b9a6ce35442df826f04da087c2dc87b90b4223a46a98d2729aa2e565ea8b9517ae156428e8bd29aa70f6c9b347b99aa2098c13781f904da087c2e485b90f7213f419e8d27036a354412194d511aa01f483147b99aa24d9c0f6826304de07e42df935d16f235bc6b58d531ace1ee46aa4d6f96f242446b78d9f28521ee43dd8cc90e5a4bc2848cb7904de09b413182711b861b4c6c54727841a0f2c3934bdd8d2a1a5c5ee4d6f998642446b74d9f99a642446cf409ba20e4202028c3bd0a5e50cc83b820d0afe422c04d822d26e2185c17c94b509620144995556f807a4f2a680c23d048634029b3cd511a720d242a085a4a49f4d9c374509180aa0f1410687269b031504a5d4d519b0232f46a88d391a4e493c84883bf069250243d38d2d1a6644849038d3f2676350a848c349047a090c3bf86eb2636024490f802d0292424466f524f9aa252ec6a88d391b02349c131826f03f232844b4802f26de1bc4912956d1256493aab5c54909ca2de26a8c0a90b3e16746938d4704c609bc0fc956b1942098c2dc881f03e635444b4909f0de224ac2a786a30d4a2dfaab4c4e509d655a4652556d89ca13acab48cc2aad713942758d2d2ad301149e54d819a4e36042a0859d29770d2469c4d81814e3504a5d80890b9216e46c084fd067a01144fa8047194207cc8ce4d8184c609bc0fc8d41279600b40228d752ad2329491289a70776080ca998d80aad332946ba92291add559e3da83d4a7df1bc4409892b07de4fbc2a74c73897a0c6407e868d0b8610f2180c30101d2206a636d56718e6121c636556798f61a5463e555983fa3dfa409c03710260d32585c341067a0e5c24f841c8be72be4aac8b0a874b06fc0d785f3047a477c58983a50c5e2812a51c47329455596186868caac707f47c255618c52423a622d00b02a23c1a620c0ef095605bc38c87170f221d2421285b105652c0e01e8b0295bb2b7462084870906313a620cc45090a3102639cc7f090631ca9b0cf2702963dd2917c3bf245d31566a08fce96270e9c9b043a5874a0e7c0154b0383ea555a580c14f02963caa57dc39d074e15ba576c397074215ba1aec3b306b92ad61f2841c95630e741cb81d88ceb185c25683050ce90ace17e82b290af12b418293808f471e8c269485590aa215c0154aaf955e2ad45814aaf95da2abc28e8ab095db14842918b0095d32ba43508aec95eb1a8434b8b1295c31ce43ad4aab95562b82556cafb15ea148c556475b8eb63152aafc1a70b9555761cc84c2962b1a6c58a555b95f62bf434a8afea7cf01ac9f355598d422c32aabc1a5038951c61cb839f09352b9e1cd9470822712cc0894add95ba2b9c2408adeaaab0cf427e55538ce61452582cb0b160a2aca644c33d0aaa13f2643c603061a503a3adc75b18b52c1e6438a2295cb1a545c14aab9556148c5724ab5960e147c55a4c878a46231a5c2cb851912321aaa8c487090a26d20eecc5516ee147c62d41d983ba0762190c2f50641553e0a887acaa9b1e9c3b692f2aa9722ac25f554988c2132494955478b120862aa2c53f0751550e2398362aa1718dc750529ba0ee1cec04b845f253544e602a950b227133a62338ce8a35f00cc8d78960a29b174430541d983b200aa190c22520d6453419055418c4e1a22a71c3b508ce196498894e3093d54fe2d0945ca607104c981529387ea4a4aa9ec4cb252554ee2ce9252a4270ebc90950938112424a642c6590939106e1cd841a970b32145c2851d170d32162918521190954e602489d38066274aa3fc3b9222d1e16907878528fd51d62079474aa6f11cc8a754c382fa060c9e0516b805e45ac2514c93816a47ac649529fa53e530aa9ac80f08b94f0e8b89322a41708fc20781612786101c21e920aaa171db495f5073a35241cc976545988e65162a5ec15109920eeca5e550986c60e8c4d95507a752067c161849ea60f10348f350cf842a02825dacdbd029e4c1a322c1db2a0d190632085ad0c892ece11e829b04fd2c7e17e90ce86531ab44724325865209641924b198d66543258bcb1717662c642598bbc962f2ed458b84a9163d2ed625584ad176942e6a8590b92a1230e2a99c067280953e61d894f8aa6300fc1bd8061010d542e334950a98631a7461854dd808a5372a97c28d18ad50be01a942ea2770bcc89d457f879615faa6fc4f129bd53b615294eca26f02d489b54c1808a5302a75c5e129d5501e0c19406a8430584a1053b980ba4ee26d4c3491b51324e0af8c92a67f0f1c99f532d84024cb2993d3cb264d18ae1d1862aaa5b189c1d4552b87064442a94c6e924fd549e0249178a287010c09184132285))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84242863f0fc643949c45329a5d62d0c5f992f181d21b5e2ea86d6a5d71a842428be2a5bb03a438d52cd8a46280a28dc5850a360cfc951c3a91ace157c2d352098c0a079c13f50bb8b22079c2ca5079876613e42b54f7b87660d5a7bbc4e10a2e0d0c015415d82ba520a399c3ad0e653db67bf820d1f313d7e01f910a9753544c7dd4ba5974a2ea273ac4c30879380622a887d08b537fe30393f29b83133cab3915e9a47196c12982012695348601b931a9a3f0804a4d4d1988d618842504d0b8302067a009c253002647ca65cc3bf1139320663c8c7b0d4630b2508c40b1b69068e0d1814b13a628446418149006a32e43328dff1b6a102c6408dfa997337fc7018df9141237ec6e0840b08ce4b647008cb71c09284664189d3029600d44eb8f4722423d445088f6d197207f427586f10dda24ac3b0854f28560d32508c9d313ae052c0a48a111905341e1c0850d26b528463328db507de284489092b71ea132e67a3931b1ed9275e5e38cb91412052c4eb8f3c99732f1c4eb8c83029600d40a48cb922423d5c98d92d90cba0cc437486eb20ee1dfc3d38f4f00c2341c68583810e42059c0518e6f18e23d649b4928f26b6345e2c286c4997344847ab8f5b26361bac3bf87a71e9e481c7aa8cb78776133443ac87526352f1e4eb8c8313a6052c01a8f4d196e39b41df9329178d32de6a08bc693af05240a58c8313ae448479a4bc7a2423d0a4ebc0351901274e0d1814b015237da26dd0770a5e1cec004908a8347052c01a81490346136c4eb83ad178e029c65c8cb71cee198c736931b0dda1d844aa909d1ce239bc448837d081600344e992ea8af714142bd94a4978f1994a2683a3014e32e465b932c93af136c0d189d7029603040a48e73178e19946da83ef08163d4495b8a119a2e34540fd8a10978f345c68a8d41178e3d4226dc9d70296136c79c4a11876a19948ca92dc8cc74e9c33183ff0ca1136e0a58f330296068ca9580491422346426d8d0b1a4645e468dc66507de36d268cd4ef1a41136e0a4814b0346284426d8f3c9423012401a8a112635274e26e945a89b7199499683a328990e36303860506d90986332865d0b45068e0a8814b13ae3da40d180a71ce9068e0a5815113ae3da47a48035034601240f982611eea0ebca2e8f5f0f723ddc29b89b684c325544e98f5f1ea60eaca2e41a38092052c0a889d71ed23d2468c8d1b006a03040a481f31a3e3d4c6a8936103fa4c6c4d3909f0dd21bb41028209063a41dc37280710206041c08280c3033e09840b38097071a0e44366922b09b6068a68fc1510296275c7b48f49009228248bc8f75019216749048f769a074c6c83c908a990705440a58f3a93af052c4eb81511e752f1e1d88dc1081611a423592e293af052c5e3840b1b6a199431881491b8211ac2348467076200d44eb8c8303fa0d2469192e29907052c0a48bc71b82102c23584690762349c68192e293af48941dd89d71ef52f1e0a5803502922f1c2a0866523920d246408f55077648941da849f1a1607ec8ca927c990315041a491c90cca0ed46da849f07de4adc0fd927d19da0eec68f919498671dfc5e4c1fb263d2f1e0a58035079a01bc05583cd1a823d0c7ab81fd2176489c9128f591e9e0eec9ff8f54978b320464186a318652e9e2a9856107512e965e28ba70d2a2e925e2c69d0d322f125d4cbc917521a8c5e3524188ea4d0a91bd17b0ad921e601b8878a43b00cc68951f3840253a28d8c6470ca628128bdc64f0cc22812386c53703e600bc2ca8591040613fc4d3870d03f645ea883c0370cca21c4865c56710f307ec8d8471b85fa21e40b7871b0e99424617a925ca11b0eac1aa4f6b88ce469a6e1c473028124c61f789308f7707f43dd4db388c2123265dc4c926812db632c947b03f64adc5b68cba9b3f1da490e4d6f8516536a6b5c6190565359e1ec83a8926b027c49a4137826e1bda6aac3e72685354e132827303f243726a8c38301c935361bb80e4996b00dc65a4d478792083433685809a670ebc8464cf7975a06d45bb4cd780d6144485643cfa1960f3a65ac9b325452f9602492af0dea422a3dbc46122be18dc26592370f6d26de02789b700e919d624086970ce92f8e14a85cf26f52f5e1478c5697ab2dd44dd880a97a70a9440f4b97861a43ea3f0c4850fc2499a3f7d4eb13761b6a0ecc03f03b2398a3c9c471097d0c160768110822712cc182811327021e4c3f7478b851a1c143aa906f021103fe07f92cc821f03b408746dd8bb2092c39a86dd0f161f941fd85b10c7d2e561de924096db0fbc2728f6a8ef714bc1e5877a96cb1184264848c96c741e44114b1384de098c0fc93c480db1ecc2e4826f048209c4121851700da2c4c2c947b396c615041a48d271a7216742df8d4d0f664d740528d33228e32f23d9c7b303f62d8ca608d2d04de098c11e81f9038613942aa91bd029233fa5b1cd270f6607f46a34b5f830233425aec3791abd1f0e3e189608f674d9c05387b28f7b2db45c786990d461a9464047b9805e506204dc02f0136023a3d9cd2704de09b46a8821f26ce16e4131827117aa53543d987b91aa6370a3dcc7b31aa24d9c3dc8bd516ba4d743de94d504de09b410f8d330b72098c2828b5f172e2d8c2d08559103e2f8c2918be496c700f49e2907b0dee4484a5886eb1b664a0c67b47b39aa2) (ReplayFast.packedGroup 6 0xb0416b82d9032a142c0a1832f033a1aa424184850fee1b5c36f8615040e03a40778a8b08822a3a36fc6030f661a3434585830e221304055844110b2359a36bc6b7032a0b5c160814302a6014c11081330d521fdc24282fd033a0b6416886d71532303c0748287018e081c0b785ad270e1c6236bc15300a6065416b82c102860884197830d0d6e067416c82d10dae04cc354848509062a2c17e8c41151e10fc54346d782661aa43fb848505fa0a5407486df18821b5c60187ab17951fde26587f70feb274c76f47ab8c061ecc0e681d504fe30242198c5c8e9b014c0a986b705a20b0416b82d9044206542858143033a02a499b85ab0b0a157c24f8917003e003c06d874d0fea04cc35484850fee286c48d81d50f551fde26584c91ee11fd644a88990ff6186497547ab82661aa42428a2d0dbe20d23a6c30d17a616d42f3868d10b21304222888502661aa60d18ed88a3729449758b34872b29441ca8a6e89b3186438d43958c32081e099871a80a70c3435b82d105820b5c16c8221032a142c197819d063a13642c285890b06081c2da868d0d52014c3fb851a80a71ecc30185890e2217342c18585046e0a1c3a680ab1ace014c41e839510cd1d362c185890b0a08dc03780a929fe157c48b8053107a219c389c0e906030c0438181108e23476405046a98b0616242c2884b0a37359c48b855f29fd081e35b82d105820b5c16c8221032a142c26c85890b0a081c28d891707b216aa28dc195044208dc0ce82d905ae0b4418e87f71096014c41e8867050e1c441ca42078b0a1adc2ac855f122e2f4c10388670a3a21b226cc30d0d6e0b4416082d705b208840ca850b033a1a2c31384d90fee146a26cc30d0d6e1a2c31382d105820b5c16c8221032a142c26c884b0a35136635b830d05a20b5c16082d904420654285868b0b6a189c26c87130e221aa2389c8450a35136616882c105ae0b6411081950a16435c26c47118bb61754a768b108d530a1c18686b70d16185411083b723b9146e6b385a8876f0bec45b415385ae054c42f863f157a0b6457e830d0d6e0b4456385db033a29141608221032a142c11b83b70d16189c95143b7850e2a8c2c28af7072b0c048ee4153832a067416c82d705a2146c06080df02a629645978b59050e1aa20a9c19d05a20b5c28d80df07de030411082d905fa04cc1db8a95180e27ec07487130e221c643a5815302da05bc15983c908c218741ca4713850e250408643b7844204cc0ce82d105ae146c06f80c11ad61d2c3a688f50e26054c23d83b714d64e441448a7315250ede47a82210c321adc0ce82d105ae037c06082c105b2065428580e90e361294974872d125a245c1ec855f08260eda396c2872721146e110851b02660b0416b819502863b3c16b81950582050c0d1451b8a360b4416c8195033a29645978b59169a0a1c06386a9a7221cd4871810d01da2d3c21f8b488c7f1adc16882c105ae0b6411081950a1618fa28dc1fb0d6e0b4416082d705b208840ca850b02860674334831d07de127428d888d14b22cbc5ac80c9050e4e44397882721a22c9c31fd50d0c4e136228dc2370266146c5358a9501a2121c76c451b81923b647688edf19b6121c60386a9050e17843fa824b0e5a1cbc1188ad30459142e0a1830d0d6e067418e8027002a0e5c06d849f0a161a2c2da8b0b0a362084447886113fa26d406481332aa23b6228dc51b0c7d1e9609992dc8a370e5c24f8015004e036c0a187a50a36222231fc7f91d922134439885b050e2dd406789bb2721142e1cb849f002a009c06d8143046e16142c4850b0c7e1e9443487f91d92213442485fd03aa0bf4074828711622dd23d2c4831dd21e8e06880c9101118fe2858015004e036c31f889b107e1ff4444861916164bac2f388968c7f005401380db0a3621a442d8b0b0bce17c4437851d10c9146e1cb849f002a009c06d81331d9e146c9ce88368a37031c49f89290c322c2c97585e71275142e11b882113da223c497886113fa243c07485fd03aa0bf414380c709a341fc9c84221832a0b6416b82c1061a1adc168863f0f4608845f8895b16822b5c60d8959046a0a1c07480c727221cbc39a90e3021201bc26885c10c52189c26c8bcd0602306462e851b1ace07a4a0280aa89b31adc2c492a289a354343458bcd0b0a3064180c5fd060108863d1830d0d6e0b6416b82c105a207ec52088d10b9a16d42f385e50d1a543434584a50ae613440748221158a2fcc5f68be9090a03248ea8beb088a2f9a110c0e905ae0b0435b8ad9044113462f385e50b9a2cac59d8a9f16862cf459c8b23050e121406384d91016075439787350f56438c3d2850b021648a426848d18d6e2f4a110c28715a2304406388d10441290635b830d17a617342da85e70d1616145f78b3f182a0a1c5ea47a38582067431f8a7914ee0b445338a5305ae290416c8a7b0bb612143d18a7094e7179ca7647a3888a112c53a8a7301de12ac06891d48c7f0c3435b819d05b20b5c16082d10c7e1a3425287a315b229c23d1cad915a21e8c0748b368f470a5436b8bf317da173c35084850f46182a180c1d506012b4e0e783008c7f0b04168863f05120a54533463f85820b5c16c82d10c7e2fb45698b3b25e229da56cc201134518fe31f8ac515b21a846acd3890f9e23146ac463f8c2a4ca45338a7b0baa)) (q (ReplayFast.packedGroup 6 0x38a43d68ff88b63065c22b45af977e2f0c34d8bb68a3711141f644d9986a30b434d8c38865313e42a985630aaa139428583288977146c652432986520054007800d09e2154c2b085eb0aaa16c425d83a90cb643ec4b682730632433c41c803d06fa02aa25dc65b11c90ca60dd84f10aaa16bc36b86b10d5a0ca425d918486531b5c02084f90aa615842b1855509ca150495084d90ac216bc30f8603037613c42a985eb0aaa0ca236bc5af0c3e180c0dd84f10aa615842f585550d1a09b4194c329268516be02084f109f2154c2b085630bd6155427285410b5e1a1c33e953b0dae13661a484d91ae916be2a98561037613c42f585550b5e3184356824d04ca08722d7c603002a003c2df85ae8653187c36f832911ca1a4425dc4bb18c11b7e2d6865b0dae09cc1328517049a31822d6c00f001a0dbc1f391cc8b1b193c2a985630aaa06ec0f98b5b037e13c427c85610bd6139428d858d05b62dac11285ad16c20c5c36b458d802a003c2c68b6b17a62e2436f8b8d061a1b5e36b92548dbf1a6c5be46d7802a003c2d8c6030b5f55841d4458d96b60c7411282e516c20c3c2d6868b0b1a495423790da8b5b2e3434f8b7c8a3701bc131826f03f25184285c0411a5a136666f8871237634fa268c6070c46355225dc2730cfe1452244c06103d2145a214c1fd0e4e083400090a0884b23343ca84cf0c6e12248ab43fd89521f9c861938104be4b1a1dbc0cf0e590e562f284fc864b247435189188643173c92e860b04be260a17fc08b00ba4f320c2c47303090bee063824b0e6a2314871875520de0432110c0e905ee206a087c3df021e0bfc1fe4207850e031c2ed88c083af1aec5e941718442319c0eb8bff02e21f5c14e8c2518a21a9c1478206844308845bd8c51184a319c0eb8bff02e21f5c14e86a7051e0c8c19282f30452304c1628bae844331446128a8918ce075c5ff81710fae0a7411e86a7051e0a6c191952f05ea2d2c5ec864508b505c66128c510d4e08845bd8171175e148c62c828f0c1616b42e7852118ca31a462f82c918de304c1908bd88443309414786a70372453462c41d798ce30940eb8c50840f315c0c88b4a83af1754353828f27121f3c462905883a703b43f74171837a148c62c40eb81de12ac3538bd7051e1d5c872879101d505be2f294ec82a7102c24e4135870e398a084d2d5012103ae21285af0c15032e35b82d105ae06740ca8153172e12ec25280cb018203ac0848aa1147249d454e410985ae1adc0a98b9709760c34314868b0b0a03ac36b819d05a2032c06f80c12a1a1294110823705b20bf40848a4b147e28f45238a430ff6075407784d08213042430c8135157205bc14a8291159a2aa422588aa82df03a41db88b2826b1864396872f076e49d455d4109959e49d457940eb8d6e067416882d70196037c0608153172e129416c84bb032a0884075810905fa04cc074820702de16c430c871912821e44212810d050e300a084c6b7172e129425d82d102122cd493a8b5282130c3435b8b970c521a2c2c2950d094a0b4430c810902e2146c1ec8b32821318645cb84a5097608dc14381090e5a0bec397813516aa2d3c2fe81d501da206a09acb97094a12ec93a92eb07b22d42075c6b7033a0b4416b80cb01be03040a986292a1a2e5c25284bb032a088416c81d301d6293c52e82fb03ae04d49c841d785120a1452d887d149903ae11086b7033a054c5cb84bb01d60f6c09982fd1502310454140eb861a1adc0ce819502a62e5c25d86290d16161406587b30c060cbca8686df05ae0b4496180ab01b6447c9dc802504fe07ac56c88aa81971ecc301830d065e054c35b8b97097618a434585850c7e0654a8684a505ae0b641cc908308e608840ce82d103f6142c3a6806f019603ac0e981d714b2297424286a916021a8452d83951e363c44a918a55070e3c121cac0d114ae112c52a41d782661aa40eb8a8d090a2a3a0ebc13305fa03bc103861918822a520e9ca6914a203bc1ca40eb81d605c40d181d302662c8459a82fb02164e5438141d38d523b7c2678ed682e32cbc603813301d21362075c0c701d6042417d80c724ea2d4c3968135a72a1cba084d275164903ae14380c705fa04cc074816f24c60422065c30d0d6e054c314868b0b0a54345cb84a5097606541108237033a0b6416b82d10dae03ac55c8a3d15362b0c4238abf15760a1c07482fd0c321c6c93a9271026a032c38187152186206c0b8842903a6075c654907a81d70c3435b81530c521a2c2c281950442067416c82d705a203ac5528ac91612291c1438619076e1fda075c22105f60b5c35b8153172e12ec18686290d16161436b8195046e067416c82d103aa03ac3898a4b148603bc3fd86cf0e922c7a3fdc6b7033a0b5c1688a3f02a62e5c25d82850ff628ea389c3010e260a4455487fb95b238023fbc70324e10c060748287060103ae5508a39153a03b4075474d8a160cbc0a986b70c520654a8686df01551b5e2fe85ff15dd18fe8e583748a171adc0a98b97097606741ed845b08aa0f662f38bd282a7054c86b863e82a71adc18682d105820b5c16c8221032a142c0298153065e06743a686df01560f643fb944d0f561b5c44088990ff6031c2428ee88fef54b462947ab803e003c06d46df861a180c3d987108daf014c11081330e9a054c18686b705a2) (q (ReplayFast.packedGroup 6 0x1fdc01b833f100a210675a9037107f07cc5f24805867e02a43cc87f5014e1fdc1a18513133a14147e247f79f1a201441f8037067e26344208995108a1b8c3fb4845806e0e7c1cb86eb22664c6c93f848320a120fe01b83a1067e0f6c420883f0dc61b84375931b206a26cc765484194123942402cf8d100a1b8c70b883f806e0cfc3fbc1f30fed201601b86eb0ebe4b6c1a581fb09ca34ca3fbd2af21023ad23fac33d1f351e661f78015004e1e649fe8f8d073e058ca2687f50cca0d0c1a087f70ca24aec6e347f7873e058ca2687f5297233ec4e992348feb0d0c19e83411b1e3644328479981520cf419f87f51ffe38bc808879902be3c3494186ed0dca440c7c647998fea0cf4808879906821fdc20e85f50bce21346ac886e8f330cf46c88d8f07420e5c0a48151029e3c343cc8f5a8feb0fbc1cf8027067e53840a487f5205a4c8c3ae90770fee2c047bc8141014e059c9078ec28fef005401388048feb052400a802702a2053c3fb87f5100b048c3fec25301b51fde1f7839f004e0cfc0a080a702ce1f1c78c8e69241e201499147c782464eaa3ccc4151e9628123cad097091d1e462f584fc8e3714144344719811211c4aa2470d82f249ca2d6c163076a193424f458d8082094c100815f0f8d154e9bb85708a1700cc8dc40bd848602f49a144d182e64eba25dc3f52a4d0f060ce8456865307cc4fc42858cb613942aa85630aa613e41e0850b008200f400a800f0ac246f41d48285065205440a78c9b0fee3782194c665008200f46578ded0fee320a142c6650ac20054007828509ca15542b1855309f20f0428583a9237a0ca4020858d097613446b187f689a3274c77c44bb801e154c00a8561075213948de85550ac613e4285804102a2053c25d87f71da112ee0a88ce487830a1419483c10cca010401e8015005a003c27c85530ac218c41d484d108be35f465387910b1a12ea268c015001e13e42a985610ac6155427283a909a2142c3fb44d1850a15840078553002a0ea422f832907821994020803d005a13e4318874109a2389c3a48e2889a313e402086650e82158400a800f0aa60ea422f828506520f0401686310b1a3f2c25dc48d09963f321e0c665008200f40dd8015001e13e42a985610ac6155427283a908e60f043a084d109761c62268c6050c0250040c68b048783003c2a980150ac20ea42398041007a00b400684f90ac61554272850b069646f438d87990e3213443ae89d306ea1da464d8ceb294a33e2194c2850cca0ca4020803d005a13e42a985610aaa13941e08fb923763bc21e0cf0d202238bc0a8808d0dd251743b487551ffe529480d42858cca010401684f90c620a1438683c1201216b480843c1850a13e43328041005a18c43ca90032002132c1e04795850a13e46c086650f2a1dfc2bb8ccf20151e562b084f90082199401e8015001e154c3758795107e1ff46be8e2722320ea43fb8740907f311441ed1191c511ff63328041002a003c27c85530ac218c475087410f220ea43fbc64f248115de1dd85768e1b1394016866506961d9c3798285007a0ca402085610aaa1ff438687f7250620d679184cb1e391c361a587610f021c348dd8ccf26763cba386ce470ec21e0441a83d30e1a4d2241acf8d099a3f9a405cf2b099a3c92142c4f9007a0a146c0838b001a10c438d83748ffb13946c08041237a1ff40a88ee709ca00b41a587610f0201043838ccf26763bbc3cc8f2e8ffb13940168665007a240c3fbce39207e16347ef474199061d0478247919afa054467343c1a0023c0c1e090028eab42ec41c85908d6303bc3f745ada02e1e4478643c188c2054424642858a820a141a487550b5a1e641e08665008200f427c85550fee0f3435887fb8992312a358cc450d6116b600785530ac2155497e92b50b591fde2a083490f32010401684e506961d843c0933b0f4e46ec7898cf30b591e6619485530aaa1c6c2c84755850a0f04020802d001a13e42aa863109ca1d543cc87f706961d843c0933b23761e9c79693151e2d1fde785954f02a23ff45b2931520291e669238707249a312c3bf84c90dd64a0c78393151e011e460a88b648eab0a141e08041007a00b427c84e50eaa1c1c9268de726a21dfa3aace2d237637ca1e0c2850cca010401e81bb005a003427c855509ca0f043aa93150f22389c3838e448f234d245bb81f31a263f2a3aac4e51a7a4d643aa879120561c1c7fb479198b61414794900f264a0f4a3aace31277639121e0c541050a0d2419484f10aa615542c886050b5a42ec28b42858652154c2aa87550b221d541428665007a00b427c85610aaa139427f860507ba369c8008e390e360d2c81c875d0ed216b480e83c1263916b600785530ac216b497e862326851d561428665007a00b427c85610aaa1d54a2e8fa88eab13943aa83dd20011d561ee8e39207a1d5480e4285850a15842aa83dd00823b9a3aad4ad06950a163328041002a003c27c85530ac217ac142841d07c60ea23a6c50522d51c9e3cc8151091d0fde9448ed2850b0ca40df81bb0ac617ac2aa8c4b18860fdc241872717f62eb45bb8c6518420a14114869f05f2210482c474989961232393c1d708ba0664571471b8c0a1c6600a800f0aa615841d486210e2b11bc9a1471388e24d0a381c4cd18951b7e21693428daf180422946b1a006) (ReplayFast.packedGroup 6 0xb8416e89850a8a23624fdc973068600a400a833f038e1ce428e897690ef20140b78343067a1e440b7833d073e0e5c1a190b7093120163288053067a00a400a880510ee261417082e3039228c44be48778f0a05bc19e88771f2e18dc4fd805321aa16ac4aa89630712389a43bc05312f9201643b880493f70cf419f8ffb0c6e3fda43bc78502de0cf47cb86371f252016328816f0f0a0cf4014801510ee27ec17082e3039217ac51888050ccd27ee43b89fb0f0921de43b8a47944e05bc4d189a890ef19440b782e105c600a400a85e30392214e1a195548ca3014c0b7878510a61944523886f10c21a9434f887310ee178c30f8666948f014c4298a470f09194602988530f0a19444378a478d4e2182328ca4506860d04300886b0f661942522c39f072e127a521c69b144529061cf85e7161528fe3c28015004e036c071844f101128f601480151ee50c26184946494730c2410b48e381d21fba451c8a30a46238a4c1c343067e260a421c84112291ff65838a0680a71e141cf8397067a0054013819b032a06740a087fd05a20b6406d849f0e820e7c435886110e6014c34b88768ffb05bc19e87fd1472210c51dd5591f2d28e6013839f02820cf451c87408ffb005401387fc94730e5c00a839f06860cf4014849b093e42dc16a81c891df23bc51c8a010d2a27f251cc69b0d4228da3d2c88f10c2254c3d28820945b03a41034a298bda107250dc343067e161c8304889911228dc34f89fc864b0c944fdca2f0d4e27f24ebc3a1072e08042b6479588c61e524e9c319043921067b68e7e8b5b0d246ba44978d4225ba192c6a3108107ae0ca80a082df07ac24b816f064a15742aa85ad11a30d0c0148015067e286439c81c48b5b125c19287b303d6234429185ad0c0645ea4c1c5850a2516b63d9878512b21a6c2d689ec92b30d0c19f8a1f0e72234a3fbc343067e1fdc4bb48d18aaa1ecc50185ad8c0a45ea192c16f092e07ac3c28343067e25644c185130b0a0c942d68523141e1a5450945ad91de1e12192c33f068607ac24b816f12b2260c28985870ab2145c2ce858503da1e1419e88d113a60c942d68ba493a70cf419f838b04f20e7c1cb8341025606540cd84c3093e10f422b85f10b1a10724c1c9830f0925660b7849703d61e144ac89839432287435089ec92b30d0c19f851306860cfc39c85851196233c34a88d282df0d0c0148015067e203c0b787391056071a44ac98513121a5c4b748898d4a1a64500416f892e00a400a816f0aba15544bc81c482df07ac3c28a1d02de287c34b89ec82df07ac50e849707420e5c444897702de032c2b748898f0a1a944f644978f0a22240f58343067e285428b826f04ce21b48bd880883d707ac44a8959130607ac444889512b221f42a0833d140e25f415089a113a645ec1378349092e35d24e9c3a1072e06d42b6488987424acc444487d90fa288a4acc86d054a25f244ac1eb0f0a225440789592466231c50385631377289c4cec6a513e5231e28f88c6912b07ac44a49838a3a288a44ac89514452566154886c912b1e1435389f29063180c30f8a0483d707ac418820115da25e444a885987b6239a425c9810a3a25ca418c1eb00520054418851f0a42515450548318052005445f851d28aa232a268c029002a07120f5c559106222642aa878509a207ac2d4410f819e043a268c3db09a2233c46586a11175134629089a483d713dc2ac84ff1062226443285550f661e1419e80290682007442c936503d6180c9a184d110960c942d6c2231efd13461a0834321b648cc3c2839f067a321c0ce84d1033616342d68b0b0e823e4c4398ae91237120443048599062156491988990aaa1e142c48859057e246a42cc84b0a4228bc42c8a3292370cf4011801d004e34bc1d248318aaa15643c293771156167427b81b91236239c1a1834121b620c4496c19b05d9246e3c288e711a123be5178a330d2e27da473c33d067e02141c548d1934a26a434a89ac91830cf419f8d730a0a3632192c325120122de19e833f1fa214147e3484b9096233a455c33d067e3e3c2828f98913300a400a8570912b266428e89a4911b25e44634889867e0d0c289833d1ae636342828a14910b4ddc0e048819446285443ec521118d21b61d08397049a207c2f2856690cf098c2dc881e90cb23bc47385211145216634c8980909722bc35188ca908b28745178521119d210635289f69063258c4d286a3135120264f98a270d42288a402c61f14561a745114803805e20c23fbc739115d1fd6302827704f6180c514479993f245ac28f91bc8f0b201442280270fea21043fb88470292005442483ef01ba02543cc80ab100633ec67e839706861e1476f866316011e161cf8397004e05048f081671e5e1e1491e84c91015200e0a48f8d073e009c4eb80d1019205144048815057e0b140428811100608a44004849878a00dc6764847878a445a422c841012a1e6486247f790820cfc3cc9025077e36946d18f8d0fea00dc9128d130fee07ec272917b15d921064028e8d067e3e9c3fa80a32662385a402c7991f611fde50490348f333e3405387f50f3202a419f80370fee20141ed884510823e341d083970f72372c6e4912b03e6415c04d81fb246d201605487990fea029c3fb8f8d067e2014422ce371bbe451c729480581521e643fa80a71f1a)))) (q (q (ReplayFast.packedGroup 6 0x280a44dc8af119e232c42a828f0a3a182c45f87cf100a231482c88a89133247450d8a1c912b129425684a91136215c4f0488d9196147445f488987420e5c2b381bd0ad9221601b91e8848f1754123487787420054011801d004e0cfc85d8f770b2121be30086030d8521b65118a150a3a281a435cf83041a3a0a144c2692611091e144824727111b76065869313ee271449d848105061b7242bc341067e03f421e485586860cf42e685cf0bae13f45054295852a182a3cfc295051a2602269c0cb0d2625bc4b3848107fa1e7c269484f909e25ac4ee913b129d213e1828811101a44ec41948278c3241aa404c32506820cfc07e93b508790c9619280cb130916ce06585b3146d12ae25589e48f4b0e8c8ff47a3862e551a1fec69707f91cbe1c393028e5b0ebca9f419388ce064a321c037069518ae34b885689430eb487f41d78bc6075a1c2c3851ebd0ede18693f4819718c40654351847a507a16bd44326d10976033933c840f00d44f541d3873618aa0c9c3ad130d05be2f8835082670d0c19f8738819704cc40783250266032c0b7845112c505be491881102de259c4b1844503a625aa0b7c44b12c5032e0998015004e05bc0c982d705a2128416b81331482009c16082070b6600a400a801d04ba150439680cb109a213c42d85db0c32120432188550fc6114447a83b70ff1032e242872f019626b2397c45105ba3ba2396c5b30196280212ec651054a0d0c0148015067e071c39c85ab0b4602a40fc81db01964d92103c39f072e06660b1849e8327066c0998193101e0bb20c9c2bf110905be099819302660e7c1cb82d705a2127c51f8a41054a014c5e9886d0bca21ac0b78a072aa213ac7934193901e2212099c78502661a84192896f0f0a04cc350839f004e064c0a488ef10120c340ca819d111e0504410819912a608dc30c82fd1ad61e943a584a525ca4ba462e858913da0754487419383362182099c3251302064c169886f004e0e7c15f814512b60e5c0ca89f7093e225c242813304a61aa20c9c325130224ec0c9820710661cb4063819b10dd081e192819d13010666186825c83270c944c085b314660c341cf80270e5e209c10388330326066444b814110de35ac12e895a840f16cc519833f040e03a4076889718e62772103c325130224ec0cd820710dd16ce3c286690b6623ba1d2c2bf07491e2646786db8a46283a2d9c7850b66289c34b89f28b6716cc36d8451089620dc22289fd101e27244f0893f095203b4067828713361e2236dc9a90b6719443c2869713d2185c3c286970bf6014c2eb86db08a2112c4108445101e26d44e885b3125d1b6e3c28697132916ce1ef823509ce16cca7543258f0a0c7436d866906491b6e44687a30db6194451346db8f0a26ec3d18a37130628742fe880f127e08d414189a90896272443b88e9088a11442da89e1106e2c64076891d0db60bd40ea88b090ef283c28f88ce8f471e14352888d0f4622244dd950d0b6a23a443b47a3911a1e8c3c286a506860cfc444890f18e60bd44e885ff112a203c4748739125e179c4f68235050626d40ea899508a220840769172912b1e144dd887711111e8e44687850d4a22244dd890f111e1e8c43bc87713d2194624b865090ef22ec4c1851f13d91e8e17a87850d4a0d0c19f880f11d21ce449785e713da08d414189b50bfa07544ca8451104249a4074907e8ca34ddc44c44978ab20e5216ec7a31252031c40c416f9382034449b40538f0a014c16e816f064b222444a416f892e0b74192805302de1e1401480150a8a44d41ca81c68a8b23644be44a1a732038a16ec2dd064a178c24dc86710610b7619282dd029205bc1cf8397067a005401384970936113c25080e30a8a0b740a48015092e009c192849b089e038c49f89c901a2250a24dc49b05ba052424b8015004e036c522816f067a15167cb87850c6e0cf44ce8f0489370b740a48497002a009c06d8837127e031c4a14497901e0c963c28497064a125c16e854509361e122a2c49713f6194443b8545047a17bc4184651911a125e02987851302125c029898113f6194441885eb12e6148c28e87f690ef0b740a48015004e21dc51849fb80a61e143dfc9fb0f7d125e24b898490ef014c3c2823d0bde20c443b823d0bde20c44fd4a3181c6103c16e8149002a009c07185ed00a605bc3c286670c3e27ec43bc87712dd19463d9897c8a8b1e141a1833d06821a9c34e85450bda10744fd89f30c06187c3d982a68a8b0b7432889430a8a267616e8149073e009c4ce814523c2229a4cec33d1f26053479a4943867a3b8a328c2dd029251c22a2c9cd01a2250a24dc149073e0e5c19e8015004e27ec4fb86030c3e28c43d98a050bda17bc24d80e3138a24ec24180d11e090b760b7833d0f0a151416e834309fa17ac52642dd85ba00a400a81c90ca20b8c2a28a4e911b0c943c2480586860cf467a42dd8f0a151432882dd05c20c922a2c16f005200542a29455072b0d0c19e83948a8b1e142a282dd03da22344ce8a468a8b20141cf8397226a1512442c029002a22140e44a4f8f0a293619282dc949727cc518c6a7144527ee4fd8a010d3a27da4fdc6a70d3e28ca46cca2b0d3e27ca43bc69b13110b76328802910ee00549e9805312e620140b7839f072e0cf47cb82dd03920b8c4fd89810a8b23a42f3849885bb) (ReplayFast.packedGroup 6 0x1fac90080fd0b9e20443e787770c7903f603680cb064a1a4c4fb89c51302232c22382f71add039e07e80eb067a0cfc1ed838b010601bc03680cb064a126c206869306821694402818d0d8a115c4bf8983087a08d417b80e714da1f442e987ef13891f4603680cb064a1a4c3e847e38f660d04494934281fb03ac19e833f07b60e2c041849b081a01b4065832501fa1b1224dc0eb00da032c192840d073e0e5c24c84e507420054013833f0c0218344298451088a126c3f187b30ba2166c50284bf0ea2271c06e85b31e9600dc8de8d1327151f8e03680cb064a1834320c9d710a5126e075806d01960c94306885307b6275a206c33d068642dc03680cb064a1034a8b85a12871103619e8343216e15042f8806d01960c943498029002a0d0419f80eb089a239c1c5844b087e01bc36286cb0936180c4c190db0ab228140e08615081a036420e847b0fd619044068be312b5190603680cb064a1a4c32087e312821fe2408c06d01960c9434985cf052a182c14788108ff3213c3cf8833227620423f5c06d1089103603682eb0197212c065806d081a28bc3dfc44b01d5103603680cb01d61e341ed88e7119e103436d83db11ce0d0c19e8029068242dc2ac85f1261e1072206c0cb073e01b41cb849f05a603ac3c683db11ce233c1a1833d081a148c50784fd0ab248ca3c6c06d144d1e1642d82dd0ff2033c42646af88ae061c42b4651906215122f5c1db0b2516ce2d989c910e6120c4fe45b3aaa2246c42d40cb80da0e7c1cb8015004e06740cd849901ba0cc406589c9106e21cc4fe80c909063ba2180c3310b6509c630083a1073e08f42f48a05057e18ba036c30104e203ac1ed806d076e15161a1833f10da1ce43fe43b786860cf43c8430183ae0c041db87850a8a09c4255c3db01d50ede300806d04e20d0c1a086b90c960e5c1ee833d002a0e24589406d89560c042f587850956180c13880eb07b6247418683b722f6005419f826f014e02a410b806c8bd712ac3018271072e1abc35688b123620f741c48015004e0074011833f1eee098c0fc8880895709c41cb80150956168432383dd116219444458389121617ac9e5465184e212ac2d088b1072e0f7445f878d2362098c328478d917e0e5c1ee826b0ca3220404281f8895709c43c284ab01d60f6c3f544ab8f0a09c407583db0f1909c60148015110621fc13887850f7e151489a865128a909c643f888301d6236c2559443056609c42a0865923620d246d3844b282a08e46774271910621fc46d84ab01d60acc04285e304e200a400a885327a5236e1388883073e236c0c684c291b703ac46d8d41110600541a08023003a009c19f88dd11de10f413a82791eee169410b9364915f22bc291851f143123be1388883031a12a246ec0eb11b620546a080eb11ce09c40148015038a22a60a481fb11521b4c82048a9867e00dca3f94411d5d21fe0cd82708f1b075c2a2427181d609c4a38844b04e203ac441839f072e1e348d387848f1b1a4c3f58665134509c644180eb04e21e143c6819d08a21efa3c6c0eb067a0cfc1c580eb110609c43c688a9033e1e140148015010a075c3f5892f10fe0712454c785073e0cf4013833f032a15143df87b3103e222c222838b04d2099431284bf014605140c5478d84e2220c3c285e30fd619842d5427181d6239c51e88a90d7a03ac46d82b30106067c6a087b3073e0d0c1a0802704e2192c13b87af03160514164878d1251236e4738029002a2482454c65b01d653f40428883117e0cf41a18341110218042f184fd140e13ac6d4864a913f148c509488f930208a446542b3867a0cfc1c5424b84964e7c15945eb8bd60d0c19e865b09f9222e30085e31409221e49188a9044e23ea07ec341067e115c0cf80fd030e10f2441c6030c3e03ac4738301093628f4502487f8aba16aa24dc01500460074013833f04de1ecc7bb88808603178c356849a85ef0bdc17a887e846b2044491890112ee220c11a830090f70e7c33c84be822723dc47988dd10f6044c46d4831900a48ca1d2c8b512ce089c484427d8046007401383a5246509c61a1834104e209f432548158bd624ba3f8c20d006e46b23f5c8f5145512ae48e86c90f0912a62548a010956227a254c7eb111e12a444547eb895a12cc4e847d78e72285234dc3310d950c7e112831f20b518ae0ed93b68ba31ecc31540eb93421ecc34d80eb0ba218ae35988ef0649174634d89a101d626544d289630d4e1e1435789a9215642444438935120903ae3d98963132a0d0c19e89ad0d3e0be43c2862b134a1b1414780eb102a11742f683230eae37fc87291b1052a174427e899881d726544d687d7131a110c4c880eb0322221a3ebc28f0d3e4b9c3eb829d24c918ae34f87850d7226a431587f1053a1fac3bb861720da2634933828d089e2052315cc9f0c561294254888710ae264234dc93f0d3606744d087b3106217b42f1845c8d3724fc4ca89ad13421af43c2869b03ae269249fc9a910970cc406547f79302212c4b985230fed24be1a18c8892531804a4c45d3a712182c2e98928923b292c4be490f92d612a44c4478d867a00541a080270f1a107247aca4313e523be2f1883091b30d0c1a088810ffa181445f85eb21e122fe1a1833f10ee144a45dca2b0af22852458c27b04de46c23f7c93b0fde20ca457ca0b0a42)) (q (ReplayFast.packedGroup 6 0x9bc50284ab0932066c2d984d71e0a067416e40cf8782073c4c18111102a0c04067424785ba16cc78240cf867a0f0407581cf02220d0c85b83fb037a205413e83db10b201b419f838b00a6144c1b280830ae6260c50d869304b2221c1d29389048e1f3406787e7106e097c403411186820f043d981cf0c0a01b402983430c9609f41e080eb07b6216419e833f07160d940888293088e2262149c25904fa0f0407583db10b201b419e833f039e0e2c02983430a260d942b9898314361a4c42a82930fda4394305828f0fed0a4e03680530d26097c48f890105f249aa12fc06d00a61a4c1fe861724dd096613e83c101d60f6c42c833d067e073c1c5836514360aca088c0eb067a0cfc1e083db039e0e2c041806f00da014c1a185130ae6260c50d88590d2604444658a2f106628cc48c82910c2e49bc3f6894124e2065444b4111878203ac42c878901d60cf419f83c107b60e2c041806d00a6216434985cf0222182c14a8293100104461e081cf143603ac19f827d07b60cf41c583430a26020c03785731306044444f895882231f5487187cd0fce01b402986930c2e49ac937825904be044440343fb8782073c00a8027003a03ac011833f1eee09f442c848507f6228c468448581d6216400a81fb07f6555a1b2c06d067a0cfc7e38fc907720f4c3be876909460c2e0518e8e839f01b419e83c101d60f6c13e833f0936073c7e38fc906070ee418541cf84fa28642548a1d0b9e0f0424d80eb10b2230c14985f900da0cf41ed80530d260e7c1cb833f0a420c7435b89ed143e066c434849f090a3fdc8008d7907720f4c3c1877d12ba1da411683650c16073c18180572421148613e84a9078203ac42c88c307b625dc11389130a4216242d2452180da1b1402944a9878209f450c80eb10b2230c40a92cc893703ac42c8029002a07ec1fd81c487830f04328827d06860cfc3eb43c186820cfc24d88bf00da014c1a185130cfa0054013801d00463ddc13c843d04de0cf4099854511b242dc1e086ca893721b4190c1b511010c2e3d3916d244d09f613e806d067a12a47cb427d861609f427f80eb064221642ac886486430c2c24d832089af03ac00a802709a7038c22680da89570e841cb85ed0be2159a16ec2dd0f0912a6254830b01d6205403680530a820cf41a190b7100a0cfc1ed838b010612ac42c86931136148451789811276271441980cf0db912ae03680530d6e0c02254c30b04fa23ac24dc1b510f9111e46782271309103601789b687fb234c1138988864b03ac1ed806d067a0cfc7fe8f0b200e068c986427d84fa0c2e27f80eb10da22bc42c888c84fb07ec0368053072e0c940f6830b07fa103496788b7111e0e841cb81fb0ada01b402986b7259e230413e440d864a07b440a887c87fb148419243fb81d6216441843b780da196c029432583f603ac03680530d260cf419f830b06421ecc1ed8859102a166c1c588cf1196230404185cf10020a543e787770a8201b4029869306824d0c30a863c864301b402983a1072e196c2b6430b83f613fc075806d00a60e841db883110b2021436582a103f2076c2c988aa85ef183450242cb908241ea159c8cb1232089c4c0423792ba08ba0e6c6070dad039e45d891481bb4eb42a740cb80da014c33b887680db039c036808501d501b607580e701ba01b406583250d960acc225844506160d0c36383410c1a436c1e684510d260c844e08481105e0bdc146890b09ae07344ec82cb12ae1ea42ff80ed046e1d0a190c0dd0f190c2e06e89f285ef0374065897c85970d0c1a082f905e628ac86d8956846b1db41b240e780da032c19280dd10de039c1a1833f0d961b1c30681130a2e144c13786771409044e50388c71429037611a87bf0642032c11a85d10c021ecc073806d064a1a4c3068a050c2a044c16580dd139a26e445a89c912ce216c2eb828b0fc1037606582f702260b2c0138103002a03740368325046a16cc3d9860101d618345028615073e174422284bf072e126434983fb0bb20c2c4b589e510ba0a343f043fb946e21cc44a80c91e490c2e16587b3046a180403680cb064a12ac075833d067e18345028615071601bc22282f70ba21a4c1858989121e134a185c28d060a0c2c38242cb80da032c1928235022616cc19e833f095603ac1c5806f088a0bdc349896f136a27f44e888610bb20f7c06483fb11be1e2a089c06d046a032c19285d1073e0e5c1d087b30c021834502862f01ce044c165856e82270cf419f806d095603ac1c58235088a032c192839f0ba212fc0c684a901461a4c5d488a902250c8642c80ea85ef01b40658325046a1744073869301d61144222844b106e208441d8825103a20642ec848107fa185c3ee84eb0c7508d6073833d067e03ac1ed88e70716020c17b80cb01ce1fdc07583db11ce032c03683250d8a260c065879f01d60cf419f838b00de08d419080e708190c8603680cb064a1a4c190423581ce01b411a440d915e232a17bc833104a148c4004235919e1b6c51740fd806648ba073c06d01960c9419e8341067e1034075849b01fa1ecc1ed80e70716020c49486c50cfa19e49a185a481fb126c03680cb0d960c92073c0eb067a0cfc1ed838b0106239c03680cb064a126c20680e70a82166c2ac87e326b2219430a806d01960c943498341067e1b1422b86af087a) (q (ReplayFast.packedGroup 6 0xbc2e643698dd2015483b87690132483c10181670b260da488d44258dd24a0a089c4cf07aa1dfc6e0842509ca044a2e7c1511bdd17360fe9224893713347e640c389363afa005c0c3001516ce37091f08a9714f4153454598aa3a6229fd1c91c5114d67828e27006253347e545218146395a14ac2952675144e29b84a90ade0cfc170866108de557c0e442c780aa0b1a284c407283912162428f4c8a0f500c90a45019ba2350470c44d788e20cfa268c201236d12ae0199356895311c429f833e8937350480644998716115224bc65f260d121605a8dc31fd9114610b8596888f3e5c211cd411d110d862fe85ff06c1108695a87ae87fb004490d43fb86fe0fe695983dfa11e0cfa1e0c3870cfa2894aae847108de47421dbc939243d0bfea928090802b005417f43a9802a1c621d3c015174d0e9600a8d1883b300540ec41e5802a079207fc01501fd03c600a80f087430054849439f802a470a1a8c01506a10e5e00a94e4872b00548ef4385802a27d21bfc0150c410db600a925083c300540f04365802a42221a1c015122d0d0600a9062867f00541d441b3802a06ca015c01500550cf62a587b517290c961c380e484b300542b7862104b10c86234846b268649f2180c66506010c1601d946c86030c040fd952286034c7ca6442f9a9f646f217bc0bb26850bce29b87a713661df216ec4e10b310b1e40b918e858b083492c42b38e9e14d214ac7c90ef90a4e33e875485170e9c1cd864884fb11740e5845a84e3069c0e4425f8dd61dfc9264259838a070c0d385f50b95091e0aa86d8846b077c41c422182d20f240a791c483c7022c23b9054839f0f9c1f491cd2aa5072e2f890e0838f0dfc9ae8b79070a4dfc2219530826700cc1a6411387de4cd2088cd411d2d03ae00a81e303d200aa073c01521f654b434640cf851a088445940cb877208d43d340938bca104499a406da54a20e46304053806a068c049402987de4232013c3ab2191008e68b86ca803b0eac1bb836f27d20db200ac33f002a00a419e8397073e0e84036805301d6033c300801d0b9a008c3d988590d721acc502862f089612640658395092e166c3b781330381008e00e85cd004615044298027140d032e00e80cb141e17744e440cb803a17642eb89b88047033c036805301ce008c35688768047039c00e85cd019e180403683a1072e0cf401185671b0a032c50240e7819e1804036805307420e5c19e80e72032362c8d880230acd039e0e380cf00da014c3568343067e144c0738111004603ac1c492d70225071e011801d019e03ac03683a1072e0d0c19e833f0ace3fec22585130a0a28742ec89bc8047008c00e85cd0c81044600e85cd019e1804075806d00a60cf42d68a05004e281c42986470896289c2ec89c0804f007406780eb0bba112c4e0401d819e01b4029801d004e1aec35c897c804f033c075806d00a604440e386b5089609c40cd8026838f00744c281c7019e1804075806d00a60e7c1cb8343067a0d0419f844b0c1a111424c896712de1b1c4b583df0902436c2ff83f91fee35ec6bc89470f0e281430c87c50196140c2898976838f033c075806d00a60e7c1cb833d0d7e1acc4b789850896111424c8967121e12fc240900a8223033c22880ea803b033c075801d05160a34088885908a220ba088c0cf01d61144400401d819e03ac0368053067a007435686b9004622fc43b81c70222362a0e3c01d00da014c067860106860d0432541118226039c04292d68047033c2f183b710a50076067860101d601b402983a1073e0e5c1a1833d067e007411e85e9140a008c359862f089612640888f970b36144c099c253058e0ae42d983250e821c6c7fb4111819e03ac42c8541072a0b14268410f87b61692011c01d047a033c30085e9140a185418e80eb00da014c1a18341088a1b1c43d80cb21b603ac067844b088a008c2ff8343067e144c1cf8397093201b419e810f201e3ff46c490150b6610842118149022213248038389014e38b475383291fa104464f689530a12140c0e5410f81d6033c2258445004617fc1a1833f0a260e7c1cb849908a201b419e8a150a0a14042838d6d1ff23fdc2d98149021e254c41089b505e603b49ea410f81d601b419e833f09923fd41c480a71c463a7419488b680470d0c19f8513073e0e5c24c806d067a27844d889d113aa12047fb8505201d007600e8111019e03ac22289d8803b008c067806d00a60cf419f80eb00de18341c583db13ae214c00e80a7022603ac19e833f0716033c1ed801d00da0e8496b85931085008e06780eb005200540118859021e48ca013c027002a03841cf8397093201b419e8246822303ac42c923301d6033c42c8029002a043e24b81c68047033c075844b08a201b44178937021e270200ec0cf0c0201b40298343002a008c00e8027067e22fc7bb851304de19dc17b40cf8266033c088806d00a61b2c4c186c48267033c088827d01d601b40298693067a0cfc50c8a1d12ee173c14786cb07b60e2c305806f01061f5441490e324e20c14449880913a9033e1db80ce8223033c0368053067e044435e88b1039e04cc41c87fc839f01b402981110d7a09f450a4111819e01b402983a1072e0c0435b856d0ace0c841808397019e01b402986b71112180c1cf8343067a0054011801d004e0cfc2898f770cee) (ReplayFast.packedGroup 6 0xee41808037079a07540904301860201661e8805926623e4a061c6e524b5016602c83d10f5a4cc4061936f0845030e1e887ad2662030a1e8c4e700b2015c70488470472015c2438de2879f015c70441d58b9a1402090cd411bb5016602b805903aa0f441e781510292053c20b80411a3a04842e984238246044a20bcde70ba63bca1e7c05903aa1eb41e743d19f96174c71343cf80ae0ee40628e1883ab01642a0805707720f3401b8d410b9a140474a8239082e121c72c4059879e01640618f9302920d2402b83b9029e048401783d103aa404c51d861887a30ee41008d2325221b943c083d1099e1f1c7ad41218082374c6538dfb011205d405a93ab23d6045409081e583ca1c42061c0570a6a0544211951f1de501661e78149079a00dc25b848700b2030a243c0370292015c1dc814f090e07ec9ed87670dce4a44290c7c71bed12de25b933109cf015c70744b780ae08e49988de2890f4adc24188f0879f015ca3f8487079e1eb471343cf84a6015c1dc812302be4eac06f83ef0f5a38ac6fd8d2308c638bc26783ce890f51fc02b85350f5a108e02b86171bcd105e93f86e90dda1b946cf91bc86c302ec1ca4113829e1ada084c1fb1419015e089811f03fe015c1dc81090d5e047c9d594091e8636e42f141098226047c357805707725024aac8108868f094c0af92ac83ff044c1a38149023e0a3c089805703fe07f4a918db91f2507fe089811f068e05240ff828f870e104c50b8423121a06e41fe41ff80ae07f423d952303fd044e20b828f00ae044c01a815122420ee4ab1922482273b8402b83b906c21e9c14791211dd21df41478417090e41dc907812b070e059c02b81fd0772053c0898ef1284a3b3a243c05707720d842904417868e0a3c8908417261a3be220bc34726164a0c770434780ae0ee4062428f80ae0a3c1a38ef3006a0ee4aac9224868f015c1dc834706c300d42e643479dc60a3e9eb8056845f058c195819e818b07f4084405780ae44840f8405780ae03141e6822f00ae0f34062924d0efa41dc3e58446845f44e42a241f183e2165c0a483cd00ae03142b985a5007a0ee41af8505248a000491281fb0ede316c0428083288d07c602b80c5090e44e40518e6502a23afa02bc0571b720c942cb81f100ae07fe7c9814f01a23cd20f8c0370292015c02cc3b919da33741f784e50025015e02b80c500b2121c0b6d4950345016602c88bd09f2015c062857306920ee41e69245000248940fd91a519c2105a02cc05700de165c02c816d0bfa0314926877d20ee1f2c35f416d834611b41da83b907a644cc3bf405980ae0c047714057864a165c062805702a2028c89c8e8480af165c062913900ae028c73040579dc6053c1dc924d0efa1da41b091b30f061b543e0895d0efe1d7c9228001244a015c02c91390a0a0cdc03c8ced0c860d1c23f83f109ce1cf429990850ef21f1438b871f03fe175c0b686cf096e07c4117828f0a55165e0628487a48a49340009114818b03148908487018a0c942cb8fb5029e047c9d58f3c8b2f121c06283251dda05447da451d824e1aba243c48704a603140af8422890f0314192930d1dd9108e209812701bd10269df840913950bce0af91f304a6047c9f641d582a2053c78488f91ead03be74a82391cb103160778f9701de03141da87a70efa41dc0ea80552a9a483c20f816722363e548c78f35025611b40ac950683ab0bcca4781d485e70ed498681a31aca0a5e045846d067d07560518e5a81df031407783010197211c0a48055006e0ee41e688490f4e49ec1f7954d2496032c3bf877d03f6107c10184ff0ebe41dc9ed920f02ce4b642d58fc12236165c45393a903463bb2077c0c50602108a062c0c50f4e1dfc3758f9302764a0c79a80d11dc5031635d80c5108e052401b83b90f4e49ec3bf81fb0ebe4f6c7da82391dd9031606287a70efe1d7c7db82390db1034608f93aa818b03147c288470472052401b83b919ba33b427283ef00263b82062c079108e052401b805507720cdc42487a724f655349258cdd01961dfc3c1877d03f6088c11285ff04120754273851d0ebe1dd483b82f3241e166c077848727b63ba406480c501a21b3414b87d2890f08e424184870d561af477846d98d7a3bba36bc0a31d49108e1e684228d771aec35fc0a31cfd1aee051803707721e9c676877f07de1bac742928104721aea35ec11f0ca11aee72b93a31cd51ae60a4927e8d6f4eac7a14621840251aa2fdc6830f6113b62fd85ff24c10fce1008620868f13b41f983468d6b45dc341879284a3508411f840f0cb2197c128881f08ad0d8e1b186e121bd1ace395804525ee4f8c91846af88264e4a356c235091204d2337c64f05dd1946129815f255a037c01283ef27ba47ca324c1570572050a320c01125e9135e29d84d68c7b14e49f1461d81d63dda2ebc20b0cde1602281c397041e479a17ec3b31fb90ace2eb87ac82771e9c3bf870f0dd60ee419b814f08c6488c6de80010006032c94b813b0a06187417e82b28c77139432146218b364c4a30cc4c91139185e0a8930c8c2b0c6486746059e863bcc70c8cad1f9517f62fe91210816338c71045fd9c323f3ca479495178e3bca2fad1f9122104de09b920e8be3046c87445e982c6198a2f2c0af058d178e0a78fca8bb3210404c45d791da068a2e9c3b90ba3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d45fb46a397762ee43518ba08ffb2d9c5b48b7f22762e023ebc18d0f6602ac033939b0fad1fe65ef8bdd17c11fde5c78ae516fd1fbe01b938c8fdb556c57a8b1516211c6e2c2871a8fd7105406f47e78082022c05a867328911f8e5e28c3118fe1a6461747e18c0e46623eed39b0fe9126e24d8f8c8faf460c8b782128f13019c3c48d5e897b47bc16784bd21751f4e85d82170b291f4618a93b1015517ae14485eb03f1045e0308116862b0c6418a85948bd7419c2f54117816610d408b80f302011f3e81f8f23237640223dfd1bd2002400c26590088f6b46ec41a47b18e8e0502201c40326851eb663e8c790d3a30b23d3cf7d29e239323cfc04127b20104956926d01c6110c269836e8f2746f480b9011297a3c323c6c78d099a13248de90108f1b3ecc2678f2f2376405a092d3011b2604923c5d1ef23960dba3b6c76d1e711bd602483c9255e1bd404c4789887e0dd23c3c6610add1e160c684c48eef060c34384c48eeb0c6492a476d9d061f247d5474f82be44b239bc06723351cae37686e5255d1c7e30994f08e3712f41ba4353829e118c1a94719883e12d238bc15f28051c560a88ef48dbb107c36dc38106dd1b661c0935a8d9f481c75146cd876a14dc33286ba8d7f110c1b746bd84723b92124ceb70492397a1fbc3f507ed1aee01b83bf288a3274689466382c60e04683838d0cc517d60a885f48d6f4f9c13f46af89fe14aa355cf192a9240ca328cfd722fa3bd214ac14f052918661dd83bf1d5d0456020825302be045495545ff840214dc1f9859b0cb61d5417782e70cee485a281c3b50a0517d62658461250d165e88f80bb00551426100921886cf0f8420e42c787ea397a12cc2c70f92000c8c44251824617f20b0c0950155026e04d803d0bea165c12c800b06be14dc890812b02c2094474f949506ce1394310425186be026c12c85f5007a04ac0b094950bfd05860b093fd0a1209422ffc09b04b244842fa83b5001614dc30c86170f66058c332862119c6127c27884f7232a0fbc1ff846b0bfe35dc326c1a3246918667d58f3921663b9a30bc1fb10e117d68e482588b2f028c04d4367801639cc8de409b8016165c70e86171f920d7c1c582590bea3bdc04d81fb26aa0d9c0b6927e86cf1bc437686d50dca1d8484091f12646190c08183ef0a3e523204dc04f25b6026c95b94a90dd20fbc08180c90ed211548de841f0a3e0d9a30bd12504b1165e00585971c1908fea10823f0246103c32c95348b2f165c12c948f01560ed400583a108da3b9c0d1910124fd17fe6788cef0b95165e12c91250b2d17d61da840f284208fc09194911252193432c823d08d2203c22e85f5071517f61008347004a53a22f1c175033d175e0c18ecc87f312a41fc45d381924c8a12cc00b1f060964a5783250ba5096600582591f51165e0058f9084b3096404a80ab00163e4411c8ee7024e4eac79c92810dda1d8432845358402094c88642598b2e14d4a5785d280b30ecc04484f90a6e15bc1bf88bd080201148bb805904b1174e0058ee71c1a3ea488092828b2f14d40058e0d1f523e4488182390dc63b9c3af81230ca114d6005850181463a0a273c08501023802271cba5045230eca828c3c89470b8ca0d4419841e063c0da9256882f02dc05a84788813145c203d51b0b250f3e02b90fa874b022c8fd833e86070f8c1f38452860300ac1f580be85670e841d48714834300cc39b834a80b30a2449981a709c6143c5d981c880af09cc41c896c801710240d0805700b20acc02b800b0ba63b820d0c057079e002cab1922880170d2402c800b034205840918045076210642038e7b12520e9497141a1882e06841e78fe883430c04005c417079e015c017804f00b20ee48fb87ad07a648940f6877f0f0207ec3728073001606841598fe8834300bc181400b866e4494a6b8ef90342002a243c537040241e21e7c409079d105ea8f8056881304ec02c43cf80ae00bc3d68151299a3b82181d4cd1df904ee09186ae80af015c1e787a700ae381c181877d0ed2128c27f9077241e059c83d82030efe233420485410276015402c805707720f342e681fd006a378c8798a2109ca37dc2a4918f0a5a53fc708440980b204ec02b8e1309f20f4629b86208277015c09d83cf9c0e0c0c02a8057058a385209dc7a702760c0c02c805707721df483b907b241e059c1e88e0f1c0e080c0628ca1029e0f3c6fb43d18efe1bac02b8e0f00ae4a0c6f14301a95e016209dc7a70efa41dc181830107a2483c0b3907b04060d242b9805900ae0f3c48884f91c8604ec70143d180b2015c1d98e12879f453c9df89cb07320f8c96583ce86031dfc375805706024a0c707430180b2015c18043cfa2822442181d30b06050c061808df086070f3c02b8417090e487c1e88253047e0c0c6eb814f0a410c0e02b805904a608fc18184ff1946383c6508409096f053c6fb448780ae108e0fe8e06882f0f3c02b83b9018a381a1e7c057079e384a204d19708120e8c27993e2879f016402b83ce87a3015c6f143cf86024a0c8928e0e860313e41d989111bc50756aac896080b30ee496a8058819754641d040c38a760a9a02cc3b90186032c4b081d51476032c4b081fb2232052494881d500b205b477141d5a662032a090c4e529d1032e1e7812122720484180805907725024065412180ae) (ReplayFast.packedGroup 6 0xfb420c864f08f20fac1fd825302be038a20cc20101e206ec00783ed29e613e427280ab07f6094c173862d0f1a0af21f6c0f104830e8405541bb8402537c29b808b239a1f7423a847701c21d1c9a1878681c30804120826304de16b40fc930e801f080407894f30a6e03842b5856f0cc2193c0e8800f239a11e41f393e7104242d486e83750b0e02ac0c887de801f003c01082a3038a24cc92a40e1840203c4a79853709ca13e40dd864f050a1554a6792b308324d0c8e683eb07ce0f8c33980ab00ce20341ca91e5057a165417283ed0fe603821f6c201299e052408e809f0e6a03ca180d1e50fa506ee10083ed01e20804a79925703de473427b80ab1076100c27181bb035a0a241804403901e207c17382650c5a0af21f6c25302be0bba0f7c00f0042154c0f740f398ea2a445ab8c050d6231aa078c2010a6e03c432785610ab6196c07982d52aca070c85d82a103f103ce078865b0ab614dc07987d124a90dae80084cb20050b4e0d18e73006e3c7476b82211e35074640788e9038503ce07886610a6e156c959864f29be03cc2d685cb0b2a15841cc820103a21c3c0e1919f21ba0b84216836f07da11340cf809f015507460788561049e14dc2ad90bb0a1242d432d89790cc24acc32794df01e616b42e585910b2a0ecc04d80ab013e067c0a481d1085a115c1f7836b0d6e48d480441d18f5a2d5c625905d18ea31f463c8a91180a12cc0e841b7836e068c41a8f1a836f1e7c26786a90296202a078c0f307320e7410094df0a6e03c43d985570a36095412785eb057e0b4c3ee84030b12161418686c30c7e472c0d581b70d3200aa201c53701e2146c2f582bf0fba093c12a85570f660e6410094df0e1e18bc8cf90dd0b961ecc0ce80ab032a1f7c20182128bd703c42cd851b049e09542ab87b301e60804a6f85eb0c0616242c288a705d61b0c0db893303f218fc558815701f51b0e30190dd21820dd421a842d04fe1a142e545eb840203c42cd851b101e14dc3d9824f0e1e138c2ab919f01e60ecc1cc85eb01561e9c3cf86c315591e7e580879e8f4f05d40a0479f83463b7a3c6c3112761138e5d287e30f7a08f4271822918621a8461f45eb832e1f5a28dc0f10aae166c3d982010a6e070c2f582a10a361c3e499828903f2419c0ed85988bd70804078859b0aae070c41780f3055f0ecc10082ef02920b9c45385eb055e1b0e40386b79c8e19d48f1877e8ceb4ce41e983bb1e5e08e482642af8402070c177815705ce0abc0a481ed1f620f5c3bf86eb0e1e444c00080030cea3de4a178f2a8ceb1e9c8ba83bb26a638122f5c7e306d7201c17bc4cf257908f62f584cb099e3f82078c0f307320e7410094df0a6e4acc2b484f706d608f412781af037e03c415f82d3061206748e5802b05ee19d4ab28bd30b8605bc22b869981f606540a145eb9fce13347ef42f78a6e4acc85d862f05ee09fa078c2010ad20dac0df81af049e08f42728537256603cc1d98399073a17ac07886758cee19fc9a191cb005602ec1f486b681e314dc1008399076603cc2b484e506d6093c0d781bf0bd608f4a6f88a7101e0bac0ab92b30fa20e748e5868d0056170c07d816f017e03c422b45eba56642ec2ca86c7047a203c85c843b02922c0417587cf061e09fc9a787410d5238142858f7c87f70fec3a08b010d5246ec76f436b840215a4272853701e60ecc2d6836b106224cc2f582ef05ce0aa40a4843b0d96229a21dc6c30d310dae100883301e616b429b843b06560cbc198836b0a37229c496436ba56642ec2c8827f23960c1c1b5811d032a040221dc201106615a427b839929be0b9c21d867528721b1c365851b21b519d61d9843b04020bbc0a482e70ad213dc2728537256603cc45390bb0b2a0fec85c881f0b5a0804173830f023a229c177856909ca0a04156844b02920fec33a87358f1a1efa33ac18d09a510ee10082ef02ae0b9c21d90cd0d8d10ee66b820105de055c17380f30ad214dc95983b3114e1654187867508751a6685c83fa8ceb45842e182bc88770804173830f114e0bbc2d6856909ca04740a4818d0875178663e8c7b0d3230b2269c6751852178482c873521c62d5c5ba8a9088932e6c40b8bbd08922e8221dc80107f6201462586a518c50c1e8e5920d04fd03ce0af839d073203cc129820109a60bb417783070876155c26894e9057a0a2415081a521ed10ee21d84d384a608042b0879e887714dc129820119fe0bbc418843a81e7094c02080b502b6453c89b867309a603e4079838d22611bd60f986f4907716248fa90fa906f01841c0845d06de0f848b0479382361afe03087e1007a021c1b781ad01fe4f0208bc117255a434c12193c0860302240338301074110ee41980e38082038c26992ad19ae42d40e0801b0d7d100e21d810087f71e4c3e740e1808214dc95984f729be15841d383fb06fe105c20180e0906700449d9483192660a842f5482f92164f9c2228cd690530c54854478b99ae1e2a2d6c54129ba0d242d68cef0472369a412c037091920861f383e308ad20765fa8b47184e238c53f4819983e08945e84817973e29845d888e31639205607d802a90232fe45a48adf189e28b4541480d862a4ec2404cadb1566089c56048079f223ea411c88348ceb302c5988c01181a19d4602480594fa2d144718c1c90032ff45ff8b2d17f2)) (q (ReplayFast.packedGroup 6 0x85c2f8843f0ff2088c5dc88170d2a2ef2224c5370136003c27c812f07e603dc02d80cb010a138a1f9d0251ffe1aec75a40f7801e14dc07b81258ab21d5207bc09b001e139427c84f7103e099c132805b0452203c22580cb010a00f40978571024a142c1408bd3010614dc2a080a3042e0204177818d05ee20749de844881033f4c7e386bb1d21016e100800f0196016c27c84e5007a026c1f981ad0372020422882ef02be03da1f9c09b001e139427c8229019600f41f98523033a0a6419592a68a47032c007805b07e606bc04d84e509f24c3c07bc0f70a1740b47ff91bb1e3111460cd8e0108ba4b14700845d01fe10bc3d59160886f139c201c3e905c90fce01e81c1003643b2097c5370aae1d5202dc4f7007a20ac4079377103e099c132812f010e006c02d81c10ab21142065c5370196188400780cb013602ac27b84f1076a08561d08d35221d032e00782150716032c29b83b3055f08042b74215855e032c0558195042a08041f6c30d0c0615a42c480a10e220a8486e421584020abc06582150ad20654055800f0a6e0fb438790dd06a20282157c201055e229c30180cb015615a42c494d3049e0bac0c691831aa61c421e8c29b0e1d0abe15780e5042a003c04d825301ee409481686ab1ffd0d4687e8b72855f14dc065821504020bbc0af82af0add0856007821507160c0e22588bc842b203c007809b042a2f4c0cd8195033a179c4088add203a409c266902c842b085440788a729a5085629b80cb0402203c0e881c30c1e1c3a07bc171060630c461140cb81ee155c04d800f09ca13e41a880cb071602ac1d08215172e0bdc181cc51189e1a5462642158a6e003c27880ab01ee155c1d084f70136139427c82290e8e08542ac835101960e2c17381b909c618a4181934286a340948168e371ffe142c8194215914e18b415e8273042a5342114cd731b2e36641148d9c85e30bdc3f140f7801e032c29b80ab0112015c3aa868d01ce170c2b282f1106213e41c5819d0b1a458407b42f1801e14dc02b87550d1a170c45384f901960e2ca4982eb22c2065c07bc0f708ad032e06585590aae13dc5e9860109e202ac1d087470805032e007882b0a6e0bc42b280cb01550bc627b8bd3101e003c29b8755114e0b9a172c0ff087908a601b91b8801f1504a5d800e81c3066c24f400f81c2003c1da8662844b0b9411488a1044a2292114c229044e2352172c8d7115a088c47f428386121f4a070c0e107a2003a070c00f29de13dca6f81630cca0ed424f910f273602aa007c00f240e003c070803d04024e94581843703ee0a0c195851a84ab095433085f68507537c00780610fc2038421b82e50a460bcc1f9918d050606dc1c0812b08ba0fbc17b92351f350b9601e8201274a022c0ab82e504aa06ac3a38351056a05dc0a142e582ae00f410093a503920bbc17280250cc20ad43d8817327810a0e21b800f007a018410080e107e614943cf828303560bc401580fb0db50bc657d82e110bd0a0e007803d01c2080421b93a500c21f84a6f808506de14d40078437010a4d6c01e80e1040207dc9d28b030ad2161c28d82f105051496007820101c200f403087e1086e148c9d294df010a4d6c1b785250a6b198432792488a4b15a42c287e28a47003c21b81f7007a018410080e1274a2c0c1f98537101e0934947856f05ce0e04095851b0a6a0c3c9ad82f109fe0a0c17b83f304023ec429287730ce90bde17b8fab063f132c7d44283988e2fe460f8bd105060c7c5d54437801e0fee01e82ac860330ac2918c2e855b01841c090ec81c3003c90380e1001e0ab41fd80a306560c043d9843703ea146e03087e107020c1a21bc32b007a0804a308381086d0c061008537060215b221bc0610fc2335c08d808687f7080407094f3001e13dc156881f00c21f8401e918d0402537c1c0812b268e20dc1b7825302be340433781ca855b00f40fb9127025307dc127832f02520ab2070c00f01c200f403089ff0ac20e643f085370702335c183836f085a4d0c34289ce81c303840074241985a2edc1148b7c81c30994133803d00c227fc1ce87e107021e4a007c00f0402537c29b824101c215ac2b787b30cc2193c1fd87dd0b950fee21b846f09824bf425f80170e350386120800f0a6e03842a9851b0fba10642eb83fa8a3714dc959851a8aa709ac28dc2b301551066237871287db0a842844241801e0e6412083ed01550fee8e5843109821c6c25f43eda4421624a99424184820384007894b07320804a6f85690cc2193c2e5843709820604055424181c2003c4a5839904821a1c3419343086e4f9c260817d04fe0cbc00780e104821a1c4a58683268610dc9f38399098205f413f824f25161584142c20128c509062ab83990a6e42ecaae859524421e820e7ccd703770e3418340f1971e1a5c3508b90801f003c10080f129e614dc07081bb0ade193c16a956501c6070a0ddc0e1001e080407894f329be14dc27b8bd30376193c142855505aa559495983091062070485d85910b961f4c01081cf07420f8c08e845683770384078800f0402495c055939b06560cbc0ca87df0b0e084c21a863e81c70a84387400f81e206ec10094f30a6e003c2b5856f0f66198432781d1048211e42de83e727ce208485a850921ba0dd42c38e4f0155003e10080f129e606ec00784e509f2) (q (ReplayFast.packedGroup 6 0x13c427b80bd07f213e427280210cca4c3c107850a817b026c007854100da016c2aa853700ae155429b80ca813b158c27b84f909e213942a0806d0cca193c094858d013a08a409781570e8e02f49a791eb028a09fc1648d30825f06fc3a081a3006e240c78740eb8a6e0e841e78754819749543aa409d8a1602747fa87b52039027626784cd204d01b61a48d9480b7003c29b805b00da02742cd867d06121d5495c8ff10fa5027629b809d01d60aba04ec09d014613e4075809d00da016c007809b0a6e032c1f987f509ee13c40078537031e04960fa82350e4617ec2cc8687023503ae075809d00da016c159855f0732252c2eb812f29860492097cb030386503c0ca8670824b19c49e040eb873a0274036805b001e13dc097856517a6180c34386832686049405180ea824b0a640ce911f072a0f941f48456813b016c29b809d01560abc0448397001e026c27284f902490276055839900da016c04e85570abe06041f69220813b02ac02d82b30a6e4acc00783990eaa1a0c9a1807f88562522036c05b00da166ca5f406d83de02740c380850a6e01b403f82ae835f35cc6cc823919d5046e08d85ca80ff01fc04e818700b60e64095894b0bae552c21993c0830f01b429b82af001e027401e806d00fe157c58183990a6e016c3fa812b0bae085c2fd90dd233e142487a932680ff0acc036c09d014613e4007806d013a026c29b807f0aae032c1f98085031d01fe04e805b001e14dc959875500ae1a0c9a181af00b613c427b84f9001e026c29b807f0aca0a141fc407f80b614dc959800f0eaa1a0c9a1841900da027492b839d001e10ac29b8755025603ac260880f030e0f9403f839480db01b40f7c0a3013901b603685590aae13e4007809b0a6e0fcc0f780cb89ee13e4278805b001e026c29b833f095211bc0658418835f06d40d7839d24ad01b602d85372566003c3aa86832686015c04e806d023707dc0fa93c12986447c08d843901760402036c09b001e027402d85372566106427c806d0aca0cfc142c18f07e501b629b92b30eaa1a0c9a1841900ae495c075839d101e01b401e911f254e0e540c88284813b003c29b809d07160ecc27c82ae813b02ac04e8301061e080402d8181126614dc93e84c706a20f4414d85890e210d4693e926d280a1624910430f80b60c04055809d0402003c0e190dd101e0d44a024301813a0ace1008568813b039402d80ab01120e5c007809b09ca02742ab8125856632ac6b98d972862369401984cf1205027602d80ab001e14dc959875508321a0c9a18125046a164c0c08089013a0d04142c3e909810496055853709e2022402d84f707f21594959800f0eaa1a0c9a1841900ae0604092880f001e14dc02b92b3050a01b6133806c850b02241808710824b20cc8c3828480b7080402d40eb9a62049202dc05b066203aa112c42f020106be01e81f7035a165c9e040eb81d600f402d859b0a6e4acc2b4800f259e04bc33b8057073a139483c93550136028c69185ff035e093c88f802b017a06fc0a4949c837f46f47fa8ff71ff23c0430c8cba81d7016c198805b001e166c2b48537259e04bc33b8057073a08941278569037e14dc9599343001e0c042c9883903d203ac05e82bd05d6460c0554301815602741b08212844b003c2cd85690a6e015c2ff42159fee3fe465d8f0080b7080402d40ff8256116a02dc05b076a003c04d85370ade13c427b82150a6e016c1da856f09ee13e427883b5001e026c0b18ce3093e0f8c235910f28e635cc3668d96819751cc6b986bb1b2d016e100805a80f71904956405b8196028c02d85370ade0ecc93e8afb0ad2032c01e800f013601ec30188a70b121614112819b032a0c34ab281430b6a0744180892d278206ac07f84e686030bcc55782dd83463b92112cafb007a0b7403e822529a50b760e1880f01ee1504175814905ee0b72178cfd30ca23f5216ec7fd0d460c049de816f9fa63f1c9e4803725fd01ee04d800f0196016c29b856f076603dc5818afb007a01ec0b7807d034a08960d584370055069629b81c90e460b720b7c537233e437430e8a390b3103de812902d1ffe40cc26484612526035e1798f1880f7032c01e805b160601ec17840818056100c55a845880f7003c29b880f039213842cc8217061e534a02dc2010196028c04d800f09f213dc02d88a701ee180c065853700f6066c5cb830d2aca06742e180d7010601fc040925707e6063c1a1408189e200f41ce812504f20694698843d010200aa092c8390249035e0dc82ec810700f49538087053242c203dc09b001e13e427b805b114e180c27880cb007a14dc17381b900f601fc04180d724ae0fcc0c780e706860e5413a86850e8e0fac20b80be81af003c45382e7035e13dc07b84f10a6e0e742ab8057072a1a3420185c30103115c06b816e80f7026c00784f900b6229c06584f701ee0b9c0d781b90c0613c401e85370892495c0408589044a039c1a186850b960fac015807b07cd1126278803d21da017c244812487cf180c31485cb07ce0f8c22c41258a6e155c20340f7901e2f4c173405b801e14dc09280cb014603dc04d800f09ca13e402d82290196020c042807f025e13dc278803d0a6e02041f98449031e066c0ca8451035e0e54201845701ae0f948b044518fda34c441992ad0f6206dc3fb832b0252) (ReplayFast.packedGroup 6 0x9344bc880f03a204ac134826526e64d0c107801b010e0e9c225844508ea062c079419982ae51f20c3c157028505c61299493255a037ca3782bd07ca09dc9a141418282050c1648832824f4bfc092c1a31e52053c76e411b9f4e002c7d840c38a823e9c0f88fb081771a3c34482650b6a207a059c30301c9020610093a1010202cc08d82010ad213e42728541015608a40f88d3a816708042b484f1016621c40b180c315cd02ce04082010ad213e427280ab024a0cac0ce80bb278202cc0938fa71f1a07fc3e740b381660d1a093c1250656080404080ab01764f04007821b007a15a40d68015037213dc5e984f90656003c974856903360bb415e85c322c205c205dc125065e080404080ab0656447c00792e90ad213dc5e9935909f213949d08541025e06540cd821b218209fc05d934f22c2049c0b8c00f0a8217cc16e81b718da07c43fc8eb7207a08347ef412584020204055856909ee13e4272800f024a23a40dc82e705de0c4c0af90b90a82049a092c201010202ac007856909ee13e42728541024a09d4132881f025e049c85c86890c36170c21e91610b6104be0af8304824b080404080ab0ad213e4272800f0a821a3c09290b902561634093c50b03e21f3a092c201015600f42b484f709f213942a0812b103e0a7c2c6828126e60bbc00d814902ae021c483844b037e07c43e782f709a5020604087e100c202aa040c2012742020408dc3b50331020608d832b065e472c10080ab0702146c85681df0101046e100856909e2003c09282730a2a046c36c8932824b08042b484f709f21394007868f023623a40dc82ef0292057c21d411b87f602aa05dc0bb023a089207bc3c30af50046008840281d713dc12a40e3824e0a3a06bc6070395032e1dc8618817b0ed424b4093870e024a04dc4f10c79020e1da910680db0a1c17d405b80be0762010c14f03463b52007c00f0042150404d806d0cb6016a02cc537080d008604d800f004213e402c854100da016c243855d05fa13e402282d50386072415081ef051224cc8ed40218a82026c007806d00b6199401080a30a82026c007806d00b6008404480bd019601640eb85370716035c2ae855b01060e841d481ef051224cc330846f035502f601080a3001e150404d806d00b6008405e805903ae14dc1c580d70ab60e845cb80e30105035e41892a4817b15542b080ea804301642a0809b001e01b402d80bd015600f401080f703ea035c2ae82d5034a180c01e86610c9e0b541958271023503de010803d030e15742ad8170804300f429b84f109ee158c2aa80cb2566008416a81250381032e29b84f109ee15542b083f8817b026c007854100da016c02c80ab017a032c01e81f501ae1574330864f05aa0cac17981c9004a069c0d7819500fa07d415085f128264f0206bc20105aa08d2065c0bd0136003c2a0806d00b6016405581870107157416a81c28103067404140598102032c2a0809b001e01b402d80d701ee121c2ae82fd01120e5c1d9839f0a82026c007806d00b250046558d57286234440b381f306a503de14c80d78a82026c007806d00b6199407b80a30a82026c007806d00b6032c04080f7025e07147ff902d0472035a0e2c26b041e0712135c5370fe907162ad85410136003c036803d0aba05c42ad855d007a150404d800f00da530c289872082e314dc0e181c50bde1fd401081a709ae0f7a097c201019603dc09780810a6e48fc959809b001e150403694c30ce23b349e0412f801e032c0c380f78102032c2a0809b001e01b402d8537071602ac04480f7025e15742ad84d7067e11bc0b88289126607bc33081aa83df09ac13d81f88357172c9f1850f21fa2ecc936940482e30e2c5b990dd21fa5012097c5410136003c036805b0196020407b853725664a943ad82891266077c5d98201247e49b4a02858f244103de12689790a1102061008081025e032c0f783250a82026c007806d00b614dc499805924aa09ac38740818136003c040854100da199402d40818402020405185410136003c036805b1f4e04bc4bc893324aa0e2c17b81708103150404d800f00da016c142812f0356094c33080ab007a25e406580f70256083c03e808501010a1614280ab007a032c0e481a70042150404d800f00da016c32786610ab604bc4bc829a82e3313460f869d02e10a6e2a0809b001e01b429b87f5067e172c0958820850b04bc065800f0a6e15ac1ce80ab007a07d411a812f0356026c007854100da016c05581f5007a25e429b866104a6101c39c85c705ca1074095808508b108d629b81c909c2101a097c5410136003c036805b0cca150404d800f00da016c097855d050a535c01080e5117a032c0e1855b046a0e841bf83e305c211e422685e28533032c0f74285846a032c09785410136003c036805b0aba070c40790dd09a20b84051838b16e62aac87e919b05b908d6007809b01961504036805b025e157405581c305c200f40e284e116061c843d087750a6e1662097c487025d07be17e80aa825f032c007812f03de028c1c592a483df032c00780ab030f080401e85370ad6467c86e839d16061874203412f8196150404d800f00da016c284824c8197150404d800f00da016c29b84f109ee15542b080bd07f2022406582350b26076c20340cb8a82026c007806d00b6158c29b85550ac2)))) (q (q (ReplayFast.packedGroup 6 0x104401f80150b92069c9f182e501fe04ac6ff80ad010e473c02f805d101e093c16882df0a32548413f40ad9dce18241cd839d11d2429c0fb807d006a0cc40f684ff005602b4414921f0e421bc4376814912ba1b5437f822b0462149c06a80d305ea0a34274937c802b0374093805b070e04ac0f7912907360e740ee8387025607bc0518dff0802104401f81b103ea06a420382e501fe23a41988d3903ee07b42098ee7080210441f7803f00de45dc32586c70cf6436c9e0911f05d200540158149015a00d490f86f10dda257437f822b0462034c4358965284d07be24487391cc503760fe8387175a016c095803f070e13cc35684e52242028c2098ee701ba14b41db40dd836a021c02f81ee80b7016c09d80dc83e32edc58d84ad178503761c3803f06ae01841b7842d055a243451a937f03da0e341ce915909ca0e6c1cc812b06821afc8a080fb0d0a0aec2ca862f040618c40fe80dd0455016e09d890d070e00fc1ab839b073a04ac051912109e61ab422a801100b607f40f7c4e5080e3b9c7d4815103dd072e03392fb1abe4a3c22184dd039609f20f7cfaf06e247b20e8c38d0b960c1c199867b0d9100460128010824f3e1c7d5812703de074480981f11c91074609380ab1f56002c0f781d1024e350403390171c5207f4017896903e6427c4d3919d244a2534378831d0406001c31886d50fbe1cdc8c186cb02ce3d54114913d093a402a0f7cfbb024e02ac0228fab068a049c0fe824106f24dac09d81ef25f610b49cd8e4d044a0cc416b93330c9509060fe800b1c6607cc01789a7233a17341018047071e02848cd813b02ce08d67b087591e2508a603386090a5611048da42259c9637bc01a942c83df07cc01781d919ee17341228358824f3eec09381ee83a328247fc41279f563eec01f822503a20ab40fb803f055a07b403083870852350c6a28fbf1f7a0dbc68381cf085a0cac093422581463a1a0ffd28f0d95049e325812683e335040198cbf1d8907be5048f9483b354944b441d787de4b620e8c00b1f41072e1bf86c10c4e0f9c19f40518de21f044ae86e91afe3a8c0289014839314bc10683cb0f7610a428f857c838b1bc4377892b212a15320e1c74b104d06fe32e8a10837300dc0fe93cf263504d608f8346824f0dec16b40ed81da4642059c0d7224a04d433680b3001e0c7c0934135816606b208dc979049a0aac09a40b3801e1334093866b0d26046c47280b301ad02060518080816702cc63c80f305b60b541618195033a2be46028c1716ae2a4406382870baa092a0d2c3791895046e26680d7001e0ecc3498c7b024e046c34a8669032a31e40d283d917a6111427a8354824f1a4c093411b8d26046c2f041b784be49fa0d7d5410d1218a419f41ab80ce19b41dd84cd0efa06bc99f8745040613fc3ef84b906e9049e63e92e911ca046e05d8c8081af035c7d5812701ae003c0b18f951f7a0ef401b8665023633b2093c0d71f56035c7d98127001e035c2678fbd077a4d043e38eea824f035c7d581ab01ae003c0db8127040206e42678fb283730ef401b932f25fe1dfc0a481a30dd61d7c9ed8f2525023b6a0dbd01520163d545ca814f0efe1bac051883c824f003c7de40d781ae52540dc40d7836e06e41da80d703561a4c0078665024e550405186170ace383427291ae824f035c0dc812702c619b458781a3291e3b9a0dcc1270372035c0d581b7037e3e7405187b91c1906fe3368693001e019c0df919b270a3ea42658c7c837f06fc7d484cb1e72053c9498ee702be2be20e0c14f1ea106fe69b84651ed106e606b8f82836f035c7c841af80ce13341e3866d0f061df499f87c10e8a13fc891837507261c6206bc1af024e13340d58693001e035c34788e5270a028c0bf87df036e0f1c0198d1309ca15a40fd88f0836f002c70541af83561a4c00780d70d1e4e140bf87df0283002c7c740d7824e133406b4127835a0eec266800f1f32049c33283d50efe1bac5e492da824f003c0d584cd07763e6409380a31c29049e1ea877f0dd64b6c0fd875f006e4bfc0a4834b09ca15a491f83d50efe1d7c1a584e50f021b949ed91a1024e05d40a0938f0c56466a0d5c1ab0d2634e404041ad801e3eba0d5c69302e315041a4808082df01242ec411b81060fbc57340e996c6258206bc66d18f9033e07480ce8187024c5e9409da07a0fd479040818102030c32f83b5013a02ac01e812b02360e049a38dff09220ffc8d5899f067d030e04e80ab0102030c0b7811f007a035c0b8416f810202ac04e80c30cc20c94095811b070205ba061c03d12f20ab406141a598fa2d5c2598c74813b0204332809c81e71eb426c86a70d3e323a04ec0ab010203cc04e81d701af06740cd86610c9e094c2fe858d068e037c27c84f1010a02dc06b89de813b03cc040819d01561984197824d013a0214072816f88ba0d9c07f409d840203cc04082d503860cbc055824d0c9e027411e816e82e3057c100864f02e217f2079c08101e6069400788e505ee1eb204ec0ab007a0ab4040812b007a0804007876f11ca02740058faf228e322c75c41a5810225e410082f7048103ce11e800f0102239407987ac82df0c9401e800f09e206940b782ad0702417c1b986070dbd05be7ea871502dd06960058fc903173bdc11c8fde81e71804040864f0cc2080411e80ab007a) (ReplayFast.packedGroup 6 0x1db437441279d763dbc81e947720850276093809d03ff002c7d34127813a016c007875103fe04ac0938d23001608520ffc05b013a196c198800f0d8e46043a881ef0317052488b409d80b60274040cdaf01010276095800f013a049e1da91a70662058c2359243292d027669181ff0662196c3638f910316003c8c081ef0292028c007809d1d56049c80f409d813a07ec17c41ff801e0cc40ab865b0d8e46040f7c20105d506968b89362813b49fc37490770fde06943e5809c834b0b1c75b4127a4fe1ba483b87c91e8e3d743e58f6e80b7016c00a8f8d024e3f8c0058fd929663f8c7e794fd00163f6403081d0824f049c00a805b03de3f8c7f484c9001606947ec41ef9fc615147e794fd1fd23f3c23084c925263bf40058fd90fb60a547a640ff80c21b6a056c00b1f01016e0f780ff002a3e3402d92d900ba4a3c03380aa80b700540f780ff024e02b40ff813b06f20eec02d8e1f0497558ca63405b9f1a0cc469380ab00b6092a0ffc0151f1a03fc1988127015a0eec0ff80ab1a823f2c65d8ef283ff0eec0af8123033e53f405581751c323f2c7a1802f0992053c97f41ef824e02b400a8f8d03de06fc0058fd5027652f477a40ff824e02b400a8f8d01fe448402e92d903de018494740ff83fe349c09d80ff04810936ab18cb881ff0dec198812b1bfe03fc7c2824b87761184264934104963bfa120c00b07763f5465d8ef4844b3f1c7ea82f107ea3bd20ffcd2703de0cc41dd8381288603fca048fd11f961184264824a83df002c1dd94091f8d02b600a8f8280a74fbc96d4015802a07bc7cb81ff024e0eec02981ef015a005412082250ba238ba112c3bb03fa002c11294c71c45092e4f8929e84933af44b4424180a602aa114c7c10391089603381d1a5b24a3c02e4053814607fc0f780ad002a08940058163007a07f47c78db9055a07b40e887290dd6014c77141d182560e046ff8061046208ac18e884106de341c21681d0844b07fc09381ef002a0892113c1fd243d08961dd80d103fa4b5490f8ee283ff00547c881ef824e02b40d48a091f8607ae1dd81df806e075e0eb8cec83a31c84167826d03a60c520dec159217e067c4c583fc835328247d640e39a823a0a056c015024e02b4071900d035206f20e5ca3b12c106f68028da91c5613241eb877f0dd607cc0058ffb1b0e2df41448933297a53c478487e71ead06a680286d700163fec80684c907760f549a0877d1e1251dc3ed8f5681c702b40718fb4825f0eec96940e3a9fa049c07184c90776118405681a900164a4c78a927b189607ec042812e83530e043fd40e39f5a02b600a812701c606a40de8a090776002c7fb8e23099202b20dec1a901c600540938a09077607f40058ff709924cec9a088750efe3c0401686eb023e094ca378091029e3d3a071ca09037a06a409380151f2600160fe83bb0992118499d934110ea1dfc00280e30dd64a7c2968091029e028c0e58f0b01a23d620e5c77d0e8a01841dd8e7f0fb2080c2ca86690dba12d20ded4fd024e06a400a81fd077606f4a638e26837b0eec2648875005e3822036c06d09b506a600a8a091f21069e0fe84eb10260fbc9c9402b88c207f496d86ef212a1ba419a802b28ae3b9c07dc15123760fd48ae402b89d6092200ac0fb005600540c3c00b1f4503eea5980fa81ff01841b78d07085a03fa07dc015024e0eec07d802b025b04ec7da93411dd903ee00a802b024e13247da40e3800a32c2036c57f096231c2015c127002a01b401540dd80163b92036c1fd077601b406e83d510ea1dfc01a86eb0122052400580e31dc903760369121001613247cf406d83fa00fc1dd82ad03da03741ea877f0f061bac4ae8091046204ac5db8a91036a06c463b8c050bbe01b206ec4c9007e0ab489081f503ee34fc07d872f0826024c4868a3511d203748bf40fba2423ee48908d3f007e0ab40fb81ed0146448406e80fb08523eda07dc061224207f47308ec1243e00d429786f112a224ac4ae863123da08c4272831d03fe243206ec12b070e37fc0308d0706de073c216832d01fd02b60178874805700ac00a81271c2e0eec2e8402b824e00ac00a405ba88602b2015c02b037e0eec005805b0ba238c202dc00b09920764705402b815601141bc939b00ce4dac6af802b073203ec06e81230826249c9bf90a503d6460c06f81bd03fa016a015c08906f201141ac835709f600aa07dd2fb086a10b46af936b066203ec05f81750e6e509402f812d241103ee97d842d1abe4dac033939b011219cca0b80ff0a2903761bc86d10826048c66b839b08ba43e43088306802b00547d6402ba7364dac0e54015802a00ac06e81bf204a255471f40dda96600ae00a80dd1c1a01141bc813b1f5207f405592fb085a4dac033939b0112427c4b489a7063a1ba410190750fbe1cdc0b380fb0056505c9af80ff1e4645947b840ff8c960b5a06ec0dd002a383206ec9551f3902b616b92fb266610b4325405d8cba1a6a02dcb5b1732089c5d1401582560e1c01f805b082637fc00a8061055a01742e481f503ee13cc902839d07320dbc1839417010f03ec02fc177056a061a02ec1fd007e00541568061070e016c200841100ba48144ff8a35251e077c030836f086a07dc0e88fb080bb0e1c0da8bac802b07f41c38bad070e0374894839b073a016c1f784130802)) (q (ReplayFast.packedGroup 6 0x31c0fe80c5006a25441c980b506d6426480040b58726089c37790950169031612f8f0280570084001812b0d261f6c869815f02e2340404281ed012a07f4214802a810b057c09581710076103c9a3402b8056024496d81c1200100ae0f68381240e018437886e912ba049c118822b06de341c66b831d04061f8421684350b9640c42ca88a70d0a187c5d982e880073eb40018021005604ac03781fd018a058c0428631210636d41cd80cd01a602547818f0f042a4b6c1e28368819b07f4095817904e24a2c113843f0de225740de408583fa3b9c1138035010a1ba44a8819f20ee0e4c0b38179241e5042062c00300420314063c6371f5103160fe8ee7044e00d43778951212a3e441c980b581f63ea2001c12b0caa00ac0108fa903fa057c47c863704be3d447fa8463029e2adc58682d9000500ae0158fac810b021416c82d514be2adc0638b9c810b2a5c5e08b0d018e0b44605402b810a00ac095802100de3ea405a80c50c62058c6da83ef019a034e31981fd044e068c3788a4915f22adc4ae86a515b608b41188195058208241488aa715aa07fc15840cd9e3a3c0c7878ed703fa0cd440980550a8644fa062c1631dce1a4c0fe81a315f22c3455b82d909462b6c3ba869f161d02d60158fa91f220564029c1fd09d6014a042c02b00421a4c05a903b00421a4c04280b5807604ac905408580560084800901d207200dc98d80550dd241dc8c780b51ed100ae23d80950256008404280c50c6e00ac69b80d3019a063406e827b06d63d449608b5681bb3c7476b8f0f03fa0962069c09505ba1d0402a82d28057055c0108085012a04ac01540cd8d26033478e8f03106a1184412402b818a18dc0158151019b11ec3498a49161a034c57583f5019a0dac6d9900281a728a42f69450805711ec78e802b1e05031680290410bea3c7a042c47b004202d4095815f02e211ec34980c50cce17043c8825300f602144748ae0818b057c060812b00de04d4129801f00220314a348637152e302c08582870e0a23144df40c594922c345658af10bb603b205ac15f025605c401d8693277e02d4a37866723d644bc34680c5103e42e2062c195057e091a040c20d1f6d00860e8808102ca074401085410692020406980c481ab4a0c7e540c583a2002c0628021001e020405192071d223f6c7e380370e0e510427281fb2625031604081d1004215041a480c501a70e1c1d9803f06b213bc7bd812b1bfe45dc33c86470d821b1c220819509890316040920703a2002c010800f0102028c06980dd018a3a7411c94e31d59031609582850189034e04088f903a2008400780a3018a002c74e8eb31ce2538c9268ead252a1dfa062d2bf0efe1df43759077018a0b14638800102ce02340a483310e4103160058ffd1eca2db4940902a804300840e880810016481c7c0402183a20204010800b240e3e8a010c1d100420314040800b014601bc09592072242034c6648eb51d5a397494181c50dd204dc1988eb320ea39c49e89165105a25944bd40d3a40e002c7d39121240e002c7cf83bf240e07f4005806f03be00d40a8928326821bc437486ed0dde24ac3e090750dfe42540f780af01a608ec68781c481a7002c09b81c91ec902be23180af22ca08cc24780d301aa2c7c14381ff8e96250493841ef87de120488e890c838b4a0c0a8812b070e37fc0fe80a30cfa08ec19894bf0c62195c0e282550732557485d937903de459a0efd20701b900860e88081004207fc00593750016028c903903503be40a20ffc1d1001602049038a091f1d008606281d10102008400592071e2a08e47fd402183a2020490381ff0102481c09581d1018a028c00582850042002c0fe80910dd61dfc95f8280850b05e4a1240c5827603140e88081050a002c9038fd8850b031404081d10016028c9038e9128763f1a062c13b01890a0e197832b04fd03160e880c50102059600592071f4d03160e8800b01020314141920702ca40a2141c00b240e05945048ff6818b02040e880c5023e057c198819f02ce002c47c80a3240e3d8c758814f077e4a141e940c58102481c04081d1001623e405180c50503282474e40c5877e002c062814f14123d3a0efceb1077e077a13ec36f26be205213dc4eb07ed09de11c8e5e84eb40f480382391e4104de0bc812b2849000e1e28055023e057c0cf8167026e000c8e2427191f23b9a135c4eb1109097e27581b884af08a437841d18102028c7d881d102561294037833104363ebc4358bdb179e299426a828d0f521c2c14e906e842b3c847878e5f0fe23c0a0e8c081014610840e88fb11a7219f47d4940705161f4a0e8c0810842481c05181d11f6219f419893c7297e18343188d3904aa1f4c10a8293062a3b343bb81492aba117c222912925061bbc84a848f07ea3e4212ac3a327c240c210ac7d305060c5439041ef82fa108425e83330c224f1a0e8cee701021cc4210812b01463ec433e833102be1c846808171030640c43e9417184ae1faa04ec3bf1d8d020602d8325013a016c04080a302e104be30486ae813b016c04e821500c204ac007806f0662196c0e886c72302348c0f780a304360524097884114ca2f3c0c68965165104be93f86ed0dd61d843bf812f249a412c8c58f2c825f49fc375812e842b3e4400783310cb61b1c8c081ef0292055c0518037011a) (q (ReplayFast.packedGroup 6 0x2dc0658f37013a40a4010902e813b002c0fe8f9f22a21bac3bf933b1f4100160518f83013a000c00d80cd0b4a463481180051d550336001809d00be01f47ce409d81460272063c3b11ed50276001809d018b1694192801a813b000c02f833100361ecc04e83b10cba4b648d38405074611ac061c7f5228252ac359844b00450276051800300be006c3d980c31f5600fe01f812b070e37fc1e0818329860272061c0610006017c0618e831f523ce4a818ee68187006c00187b3016f055c198803f02560e1c6ff872102e605dc9e0809da54e184409440618a3a006a01ed3590a3218741ae827922d100ee12b8226804313249a08f148037028c010801b1efd0086001805f00363e0c010800f0076348c077800300be348c32d8201001e00ec0058331006e006c3d983bf257e344c676877f09ca0fbc3758b03025624a4046814905d60bbc3908311049e146c13f817d0449008600d8f830006017c2d28e7d001650ec03e8fd88037006c001805f007a000c02f807d004205047c8802181460082028d27b07760272010c0210036000c02f803d8b4a00ee1da86590f6608048e49337234e03d48c0846b08d249f4362860126850086010801b001e00ec00580c50006017c9038a0903d63b1201dc01b00420efc01b800303ae017a010ce830042006c01d806100061ecc02f85a50cb20ed410091a70fc20c8201dc021000a3eba010c00f0351006e051801b1f26008400d800b007602dc7538e9d077a00f40618e5b26821324367403d80423a9c1de800b1d3a3e5c0fe833d0a5e00f472d803525064d044a884c9240e014205bc01b004202dc0a083bf240e3b8c65d8f94816f02dc061c0c3000502de01d80b6807b002c74e92070fb63a8c737933b0c26454201dc0030042006c02f807d0281006e010803b0006017c34980c71d0a00f400d83bf00de04ac1c082ad03da086c04083d314c6512c3c18965046d031e001805f00760084007800b00fa2824814408f83fa095c047403b8006008401d805f018e003c06682391cad033619880cd077e481c1c0821b24f608e440c84c91dd5033600586bc80fb0cc403087e1007a1ecc1c08d0701fe01f415640c78006169402f8021007a1ecc19880c700c20e0468380ff055a1f8403ed35b24f210b421a93c10b0a01f2063ca09030d00ee001803b0187348c02f403b807602de2d2800280770084005815f023e00ec00187b301860d1c129805f003202dc198819f018a0ab41c08d0701fe1f8408b81f726b6191433f807c818b282475840c3806e057c08f83bf04a6366c06f40b586661b12049c69300bf16ac00785a880433e440518021001e000c2d48093007a080469182ad03ee07d400780030b52196c90387b31dce3ea40a891bb25061394374927d0eda017c28d40938006003c2d48d23012609dc75b4093801e001413a407d8c96008c30685cb056e0c6c0c682e903620baa010cf910042282481d4021804207f47d6402182563eb496d86ef212a1bc449581a721363b9c1c980fa80070084001918d00f9008603e80030042481c06b408588320e9a03ec07d015a3e0c03ec003064a000c01080d72392008403e80030146003c00580851d3a3ab47598037099e0ef497f9341029e39740688e70810b000c007802101ae01f400580851f3e0efc00584cf26823b92042c3bf010a002c47c8f9f041a0efc00584cf172a1dfc3be87d90dd61d7c83b81fb2116000497f8dbd02924f6c7a7408580163ff48158037099e4bfc9a0814f1e2e03447b2407d8a02000c0d68005a28e3e72001c0032242008403e8003010a001490380870146024c75f8ec507764d0428e8e648127481c04383bf0259021e26784cd209102160019121004201f400280030146002c7589029077e133c9a0851d1e2901f67d680058006448401080850006028c0028087240e08f403e86371d2a147477c8035049901f601f82ad0d2631ec4bc807c810f002c7ea8e91099e0efc9a0851d1de902160028f828037002c7cf40058006001401f80210d26002c00d86370a3a02140498f9f11d20ab2042c63700163e7c04281fd177e1a845db4085807e0ab40fa806102520e1c09581b522520e741cc89ff08b6146c04381b2803700140058003070e028c09580210d26147405a80850126199c311862512f254c4061881f12f2046c133826507fa006c10b937305c6051416e880880fb083c1c3812b0d2607d403e8dc51bfe116c22e843508220a0c333861f01e502160fe83870256021205ac38718c5001601080030a3a0e1c7d481fd000a3b9a042c69308ba1044333861f0b5e0b640794005805645141f786f1266a24ac272915e8007000c0108005010a002c7ec920707021c0c7f64085800a021400180210d260c2c095806f077e002c7e392071f9a126c1ea877f0efa1bac83b9559011e487c04880011de6044c8c78604810b001400180212876350401b92d10ec21e042bb8111240e002c7484005800a3e5c00280030042061c223812b0702481c01b83bf288a07ec04283d525fe1dfc3af814919da2a149ed80c91dd902162668fba800b282400180210d2605049038005010a3e5465b80351dc500169038f93000a3e52029c4cf189500ae0a88637228a081c377839328a5000e7c1800301c63e42001cfad0006008401580b502c6014c7c840b5a40e) (ReplayFast.packedGroup 6 0xf34007801500421d4404394af00160f4c3bf86eb1dca4a0c7cf4021810e039445e804507660f34007801300a6002c00a8349015a40ac6d0802f295e4dbc78b843f00424a0c04494a70dda135c37291771b62026c023803c815b021c07288bd0026014c00a94af087e0ef400583d30efe1df437590772232454c16e94a71d01021e00a8013028101f6239833e802b01f400a8e1280fb0054a8e80131c1100c60f98030802b1ffc03e94b300fa032405680c327360d241e683791abe4bec9998cd7085a00540fc82a101a20f3402d80871895005603e837925f610b421a80c919ae4ccc6af80c3015a4e6c1a4801300a60f34065801500be161c19987df02fe03443c540cb86f2021c0f98b70819302b4061807d29660f342d2805b01ba021c1ea8fc103563eea056c07d079a003c1a4804506f24bec21691d30766019c04480ad06b1030e4b8807d8026014c03e936f1cfd01f60098f9700260f340078f9900fa0ef40098f9507a61dfc0d586eb1f3644646918ee3297a068ca4a8f9280a323e479a403180622f92009c10b079a003c0288e150026199401b924d186650b2009c037077a01449268d1319da1dfc27283ef0dd649fc0a48e0f0472004c6f1407da49a1e0c3e083bd04b90146028800b079a003c03e80c31f4a07ec92680cb0efd030e03e803312c219940b1928c80fb014406183cd001e01f2061c00b00660ef4926921d19da1dfc27283ef0dd644640a48f9f00261af2028c0cd079a003c06180e301be03240199441079a003c07d805081c7030c2a08349079a003c9cd80ff01c63ef41dd80331a3633b207fc0c301bf00cc926942d0efe07ec065c665263d030e1e680c30155032674583bf257e12ac3be822328cd030e0648541079a030c06480ff079a003c11c80cb03f63bbc007815f0246094ca23825101be4dfc3c440cb84720f3400791af12c24adc27286eb07de1dfc99d8f2d02be004a064c0cd249a1dfc37591190f021b9401983bd19da487427280ff0196442406482511dd1032e066924d0efe1bac88c87810dca1e0c36a83bd243a00cc67685dd09ca1df4033807900160f34007833504720fc4a78847f09061cf4298853303e636c4884804b019606ac27688c90ef214ac3c784270221032e089919b01961344775411384a23b6a07fc067079a003c0c084311292131407f84710312196c3454111866a1c2426484610aea498207ed31500d6003400c838d2946056c15a912f060d034e1df83bb1bb103361e6805329fa034c0668053079a003c1a2811101fa3e32088c3cd001e045c0198d9b079a003c08b818b190903d623383b5260a522c916840f01e9034e8e480cd80a60f3406680d329fa3e340298345079a003c07ec5a901ad034e02983cd0016034c7ea80fd1fd6003c9ff8fe928763a5207ec00b1faa51647a48d611aba0ef4926877f0f061df437587c120ee50bc12e8e9501fa41f425540d3819a3e3402983cd29fa0f3400780ab00a608e4005803302223bd477f945901a504460298033030250040058d2711f2048c08c815f1a160a0c195832f0e22079c06993df1fb5034e267800b077a49340698783029e1f0412e8f44819b014c08887ff0226196c19883cd001e002c019811b1faa3fac0db87070292139469182011df2033493e8c830d8a1e9c39b92d7233d046e08880530472348c7704117877a0eec7f741138ffe002c1e6811100a6060432d80ff1faa348c11c8ef481ff003c21895330e4a4f7c262839903ce1e8c07f411180a6042e1e694fc81ff45fc2c5856681f70ed41e6800f08ce44cc3bf924d1d1503d64e991e681873ed40078fb680a7381c0298f7e815b030c13e4053815a52cc02983cd01f6003c7f480f51fce0eec12540fb80a6002c7ea80fb2a3a3fa207dc0531fd60ef412540f580a6002c7ea80ef92e21ffa076c16321fd038e1da808908ce135c19f853908620a9c98887a481bb0ef4a0640d3877a4bfa066d1810c36196c175405380a6381a05bc04525c6450421f835880a702b47bf87ff016e03341bc8cd726664bec6af897100a60f34693939b02f605d42168435001e0314141818d01a2016c2678af881a3017c2c286112689014e05b83791abe25c41e6800f0fbe161c029805a819b104c1bc8cd700ce4e6c09180cd0fbe460c0bf8506819b048c209837925f610d49cd8d270e2e084a062c47b19064e5a05bc0b7019a25c41e685410b4a11ec02d8693099e18dc09d80c500ce460c57c8c83024a3bec0d5924c819b02dc4b8806723360f342a085a508f6016c34984cf0c6e031663d8b5d24ee16dc4f140b7818a54747f980b71e99032e49990a2818b0f3409881752a3a16947f9924d0efe1bac88c928302923bf424289750356016a030c0610189030e1c683b309ea030a062c37913b610c48aa838d001a01ac8bf851506b217041cc8725097e060c345943f023a26ba061d1ab074902de38f924c813b353c38e407d80163e92030c06106f20e32030c37919ae10c48aa87770a1a047435a8862807f07b4a2340219d66003c758401b801e3e5a002c56f0cb6017a001c003018a000c02f807d0006006c02f87b3007e0184001801b00be02740108005001609047eb409d86621ecc1d8865d25b2469c1d1846b0146101406140218006017c03e80a300c20014007800300be006c00587b3007e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c40fa81a324fe14dc00781ef0dd226cc1d7945d047227e491a83ef029607cc7ea414b801e0ebc0f7945d29c6140c7d34083829609c400b800f075e07bc29b945d01063bec11b8f128107020c29b81ef001e4acc1d7822503e610347724225806601246938ef904423b44045833f04020892041c1ef0a6e020a0a5c271002e003c1d781ef0296517411c8f9f03de14dc4d982810eba174c3cc414b801e0ebc0f78537052e517c0a581a324fe27e4374907503e60932140c1ef0a6e0a22138c271002e003c1d781ef0a6e02a4a2e8de9196a26cc0fd875d0c7607fa13dc389264109c600b800f075e07bc29b827103ea0f7405481a3047249fc37489b304f60df4718427b801e07bc29b927f0dd226cc91a83ef0152538c00783af03de51742818e3684e3005c138800f015208e47074271801e0ebc0f7853726420a5c05481a324fe1ba44d9837d1c661f246fe414b801e0ebc0f78537052e068c4d99528802f005c0a58f968467033c038414b84f6005c1258f7e802f08cc7768281050e08cc13d8033009208e400b8fe903e601d44fc86e10346052ca2c82712051005e00b828b19d2052c1948fd8850308cc7768287046609ec1488db71b763fb411c81f3209227e414081a2852341cc11c8fb505170eb4145828f83e6549c4fc83ef247a068a145cd271ad20a047a64287835208ce145828f04f654e427591bf2376068c1438232851f096c13d428b84f654e4127d09d049e1d9a144c9b30b650a1e6938d2b05030eb40458c97247a0a5c1bf854a84f709d4704827b04fb09d4709427b941209de70382758152000a138d5431ee90996308845c802f0df498a8017075a517c98284670685039e5048fea80af1d5402b80e684bf533c9a1425d8006042a12dc0e32a7203fa12cc00d00321d3c8e54257878a0cdc39d852d136509560178dbd12d23d0a01fc03f0ece00cc024807513f21b8c0a486eb04aa258201fc6f30d7200fa12ac1fb27b500fe01986f30dce258495791c103f600fa127c03300921bcc373896124fe470403a81fb029200fc770424d9e8a3bd48d48fd6849700bc4b481f30e55091e19a913e848b190c11dc1fb0475090600783af03de14dc0ff82e30acd08f60f78537047a080400f423d8eaa015c92a423b89ca07fa11bc1f3081908d61d6936c8467558c369422d806e014a112c47508ee4d0c91f4223a282441210dc20d1f0d085e03680351bcd08567c28ce91f010536a7b8df8807f040c01f40af829a02ba05bc607016d078e2e181e281671294059419988ea066203fc46f00fd08460e494f2803f072492b4011803e00420ffcd33001d07dea9d800e83eb07241cf41ef8b3a003a0f1c5bb03c500860108f8883d742f4ab141df83fa06a20ecc4770c91075e1cc83dc83a30eac1ee8993189e0dfc4e186670bda42320e2ce1f011e390a029c053011e06b208dc14f023501b670c808f1c5500ee98d86f10dd21f0483b83cb0afe01b46388669038a00ea0e4c3af001d07160b38cd0800f001c69b41c1800e41120dec0071b2906de0038cee836b001c69c41b3800e36aa0d8c0071b5906b60038e3a8357001c81041a9800e3eb20d3c0072081062e0038f1e830f001c7f1417d800e3f220bdc0071fc905de0038d5a82e7001c81d4165800e369a0adc007207105660038e24828b001c8024141800e3fd209ec007200104ee0039008826f001c6ba4135800e3b9a098c0071e3904b60038f1a8257001c6f54129800e33c2093c007200d04960038e3c823f001c823411b800e3d4208cc0071dad045e0038f388227001c68a4111800e3da2085c0071c1903fe0038f8281f7001c7d440ef800e3e72071c0071f21037e0038faa81bb001c7d840d3800e3eba068c00720450336003901e8197001c78740c9800e4072061c0071fa5021e0038d9680a7001c70e403d800e3332011c0071d25008627583350a5e42743b2875d12561cec2a3845f289d0056318802280275574043400ba2821902003c007079a000a003c00b0026001c704400b800e002c70594b30042001c00a80c301de034a00ac0210776001c0778e410276173c0098053002a07f417f4021800e002c705837922220084077803c818725c401e40218026014c003801510ea0f5401a80212286326400a801300a621d401a83d50042022c0038de31946324a010c01300a600540fe877f0dd6001c6fb9151004100ee6ec803b1bdd021e26184c508de021a056c5a500b501b683b806c807b001c70884c91c1d00867078007802a004c029800b0042001c0fe81f3298e4dbc4d3919d07763a741018047280a3fe2003c0210026014c00a81fd005e25a437686eb0dca1dfc00381f3213e4dbc4d38db1249a01dc1468cc519820bd40258210800f0054009805312d21bb437286e920ea1bc4495802f03fa00840f9909f298e07644d38db100ee0a341c783910776253410182f5000e012c02685490d4a1f7ca99873709d2059c6bf8d831eaa04f43a192970fca096a010c01300a6002c010803d26de3a02043c471016d00f6010801300a6002c00a81f303fa25a4a6381d9134e4674378838f07220eec1228203008e24ac2a480a109ca059c4888181233608d2010c01300a600541bc804503fa25a4a6381d90de20e44122892b21b100560058021002a382a010c015030e008489280868043) (ReplayFast.packedGroup 6 0x6960a88997127904960e2801f1c89046600f8e14813309dc08c8035011e04641068275079609f4092810b0e5a0df470b81a524fe1bc437487c120ee0264023945b262a13fc6a38e10824b09f408c82751c1604940d2c151034652547074193834a508a09cc4eb0f750496a6287ca823304640548345002e034a08cc345002e385207cc0a91c29014e0018053024903161c19104816305440a78118810b02240f2401f802e07541c180452216100488284f309f6007c1d583dd0f6607dc05480271c2600bc04280610056172c25484710d06130c25f819508820a8c81a83631f19021600b81d5296202a41c181f707560f7400f80452216384c200910509e613ec3d98d49010a40c42e581571e9502167768fbb20e63cf2015cdff0322500200fc01f002e07541d5838307ba1ecc88284fb008a442c200808507de54ac03080a9004e52c4058802b03fa3b847c68f33018a4a0c31b87948057005c0ea8383004e02a41d583dd220a139400f87b309f601148858401010a0184a9580b101f201244b0802b24561bc43748203072214b449590770ed24b247b3854f0446059c31b868322963e9a07cc4b708460244378892b22be385a058ce0f1f3e25547c2402ba4560e443e1401f83aa005c1c180a9004e52c407c801f005e00ac0fe8ee11f1a02c47c3402b802e07541c194b1004e02a41d583dd01f2007c022910b0802441427984fb09ca1ecc04a896124561bc437483910a5a24ac83b87f50a9e3d9c2e5863702ce3efc0ec92ed1e81007e211804522160fbc88284e5003e00ac70b401f803e37ba07cc01703aa0e0c022910b0802441427984fb09ca54ac1d583dd0f6602a404a95631c1e01244b0922b0dd21bb429690770dca1fd47c28fb3231e440c2e58f3b03c63e7a067c0ff12aa03ba058c46102a218dc3a4408588e61ebc1b2407b82ce458a00fc7b71be9005e00b801f024601ec3988431010a064a03dc07b003e005c0c9837d03ee52140d48049005e02c4809900d044203e47ab40b1835200bc0248017290a01ec06081d703d635fc6c18f551f9a402c0a784631b7a07f437886e90dda07cc4ae907720ea1b9411580710462082410280b1019e0a348b181390e3a070c98c41eb83ae06a40178049002e521403d80c103d6095411086f10dd21bb47a18d051a12257483b86e503fa468c411820503e601c4067823083d73f2c1248f5283af005c0c980f9003d06a60c980a91c1201ee00b8123003e01ec3988431035202161be8085071a53d48aa845b073211c420a850d2542219c2e541cfa40e01045898259262905561128f4c80f7005c00f81a9012a0df40fb807a81f3048c686837d02aa03e41c681ce81f31ecc0eb80f8839f073c13487e68353003c0cfc00329f9025e0f78f96803f005c060801f03de067c7cb81a90b3e02a4a4281eb1c4635c46b68fc71ffe3fdc024802f03e625a40fe86370dd21bb484f89a70f3a41dc37282050466025a0f5c01f0352067c05481ef1f2e09147bf41a981c6067e00f81ef002e067c0c980a9046e07aa0cfc01f0326005c0cf88f903de521405481a904860904112814f0f32384a0d4c01711f2508c3b386f30351067e0f794850152167c02a819f0486090401f80371c9208843e38224848300fc721419f8246508c8df875d029241dc3b48171241e4bcc0b3841f033e0f6c5e9845a844b00fc70141d5812a045600180aa803f007c7c7801f044a075429b800f002e26cc37486e1022a07d40a58e09005e09046de90df1e8504560ea8115002d090686f8fca803f075429b92b3002e007c0ea80170246090400783af0a6e196c10888790acd090600b8109847a090408481fe8483003c1d78537047a07fc2b3824127c908960ea80a9001d07561128f8f044a3e5c0ea822504ea09164aa8e0883ab005c1128275290a4ac47e78fcb1f8e38641228fcd2a121ba40ea4245805e005c11087c71e85089600b8275044a07ac121803f1c25090e7108799290a3fa40a787c71e9908961128237818228241278e1a844b2824a11875d20ee1da4a848257241e4bcc2578f8683d738d47ec803f83e600fa0d4cd2124fe07ac96d408586fa4c540068019024610c422d872522ce063447e401f8082057c100825304a2347400f89ef010904561288d23047901ee09183470486006408a82532756057c0b880a906fa0e348568cd7131e0a0c03d819f120e07e20c9c003001e06a412d810a8297103c0c940d58066431c7f44083866a452200bc14b0106005c00783af03de14dca2e8237002e003c11283af03de51740fa814b0106068c12280d506523f1a122c017239208960a58083002e003c1d781ef0a6e51741228225046f3bcc11b8f00844b052c0418017001e0ebc29b9073044a0a5c06a8ff71f8e09360a8832881ab052c041801703de14dc20689b303e61ba406a4245802e003c0f783af28ba052c04185371f9a08dc7fc42258296020c00b81ef0a6e3d3c11b8f428297005c0a584a50106003c1d781ef0a6e0f74a2e83891c46379c4d986e9250614fc713414b8106005c007814b0152379a0a5c083002e003c1d781ef0a6e02a4a2e8e23029626cc2128e2682970a5ca2f827b1bf6068c71185e51c51020e00b82710106052c0fa800f075e07bc29b945d044a26cc16e83291de90896374875d048a25820a5c0170106)) (q (ReplayFast.packedGroup 6 0x3a607480111dde09d401280c106fa4c54006801922aa10c409194f508b6105407c872d01b7203c40f80db0f361e1207cc275004a03041be931500d64554218812308b645fc1c683450b7e036648580698862048c22d94f5262a01a403581cf25f2060c06c93f7101d03a60088eef01d203e413a80251f6e041447c8f3e820b053c3cc40f984ea00948158fdb11f207cca1b8f6481d3030404ec2750296009204cc1df01fd00b66818eec804b00943e3802d011d00d6017804900221b8c37b9500804b00b40128f32805b00d404c802c804b00b401a80250dd241dc97691531f0d0096016802f1b7a004404e8ee9006a00b40178dbd013a03a437b875f02c252c47c98123005a25840fd93fb068e0fbc0128121026503a68a992ed1fcd02760b0802d005e012401a801102c654aca42809d01ce1994671820129de51341f783ff08d649f49a18ce522f2339a073c83f1df90276016802f009200d4008852f1a063bec1238ef2813300bc41f408f80223b8202ad19528d500b60858e1100aa382c0478e1306fa014c091802d006e08fc7078bb5275637da047c0111bc6384401a852f005a00dc04794210c6226ac703408f8a8200dc0928bb50a4100b604c809d006a00446f383ab0706379404787bb005a456a04ec055002202646f88de71a9a37a204cd4b11c1102060c991471c41015602a8035240600d43e58e0680a700446f14035803e014c7db801f01a6007c7de8119003e00d40ae808101d205a479f40819f1607f4a478fc080a7007c0088eef003e014c3e38f3e80f70fbc9fd40538232007c0178049044250dc0f98fee806b0044777402ba3fa0dba014c4ff008e516a010c3ab215d005e05e91aa802300a4008806f02c10046014801f002200ac0298021006a4a0c3749077002e468c7de4017802e00a4008802b00a6008403d803525061bb404a801f0ec203948c58840806b007c01a904b01021bd203dc0530042007c7e0802900f6014c1e481fd0f86004400f808100f600a402989690dd241dc411816b079207f43e1820504121bbc84a81512a16014c01489690dda1b940fe801f0042352c024803503e6427c0388107064602743ab407b803e014c0108d4b0056004400b8029009200d48258dbf20a64a0c0fe86ed0dca07cca9c89a7213e01c480a8209040a041408383ab10360f743a985a30d260c8a029c01f1f1603e401483cb25061ba437686e502a2458c0b386f30056007c01a8f8720e611840b58f3300a61a4c83b8d251a520f2c3f4916302ce0124a1281570662040c038832710a21dec7c485a115b5014e7c684cb0cda055c0ec868915fd00ae01480990796039c03d8053002e039400b805307560f743d9802b02da11c40a1416d80a6007c00b83ab07ba168c3d9802b098619e40a140f387560f743d980610056022c945847300fa10ac2198e750c4e050a073c053002e0eac1ee87b30292068c386928b057210ac05b40538132039c00f80951082014a04cc0e7003e3e6400f801707560f743d980611f4a00a401a8011013203cc8739282828701141118401221503ce00f8fb681cf039c010801101e503e60088f8481e708e47c240e78022007c07382391fd5039e008801f1f6e12ec0144053802200a41e587e90dee1bac94180211f9500c67e889551ff9004600b801126420eb400f8261238d0046a9580310022007c7e68021202900c61d6816d002e007c07383ad28ba0e34018801100523fbc1e5821b00a500c63d9948b22aa4c1401881830f3650fa073c01101ce3e046748f8681cf004400f802101ce33a47de40e7803e3e92018d48b260a10c40c888b8802300c411a80e700220eb40188c97094a007c00b88e51f1a19b463285a30aa20a5a073c0110133007c7c540118062539c0108010806300a4839801f0062008479f4031805241cc7994011802252540184011875a48f464b84a5003e00a411381fd0dd241dc4118167275242fc8c0862500220b3458b401180320eb43038011054e0a5c26f945a8063007c7e04021806200a200bc021013200a4073824b00620e0c00b901881cf008401480e7003e0e0c1be80f91fa1039e073814903460eb491e8c9708da007ca44823504c208747c6844b01e60654161814281cf0084073801f07063f42073c383004200a43a6837d1f1d008604c8029068a005c07383ad02da3e2c1e58021237e1e641be8fd880430524010416d851e00a2073c239068a005c0b680e7209d05b611c80311fd2527c1be9510813300a404c83cb02de08e4029820d1f0a026401483cb02de014c106837d02da1e647c0416f81320df41c183cb003e00a404a80311f8e4d8c3b886fd02dd03e60188fc71f9614140a8916a81330e0c00f8029013203e411c8fb681f33f44126900e81330df41c1801f005200d404a80991ffa3f4486f86e120ee0b2a04cd49519c6068ca704053806a1fa440186f70dd61d7ca3c927e8053097405480991c1200a46a8825c805300a401a80f90ae6014a07cc0290183007c0694029803e03e406083cb013200d40548cb31c560eac1c181c3024a38840a8820d25061bc437486ef0f8241dc84a87cb211631c471a804700c25174a2d8e4909fe11842c084ad17a2122c63780288183026401a80c10152085c1c181c3035204920e1c0990182444410b41a98182026410b84230a5e) (q (ReplayFast.packedGroup 6 0x16496d81fb02320244045c211047a07fa02cc6ed0dca440c04e404f813a013650481f3009e440c3dc9193034245e437181fb09ca0fbc375927f02921284026928100b208e447c80f280b3068c9fd816a809b045c0ff8192809709bc2e487b300420294025945d0a2e349c053808b02de052c0f980332256421c0e2805900f9012e69383af0f660084026826f04c602940fc85b9075e17243d9804b004213f41cc93170a2e1ecc5c281dd088a2522052c7b3071202941ee925303aa0712026c16f14120712025c7b30042349c02587b30b9209bc053816f1412071429b81c928ba1022025cd27014e09b4137821f00fa171434887b304c602a404585bf03f207cc5c68b870af22d82014c04d015203dc08681fd011e25a437686e50de21b5401781fd03e6427c0d2804b0d4e01d4014852a811f023c07e82050c6e52c437886ef018224ac84a8151040e0e4c0f241a592aa03d2086c37d07060432026c1d50099043608680f8809b02a410680f7009a0df41c1810d839a03f2026c1fd0d264a84026896912aa012c37880d502c201de495899723d901360fe81a901fa14bca5881a50181012e0fe802f12d207cc4d3909f0de21bb417a86d50dca1bfc03a8077008e01340258103051a516c27f85290a5613a430485f90c1611743e687d507de206c871934d0219083611c8a09237e05a40a787c702ad08263dc80f6840b02a407e8171296207f40f5d1450181050e0548142835302a40d441e5891e24c42a741b18f7203ba0bbc0d701b9021e0438177283206c20f1cb6f17261a945c14005800a15aa0efc0a90229068602781a083ab02a40eb81d50139075e0fe80f683ab279c0e7c3ab02a907360fe919301a9072e044836c8003000495441c58002334a0e1c001198d06b60008dda835300046ee419380023afa0c8c0011d61060e0008ea482f3000474c4171800237420b7c001198505b60008e6482d7000472a4169800239620b0c0011d65057e0008e6e82bb00047354159800239e20abc0011cd905560008e7e829b000472e414b800233220a1c0011ba904e60008cca8267000473b412b8002396a092c0011ccd04860008e9a82330004745411780023b02083c0011d5104160008ea681fb00046e940f980023a3a07bc0011cf903d60008e8081e7000472b40e980023a5a073c0011d0d036e0008ea281b3000474840d580023a72060c0011b9902ae0008e8c813b00046e7409580023b2a048c0011d11023e0008dde8117000464a40818002330201ec001007901f60008cd480f3000465e40238002008a039c18102464a6201fc1fd007d01b60008e848093012419f406b874614e429d85512869014e2e385b709e2347a028c52f01ed01263d284bf08e2189c19f403b8cda132c5c14035808a442a012c38302f203ca00fc37d22a900460af82530f5617f426b9342800309d4012801f03aa00d401780532962004401d91530dee1bac0008dbd00a1000600881d500a652c40008275004a0ebca3a8f92807700440ea805329623dfa008c03b1a4e09d401280530e6200d401781d500020ebc00f801124fe0524024808b08e601f4a9b87af2356059c91d81708093004401a801f00760754029802f000209d4012857300d63e1407a82148023007c1e580350dd241dc01780490dda1b94039806d0076000403c80111a5241f2036c1d504ea009401a89f90292012483286e30ebe4c8c1f784a1003e0f2c375802f25be059c01d80532a6e3e14035cdbd1e65014e047803b806a00bc41f801e806b09d4029800104ea00940ea801f0ae600d41be84310e5a4c548aa94f502460064006841501b6116a01ac01f006a4fec1f780c127864d8a01ac1d529620362000c03b006a061c01d8035000209d40128011075a51d477e403b800201ac04e803a80d709d4085806b04ea0094000803b29f2038a035c275004a000401a8d270076007c036806b032603ba035c40f039a119c21893150e4a4c1422a806b06321fca036c345066a012400f852f079609d4012838b08624a6c9f5403b811e00d6000801f079609d40088095041a00d40fe87c300da04aca95803b006e085a036c035003e0f2c10681fd0f861eec2728275004a000423390f300da08b40ac406d83fa1ccc87781490c6200fe0489071253900d60008275004a004401a81ad029637c201ac02f003e00440738001003e09d4012803f029605144a2802d8f7206aa000c01f04ea02540008049005e00b401a91531a061be437280ab296201b406a900c80db00b404a8275004a007c0008035005e012468191530dee1bac05594b11b7a23e40aa81ca806b03fc01694b100023e147c4801f07963dfc6928d29006900b6008802d1dc100d623e8034805b0004017801f009200440164001803e09d4008825d000237c46f287bb0272139406282168003097400f8275296202040368001006e422c71582290df501b6040825d2962007c13a806d0272384a040c25d296209d4012801f079638646938e211c3e14bc0408e1b06fa03f40a640d984ea3822060c2751c1500c66de8116803f007c018401d88620072018c275023203a40608275004a004401880d91aa23c2a06cc0c129623e62018c0311e6252c480c403180620df4218931522aa00ac1c6801d00d616fc26e8f0b0246036422d4031806252c477f89551e2d) (ReplayFast.packedGroup 6 0x1e6c01c4025800a0074006801b002e00b401780210022506488181050dc607d43758dbd02bd005e002801d0042003401281ef002e0ebc027945d01e9009600280170062004401280c111f212dc93f86ed0ec200dc010800d009e050c1be92ef29e900e6318869703c500c600b8025000a00dc010800d002200c409288f902b24a0437686e503e6013c03a803f02c100c6012800501e6001401081f3006e003400888f9007249fc37686e500ea00c401fc047290d00e60a7815c8063001401087b901e9009611c80108043001407b401d803a00140bc8011003603e4010815703ae053c135817880430044002801d02f2006c07c88f902d20fd401c802127064512010c00503ad0076002801d11f2006c00680110152516401081fd006200943b386f312d207aa018c1cd00590096275909d1da6030200ec01d000a057200ec031000a003400e802500de006c01f816f0386048c086895501aa10c400f94f5262a116c20a81e91216263c034403f94120092018c005001a00940fe8011029e006c135802d815203f2012c0050036060c008800d003a053c01283ef0026048c02694810321009691a8182803b001400e8011003600860c1823902d9007600e8021002201bc231801b001a00144aa896903fa269c3ac86ed02ce1d8484e80d5021a10c400f8725098a0e641ee85851081008600280f2803b0034002801d0152030200ec011003600340548e0907ea00e4275834d0eba1d8c83a8701212a02ba00dc00d015200140528021003600743dc8118803b0034002804b00c203d200dc021001a001400d801d01b1006e002800d0036008409080a9014a0044a52876b0dd600bc843928303da05a427c84d08043003400d81ef0041006e00683ab01520d14008800500360094025838300c2009c014817103fa023a014c3ab068a11ec0d28f8d0c6e00a40e84025801a02a400281c502f206b4012802f011a1bb4372910300c2064200dc00500360242012c011000a053c0a8813311f205b200dc01b004a0014090807d00c225540b0402580360034012802f00220034002804b00c200b40ab80d908c6493c6de402d870607f44b480770de1006e00680a9000a027200bc0a90019004600b8011001a0eb47b54017800a01b2008c00500da00340088467000a058ca26820f0155004600683ad08ce0cfc00b853d00360f743d9858319a212fc0c68010803700b400d800c805b00341d68467067e005c29e84a90f5e001488d818d094201e4153401b875a006a00bc00d075a472400b84670092006e21f80ec802f168c1ee401188ce1ebc0084013815206b2008c4a107c2074a006c115000b029c00d80d301fe028c08581b100360034002818100ce062434584710e490036002805f01fe006c0c084c5244211c41d1955d280201fc09b800d016e049c0098d40801b00345af922108e20604262807f2aba04dc05b8005002248840c0955d026e0e8ca00801388323362008cd41027a04ec0a28637007d00365af922108e20604262807f2aba04dc05b8185280202c409180111a82046c09e4005814e00c4002800d002600b41f08441002e01cc20e40178302500423383b50cb2072c07080170f661b2a016c031001a0014221801307de02f420a8085005a48d40be402d801a00140168443006202f420a80850146004c08583ef003648d40204085850a02c2020c1270f720502018c02d0026028c6a08e0902d60512016c4310009004e006840b001a001400d843f01ca104421880a302160f840c094010082004c33c8681016e45042e5839b27c64fe428c82670e21003600281812802006c051800d117a01fc21885a50062042c02080130cd219e48a08927088a02140c3802d0381021604280d1018614bc01781fd213e254418e943c810b01444aa817a8083051c0d9811302ca06f4a508da88063031c006c1a12622028c006806700324784071810b01f603fc01980310dda1b9487580ee801b038c6a09311001a043c0b2400d8036038c6a0807f280a0604a008041073255749bc8679001a0862020c0050036038c6a08433086201fca0281812802022426b800d04320c5c28c809b0b96183432980b4801b079c04d85cb0c1a03aa002c1812802006c051928b22361304262839908e211bc3408005026e4b8c0069405014e021402080b10432079c1ba838b08aa114c0cb8b1915c502160c080a3280213041cc84c50d020014945813708de11c4971800d014e5014044808504f2099c0f381e106ea02fc0918498810b006c0c09401098a1a040028137001a0864a02400d803200340328063010a04744af4137814e06d2087c089070a01140208137047206da002c181098211bc88d8089021e00142dc8385008a010420e40058036060408780a701465014260846f08e20e644929401000a53f4071914122ee25c49fc93e2800b08049a18004821f06042608399098a1a04031806500ce00342378471124a500400d80a3014e043c100825f0009043e0da833104fe0474308845b021e50e41c585190c960d3c9f141a19a82038a0b5c17d12aa0502058c1a3016204b200dc0a7001e350405193ff02d6006c0a08e0912aa05f20b5c0a7001e0264053800f0146042c4b880cf022f06ac8c98186814b029c04e405983e6464c11d81a0809f00dc02794190139013e0278a0906be)))) (q (q (ReplayFast.packedGroup 6 0x2e00b8009001a0044002800b0d260524001802100ae00bc45386890d1a04fc00c803c802f0044349805f0016004c0cd85f28017002c0ca80090016007400880ff0d260634010800300be2022005c0110d26002c0028017001e02ea00bc075001a01e43498011000a002c014805f002e009c01282a5061a545200bc04500860032005c00500221a4c02f8009002200c400b8601033600ec06f80b300ea01240f8800305a20b0401b80570332002c09f403b81ae00fa018c065002e0024008800f007e1804152819b033a011c001832b006e00ec018934f0172016422091d6808f066c02380658022024a02ec05f002d012634985a7008f2be45868697161d01160398b7c805f010c07887f680470544029401f801203ea00bc0170bc21a9434f8c90802f178461c8697186d00260198011002e52cc0044017804600fa004c00d0022008c004804901dd0026008802f08160ec400280170d26017c02292e1112200240b1841a802f008c008805d000a011a000c017003e000202ec1bf005f01ec011c00d004600bc02e81ef002201b2011c01100a60194332849d07de054c01180e308da1932032c023092a124c6da402380ba1ecc03583b500450176008805d01ba001489280d680bb003c33283b50662001402e92d9234e113c23586c700ca1a4203dc011007d01e6101806680ef0a84037407580220262039cb6b0d4a2e2a038c59f022d01be03781f8801b09d4006406b873601aa036c02d010d01a684f803280cf269c0194065803e08ba001c0030161018e3dc803280c325540194059804a040202bc02103b10156001818a80a7000c09a4051800604c2027c0030259013600180ca8097000c094404383e600ce00880fe800700cc077804b007e104c021837906b6139401c84ff02460264001800d01fe25840f986f10daa502c293404ba95e348c002805f02ed01263dc8955038101060078098806700cc02094af01c5010604c8040808f017c02d4041800600348c980fe8067000c0068345033e00cc0208d23033d01060078003001a001402f80d71f1a506408f403f833e038a004c00900ad00069d88000807b1854000403b8e22000201ccd5f000100dea6c8000806b466c000403184260002016d39b000100ae3ef800080530284000402780ca0002012c0630001008e004833e804305d4000401f82fe000200ec09f0001006e03380008027320400986a50d4230d2009cc370d4e3232008c0a7000100260448001822a004c011801b0122002400e8011002618dc01b8001000a03a423084cb00f61e5a008c4eb002618dc0dc4009803a006c0048001022a52c404a8f8d002207f4010401b83de04541d7945d000a006c0f780090002048c084401b8036000408a94b10152009200dc11503de0ebca2e400980020454a58801b003e060c39680092996009600680d501f2464c00281fb0115002600081152962007c00d81830026532c00440238152002200fc115003e006c009806f001200cc04881150b3e0ebc29b865b2196484a00ec115000252c40aa401b822a02a408a80130012167c00681d712c21bb43b0801b003a045200dd09d00350076369810c800300140004011812a13ac08340018022055408a801f0026008c0008011047205340b480590039008e08a837d002600040fb8023022a00042cf8013002200740a892830dda1bbc3b090952316036c04b950b020d007600e812a804704541be801b047200760b48a0902d90006000806d03be0022008c0e700220454009801d004600941c1802703ee00a40c840258022004c00e8023022a0eac1bb92a10156118426580f3022a00bc1bb81f702a2123431b8090803b0454004806f038e050a009c00100d90046000806d002600441af801d022a0e0c01380a903ee00340148178803b118408a8383004e0fbc1af80a903ee00340d280952a7a05b2009c115000202a40068009023204541c1835f1aa244140c993590a0a1cfc02884a71891004608a838300690006000952b022900060aa8011002605e400e80008047007c08a40138022004c00e811509d600868d7801f81520032009c01d022a004c01b811512c207cc8c986f10dda4adc0c886d50dca0fbc88480750206011c1be845d025e42b200ec01d03fa024200ec1d702f1004607b81df0022013c08a4011822a0eb400e81fb003e04e40a58010803f04541d6804b28ba0df41c6806b02c6015200ecd1b256d005e1bc85110376047413240098012005a00dc1cf07b9002608c801b0a5e003401783c7003a25a40fe89510de21ba437686f30c7218d431b892b0f821c2437280830a9250cc19d80090672139400f803d018a020200fc02f0f8a1d4c0f989a7213e01c4105828d0645007600681190036007401180f90706007c378892b220a13940eb91ec803f008ca58816903ae451200ec33527e24faa00dc00d0232024408a801d001a04640488017022a129400d89330d1e007c1be80ab099619b4628401b875e1294055818f035e006c07b401f841203d200ec0f70f721cb407a401b83e600ea00bc00501cd004602985e8801b02940854005800a0044006801b003a008400b802d005e07cc01280d528b20df439693150862007c0af81f7020e011c0158463029e36f42db86ed0dde1b9484a80710206218c22d8e0107de0f6440f9239091e) (ReplayFast.packedGroup 3 0x96005800d000a003c02d805f063a00743d984610046017c0078075019e01c2011c01b005a0de401c800107de4a3c00a8726803b003c01f40178012005c07d801980a64a0c37687612316038a00bc00b000a02b400680172a3a03ba00bc06301a5004e069806301dd002e004801101f600140088013001618c4006803303fa037c4b086ef212a008c7504013801200440098005001618c40b98055034e054492f928280271a4c002801101be017c059400b802606540058017004e076c01440178026003403b800a80270064008869300be002c002800d002e004a00cc0110d26017200bc2a911d201bc2da82730d19)) (q (ReplayFast.packedGroup 2 0x13c002815b02ce008483481108003005c0058009063a0014007805b00be00743d980ff001a001c02a8051009607f44b4806100ce1bbc0268203212a006c1bc80350072000c00083ef251e00544704007801603fc006831d000a003c02d805f003a1ecc01281a703fa018403380cd0406006c0118035000d) (q (ReplayFast.packedGroup 1 0x600080e506f2000400780128003000403a8069001900060088009002e003c020800102e6000c00280c900c20032002c02b0406019c00640038012) (ReplayFast.packedGroup 0 0x2200340008019003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34571 : (runProg 6 (evenMask 217) (s34571,get4 s34571 0) p34571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h88 h94 h103 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s34571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,Z7742,(R u1 Z3 1)⟩,⟨(R u94 (R u82 Z1139 82) 94),(R Z4672 u112 112),(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,⟨(R u108 Z2145 108),(R Z5621 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6774,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z184 72),Z4202,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1394,(R Z5013 u36 36),Z1394,Z1394⟩,⟨Z2341,(R Z5851 u112 112),Z2341,Z2341⟩,⟨Z3247,(R (R Z7098 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨(R u27 Z1570 27),Z5178,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2595 52),(R Z6246 u88 88),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3417,Z7248,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z759 80),Z4544,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u108 Z1853 108),(R Z5401 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2831 u56 56),Z6550,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3691,(R (R (R Z7569 u21 21) u85 85) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4096 u112 112),Z7773,(R u65 Z29 65)⟩,⟨(R Z1200 u85 85),(R Z4710 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2181,(R (R Z5713 u36 36) u56 56),Z2181,Z2181⟩,⟨(R u121 Z3136 121),(R Z6826 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4254,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1425 91),Z5065,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,(R (R Z5978 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3276,Z7131,Z3276,Z3276⟩⟩,⟨⟨(R u80 Z603 80),Z4426,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1628 u30 30),Z5222,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2656 52),Z6282,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3536,Z7270,Z3536,Z3536⟩⟩,⟨⟨Z830,(R (R Z4576 u36 36) u56 56),Z830,Z830⟩,⟨(R u101 Z1899 101),(R Z5457 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2899,Z6596,Z2899,Z2899⟩,⟨Z3759,(R (R Z7600 u21 21) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4126,Z7809,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4909,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z5754 u36 36) u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3182 u30 30),Z6869,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z459,Z4294,Z459,Z459⟩,⟨(R u94 Z1528 94),(R Z5111 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R Z2430 u103 103) u112 112),Z6129,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R Z3311 u112 112),Z7161,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z666,Z4466,Z666,Z666⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5255,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R (R Z6429 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3578,(R (R Z7331 u21 21) u85 85),Z3578,Z3578⟩⟩,⟨⟨(R u82 Z930 82),(R Z4608 u56 56),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1969 37),(R Z5504 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),Z6686,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3824,(R (R Z7630 u21 21) u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4164 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),Z4964,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R (R Z5783 u36 36) u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u94 Z3202 94),Z7047,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z509,Z4346,Z509,Z509⟩,⟨(R u94 Z1545 94),(R Z5151 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u121 Z2529 121),(R (R Z6184 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3351,(R (R (R Z7215 u21 21) u85 85) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z710 80),(R Z4514 u36 36),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1786 u36 36),(R Z5336 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2796,(R Z6471 u88 88),Z2796,Z2796⟩,⟨Z3635,Z7365,Z3635,Z3635⟩⟩,⟨⟨(R u91 Z973 91),Z4644,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),(R Z5571 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),Z6748,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3875,(R Z7662 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4072,Z7747,(R u1 Z11 1)⟩,⟨Z1156,Z4682,Z1156,Z1156⟩,⟨Z2152,Z5645,Z2152,Z2152⟩,⟨Z3052,(R (R Z6808 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4220,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1398 27),(R Z5020 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),(R Z5863 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3258,(R (R Z7104 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R Z586 u16 16),Z4388,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1584 91),Z5185,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2604 52),Z6255,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3437,Z7254,Z3437,Z3437⟩⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R u108 Z1862 108),(R Z5412 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2841,Z6561,Z2841,Z2841⟩,⟨Z3708,(R (R (R Z7575 u21 21) u85 85) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4104,Z7784,(R u65 Z33 65)⟩,⟨Z1212,(R Z4718 u56 56),Z1212,Z1212⟩,⟨(R Z2195 u44 44),(R Z5721 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3143 121),Z6843,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4264,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1429 91),Z5075,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z5993,Z2388,Z2388⟩,⟨(R Z3288 u56 56),Z7136,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u80 Z608 80),Z4436,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z5231 u56 56),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R (R Z6403 u21 21) u85 85) u88 88),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3546,Z7281,Z3546,Z3546⟩⟩,⟨⟨(R u82 Z910 82),(R Z4584 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5463,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6618,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3764,(R (R Z7606 u21 21) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,Z7834,(R u1 Z89 1)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4917 u56 56),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2259 108),(R (R Z5769 u36 36) u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3187,Z6875,Z3187,Z3187⟩⟩,⟨⟨Z472,Z4302,Z472,Z472⟩,⟨(R u94 Z1533 94),Z5122,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2437,Z6134,Z2437,Z2437⟩,⟨(R Z3315 u112 112),Z7166,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z671,(R Z4474 u36 36),Z671,Z671⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5270 u36 36) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6440 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3591,(R Z7337 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u82 Z934 82),Z4616,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),Z6710,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3841,(R Z7644 u88 88),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4172,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1381 91),Z4983,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),(R Z5788 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3211,Z7052,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z518 27),(R Z4354 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1549 94),(R Z5158 u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 Z2552 52),Z6197,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3372,(R (R Z7221 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z739,Z4522,Z739,Z739⟩,⟨Z1791,(R Z5366 u112 112),Z1791,Z1791⟩,⟨Z2801,(R Z6484 u88 88),Z2801,Z2801⟩,⟨Z3642,Z7371,Z3642,Z3642⟩⟩,⟨⟨(R u91 Z982 91),(R Z4652 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),Z5589,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z6755,(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨Z3881,(R Z7675 u88 88),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,Z7758,(R u65 Z21 65)⟩,⟨(R Z1174 u21 21),Z4690,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2157 108),(R Z5666 u36 36),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3097 108),(R (R Z6813 u21 21) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4230,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1402 27),(R (R Z5038 u56 56) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R Z5871 u56 56),Z2361,Z2361⟩,⟨Z3263,(R Z7109 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4398,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1591 91),Z5190,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z6260,Z2639,Z2639⟩,⟨Z3454,Z7259,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4560 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1880 37),Z5416,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2853 u103 103),Z6568,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3719,(R (R Z7589 u21 21) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4110,Z7789,(R u1 Z37 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4726,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2201 108),(R Z5736 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z417 1),(R Z4274 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5083,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2398,Z6009,Z2398,Z2398⟩,⟨Z3294,Z7142,Z3294,Z3294⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z5243 u56 56),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u37 Z2712 37),(R (R Z6413 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3564,Z7290,Z3564,Z3564⟩⟩,⟨⟨(R u82 Z920 82),Z4592,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1936 101),Z5479,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2924 57),Z6654,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3809,(R (R Z7611 u21 21) u85 85),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4147,Z7841,(R u1 Z99 1)⟩,⟨(R u82 Z1347 82),Z4924,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2269 108),(R (R Z5773 u36 36) u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u94 Z3194 94),Z6882,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z478,Z4310,Z478,Z478⟩,⟨(R u94 Z1537 94),(R Z5128 u36 36),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6148,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3321,(R Z7176 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u6 Z689 6),(R Z4486 u112 112),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1755,Z5289,Z1755,Z1755⟩,⟨Z2781,(R (R Z6446 u21 21) u85 85),Z2781,Z2781⟩,⟨Z3613,Z7354,Z3613,Z3613⟩⟩,⟨⟨(R u27 Z945 27),(R Z4624 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5544 u36 36) u112 112),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2948 57),(R Z6736 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3860,(R Z7650 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4182,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1385 91),(R Z4992 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),(R Z5813 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3232,Z7059,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z541 91),Z4362,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1553,(R Z5168 u56 56),Z1553,Z1553⟩,⟨(R u82 Z2574 82),Z6204,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3378,(R (R Z7226 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z749 u16 16),Z4530,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z5375 u36 36) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2805,Z6535,Z2805,Z2805⟩,⟨Z3651,Z7376,Z3651,Z3651⟩⟩,⟨⟨(R u52 Z1007 52),(R (R Z4659 u56 56) u112 112),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z2122,Z5595,Z2122,Z2122⟩,⟨(R u121 Z2980 121),Z6761,(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨Z3886,(R Z7681 u88 88),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,Z7766,(R u65 Z25 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4700,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2161,Z5699,Z2161,Z2161⟩,⟨(R u57 Z3112 57),(R Z6819 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4246,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1421 91),Z5054,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u112 112),Z5962,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3268,(R Z7115 u88 88),Z3268,Z3268⟩⟩,⟨⟨(R u108 Z595 108),Z4412,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1598 91),(R Z5215 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),Z6269,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3463,Z7264,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z815 80),(R Z4568 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1891 101),(R Z5427 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2858 u103 103),Z6580,(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3749,(R (R Z7595 u21 21) u85 85),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,Z7803,(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4904,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2209,(R Z5749 u56 56),Z2209,Z2209⟩,⟨Z3175,Z6857,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z443 65),(R Z4286 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 Z1483 94),Z5102,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2407,Z6108,Z2407,Z2407⟩,⟨Z3301,Z7147,Z3301,Z3301⟩⟩,⟨⟨(R Z642 u5 5),Z4458,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5249,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6418 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3572,(R (R Z7324 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u82 Z924 82),Z4600,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1959 37),(R Z5491 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2934 121),Z6679,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3816,(R (R Z7622 u21 21) u85 85),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1363 27),(R Z4930 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2273 108),(R Z5778 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3198,(R Z7041 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z504,Z4328,Z504,Z504⟩,⟨(R u94 Z1541 94),Z5136,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u57 Z2490 57),Z6169,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3333,Z7182,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z701 80),Z4502,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1761,(R Z5296 u112 112),Z1761,Z1761⟩,⟨Z2792,(R Z6461 u88 88),Z2792,Z2792⟩,⟨Z3619,Z7360,Z3619,Z3619⟩⟩,⟨⟨(R u91 Z964 91),(R Z4636 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u72 Z2053 72),(R Z5550 u36 36),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 Z2952 57),Z6743,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3866,(R Z7657 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4190,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),Z4999,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,(R (R Z5847 u56 56) u112 112),Z2325,Z2325⟩,⟨Z3240,Z7066,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z550 91),Z4370,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1560 27),(R (R Z5174 u56 56) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2586 82),Z6228,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3385,(R Z7232 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z754 80),(R Z4538 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u108 Z1846 108),(R Z5379 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2824,Z6545,Z2824,Z2824⟩,⟨Z3666,Z7387,Z3666,Z3666⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z4666 u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2138 u44 44),(R (R Z5610 u36 36) u112 112),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6767 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z4052,Z7736,Z4052,Z4052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,Z7743,(R u1 Z5 1)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨(R u108 Z2147 108),Z5630,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6776,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z185 72),Z4212,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1395 27),(R (R Z5014 u36 36) u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,(R Z5852 u112 112),Z2342,Z2342⟩,⟨Z3251,(R (R Z7099 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z565,(R Z4382 u36 36),Z565,Z565⟩,⟨(R u27 Z1571 27),Z5180,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2597 52),(R Z6248 u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3432,Z7249,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z760 80),Z4546,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u108 Z1855 108),(R Z5402 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2834,Z6551,Z2834,Z2834⟩,⟨Z3694,(R (R (R Z7570 u21 21) u85 85) u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4098,Z7774,(R u65 Z30 65)⟩,⟨Z1202,(R Z4712 u56 56),Z1202,Z1202⟩,⟨Z2188,(R Z5714 u36 36),Z2188,Z2188⟩,⟨(R u121 Z3137 121),Z6839,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4256,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1426 91),(R Z5066 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u112 112),(R (R Z5980 u21 21) u85 85),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3277,Z7132,Z3277,Z3277⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4428,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R (R Z1629 u16 16) u30 30),Z5223,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u52 Z2662 52),Z6284,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3538,Z7271,Z3538,Z3538⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4578 u36 36),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u101 Z1901 101),(R Z5460 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6598,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3760,(R (R Z7602 u21 21) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,Z7810,(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4913,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),(R (R Z5757 u36 36) u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3183 u30 30),Z6871,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z460,Z4296,Z460,Z460⟩,⟨(R u94 Z1530 94),Z5113,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6130,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3312,Z7162,Z3312,Z3312⟩⟩,⟨⟨Z668,Z4468,Z668,Z668⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5256,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,(R (R Z6430 u21 21) u85 85),Z2758,Z2758⟩,⟨Z3579,(R Z7333 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u82 Z931 82),Z4610,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1970 37),(R Z5505 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z6702,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3830,(R (R Z7631 u21 21) u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1378 91),(R Z4969 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R (R Z5784 u36 36) u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u94 Z3203 94),Z7048,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z510,Z4348,Z510,Z510⟩,⟨(R u94 Z1546 94),(R (R Z5153 u36 36) u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2537,(R Z6186 u88 88),Z2537,Z2537⟩,⟨Z3352,(R (R Z7217 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u80 Z713 80) 94),(R Z4516 u36 36),(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R Z1787 u36 36),Z5337,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2797,(R Z6472 u88 88),Z2797,Z2797⟩,⟨Z3637,Z7367,Z3637,Z3637⟩⟩,⟨⟨(R u91 Z977 91),Z4646,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),Z5572,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),(R (R Z6751 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3876,(R Z7664 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,Z7754,(R (R u1 Z18 1) u5 5)⟩,⟨Z1157,Z4684,Z1157,Z1157⟩,⟨(R u108 Z2154 108),(R Z5648 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3075 u44 44),(R (R Z6809 u21 21) u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4224,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1399 27),Z5027,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),(R Z5865 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3259,(R (R Z7105 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4390,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1585 91),(R Z5187 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2620,Z6256,Z2620,Z2620⟩,⟨Z3439,Z7255,Z3439,Z3439⟩⟩,⟨⟨Z776,(R Z4554 u36 36),Z776,Z776⟩,⟨(R Z1867 u116 116),(R Z5413 u56 56),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2845,Z6562,Z2845,Z2845⟩,⟨Z3713,(R (R (R Z7576 u21 21) u85 85) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4106 u56 56),Z7785,(R u65 Z34 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4720 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2197 108),(R Z5732 u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3144 121),Z6845,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4266,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u91 Z1430 91),(R Z5078 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z5996,Z2389,Z2389⟩,⟨(R Z3290 u56 56),Z7137,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4438,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u94 (R u80 Z1635 80) 94),Z5235,(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R (R Z6404 u21 21) u85 85) u88 88),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3550,Z7282,Z3550,Z3550⟩⟩,⟨⟨(R u82 Z911 82),(R Z4586 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1932 101),(R (R Z5466 u36 36) u112 112),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6622,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3784,(R (R Z7607 u21 21) u85 85),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,Z7835,(R u1 Z90 1)⟩,⟨(R Z1330 u30 30),Z4919,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2263 108),(R (R (R Z5770 u36 36) u56 56) u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u94 Z3188 94),Z6876,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z473,Z4304,Z473,Z473⟩,⟨(R u94 Z1534 94),(R Z5123 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2438,Z6136,Z2438,Z2438⟩,⟨(R Z3316 u112 112),Z7171,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u6 Z676 6),Z4478,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5276 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6441 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3593,(R Z7338 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u82 Z935 82),Z4618,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 Z1974 37),Z5519,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),Z6712,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3854,(R Z7646 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1382 91),(R Z4984 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),(R (R Z5798 u56 56) u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3214,(R (R Z7055 u21 21) u85 85),Z3214,Z3214⟩⟩,⟨⟨(R u27 Z520 27),(R Z4356 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u94 Z1550 94),(R Z5161 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u52 Z2553 52),Z6200,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3373,(R (R Z7222 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨Z742,Z4524,Z742,Z742⟩,⟨Z1799,(R Z5369 u56 56),Z1799,Z1799⟩,⟨Z2802,(R Z6486 u88 88),Z2802,Z2802⟩,⟨Z3644,Z7372,Z3644,Z3644⟩⟩,⟨⟨Z985,(R Z4654 u112 112),Z985,Z985⟩,⟨(R u121 Z2109 121),Z5590,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),Z6756,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨Z3882,(R Z7676 u88 88),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4082 u36 36),Z7760,(R u65 Z22 65)⟩,⟨Z1193,Z4692,Z1193,Z1193⟩,⟨(R u108 Z2158 108),(R Z5671 u36 36),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z3100 u116 116),(R (R Z6815 u21 21) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4236,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u27 Z1403 27),(R Z5039 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,Z5874,Z2362,Z2362⟩,⟨Z3264,(R Z7110 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4404,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1592 91),Z5191,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),Z6261,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3456,Z7260,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4562 u36 36) u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1885 37),Z5417,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2855 u103 103),Z6569,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3722,(R (R Z7591 u21 21) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4112,Z7790,(R u1 Z39 1)⟩,⟨Z1254,Z4728,Z1254,Z1254⟩,⟨(R u108 Z2203 108),(R Z5737 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3160,Z6851,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z434 65),Z4278,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u30 30),(R Z5084 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3295,Z7143,Z3295,Z3295⟩⟩,⟨⟨Z621,Z4450,Z621,Z621⟩,⟨(R u80 Z1651 80),Z5244,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2714 37),(R (R Z6414 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3566,(R (R (R Z7320 u21 21) u85 85) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u82 Z921 82),(R Z4594 u112 112),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1937 101),(R Z5481 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),Z6662,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3810,(R (R Z7618 u21 21) u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,Z7846,(R u1 Z100 1)⟩,⟨(R u94 (R u82 Z1350 82) 94),Z4925,(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5774 u36 36),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3195,Z6883,Z3195,Z3195⟩⟩,⟨⟨Z481,Z4312,Z481,Z481⟩,⟨(R u94 Z1538 94),(R Z5131 u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6158,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3322,Z7178,Z3322,Z3322⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4488 u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1756,Z5290,Z1756,Z1756⟩,⟨Z2784,(R Z6454 u88 88),Z2784,Z2784⟩,⟨Z3614,Z7356,Z3614,Z3614⟩⟩,⟨⟨(R u27 Z951 27),Z4626,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5545 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),Z6738,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3861,(R Z7652 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4184,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z4993,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z5814,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3233,Z7060,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z544 91),Z4364,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1554 27),Z5170,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2577 82),Z6216,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3380,(R Z7228 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z751 80),Z4532,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1815,(R Z5376 u36 36),Z1815,Z1815⟩,⟨Z2806,Z6536,Z2806,Z2806⟩,⟨Z3661,Z7383,Z3661,Z3661⟩⟩,⟨⟨(R u52 Z1008 52),(R (R Z4660 u56 56) u112 112),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2134,Z5596,Z2134,Z2134⟩,⟨(R u121 Z2981 121),Z6762,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨Z3891,(R Z7685 u88 88),Z3891,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,Z7768,(R u65 Z26 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4702,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2163,Z5705,Z2163,Z2163⟩,⟨(R u57 Z3118 57),(R Z6820 u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4248,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z5059,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u112 112),Z5964,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3270,(R Z7116 u88 88),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z596 80),Z4414,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1603,(R Z5218 u56 56),Z1603,Z1603⟩,⟨Z2646,Z6271,Z2646,Z2646⟩,⟨Z3465,Z7266,Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4570 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1892 101),Z5434,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2887,Z6581,Z2887,Z2887⟩,⟨Z3750,(R (R Z7596 u21 21) u85 85),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,Z7805,(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4905,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2211,Z5750,Z2211,Z2211⟩,⟨Z3179,Z6860,Z3179,Z3179⟩⟩,⟨⟨(R u65 Z447 65),(R Z4288 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1489,Z5107,Z1489,Z1489⟩,⟨Z2420,(R (R Z6117 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3303,Z7150,Z3303,Z3303⟩⟩,⟨⟨(R Z643 u5 5),Z4460,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5251 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z6420 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3574,(R (R Z7326 u21 21) u85 85),Z3574,Z3574⟩⟩,⟨⟨(R u82 Z925 82),Z4602,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 Z1960 37),(R Z5492 u112 112),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2935 121),Z6680,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3817,(R (R Z7624 u21 21) u85 85),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1365 27),Z4934,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z5779 u36 36) u56 56),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u94 Z3199 94),Z7043,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z506,Z4336,Z506,Z506⟩,⟨(R u94 Z1542 94),(R Z5144 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u57 Z2497 57),Z6171,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3337,Z7183,Z3337,Z3337⟩⟩,⟨⟨(R u94 Z703 94),Z4504,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1762,(R Z5323 u56 56),Z1762,Z1762⟩,⟨Z2793,(R Z6464 u88 88),Z2793,Z2793⟩,⟨Z3620,Z7361,Z3620,Z3620⟩⟩,⟨⟨(R u91 Z967 91),Z4638,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u72 Z2056 72),(R (R Z5568 u56 56) u112 112),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2953 57),Z6745,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3868,(R Z7658 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4196,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1391 91),Z5000,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,(R (R Z5848 u56 56) u112 112),Z2329,Z2329⟩,⟨Z3241,Z7067,Z3241,Z3241⟩⟩,⟨⟨(R u91 Z554 91),Z4372,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1564 27),(R Z5175 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2587 82),Z6230,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3388,(R Z7233 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z755 80),(R Z4539 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1848,(R Z5381 u36 36),Z1848,Z1848⟩,⟨(R Z2827 u56 56),Z6546,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3670,Z7389,Z3670,Z3670⟩⟩,⟨⟨Z1095,(R Z4667 u112 112),Z1095,Z1095⟩,⟨(R Z2140 u44 44),(R (R Z5613 u36 36) u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6769,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z4054,Z7738,Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4066,Z7745,(R u1 Z7 1)⟩,⟨Z1154,(R Z4678 u56 56),Z1154,Z1154⟩,⟨Z2148,(R (R Z5634 u56 56) u112 112),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6778,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4214 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1396 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,(R Z5853 u56 56),Z2345,Z2345⟩,⟨Z3252,(R (R Z7101 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z567,(R Z4384 u36 36),Z567,Z567⟩,⟨(R u27 Z1572 27),(R Z5183 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2600 52),Z6253,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3433,Z7251,Z3433,Z3433⟩⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨Z1857,(R Z5404 u56 56),Z1857,Z1857⟩,⟨Z2837,Z6558,Z2837,Z2837⟩,⟨Z3696,(R (R (R Z7572 u21 21) u85 85) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,Z7775,(R u65 Z31 65)⟩,⟨Z1203,(R Z4714 u56 56),Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R Z5716 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3138 121),Z6840,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z386 72),Z4258,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1427 91),Z5068,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z5990,Z2382,Z2382⟩,⟨Z3280,Z7134,Z3280,Z3280⟩⟩,⟨⟨Z605,(R Z4430 u36 36),Z605,Z605⟩,⟨(R (R Z1630 u16 16) u30 30),Z5227,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R (R Z6401 u21 21) u85 85) u88 88),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3539,Z7278,Z3539,Z3539⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4580 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1902 101),Z5461,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6600,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3762,(R (R Z7603 u21 21) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4134,Z7815,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1307,(R Z4914 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2257 108),(R Z5759 u36 36),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3184 u30 30),Z6872,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z466,(R Z4298 u56 56),Z466,Z466⟩,⟨(R u94 Z1531 94),Z5115,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6131,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R Z3313 u112 112),Z7164,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨Z1712,(R Z5258 u36 36),Z1712,Z1712⟩,⟨Z2771,(R (R Z6432 u21 21) u85 85),Z2771,Z2771⟩,⟨Z3586,(R Z7334 u88 88),Z3586,Z3586⟩⟩,⟨⟨(R u82 Z932 82),Z4612,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),Z6704,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3833,(R (R Z7632 u21 21) u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1379 91),(R Z4975 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),(R (R Z5785 u36 36) u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u94 Z3204 94),Z7050,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z511,Z4350,Z511,Z511⟩,⟨(R u94 Z1547 94),(R Z5154 u36 36),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2541,(R Z6188 u88 88),Z2541,Z2541⟩,⟨Z3353,(R (R Z7218 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z716 94),Z4518,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1788 u36 36),Z5339,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2798,(R Z6474 u88 88),Z2798,Z2798⟩,⟨Z3639,Z7368,Z3639,Z3639⟩⟩,⟨⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),Z5578,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),(R Z6752 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z3879,(R Z7665 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,Z7756,(R u65 Z19 65)⟩,⟨Z1158,Z4686,Z1158,Z1158⟩,⟨(R u108 Z2155 108),(R Z5649 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3090 108),(R (R Z6810 u21 21) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z4226 u112 112),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1400 27),(R Z5029 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),(R Z5869 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3260,(R (R Z7106 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4394 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1586 91),(R Z5188 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6257,Z2632,Z2632⟩,⟨Z3441,Z7256,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4556 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1878 37),(R Z5414 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2847,Z6564,Z2847,Z2847⟩,⟨Z3716,(R (R (R Z7577 u21 21) u85 85) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R Z4107 u56 56),Z7786,Z35⟩,⟨(R (R Z1225 u8 8) u56 56),Z4722,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R (R Z5734 u56 56) u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3150 121),Z6846,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z406,Z4270,Z406,Z406⟩,⟨Z1446,(R Z5081 u112 112),Z1446,Z1446⟩,⟨Z2392,Z5997,Z2392,Z2392⟩,⟨Z3291,Z7139,Z3291,Z3291⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4442 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u80 Z1642 80),(R Z5237 u36 36),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2700,(R (R Z6410 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3551,Z7285,Z3551,Z3551⟩⟩,⟨⟨(R u82 Z913 82),(R Z4588 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1933 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2915 57),Z6624,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3795,(R (R Z7609 u21 21) u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,Z7836,(R u1 Z91 1)⟩,⟨(R Z1331 u18 18),Z4921,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2264 108),(R (R Z5771 u36 36) u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3192,Z6877,Z3192,Z3192⟩⟩,⟨⟨Z474,Z4306,Z474,Z474⟩,⟨(R u94 Z1535 94),Z5124,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2443,Z6137,Z2443,Z2443⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩,⟨⟨Z678,Z4482,Z678,Z678⟩,⟨(R Z1737 u38 38),(R Z5278 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6442 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7340 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z2011,Z5529,Z2011,Z2011⟩,⟨Z2946,Z6731,Z2946,Z2946⟩,⟨Z3858,(R Z7647 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z139,Z4178,Z139,Z139⟩,⟨(R u91 Z1383 91),Z4988,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),(R Z5799 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3219,(R Z7056 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z522 27),Z4358,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1551 94),Z5162,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2555 52),Z6201,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3375,(R (R Z7224 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),(R Z4526 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1812 u103 103),Z5370,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2803,Z6533,Z2803,Z2803⟩,⟨Z3645,Z7374,Z3645,Z3645⟩⟩,⟨⟨Z989,(R Z4656 u112 112),Z989,Z989⟩,⟨Z2112,(R Z5591 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z6758,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z3883,(R Z7679 u88 88),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u36 36),Z7761,(R u65 Z23 65)⟩,⟨Z1194,(R Z4696 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2159 108),Z5675,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3105,(R (R Z6816 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z300,Z4242,Z300,Z300⟩,⟨(R u27 Z1404 27),(R Z5040 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,Z5958,Z2365,Z2365⟩,⟨Z3265,(R Z7112 u88 88),Z3265,Z3265⟩⟩,⟨⟨(R u80 Z592 80),(R Z4408 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1596 91),Z5192,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),Z6262,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3460,Z7262,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4564 u36 36) u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5421 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2856 u103 103),Z6570,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3743,(R (R Z7592 u21 21) u85 85),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4114,Z7795,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4730,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),(R Z5747 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3166,Z6853,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z437 65),Z4280,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1476 94),Z5085,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2403,Z6022,Z2403,Z2403⟩,⟨Z3297,Z7144,Z3297,Z3297⟩⟩,⟨⟨Z630,(R Z4454 u56 56),Z630,Z630⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5245,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2722 u21 21),(R (R Z6416 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3569,(R (R Z7322 u21 21) u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u82 Z922 82),(R Z4596 u112 112),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1939 101),Z5487,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),Z6677,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3811,(R (R Z7620 u21 21) u85 85),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4150 u36 36),Z7847,(R u1 Z101 1)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z4927 u36 36),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z5775 u36 36) u56 56),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3196,Z7037,Z3196,Z3196⟩⟩,⟨⟨Z484,Z4314,Z484,Z484⟩,⟨(R u94 Z1539 94),(R Z5134 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6162,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z698 80),Z4490,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1759,(R Z5293 u112 112),Z1759,Z1759⟩,⟨Z2790,(R Z6458 u88 88),Z2790,Z2790⟩,⟨Z3615,Z7357,Z3615,Z3615⟩⟩,⟨⟨(R u27 Z954 27),Z4632,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5546 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),Z6739,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3863,(R Z7654 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4186,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),Z4994,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R (R Z5819 u56 56) u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3234,Z7062,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z546 91),Z4366,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1558 27),(R Z5172 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,Z6221,Z2584,Z2584⟩,⟨Z3382,(R Z7229 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z752 80),Z4534,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1817 u103 103),(R Z5377 u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2817,Z6538,Z2817,Z2817⟩,⟨Z3663,Z7385,Z3663,Z3663⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4662 u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2135,(R Z5601 u112 112),Z2135,Z2135⟩,⟨(R u121 Z2982 121),Z6763,(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨Z3892,Z7733,Z3892,Z3892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,Z7770,(R u65 Z27 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4704,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2168,(R Z5708 u36 36),Z2168,Z2168⟩,⟨(R u57 Z3123 57),(R Z6821 u88 88),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4250,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1423 91),Z5060,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u112 112),Z5965,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3271,Z7128,Z3271,Z3271⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4416,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨(R u52 Z2649 52),Z6273,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3483,Z7267,Z3483,Z3483⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4572 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1893 101),(R Z5439 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2888,Z6584,Z2888,Z2888⟩,⟨Z3756,(R (R Z7597 u21 21) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4122,Z7806,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4907,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z5751,Z2222,Z2222⟩,⟨(R Z3180 u30 30),Z6861,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4290,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),(R Z5108 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R (R Z6118 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3305,Z7158,Z3305,Z3305⟩⟩,⟨⟨(R Z644 u5 5),Z4462,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5252,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6425 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3575,(R (R Z7329 u21 21) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u82 Z927 82),Z4604,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1961 37),(R Z5493 u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2937 121),Z6682,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3820,(R (R Z7625 u21 21) u85 85),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1369 27),Z4935,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5780 u36 36),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u94 Z3200 94),Z7044,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z507,Z4340,Z507,Z507⟩,⟨(R u94 Z1543 94),(R Z5148 u36 36),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2516 121),(R (R Z6181 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,Z7186,Z3339,Z3339⟩⟩,⟨⟨Z704,Z4506,Z704,Z704⟩,⟨Z1763,(R Z5333 u112 112),Z1763,Z1763⟩,⟨Z2794,(R Z6469 u88 88),Z2794,Z2794⟩,⟨Z3632,Z7362,Z3632,Z3632⟩⟩,⟨⟨(R u91 Z970 91),Z4640,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2058 u103 103) u112 112),(R Z5569 u112 112),(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),Z6746,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3873,(R Z7659 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4198,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1392 91),(R Z5002 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,(R (R Z5849 u56 56) u112 112),Z2335,Z2335⟩,⟨Z3245,(R (R (R Z7095 u21 21) u85 85) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z557 91),Z4374,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1565 27),(R Z5176 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u116 116),Z6232,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3390,(R Z7235 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z757 80),(R Z4540 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u108 Z1849 108),(R (R Z5399 u56 56) u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2829 u56 56),Z6548,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3689,Z7391,Z3689,Z3689⟩⟩,⟨⟨(R u6 Z1111 6),(R Z4668 u112 112),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z2141 u44 44),(R Z5615 u36 36),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6770,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z4056,Z7739,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,Z7746,(R u1 Z9 1)⟩,⟨Z1155,(R Z4680 u56 56),Z1155,Z1155⟩,⟨Z2150,(R Z5636 u112 112),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z191,(R Z4216 u36 36),Z191,Z191⟩,⟨(R u27 Z1397 27),(R Z5019 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,(R Z5857 u56 56),Z2348,Z2348⟩,⟨Z3257,(R (R Z7102 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z579,Z4386,Z579,Z579⟩,⟨(R u91 Z1580 91),Z5184,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2601 52),Z6254,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3434,Z7252,Z3434,Z3434⟩⟩,⟨⟨Z768,Z4550,Z768,Z768⟩,⟨(R u108 Z1859 108),(R Z5408 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,Z6560,Z2839,Z2839⟩,⟨Z3707,(R (R (R Z7573 u21 21) u85 85) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,Z7782,(R u65 Z32 65)⟩,⟨Z1206,(R Z4716 u56 56),Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R Z5718 u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3142 121),Z6842,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4262,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1428 91),(R Z5069 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,Z5992,Z2385,Z2385⟩,⟨Z3283,Z7135,Z3283,Z3283⟩⟩,⟨⟨(R u108 Z606 108),Z4434,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1631 u16 16),(R Z5228 u112 112),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R (R Z6402 u21 21) u85 85) u88 88),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3545,Z7280,Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4582 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1903 101),Z5462,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2909 u88 88),Z6606,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3763,(R (R Z7604 u21 21) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4135,Z7817,Z88⟩,⟨(R (R Z1328 u18 18) u30 30),Z4916,(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R u108 Z2258 108),(R (R Z5768 u36 36) u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3186,Z6873,Z3186,Z3186⟩⟩,⟨⟨Z471,(R Z4300 u56 56),Z471,Z471⟩,⟨(R u94 Z1532 94),(R Z5120 u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2434 u103 103),Z6132,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3314 u112 112),Z7165,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z670,Z4472,Z670,Z670⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5261 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6438 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3589,(R Z7335 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u82 Z933 82),Z4614,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),Z6708,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3835,(R Z7643 u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1380 91),Z4979,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),(R Z5787 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3205,Z7051,Z3205,Z3205⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u94 Z1548 94),(R Z5155 u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 Z2544 52),Z6196,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3359,(R (R Z7219 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨(R Z1789 u36 36),(R Z5356 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2800,(R Z6482 u88 88),Z2800,Z2800⟩,⟨Z3641,Z7369,Z3641,Z3641⟩⟩,⟨⟨(R u91 Z980 91),(R Z4650 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),(R Z5588 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z6754,(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨Z3880,(R Z7673 u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4078,Z7757,(R u65 Z20 65)⟩,⟨(R Z1170 u21 21),Z4688,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2156 108),Z5650,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u108 Z3094 108),(R (R Z6812 u21 21) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R Z4228 u112 112),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1401 27),Z5034,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),(R Z5870 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3262,(R Z7108 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R Z589 u44 44),(R Z4396 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1590 91),(R Z5189 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2633,Z6258,Z2633,Z2633⟩,⟨Z3443,Z7257,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z806 80),(R Z4558 u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1879 37),Z5415,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2850,Z6566,Z2850,Z2850⟩,⟨Z3718,(R (R Z7588 u21 21) u85 85),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4108 u56 56),Z7788,(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4724,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2200 108),(R Z5735 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3155,Z6847,Z3155,Z3155⟩⟩,⟨⟨(R u1 Z411 1),Z4272,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,Z5082,Z1447,Z1447⟩,⟨Z2395,Z6008,Z2395,Z2395⟩,⟨Z3292,Z7140,Z3292,Z3292⟩⟩,⟨⟨(R u108 Z611 108),(R Z4444 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z5240 u112 112),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u37 Z2703 37),(R (R Z6412 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,Z7286,Z3563,Z3563⟩⟩,⟨⟨(R u82 Z918 82),Z4590,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1934 101),(R Z5472 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2917 57),Z6626,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3799,(R (R Z7610 u21 21) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,Z7840,(R u1 Z92 1)⟩,⟨(R u94 (R u82 Z1344 82) 94),Z4923,(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R u108 Z2265 108),(R (R Z5772 u36 36) u112 112),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u94 Z3193 94),Z6881,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z475,Z4308,Z475,Z475⟩,⟨(R u94 Z1536 94),Z5125,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2449,Z6146,Z2449,Z2449⟩,⟨Z3319,(R (R Z7175 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u6 Z680 6),Z4484,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1752,(R Z5285 u112 112),Z1752,Z1752⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6443 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3596,Z7353,Z3596,Z3596⟩⟩,⟨⟨(R u27 Z941 27),(R Z4622 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5538 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3859,(R Z7649 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,Z4180,Z141,Z141⟩,⟨(R u91 Z1384 91),Z4989,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),(R Z5812 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3231,Z7058,Z3231,Z3231⟩⟩,⟨⟨(R u27 Z531 27),Z4360,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1552 94),Z5167,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2573,Z6202,Z2573,Z2573⟩,⟨Z3376,(R (R Z7225 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨(R Z747 u16 16),(R Z4528 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1813 u103 103),Z5372,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2804,Z6534,Z2804,Z2804⟩,⟨Z3649,Z7375,Z3649,Z3649⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z4658 u56 56) u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2117,Z5593,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z6759,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨Z3885,(R Z7680 u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4086,Z7762,(R u65 Z24 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4698,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2160,(R (R Z5689 u56 56) u112 112),Z2160,Z2160⟩,⟨(R u57 Z3106 57),(R (R Z6817 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4244,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1420,(R Z5052 u56 56),Z1420,Z1420⟩,⟨Z2374,Z5961,Z2374,Z2374⟩,⟨Z3267,(R Z7113 u88 88),Z3267,Z3267⟩⟩,⟨⟨Z593,Z4410,Z593,Z593⟩,⟨(R u91 Z1597 91),Z5214,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),Z6264,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3462,Z7263,Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4566 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1890 101),Z5426,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2857 u103 103),Z6572,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3746,(R (R Z7594 u21 21) u85 85),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4116,Z7796,(R u6 (R u1 Z42 1) 6)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R Z5748 u56 56),Z2207,Z2207⟩,⟨Z3172,Z6855,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z441 65),Z4282,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1477 94),(R Z5098 u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2406,Z6106,Z2406,Z2406⟩,⟨Z3299,Z7146,Z3299,Z3299⟩⟩,⟨⟨(R Z640 u5 5),(R Z4456 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5248 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z6417 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3570,(R (R Z7323 u21 21) u85 85),Z3570,Z3570⟩⟩,⟨⟨(R u82 Z923 82),Z4598,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1957 u70 70),(R (R Z5490 u56 56) u112 112),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u121 Z2932 121),Z6678,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3814,(R (R Z7621 u21 21) u85 85),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4152 u36 36),Z7852,(R u1 Z103 1)⟩,⟨(R u94 Z1352 94),Z4928,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5776 u36 36),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u94 Z3197 94),(R (R Z7040 u21 21) u85 85),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z495,Z4326,Z495,Z495⟩,⟨(R u94 Z1540 94),Z5135,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6166,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3331,Z7180,Z3331,Z3331⟩⟩,⟨⟨(R u94 (R u80 Z700 80) 94),(R Z4500 u56 56),(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨Z1760,(R (R Z5294 u56 56) u112 112),Z1760,Z1760⟩,⟨Z2791,(R Z6460 u88 88),Z2791,Z2791⟩,⟨Z3616,Z7359,Z3616,Z3616⟩⟩,⟨⟨(R u27 Z956 27),(R Z4634 u56 56),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5548 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),Z6742,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3864,(R Z7655 u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4188,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),(R Z4995 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),(R (R Z5839 u56 56) u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3239,Z7065,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z548 91),Z4368,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1559 27),(R Z5173 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2585 82),Z6222,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3384,(R Z7230 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z753 80),Z4536,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1845,(R (R Z5378 u36 36) u56 56),Z1845,Z1845⟩,⟨Z2821,Z6540,Z2821,Z2821⟩,⟨Z3665,Z7386,Z3665,Z3665⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4664 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2136,(R Z5608 u36 36),Z2136,Z2136⟩,⟨Z2998,(R (R Z6766 u21 21) u85 85),Z2998,Z2998⟩,⟨Z4050,Z7735,Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4094 u112 112),Z7771,(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),Z4708,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,(R (R Z5710 u36 36) u112 112),Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R Z6823 u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4252,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1424 91),Z5061,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u112 112),(R (R Z5977 u21 21) u85 85),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3274,Z7129,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z602 80),Z4420,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5221,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u52 Z2651 52),Z6276,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3527,Z7269,Z3527,Z3527⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z4574 u36 36) u56 56),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1898 101),Z5441,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2893,Z6590,Z2893,Z2893⟩,⟨Z3758,(R (R Z7599 u21 21) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,Z7807,(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4908,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),Z5752,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3181 u30 30),Z6862,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z455,Z4292,Z455,Z455⟩,⟨(R u94 Z1527 94),Z5110,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z6122 u88 88),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3308,Z7160,Z3308,Z3308⟩⟩,⟨⟨Z665,Z4464,Z665,Z665⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5253,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6426 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3577,(R (R Z7330 u21 21) u85 85),Z3577,Z3577⟩⟩,⟨⟨(R u82 Z929 82),(R Z4606 u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1962 37),(R Z5503 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2938 121),Z6683,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3823,(R (R Z7626 u21 21) u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4162 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1372 27),(R Z4962 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2276,(R Z5782 u36 36),Z2276,Z2276⟩,⟨Z3201,Z7045,Z3201,Z3201⟩⟩,⟨⟨Z508,(R Z4342 u112 112),Z508,Z508⟩,⟨(R u94 Z1544 94),(R (R Z5150 u36 36) u112 112),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2525 121),(R (R Z6182 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3341,Z7187,Z3341,Z3341⟩⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z4510,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1765,Z5335,Z1765,Z1765⟩,⟨Z2795,(R Z6470 u88 88),Z2795,Z2795⟩,⟨Z3633,Z7364,Z3633,Z3633⟩⟩,⟨⟨(R u91 Z971 91),Z4642,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),(R Z5570 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),Z6747,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3874,(R Z7661 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4200,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1393 91),(R Z5005 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z5850 u112 112),Z2336,Z2336⟩,⟨Z3246,(R (R Z7097 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z558 91),Z4378,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1566 27),(R Z5177 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R (R Z6241 u21 21) u85 85),Z2594,Z2594⟩,⟨Z3415,(R Z7236 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z758 80),Z4542,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1851,(R Z5400 u112 112),Z1851,Z1851⟩,⟨(R Z2830 u56 56),Z6549,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3690,(R (R (R Z7568 u21 21) u85 85) u88 88),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4670 u112 112),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u108 Z2144 108),(R Z5616 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6771,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z4058,Z7740,Z4058,Z4058⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34571 ok34571)
