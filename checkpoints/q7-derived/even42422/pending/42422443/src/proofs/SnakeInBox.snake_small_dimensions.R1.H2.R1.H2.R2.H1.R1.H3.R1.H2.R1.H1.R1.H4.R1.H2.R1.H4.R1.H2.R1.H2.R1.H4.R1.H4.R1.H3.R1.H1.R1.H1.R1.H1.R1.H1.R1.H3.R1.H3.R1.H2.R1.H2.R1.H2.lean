import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s12647 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953575611) (lf 2072701) (lf 1071977669606621276)) (node (lf 46732801155093) (lf 184724396580942) (lf 3195179) (lf 1153006176398475290)) (node (lf 8117414157133615939732) (lf 9371950412022486253726) (lf 13087473688) (lf 1044938477575929876)) (node (lf 105015240155279) (lf 61030076833839) (lf 12013928588) (lf 108863462965318))) (node (node (lf 1006706695) (lf 2654292) (lf 115457138711704186634616894) (lf 8559955857719852957704)) (node (lf 10671546515) (lf 134155184283796) (lf 3293509) (lf 1933452)) (node (lf 122606352326799) (lf 15772475619) (lf 16913031292) (lf 8781650059574266019860)) (node (lf 1466515) (lf 15906709681) (lf 891811142442729492) (lf 1933500))) (node (node (lf 110512261111941) (lf 1695949) (lf 17249050849) (lf 999895883427069960)) (node (lf 720660063086346376) (lf 16846135515) (lf 3359063) (lf 1062934183984447502)) (node (lf 123708011454617) (lf 131407143526599) (lf 123156577386536) (lf 130852219371546)) (node (lf 9076653869361316282518) (lf 1728691) (lf 12013797408) (lf 1071986466974711878))) (node (node (lf 1216014782356905990) (lf 7449747535) (lf 3260687) (lf 8560289124092278980616)) (node (lf 18143888236565) (lf 9298167940976811278492) (lf 3309929) (lf 9445777878926756741134)) (node (lf 1384489) (lf 15638241449) (lf 8412670153098246389800) (lf 1071944679627030560)) (node (lf 1531963) (lf 974935) (lf 1071965574978715718) (lf 130857453863016)))) (node (node (node (lf 1597573) (lf 12819226783) (lf 139105067180221) (lf 130857722298419)) (node (lf 99516339658901) (lf 5839151123) (lf 3424567) (lf 1540236)) (node (lf 52229017165851) (lf 70925010329681) (lf 13087653934) (lf 8560181044298291658772)) (node (lf 1071961176731410598) (lf 17114718439) (lf 127555362455656) (lf 14765391964))) (node (node (lf 9597689991) (lf 1468229558850871302) (lf 9408965512754617893054) (lf 7305604282303086018568)) (node (lf 1253401) (lf 122609976631495) (lf 3162443) (lf 1071977666989375580)) (node (lf 8191210140627843104918) (lf 860261) (lf 109964250579008) (lf 720660608143589402)) (node (lf 1098979476296319124) (lf 111830139851395718072385586) (lf 999897533499818004) (lf 129757942874216))) (node (node (lf 900812293645844612) (lf 1794255) (lf 3195139) (lf 129754989658120)) (node (lf 50031738724379) (lf 14967070875) (lf 3539287) (lf 11812323342)) (node (lf 124256760676515) (lf 9076870068535266164902) (lf 139650057355316) (lf 1071986464021921818)) (node (lf 3825541145) (lf 8121131093) (lf 1466544) (lf 129757136781392))) (node (node (lf 783713206178758790) (lf 5302181903) (lf 3227925) (lf 1071986462813962248)) (node (lf 88521223397517) (lf 69825498701855) (lf 3391859) (lf 84672327663636)) (node (lf 10920940896786378440712) (lf 1925227) (lf 806225706286743560) (lf 130852622024736)) (node (lf 1126004372998078618) (lf 2023639) (lf 130853897093200) (lf 1062971572614840412)))) (node (node (node (lf 1597587) (lf 1441222253865271328) (lf 141304224653501) (lf 129751768432648)) (node (lf 7822230218758660702340) (lf 7852499029) (lf 3506491) (lf 1071965572361470022)) (node (lf 52231030448159) (lf 70925010214945) (lf 1638595) (lf 129752304844820)) (node (lf 12953460905) (lf 140203773452463) (lf 806225706689396750) (lf 15973351534))) (node (node (lf 11208351879) (lf 128106595147913) (lf 70927023808577) (lf 792721504474497032)) (node (lf 10330428900450345598996) (lf 1794139) (lf 3342667) (lf 1071984264059142248)) (node (lf 53330676293661) (lf 134155989721314) (lf 125357748936804) (lf 12617728026)) (node (lf 1564857) (lf 2007251) (lf 103366106759194) (lf 15839313990))) (node (node (lf 1171595) (lf 1925259) (lf 3547567) (lf 990866690986868744)) (node (lf 87421711769747) (lf 12839366271999406669852) (lf 3342685) (lf 120955809267726)) (node (lf 3154452519) (lf 66527500754985) (lf 123159530176596) (lf 12617777184)) (node (lf 12416622761) (lf 16712114357) (lf 120958896988252) (lf 130857722298448))) (node (node (lf 7600842271574514024582) (lf 16040714439) (lf 3162395) (lf 1044913188271620110)) (node (lf 121506572230797) (lf 105785658228184424664121374) (lf 3449251) (lf 8560009907512451268628)) (node (lf 1044936280432255142) (lf 16040960235) (lf 891811141637423112) (lf 8781641058972081029152)) (node (lf 1135012671898730652) (lf 9445854497302812360888) (lf 15570108467) (lf 8781695135152958406748)))) (node (node (node (lf 10000343173) (lf 9445602264933327044768) (lf 139104127525053) (lf 5903624711100845686792)) (node (lf 5838725143) (lf 134705007206549) (lf 3178821) (lf 130851279847504)) (node (lf 86441664369572614550798358) (lf 140752589668512) (lf 15033983072) (lf 130851816718356)) (node (lf 417811) (lf 16040960177) (lf 990890333842407438) (lf 1540176))) (node (node (lf 145138219294726) (lf 127556839325832) (lf 70926620958785) (lf 8117288043145546956808)) (node (lf 101715631349909) (lf 6241869851) (lf 3293521) (lf 1062930885449515022)) (node (lf 106113677910173) (lf 61029942616135) (lf 1144050657881211000) (lf 10335420442)) (node (lf 1564851) (lf 2056419) (lf 135805524983834) (lf 8781641079862801956934))) (node (node (lf 112159649513604) (lf 15906480269) (lf 3326217) (lf 127552476479496)) (node (lf 8043492070650799079562) (lf 139103322218653) (lf 3408231) (lf 130851414065166)) (node (lf 15503532199) (lf 15638257833) (lf 7084306412609045069848) (lf 10738073632)) (node (lf 12953526425) (lf 16443547829) (lf 13289021510) (lf 130856648556636))) (node (node (lf 10403094675) (lf 16040714383) (lf 3490079) (lf 84671791235098)) (node (lf 103914386137229) (lf 122610245099679) (lf 3219847) (lf 11812372500)) (node (lf 163834346553390) (lf 16980484331) (lf 999897532694511624) (lf 1062977066146529312)) (node (lf 4362592287) (lf 8523833403) (lf 2023660) (lf 1071986469256413288))))) (node (node (node (node (lf 17314234374) (lf 12953575599) (lf 141304224768237) (lf 1071978769118249054)) (node (lf 10182836931263069331474) (lf 22549364817) (lf 3309867) (lf 96767761809440)) (node (lf 8117414157133615890572) (lf 1843297) (lf 13087506460) (lf 129754989756436)) (node (lf 131403519221903) (lf 69826438291503) (lf 108863664783430) (lf 13288996934))) (node (node (lf 4764803079) (lf 2654308) (lf 141304358887647) (lf 1062930885046861832)) (node (lf 10671546503) (lf 1761367) (lf 3342661) (lf 15973056622)) (node (lf 87421577519247) (lf 15504007331) (lf 17047249022) (lf 1062977065341222932)) (node (lf 11363716797751741530132) (lf 17248919729) (lf 98416223453204) (lf 15973449838))) (node (node (lf 110512261243017) (lf 1679555) (lf 17249050817) (lf 1044931879700856840)) (node (lf 828750302635278484) (lf 14832853147) (lf 3408215) (lf 87970459942926)) (node (lf 864779649745649816) (lf 9076870068535266394310) (lf 125355600674856) (lf 1062970468674011162)) (node (lf 4362543157) (lf 9224480056518695862450) (lf 129753109913632) (lf 14764703824))) (node (node (lf 1216014783430647814) (lf 5436465167) (lf 3326223) (lf 1062971566977695752)) (node (lf 51129505521691) (lf 9298154428528259072156) (lf 3285391) (lf 1071986463216615438)) (node (lf 2751782921) (lf 16712016073) (lf 8412670159695316156468) (lf 120957017227296)) (node (lf 11585104751532957909018) (lf 2040055) (lf 127555362160720) (lf 15973843054)))) (node (node (node (lf 1204359) (lf 1441222253865320504) (lf 141304224719085) (lf 130857722863726)) (node (lf 117108525703317) (lf 14295916691) (lf 3506487) (lf 108861047046214)) (node (lf 18144022421519) (lf 53332689952801) (lf 13087703092) (lf 8781541973183208931348)) (node (lf 106114751783081) (lf 16040911023) (lf 15839158412) (lf 14899609694))) (node (node (lf 10134560903) (lf 7896134315035445444742) (lf 2105473) (lf 693629114774667272)) (node (lf 18143619768329) (lf 1108007568553951382) (lf 3195211) (lf 1071978766501003358)) (node (lf 1318945) (lf 958565) (lf 1008913531800387648) (lf 87971265249306)) (node (lf 516153) (lf 2023669) (lf 129754385776660) (lf 13288210502))) (node (node (lf 900812294652502150) (lf 1794243) (lf 3318163) (lf 8117459179931387346952)) (node (lf 50031738740763) (lf 9224371956933029675162) (lf 3178845) (lf 1044931880103510030)) (node (lf 434217) (lf 9076870067985174806694) (lf 14228717652) (lf 96767761317920)) (node (lf 8120639529) (lf 8121131061) (lf 130853897633902) (lf 129757271015504))) (node (node (lf 927828394254614662) (lf 7449862223) (lf 3277077) (lf 96766553849870)) (node (lf 103914654638235) (lf 52232909938719) (lf 3252619) (lf 8559982885914686996500)) (node (lf 97318121824393) (lf 8255299691) (lf 806229004821676040) (lf 8191345248612301635616)) (node (lf 139100906021021) (lf 2039929) (lf 140749501890640) (lf 8781650099156684619868)))) (node (node (node (lf 1597603) (lf 106115557105825) (lf 141304224522429) (lf 8559928836122088685576)) (node (lf 7822230220957683957892) (lf 6241820693) (lf 3350935) (lf 1146960)) (node (lf 52228882915343) (lf 141302345490653) (lf 14228676692) (lf 120956211920916)) (node (lf 105564995961000) (lf 9372022478413690945710) (lf 806229005224329230) (lf 1044956071641022556))) (node (node (lf 13355835527) (lf 15570903238) (lf 70927023611969) (lf 846764700002942984)) (node (lf 84122774184073) (lf 6376104027) (lf 3178833) (lf 1153052355886841966)) (node (lf 53330676293657) (lf 134156258156770) (lf 1117015865977405536) (lf 129754989805594)) (node (lf 1515687) (lf 2007219) (lf 891811142845382682) (lf 8191345269503022563398))) (node (node (lf 1269899) (lf 8634058124478226382986) (lf 3178761) (lf 999873890375827464)) (node (lf 102815008792731) (lf 12839492374438441861148) (lf 3162463) (lf 122055320911886)) (node (lf 6912548903) (lf 1621353597059760168) (lf 125359358771296) (lf 129754989854752)) (node (lf 12416622745) (lf 16980549861) (lf 135804451520604) (lf 122060555403356))) (node (node (lf 1812111379) (lf 13893165199) (lf 3195163) (lf 129751902683150)) (node (lf 88521223348365) (lf 123710025195679) (lf 3473785) (lf 1062937482922033172)) (node (lf 1044936279962468488) (lf 15906726115) (lf 98415418146824) (lf 1062971568588308512)) (node (lf 1135011022429913244) (lf 1153058410315284664) (lf 15570722920) (lf 1071986468451106908)))) (node (node (node (lf 10000375941) (lf 1630403) (lf 9445872513900345131196) (lf 7305577260705321746440)) (node (lf 10671562903) (lf 134155184283858) (lf 3195205) (lf 14765097052)) (node (lf 88521357615247) (lf 140752589652128) (lf 15302418532) (lf 8560280123490093989908)) (node (lf 1482931) (lf 16040927409) (lf 129751901954062) (lf 14765490268))) (node (node (lf 1188972293469052934) (lf 15570903176) (lf 17249067261) (lf 1062937482116726792)) (node (lf 101715094446217) (lf 6376087579) (lf 3342673) (lf 8781316789903305113614)) (node (lf 106113677910169) (lf 61029808136231) (lf 86871619387416) (lf 1044919782925271066)) (node (lf 1466535) (lf 2056371) (lf 1071955127940530202) (lf 9445723866517553774662))) (node (node (lf 112160656171146) (lf 1695823) (lf 3162383) (lf 15838806024)) (node (lf 8043618171440365453450) (lf 139103053717661) (lf 3457383) (lf 140747018862606)) (node (lf 15503515811) (lf 128108608430249) (lf 8486258962213521129496) (lf 990879885126402080)) (node (lf 16711688377) (lf 991351) (lf 990900781685899334) (lf 127558247841886))) (node (node (lf 7748434236364146507923) (lf 184724396580942) (lf 3178785) (lf 10335911962)) (node (lf 121506572181645) (lf 9371954918371161194702) (lf 3416479) (lf 990888684977618964)) (node (lf 1433647) (lf 16980484325) (lf 129754385678344) (lf 8781695102167609573408)) (node (lf 4228341791) (lf 17114833147) (lf 15973376110) (lf 4228341791))))) (node (node (node (node (lf 1106053) (lf 17114341567) (lf 141304224768221) (lf 129757942800488)) (node (lf 10182981046451145187346) (lf 5839167571) (lf 3391797) (lf 10738565152)) (node (lf 1302559) (lf 53332690051153) (lf 13087522846) (lf 108861583835156)) (node (lf 131403384938639) (lf 13503516619794991923246) (lf 12013633616) (lf 1441872))) (node (node (lf 1543626759) (lf 1630279) (lf 9445881521099734106302) (lf 9445399573259522048008)) (node (lf 14429708439) (lf 52232641372183) (lf 3162439) (lf 17181016192)) (node (lf 122606218076303) (lf 1876069) (lf 109964250382376) (lf 8781695095570539806740)) (node (lf 1098981675520925874) (lf 17248886961) (lf 12013699092) (lf 17181409408))) (node (node (lf 756688309476966532) (lf 1794253) (lf 17249018049) (lf 12617580552)) (node (lf 828750302635262088) (lf 14967070931) (lf 3473751) (lf 8560009904213916385294)) (node (lf 1008911880453079192) (lf 9076870068535266394278) (lf 98967723868206) (lf 1062971568185655322)) (node (lf 8120639541) (lf 2007157) (lf 129753110470688) (lf 1933392))) (node (node (lf 1216014783430770703) (lf 6375989319) (lf 3391763) (lf 1062977064535916552)) (node (lf 51129237069845) (lf 1826911) (lf 3309935) (lf 7305604288900155785236)) (node (lf 3825541129) (lf 16712016041) (lf 98415687041032) (lf 122056528871456)) (node (lf 1126004373065261234) (lf 2089207) (lf 15839158352) (lf 17181802624)))) (node (node (node (lf 1597575) (lf 1441222253865320480) (lf 141304224719069) (lf 135805659873390)) (node (lf 6641530511650192507012) (lf 1744981) (lf 3522871) (lf 13288702022)) (node (lf 34636831121423) (lf 70925010313297) (lf 13087752250) (lf 9932767252)) (node (lf 11879702697) (lf 17114718383) (lf 130853897338990) (lf 15570698344))) (node (node (lf 13355786375) (lf 8486430125394151096454) (lf 70927023841401) (lf 8559982879317617229832)) (node (lf 18143619751945) (lf 1108003719927611542) (lf 3260747) (lf 1153043559793819742)) (node (lf 53328528793625) (lf 1099008067021611234) (lf 1116999922857476160) (lf 8560009910810986151962)) (node (lf 93696104730989123072213014) (lf 2056437) (lf 135805524934676) (lf 999907975236288582))) (node (node (lf 900812294652502148) (lf 1925315) (lf 3326211) (lf 9445624753240890982408)) (node (lf 10404368998033204142098) (lf 1810525) (lf 3195229) (lf 12617629710)) (node (lf 827433) (lf 1908841) (lf 15034024032) (lf 11812470816)) (node (lf 8120639513) (lf 16980582645) (lf 108864269082694) (lf 1071978764487606352))) (node (node (lf 927837190347636870) (lf 6375989263) (lf 3326229) (lf 891790800940744718)) (node (lf 86322065875085) (lf 69825364418591) (lf 3375481) (lf 720657309608706068)) (node (lf 101716705222793) (lf 909419) (lf 98418102960136) (lf 8560280130087163756576)) (node (lf 139100905971869) (lf 13872528070710259515448) (lf 14765416540) (lf 9445732885811436437596)))) (node (node (node (lf 7158066364012550996100) (lf 141300197630113) (lf 139104664527069) (lf 1062927586511929352)) (node (lf 2080579607) (lf 12544308438262509879316) (lf 3522881) (lf 122055186694224)) (node (lf 52228882882575) (lf 141302345474209) (lf 14362894422) (lf 122055723565076)) (node (lf 434227) (lf 16040960233) (lf 103366106660878) (lf 13289095238))) (node (node (lf 1122313) (lf 13490503816) (lf 70926889590881) (lf 720650712538939400)) (node (lf 88520954929289) (lf 6241869907) (lf 3211601) (lf 81373390077966)) (node (lf 10625756950164884652056) (lf 134156258181349) (lf 1144037463741677664) (lf 8191246166121964421146)) (node (lf 1515671) (lf 2056439) (lf 12013748250) (lf 8560280150977884684358))) (node (node (lf 85771370446980) (lf 15906611405) (lf 3211529) (lf 129751499538440)) (node (lf 120407194837147) (lf 139103322218715) (lf 3318163) (lf 127552879132686)) (node (lf 6912598055) (lf 128108608659657) (lf 7822122132363240767512) (lf 108862389141536)) (node (lf 16711622837) (lf 16980549845) (lf 15839232179) (lf 127558113624156))) (node (node (lf 82814444134824463330082835) (lf 16040845519) (lf 3244315) (lf 9933258772)) (node (lf 103914654638221) (lf 123710025162911) (lf 3539321) (lf 8781370836397368541204)) (node (lf 8560118009301034123400) (lf 16846266603) (lf 12013600776) (lf 8781650066171335786528)) (node (lf 1135012671898681500) (lf 1153058410315186360) (lf 15570231400) (lf 1062977070307278942)))) (node (node (node (lf 81373256810629) (lf 1728707) (lf 70927023726687) (lf 666607517010395144)) (node (lf 10268893319) (lf 120960574963860) (lf 3227973) (lf 14899314782)) (node (lf 88521357582479) (lf 6913040483) (lf 15436636262) (lf 8781641052375011262484)) (node (lf 1532083) (lf 17248936113) (lf 806229005626982420) (lf 14899707998))) (node (node (lf 145138219417609) (lf 745551) (lf 17249067201) (lf 11812274184)) (node (lf 101715631349897) (lf 14967087323) (lf 3391829) (lf 846761401870663694)) (node (lf 123708011454623) (lf 108203214782563847118798886) (lf 102264782405656) (lf 129752707498010)) (node (lf 1466519) (lf 1859795) (lf 1112519960179884058) (lf 1062971571138445382))) (node (node (lf 918820095354028164) (lf 5436465223) (lf 3211535) (lf 8560280116893024223240)) (node (lf 8043618172539877081226) (lf 9298167940976811344076) (lf 3506535) (lf 1062970467868704782)) (node (lf 15503581351) (lf 16712016101) (lf 9150341748868272947224) (lf 999887084515360800)) (node (lf 12416524441) (lf 1040503) (lf 999907980940656710) (lf 15839510622))) (node (node (lf 1220629) (lf 184724396580942) (lf 3326241) (lf 999883789067599898)) (node (lf 121508719730837) (lf 8265145767599913156766) (lf 3359103) (lf 1044931880506163220)) (node (lf 7449468943) (lf 1135037413930598604) (lf 1071955126732570632) (lf 1071986464424575008)) (node (lf 8523341883) (lf 16980598971) (lf 999920075568562268) (lf 8523341883))))) (node (node (node (node (lf 1204357) (lf 12819325087) (lf 141304224768189) (lf 135805525622888)) (node (lf 117108525670547) (lf 6107619411) (lf 3408183) (lf 1441932)) (node (lf 18144022454287) (lf 53332690051105) (lf 13087604776) (lf 8191246162823429537812)) (node (lf 855780697969049742) (lf 13503584176538449985582) (lf 1466508) (lf 120958090969168))) (node (node (lf 4764852231) (lf 1468220762757849094) (lf 9445881518900173848766) (lf 5903651732698609958920)) (node (lf 7895918115861830975622) (lf 12618104422856248672278) (lf 3227975) (lf 1044956069225103452)) (node (lf 122606218043535) (lf 827491) (lf 109964250480692) (lf 1071986463619268628)) (node (lf 9002857885867424759956) (lf 140753462165680) (lf 990890334245060628) (lf 129757137567836))) (node (node (lf 900803497552822404) (lf 1695939) (lf 3162371) (lf 1044938476770623496)) (node (lf 32437673631771) (lf 16846151899) (lf 3490135) (lf 8781370833098833657870)) (node (lf 1008911880453062808) (lf 9076843046387410583718) (lf 123157382692916) (lf 8781650062872800903194)) (node (lf 8120705081) (lf 8121131109) (lf 12013928528) (lf 15972810832))) (node (node (lf 113811198828687) (lf 7449731143) (lf 3178773) (lf 9445777875628221857800)) (node (lf 51129505521685) (lf 69825498701911) (lf 3482023) (lf 693635711844433940)) (node (lf 7046766601) (lf 15638012073) (lf 806222407751811080) (lf 15839002656)) (node (lf 9224227824150620029082) (lf 2023655) (lf 16577822800) (lf 8560289170271767347292)))) (node (node (node (lf 1204363) (lf 11806492703664705568800) (lf 141304224719037) (lf 9396355080)) (node (lf 7822122132367603810436) (lf 6241820755) (lf 3440955) (lf 1044943974597197894)) (node (lf 52229017165839) (lf 53332555735073) (lf 13087801408) (lf 1044916484390387732)) (node (lf 12953460911) (lf 131407411994799) (lf 135805659086958) (lf 1933488))) (node (node (lf 10134610055) (lf 8486466157489704943750) (lf 70927023808609) (lf 1062934183581794312)) (node (lf 31338296188937) (lf 9076798001593970114710) (lf 3293515) (lf 129757942481000)) (node (lf 53330676293663) (lf 129757943210210) (lf 1144021520621748288) (lf 1062937483324686362)) (node (lf 1515699) (lf 2007267) (lf 1071955127537877012) (lf 1071965570347958342))) (node (node (lf 1155211) (lf 1925339) (lf 3514795) (lf 9127460872)) (node (lf 10404369013426366930962) (lf 53332555767837) (lf 3277149) (lf 9530114062)) (node (lf 6778429481) (lf 57731273498665) (lf 15302459492) (lf 129754184548384)) (node (lf 12953526453) (lf 16712114405) (lf 1540275) (lf 129757942186064))) (node (node (lf 927837191354310794) (lf 7449731087) (lf 3490073) (lf 9530605582)) (node (lf 103914386186381) (lf 105784551419033653416149022) (lf 3408249) (lf 87970862596116)) (node (lf 128104984289417) (lf 1007723) (lf 103366106611720) (lf 1062970469076664352)) (node (lf 864795044787683484) (lf 13872496543863466164280) (lf 16577708126) (lf 1062977070173061212)))) (node (node (node (lf 9463472261) (lf 9445602264933595545776) (lf 139104664527037) (lf 9445372551661757775880)) (node (lf 5838675991) (lf 121510330785941) (lf 3547567) (lf 127552744915024)) (node (lf 52231030431759) (lf 123709958095008) (lf 15033524320) (lf 15838904340)) (node (lf 483379) (lf 17248936173) (lf 12013649934) (lf 990900782289879110))) (node (node (lf 145137145552902) (lf 127556839325832) (lf 70926889590849) (lf 87970057289736)) (node (lf 88520954912905) (lf 8255152219) (lf 3244369) (lf 8559955861018387841038)) (node (lf 88521357631641) (lf 1892455) (lf 1035953271707844708) (lf 1062958374045925402)) (node (lf 2023609) (lf 2023603) (lf 990890334647713818) (lf 1062970471626801222))) (node (node (lf 918820095354028164) (lf 14832738445) (lf 3227913) (lf 120955406614536)) (node (lf 6862900449933387776138) (lf 139103322218709) (lf 3514795) (lf 15838855182)) (node (lf 11745435815) (lf 15638257865) (lf 6420223625954293252120) (lf 1062958374448578592)) (node (lf 12953526441) (lf 16980549813) (lf 130854501638254) (lf 15839494236))) (node (node (lf 10134659219) (lf 14966972559) (lf 3277083) (lf 1071938084570775572)) (node (lf 121506840682637) (lf 140202833862815) (lf 3187075) (lf 96766956011540)) (node (lf 876603) (lf 16846282987) (lf 990890333439754248) (lf 9445732852826087604256)) (node (lf 4362592315) (lf 8389615675) (lf 1933491) (lf 1071986468585324638)))) (node (node (node (lf 1105927) (lf 1859779) (lf 69826438225983) (lf 81372987424776)) (node (lf 14429659287) (lf 1098999269653364884) (lf 3260741) (lf 15570403432)) (node (lf 105014166282383) (lf 15504023779) (lf 16644595832) (lf 1062971567783002132)) (node (lf 1466531) (lf 17248919785) (lf 103366106710036) (lf 15570796648))) (node (node (lf 110511187370117) (lf 181426532859982) (lf 17249050873) (lf 990888684172312584)) (node (lf 6789122479188201341064) (lf 14832853203) (lf 3490133) (lf 84671925010446)) (node (lf 123708011454621) (lf 131407277777095) (lf 13423018008) (lf 15838953498)) (node (lf 1368215) (lf 1859763) (lf 98417028759584) (lf 8781650087062056714310))) (node (node (lf 1171471) (lf 6376005711) (lf 3244303) (lf 1062970467466051592)) (node (lf 1286173) (lf 8265136760400524181660) (lf 3539303) (lf 1062977064938569742)) (node (lf 8486285992611741450374) (lf 15638241481) (lf 9371702677753190219800) (lf 129753110151200)) (node (lf 16711622825) (lf 974951) (lf 129755661099078) (lf 15839592552))) (node (node (lf 46730922074131) (lf 22549241934) (lf 3457321) (lf 1071941383105658906)) (node (lf 121508719730829) (lf 9371954918371161129118) (lf 3383707) (lf 12617678868)) (node (lf 97318524477583) (lf 1957999) (lf 98416223944724) (lf 1540272)) (node (lf 4228243487) (lf 17114816699) (lf 135805525524572) (lf 4228243487))))))
set_option maxRecDepth 524288 in
private def p12647 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x127c251846b009a00060428001006d13de03984f6868f09dc09284e683bb008419f845508a611cc4008346808f077402347ad820e135a191c027020e000c3d6415b82b60c8c0a4483180520dd425780bb09d120be15d845984d611921bac06b08b2205214bc29706e911661048458903b0c1c40e44f782120aec066447b84ce13da20dc285054e0a5420d84c2826b11ec09a44c9815e12342644475843611d2136c26d105d0d1e083834700c120be08780608ba70dc402985d2895b081c256482d82ce2022415c021006d0cfe056803684e309c419f4829802e015a23ac37109a911a612c805a87a311a423a41d587a20752413c12104ee13b2275c27909d50dd61ba83730785120612a825305c20dd424042bf857e0f0c1ba825290070db424442ab868a0ef415543f384ce200a0eac1d507e520960b3881309ca00e2411c27909cd20861498084903f0a4c110431f863e0d12260c17d098100be035802f038108fe23b823e888f008c22384a30441207615982d08fff02f43ff48038652200a409c3290445202e0a682229007088c19c8499094a08a2145c4a508a501ee145807a8ff7111c25147cd80e6039406640a38142028c00a47ad88ba01823b2c4f90931174e13a880a8a5f111c24a452d8482015a27ec4cb05a113ee20e838489f30ae423244f7867208a2278c07901b113ae0c1881489af008403044d384e208aa263c18304f201ba260c02100c501c6139803300e112fe0008060867f0cfc11644af82d605b40e0442184e600cc035431384ea0c4a1f6c02910250f8612e827e834f0f7c0d3433d87be0cf2153c3e1054d083e1f0820e87bb0f6c1f641f787ba10820e1c1f7038512b60ce8764892f0fbc24b449384ee14b21f7c25d07dd1136278844c888f124c223446d892611b2231c49308c5122627c8488800713e400144ab89ae131a254c4d7097d0ea627d83a880eb13ec03a44a789d6129a232c4f708c9111627b8444891713dc269423f895a08fa244c4ab047d121e257823e88cb12a411f41ad891606b2226c4890359112624381ac80eb119403a40038892000a223c44d000511162238002887b03a402b824501b10f8e134880283b711140ed415987ce056210bc43d042d0cd6029833485430f8c150434987ce0d2206bc05301ad036e02980da81bb014c06e422f843608ba034c05100d101c6028807083d306740f4442987ca10a2212c3e50849036602980d880b7013c02d4055809e01521f8c3e307e1109e1f2842680f7068403d434387ce0d0a1a2c3e7068908ae10d822a8293067c0a4406b80a201aa02cc04f00b1015e027805684170fa410542af87d20aba155c3e9055501b613c806c876f0edc26041df887e077a07dc04f01f513960c3845489ab09c412942bf85820afa22cc17f0381107626a84e4870f10741c34185809e095c07b84fc809b124c22c404b80960014026406d80a200c40c2806c857f0afc1e144978f5a099413387cc891b06b424b848c88e713e4239452d80a20b2409287fa8a5717442e981c089a3014c26844e38a5614bc217852c899f133c271849e90370a4c35a47fb8ff60362274c029003201120f3c19d03cd0ea627483a89033006c076807901251fee005806a88f3135c23c47af851a08820eec09b03b911a6275846888e311c427b849883cb06740f2447b88e213dc23d447d892611f2037c05100dd1eb61f787af04d61eb21f7c26104be1efa189c2bd06260fbc17f47d38152023a3b2c3fd03c913fe10f83c289fb005c02b4347847a0d1a279c0b7008d13360148814884713e426642ad87d20ab2189c2bd08460c4c17f44e7809e139a276c05109cf00a403544d180f20b2406c42fb87d20f9417d44c183760efc1a2435386a6088a23bc4e308ed101e203840f078512f60d0819f002912c63e9830f0ec9017625d84d104fa08f4168400f801e001c12c805c83bb012402381dd0185126e08e811f0381069e0a987fa8113066c04481d3034d116e01b845b09ee114a24ac4b1047d115e0c384b487e70f8c1f943f589d6115a0edc3e303b60d8c1fa41cb839613f223fc205087a08620f1c197018e078a1acc19703c50d1e03980cc830f13e424d415986b205641a341578406055c0c5818683bf0f8c0ef83cd06ca0fc210bc1d7040a064410b41a3839613020cac1950345106e27d84bc839713fc276416983960f6c0b443ff833a0ffc0f443ef87f6106a0b4c16907de11fc27384f288a3114424a4817898a136e27384da890b13ec242446f877607021ecc3d90351113e227846e834b066c0d241a9833606a2270c49f08d7138c235433585860362197c3e702b60c8c1a240c5865e0ebc19a40c1818a06d4060449d81e6112e027801b00ad0d4e2508353089613821d8c4eb093903ee12b801b01f6015a150c1db07e908b610d822c853b0a741d882a0869305641a4481580a201b2409c05100d601b40248047014a08240ee81f89023138c267480f804e09a403044838896120a406c37104a5120620a83c287230e44240480b8592094a404c0230071201e15383a9098613ec27444a589ee1292402c0ad0269200e0138062900313dc22d47ff816a07023fec4f708e10e4627c845c841f0a1415341f987ce05640e0412f83f204bc107434b87ca0e440ae834a8417027c15541c38386082a3fdc31d0679) (ReplayFast.packedGroup 6 0x8b40bf83b70ffd2376184827a8b7b16ec2de81c08ecb1d9440f445b8042116a118c4bd0ffd00b6118802c918b0ca43ef44d989b200da132c265118902460cd809089ff097c3fb443d89fe10f246dc0f300a9213618284cf903e133c25444ff800a001c08d80e909fd02361b6884c801701ac005808d039e050a254c2b9052603941684283861a0a0a178c02305e200e2142c2850952069a178c86d04520a5404b82f091b30c0c42e48d7815a1c32403c4a5056a1192148c291051e201a419c0ad103e0a4c073883289c3207c2708820884f081421348d58762234e25b83e085e3083c40b81a68223044417844d980fe11121d4c3a909b2069a33ac33f0ce912a625484dc91a3097443e48bd84c209743e048af903e1f5a1c2c36d070902ce07c805480ef00640598077011d21e61f0845788ae204a053c0b300ee029a438c30b09610f9e13983e69043038c0568073104120c613b8125117a037227ec8af05660c1c073829309f91fae03c80ed011d1356210887910cd0fa612b84d486030f941f48121060108de10d82370a211dde0198421023a0dd21f3c3e707d200cc11742e384aa0b8c1be45a5852621c440f411f8302047c03445498082012a238c81f08e21f32257c26104be1faa1e0c867030205fc44b827300660104118822d0456012c1f3820b07821ffa1f6c5ed0526169205bc0b709d10e1e182830d0eed07e60208867030205fc2108273043600a402880190a9213a425e80bb10620e1c1f3822e8083219c0c0842104e6224c014816f02da0fb4020822d04560edc05281f887db05b40b78867030205fc21082730436224c0148051097a0fb41c3822f07ce0cbc25748cf80520064466c23300910afe12a82be9197099c43648c9916211b2463c25f118b0aec232445985660db422c447b804611ea093c2770052049a461c19b033a07ca06dc1a1033a036a460c2610e31048e035812306e922fe13b812500d522f6005806a9177088445cc4570505093e122824f06f9221611d822c80df09dc090806e805f126c017438787d202940e0426b84d60e1a257c02900a212bc02088848a9302cc27445458a8a0e0c2a448b78446226622b828086470ca444c40c38136030a134c269064521ee12e884680eb066403a41fd84d221ea0fbc1fd03ed21d612b8874834f0d3c0d3408987ae022245ac30305c122ce458827e89ab0b0c26a48b188ae088a44cc22308ae218a177c2b305dd223612e8898903b098444488128907039c40e40c980e6128424c849f09061194235817901920212414c0f9105113ce00c84f28fa70ce41a944ff81b2092403544f784aa0b7a236c25f11190ff610e84fe86d3038427b42d381da01e43e9405d85a60da41fe4001861e0a4c05680e700ba0134236800089a303b426848af85660994232484984c62124423485d84ae2172456c263108d224e01484ea80af096402b43f987ae06921e5c3cb112507de1fc81f68a5f05dc29745178a32145c00a443d823603a421e80570016090403548ab802e226a225c0ed089522a61268392900b039c4024809804620241f0402d805a012209bc0290a5a04dc03444f986da13e2453c24d002922960c188669097212c13d4025804a042c03048a381520c0c0a248a184c6008413f8809908200e2145c02310120a2c23d489f805205b40b5849b00d1227612b80f11051226e07a805485030c1412f8280910f05f444344fb896a12cc25b8187094a0fd427d8222904b0984140422784d2089a17ec2b901c60332113c4a51002009c113806105460bf21bcc02110490b8e12a824f06f20b8a44cc0230451225e0908420912b02641074893838a0f7242ec0f110b92246010826310b7216c01b4295804600da142c2850529135610d84d488b7116c26b488f908200f2156c03304e608aa04fc09f05592236185827c911709a411347e584c609f236fc415081a1f9207bc25701ee016a226c3c907b90f6e19486de8473095c07f8056839b0f6c0e680950899010e02183670471222622b827c80c7098c031488784c6008422d8062910b028400a488384c609fa440c45704fd21ae435827e90ff008401c42fd820a0bf243ec847096a061c40f487b804e08a243cc2090311077607081dc90ef005c434487581fe016a113c027044d1f3615c87cc90e70884438c4cf05a121be12c844a90db008c113486b88ae0882296c0170a5a1332434c25900b109c6118802d04e1219e019827310290e261c48426811307b40444865857a09d4129486384c209fa430c02308f620f41f0485f87ea1f4a15ac02305660ad242ec2c305bd13c616480ed09e1216e420827c90b303dc23448578586036a42ac277024201aa429c30f020e2146131884904f9118e23184ba909f211c426c2b91097119425948498966200426b432380e60c8a423c30f04f92116259827a908720b41f08841809a12ea41fc00300ea112227dc4fb045120f625384b690770ae424444fb869e202224ac4630929134609284d0890f13ec24343fd88020df20f3c3fd03cd200e1338802824f0dd4093806a8fa708843e98036856b0adc15a8227006e025c41d47d3851a1f4a41dc2210446089c1148291063a201a41cc4e704121332256c0db095a03621f6c273005a08b41f6822a906f095c0788056903b0a4c40f84cf103920d60be83e29067)) (q (ReplayFast.packedGroup 6 0xfc00c860e80eb0234423403f807600fc03a8077803602ca03ac03f06da00ec13386930d4201d403b8023108e12d425984b7030e000c25283f5033222341ef880680ef21841d086a680eb03f412a841905c612641d88465096e0ac445a827c807f008c01d807d04ce1a2407d801b10d21e643d38847096a12cc25b84a509160fd444688cb00ea0a5201dc267003200fc01d80770c7618641b6825900b618cc43a80ef0c721d9431340778076008c03b86f307e60e843784077807e00ec01183f304ce0db4041887500ee02bc05b876507421cb205bc3a10ed901de077846909261dbc03b8772815f1cbc3b2876e810700ec3a840778eba207a01dc03b007e00640418077003202bc3118621103a0c441d18624815f0c8c00c866504b2016400280af0cba0c3c24184cf0cc222fc31640af90ea191a03bc06704ce01dc391825906da016c380887501de1c6c42786ea80ef02b403b407587be0cec05780ab04ce200c00182b9033201d2041c019016e020c1d08622810700ec133887d010602dc00c83a10cbd02de01d83e1101212d40c3880a816b0c3c4224083810600641d0865a810700fc041887507421c0a041c0ad003201da01fc0190d0a012c306860f0946013401f404b87421a8201fc0230ce900ee349803b003602cc3cc403b816a012c1bf803b0ebe1bb43ad82590526207c02c844709320014039803f08dd00ee05a804b004602f412c805b01be1e6407780b700460fcc05d80ad00e611142298467093200ec041814f044502f638887c909c2120c39e87cb092603bc3cc40bb87421c3a05bc3f307421cea025c267003218d432a825906da0164002801b0c3a02d432884fd0ca609dc45f806b0c56041402540b590ea1e6203ac28900ea130c22482a7083e0c1c159811080ef08940608069846a14fa033c1670515012e15c823f0f99011e25c841d0709010625a8862807f22fc3944019807e019c00c80410185006600c88da8083010401f81f91126106c1a4816d0096031403380fb003200a40288077008e179c3e487cf024e204c3ae87ca808f0144014804b007e07e400c8041018a224c20d834900ee058403380fb008e01a430387570bfd01de30285df097a0ca419c853680d305b4093803f01f6012c05b816d024e00fc07d804b0052224c185881d09521264110828d00d20dd412088290f5101a603b80f90f51011e0c987788083012c3e28067009617dc2fc803f02de13a405d8127007e03ec02587dd0ece11b425984590fad00fe025889300ce011c4138185087a00fc3e887270fe61fdc4268748807f02d40148047023e019c00b805100d205fc05e821b07ce01042a4803f008902f600b8029031a2332034c067008e10f40c28029023e005c02580510a5a2054433806901be04e412388cd023a12f40b6816b113e033c2ff80850b7102d60338047087a005c44d81850052047c413804b112605bc1e08045092e02a405e80b5026e05ec0bf80c9019f16b42d581c0819322bc235836d01921cca023c0470187012c44987e2816f1fd43ab87e8808f019c00b8029019e03ac05b80470466010402280c303a605ec02587c500ce005c01480450152012c06288930e2e046c1a3889d053a22bc235849909520ca42b1814b0ac1046e38b836d04c2016412b88af08d6032439f40b7802e00a405b806a81d700a443380690466011a067c0cf0302019c014804b01d609dc45f84e7020a1c5c39f84710fae21d43d040eb80ce005c014816f008a012c02c824109ce026c094805501de1e82067c067002e00a440a80b784820162033c6a1009700a413d804b03f202dc279404b805209ec08f882710ee224c025816d02d605bc07580670cee1a642c7858d0d561ac433f8073113e1ffc24d88130576062c24c81430ffa231c06f8177019d019e13d804b00ce03ae014811b031a01a2033c04b02de010443b827b104e183424c806706da19ec463869c809709ec02584ed02360414266817f0052047c413887711260e8407586770d32163c2c686ab0d6219fc0398471097e1ffc15d88130d5212641d887fd096e033446e80df028e1aca075c3a104f6012c276811b104e21dc30684990cf60db43b040678d161a5c34a867906da099424c8812809721dc44986a304e609ec1d082330096019c0bf813a80cf09cc014827b07422334119804b016a02f40038249023e0ed4033811b01d5019e43b83a10c1a128420e849904f6096c014882700ce01a40bd836d0746119418a826a80cf09cc1d0827b0466012c033813a84f721dc349887711261a8c1d083a310ee0984306868507621a9425b831104f509ae340826b0cf91d86417869c8ebb116424c44878562121a3abc30f10391836409869e897f098412f86aa862b0aec34e41e58c1618340e040b783ca02da118c459096500fe01f8230828f085418a814683cb05bc119419386521df43e98756827700a4034813b032503ae06e80d901d60792237c75b0eba11643b043b5876a11ba254c7f90fea11643f7449f80420cfa235c2930fad0bf608384bf05f9021640f849f102211ac149847100e612a408288a301090b8e1118221064a0a3417148cf84ba09f2441c3b1096e220a45cc8b904451f9620c825506f902460d08090883707e44674097812e106a096c12d0fc91526014811f112609cc1f388670a92) (q (ReplayFast.packedGroup 6 0x12dc0a1c07901da006c0a141a38d1206bc3ca802310d2006c0d186fe835f21a4210801b020a11c437f41a380e61fec40f418f89320ec411384b70606233a06dc02101b6117c0314175817a04a20b9c3c902ea068c1ee416f83d6079a016c16f0059044607f8468817f0b5c14d407f827a01aa00fc01f0102171a00fc3bb076606ec0dc81af037a04441d08399074602041db85e9084a0fc42f585e30b0a1e6443b807f01f215cc0b9801f0b4602fc0b380ad0ab6157c2ae83830862155c0c78558835700cc1398884834309cc01982ad06ae08ba0cfc5230862147a0cec203031e08620cdc01700a9037613180dc83270944453418b85261ba20c4c243049a0df20c2c541029a154a018c03100d5060e0fd81e282f3091c4544177839607da07ac0f50ec505d61768894826b1b343ca81350c8905c6167879a82db226440f406180c2200425988ac81cb014413c880c810b0394042416b8f26059c31f4161877a0ee4165415d86521de20a5c3bd075e0a6a07cc0f910dd028613180a11159051e4078463119d050e0c3885e81af008c06b413b83a20fe209cc355063d04de10881ab041904d646984a7111a0ec41fa877f10fe088c1a781278f3e0e843d0410984da118c23640e18212038208fc05307d103d60958870816f0c3c1c340a787ce02da03fc0f500fd00ae01580a6823b09dc180401f803e16fa088c0810bc9043e03c80ed0592041406c40e186d20c2c07080ad0269028625a80a1096503f622b827e81d70ca445c40e9861a1e9206ec27f108220aa06dc3f50762202c43f40d784ba216a068c3290d5d033e1c7815d015d032e1c88178814311cc40082fc813b03bc249409b87be0c741d4408781360274035407b81420344043807a8187139440940bd902a082403540b784e61dda059c03304e608b2040c5f70102161c00f846901e6216407a80e90732175c13081bb037206bc0de836d0b62167c3b2852a810317dc0408581003e02c612c849c810302cc1df83b3037606bc040834d02ea0cc42b6832902ce150a040c0b3016e02f42c081bb016e06e40c480b30bee030c00f83bb033601bc21483ef04fe12d425984b7030e12941fa8221017615bc2e680b1111a0a542cf80810a89030e0dd84d5017b15d42e5826110c612cc40084c10b2d02de05b85f6817703d423440b184ba09fc25a81870442088c25b83f50966129400f812b00462024446886d052a072417881a7054a137422784d9016102de1ca85f2816b0dc412a8864816717dc43b8586812705c4022409180321e3a03fc19d0336084c0f74069861e21f4149823d10e500fe00b8058803f007c2fb4037900202d200fc587003e17042e4887700d201fc000803703ba16640498594806f21dc03480ad006e030c2c98887073216ea01bc001015a16641318021006e116c1368105007d01fe03f80b300ae024407d80f90ba1024603f80908167006c048c5a70126167a03fc19d0342024402b801b0b222124429810501ae01fa048c09100fe214c2c880f90b2902460ce81a101da16444248105021e037416485a880ff0c3c2c9859d115a224400d84b50152061c3d7809080d3159c13180690aee21f44568569096a12cc00d84731002015c17e80ed0ad501a6049856e807f06740d085b7017617f201bc02108ba117c0c383f5044200dc03f8002803f17042c380b70b92007c2758005007e21a40dd81b9035e06f406788690166175201fc5c9016e00640de81af00fa02fc00f84eb000a21a40c188670af602b4034401f803201440cf819d0342007c05e86030af200fc2ee821b0066005400d85a90002030c2fe401f80a2067c0d0801f020a032c10d8033002a006c2da85fb01b617b443a85ce81b7098407182b909f20c3c16684cb07da0b42065c11d019600fc2d9836d01b616842e688750002176a06dc26101f6213c2ed40cb837606e40d781bd0b7a178406d801b0195036e08e85e1004616bc19f845508e6175c3e6887501f9007e0dd81b9035e06f400f860304ee01ac002886903c9032e434811e803f1084130803f0bba16cc13b806b003e049c210811d003206bc0de819d017e03ac2d080ad00e614f4065852e816f17240dc81bd05ca02dc09480db0b0e131c21080fd01f603ac08485bb007e16ca07ec601007e176a075c421023a00640d781bd017e14ec05680fc81b7036c08880eb0bb104460dc81bd05ca04a406d8111024f006c263842110d2177c08fc03f0c15047600c857d007e15c206dc0190aea06f40dc82e50252131c2108281096a12dc23983f501b603f62d7803f0b41036e19f8369004616ca05bc30b0b9202dc2f68281096612dc25d83f508fa03f406d811d0afe0cfc4028023020a10842c1411d823a21a400284eb090611642d7411d837606e40d781bd0906033a07ec5c9003203f42bd85650237006c43441118b1600fc1cc858c81fb172405b85ed04be03ac14084b5030e066c110828d1032160c01f80230b1a13ec1cd858881d701440cf81a1043600cc00a801b0b0d036e00c8574816f02dc0788586819302b429f40c381e202da05ec2c9106102ee16480dc816f0b0c06d409381fe1064461408f811e074c049403d82ce00f2057c3210689020e3e683d1104100ee041803b003621a4059803f0ea5020e342803f810600ec01f801b10d202cc00c86488107) (ReplayFast.packedGroup 6 0x1d54033825d013209fa033c74d07321d343aa80670112210c3bd409f813e1d9a05cc4b5096612dc0c383f509b2088204fc3a10e990266011825d096a12cc25b81871002129403f83f507c6203c446886d007205540ff809907be05940d6848d0956137c04f838108ca0a1c17582a6813f069c111408b8ef20574045822280d3097425a84b3096e061c40084a507ea0f8c446806907021192033c6c500ce1b1a045c4e51059022601d875480ff0664222407d810a191202cc2c309ed012604886d680870974467883d045100ae1188280802711ac38b40118ece02b438b400d8c5e197c31d80a10c2900261168009001a1442004c0bf0011003610d8233046a00d41b3834d0a3e144c00685070792027c0b4400d829a00340cf81e4801b0024220802a8013010c2878013001200340088517009200ac0a08439018d01260f2802b009210142068413003e04ca024c00904860164015804900fa0f34044843f03c901f600980110012003428b80430a1e00ac10f851f0872079403e850b07ae0e8c1d2832d0a3603441e380b880fb010c287851f038e10e401583cb09ea114409781c30a0a14340698503026204da024c0d903ca01f4093802b087e10ec0a6807f026a010c015824b043a091c02480d3028a0bfc045820b0a3e148c282851302061452024c0130012003400885170a3e148c28680490a1605dc1e54135805607b409d407f81b200ac093807f03da00ac1eb81e5003e06940db81350d4101fe015821f00fe079a081c1c702e5036602180d90a1e04f428c40d980560f34044407d82a201f4044c1410a3101f60f2807d005610fc28f407d82a202240f2807d0d0502261f5813e80fb00ac093804301b2022c044850f085600ac0e385130a1611341e484ef090a065403e810308221a820a8c02b079a054428f851903ca010c21c850e82a3049c0a8802b07ae142a0a8c02b081e040c1e6851f00fa10ac1e283cb038a13bc2428194829b010c287413f808600ac1138214824f049c00f8013002200240068517027e05040f2802b0496087c10e8247080e080c17d8523009217ba0a0c0430a1e00ac21982270a4504fe021850f0056103c1e681e5027b10e428f413380260044004800d0a2e00ac125821f043a091c10183c30a460bec024879c824f00ac0098009001a00442818517043205c428940bf8056087405f408b81160f5410e82db053d031e1e6851e808700ac10f804300ff0f4c1bd83328087010c0a6851a809304cc09e40438a0e010c0158191088614441b383a68087141c015821f0436007c0ac844303be075c0f2851f0092010c10140498a4605e4217815700fe1462021c02b0756007c10b81eb024e1a82015c0c7001200340e88049008604fc015878e827f086c1cf823282670b9417381330a2904f617485048267087410d80a5055d031e06381e281b3004c004800d0022143c28b81330a01031e1b385108057031c290802b01a3090c00483a50746016410980d10a35031e004800d0436148401583a5041902e61f58507043e086c1ce8343046e14740fb80350411027e10f821b02a2054c284834b0a39025600d87ea805710040154069847a0ad2005c0b900150116073806880871484015c1e503aa00ac0098009001a004428f84350a2d00ae0638095008a07640ce85110436010c006801304660d5c0af82350632068c10e809f003e076c29183e5040a11fc17b81c1073600ac21283ad0352079a022c511018e0254004800d043603640dd804481b3076c2914095812a07bc0c481eb0d41031e103850e812b081c28781e50a3e10d40ed801300120034008851703ca10d409f80df0256092c008813d0282036428285230a0202540fc850c812b0254102819707ee07ec0c180c7091e0b940e6842707120e3428e81550a1104fe0e5813f0a0507e610283fe83b7075429081f903c907560f781d5042214c20eac23f03b608fc15083650a4a07540a78526847f081c1088528840f081c29041ef86ba07ba103c207045b08442884215842a138a113c3e507f6007c1fe421987aa087414d4215842a14d42188532842b10e4219853884270d84062421184360d8c1194207840e07920fbc1f70a390836466823680ff0034123807e8413054c0b440bf87aa02fa103c4370a3d0116022823484070f941fd83fc83af093412381bb03ae06741c941f9885a147a0f1c21b03c507de0fb850683df087c0f741f786a2147a0f7c3cf066107ae121800900b1079e285851b029e141a0f2c2430012016435241e3846614420e9c29310d5074610d82350a21072e0098009001a004428b41c988c6218a0dec2d505b212b20ddc1d7032211fa0dcc6d5003219620d7c78f02df1b5c00c865a81a7034c103816e81d30af417040c7818e03a20d1c35f046504d6201840b07f9049e204841707f9046612c844a81d307ec1ac811908f21242030c26300c103263cc80850c8a1a2443b87a0810b1a243bf80e90d9a03243a8843d0e62021407b879a819300d40958127046a04d43cd80fb0dfe0304064412781d21b3401984eb0f460c8c09340db82fa036a074c77f04c609fc25a81871026049a042c6890efe068c36688530ea21e8412c849d0dfe0214267821501d104d601a8135035e1cc40d1c1a30f4106be3448795004600d409a843d0ea2000443d86ff096a)))) (q (q (ReplayFast.packedGroup 6 0xbe018802e80c309bc3d64055804205f40314043808a1c12013c02700aa025c021804f04b211d41608371023e02a407c80ff08321f9403081e900c206c410083d903e901860f981f1039e0f62021c061004e193c04b8027073202a405d80f900861e1a029c00510d1009e1ca8097004e04440368097009e009c049805280db0e643c64053865222cc12f879c804f025c12c806100a602a407c839700da026401380810c96186c3268629061a133a040c027012e02a41ca839700a602043dd87b501d60c44063408181f2031c05a80010e11009e01380610cae018404b80a9072a009c1cb80f90102026c19488b31172098c1868616813718843338293061a22ea040c06d004e0e641ca80b8804f0e5404d87d5004e0de43684027812e0964054806d01360e64030816b0faa0dc40278275010e0b14013808107ce06ac19b83410786105c127832506a5026e04b80a9072e03e41cc809b016e059c450832911720c3436d40b78dfa207c1d884b711060a0c370409b80c2025c036825906e2013c13a8087006606ac1c5807105f2026a036c061073202dc1ca806c818f02ec03340b7812e02a41cb8395073203e403080b702d602ec068825f01fa09fc38d80c70ed903463f687e70ed60c4407540b7812e02a405d809701520e5405b40c7815a223a05bc397016e0e6407c88b911760ca414986fc80d7025403540b9912e01843218631016b0ca418788b880db01b431f40ab84761532036c64300da1902054c3990efd028e258830501e9027e2a38541029e154a04dc23b09a5025e1cc8686812b044c182885080d70084182828110a212d425b80b9022a045c0c383f5044221fc147816502c620fa030c87700c101a60ba806a80c301a4030407f8296052203ec15b045d01b644c881280c321dc349839900c209c4335826301fa1a7a030c39500a60e643c080530cda1a3c13180fc80ab1eac029c399001a1e12025c161010d005602980790029010e37b88330e95008e14c8296801b21e40218023001a012a021c00d0d3d008e343800d801a21d4064400d844a003402a80610086008c05c83e080c3015412e81d300721c5c05d808480ab00e411280550cae21dc3eb4055853a015400b887711361e8202ac2350a960a4c30f404380721c4a006c879001900e608d8060804f09d4013402981e6006c02a4027858e0ddc043400d80ce003401380290d3e00e418886a1072e1a9201cc37f059a010c01c806d0cde0e54048406d872a1842014c029004e01b43514029804e00a2034c0190d0d00fe188830b0d5900a6351866f00761a1a013c00d007e019c0148027021201a43ed8027021201f2034c02900ce09d415e818f04420a34027809306fe03ec034885d0606010a034c73f04d21c5a014c37f059a019c034807f012a06e4166837f00fe02543c780fb0051025601c830b0fb501fe03f8095072a05ba04ac3950f1d01fe1bf82cd00720c2c03ec3950fb901a60338069009e024c03f816e80d3013c049878e8053095c027809300d200a436540698c42184c330809f08da0b0c25a862d08e60da201fc00d04ae019c03e80690fc600fc32d80fb0e2e02b44434069801a01a404a88770742196204ac63d002e08e43bf406980fa019c013810900ce0b340344043804e04240a388cf0086042c25a84b3030e2004252822104460f8c445832702aa083c40b833c80fb01f436b87e300761e3a03ec07d11aa017a03ec257007e01f203fc2cd05ca01a604b83e08073008c12e80d70086233c05684b5096612dc04b8187094a0fd4464822110da00e4195828480bf106407f82e2804b095c20c80ff01d1003603486a100ce1f5c012800c809303bc0cd402584ba211c2598801004a0f8c252802702120c3c06880431176222c193807f07be05541078291098a0adc26d80b510950036024800d00be1994033830f01ae02b4391806180ee1e8202fc7d5001b097403380a3061e234443d84b50966061c40084a5012a017c013810900c20f8c01281fd11160414086815507be031c311800d09e2198a04ac06701461e3c1cd80950c2a00ec334409590f612d40c38221051e09740688327065612dc1fa84b3094a2344187802301ae22344368039015202ac0b180950566026c22c86e2813700ec304809b06de122204ac3df051a083c26284db067a00ec2cd86b9052202541b5883b0d81028e033878f01460e6c3f9803b0db9031e06b822100fe132444a40b586d60cf2051c02702120f8404b865e80d3028c034887707421a7a034c067016a028c03480c701a60e6435840d390f612cc400803b106a19c2063c3a1014501a61cc80670742097442388d1018e1b543f086590be217d403440d1916221ea063c03b02361c9205ac0a307421f5204bc02304ba12d425984b7030e12941fa8221044621b414a833f0656025a051c0a3072a1e32051c78d014621dc34340a380ce028c05a80bf81f21dfa05ac23500ce1a6c187854d073e0c6a051c0a311a21be2051c0b5096e0fd40518656816b218c3ec40a380460cfc37d40098012028a04fc00901c9026600485d28127002405a408b80120afa044c0090901021e0048252802b002400a40678d0a019c00b88690ecd01b60e488348053002444e8279107200a400b882300da013c05a8129036a021c1ca809280cf18dc3aa809f0116) (q (ReplayFast.packedGroup 6 0x24002811101910016000800b001e00141d1831b074202aa007c0b50cad002e0648001001202ec32d40098002183a002c63d00030014000878e800b0014000800902221dfa004c0010f1e00043c480090002002c3a680450df1002e0028001017d002600480010f110026000878f00120004013878b00561e42004c0010f1e003400080090d92009c06d87908013225c3c140058d0e0006000800510ea0212002c0050002007c350800f0256002c1d083a3007e0022007c027001e018c013800b001e019c1d083a30d4a1a74184869f0126008a007c00b07421a1401380b280170034346802707ce0e8400e40058002001400580110026005407d86d308da12d40c3822100be0a3401280e10d7a03c402c800f037a0b8a012c0270d760e8402a401590b21b0a009c6d70023002c00280010042004407d801302121c5405680dc8027216413187511102017a008c00b000a000400880fb0042042400980ad093e077444884550606061c110828d10ba1d12009c02102121c7a008c005000203dc3b3400b800200140058011004e1b641308085004a017c181888880231b5c005c001000a03dc005802701f6036c009400b8002001400580f7000203ec13182bd04ae004c00888911056116c1818455020a061c110828d05be0b7407f83130ece0c4436f40138026088414687690e3202b40ee889111b21d02009c2630932128c1d88801009a12dc26b882b025a1da2005c0f701f60044443400984760c642a640058cde036c04d86a2800300a404c800d00a200a400f80050016004c0008067092e011442384b3001221a400d803708b21c1a004c00d007a1f02000c00b000a0004434801b0012098412f80428013096402d80df10d2006c210886702fe09cc027802f006609cc05e842102520294115822f062e028c14e81390aa2015c0c540018016001405b8009002a0002004c005001100560358045108e08c438f400990ce05fc139803307ce013c00d8009002a048a009c01f00a200a40058005087a004c24b8047001a01b424b87c10f7e0964058846901be0102023c00d00da00f412c80b108d202ec06f879d0083003418288b70b4a0c9402b86e4807b003401587bc80270144014801f000a01c400f80510052002c00287a100ee02cc21081050112068425a84b30546061c245881f01521c7a005c005001a004c00587b700ce1ecc464832900a5002e433817f04e600cc05e84210026001400587d704b211a4077812900960294115822f062e028c1ad81390309002e433817f04e61084009804f00161e8412c805b005f035404383a1015e06aa009c00d00261edc05d8796802710f400284af002602ec3f487f30e860aec1b684890081004e00280710f410016006803d000a004c0338047005e025c3e088bd00ea1cda023c067008a003403b809d006e230403a86e480271084082886702fe00cc45f803d000a09dc027801300ee011c02e81ab063e02bc000825908d20df404381ed031a0bcc034830f013d01a639584710de9000639380010ef9011e01e8005002601dc433817b04c201740d58337008e218a02ec3a10171004e01988bf0017025c3d04005912e21540058235053a00142a58869002500f6006803d0f6e01ec3dc405387421ed201ec00d00a6017403b80690fe61dc438e83a1015a1fc4061803c80d3219c0bf817b04ee013c13087d704b20e840d5836d066e02bc243808680bb00cc45f800d00a6025c3eb4053912e215402987b680871dd40228720802b00cc00d80ed00f2023c03f8014801300cc139842100d2029403e8008806f003403380450e1500be00684d1024a1084021806680172154002806f0302048413b849d01e60914005811d005d00a6014805d0736009c1ed803680bb0174014406b8de605b43b9405d804e0e6c1bc87de806f031411d854e8053022c028803700521b6202bc27d00ba12d2014c02900ae1b0c02286b480af1b5c12c802904c2006c08c805701be01ac1878847096a061c111832500ba1afa035c2610e560234431405d88460ae402e883a80ab0c8c35b40298052098440d886a806f022c0288021014e031c01b80550eea0254140872b096a12dc0c383f5103e033c37a40558042011405088ad02121d1c25a84b702861c8201bc06b006e0154377826303a5015608c80550e5501ae010806b014222b40848745096a12dc0c383f5019e011438f40cf80360b4a035c5c30b8a01ac3b940c780a2022c05380db018e1da40228718818f014404580a701b6031c08c876901421d02063c77d008a02844248727021e1d2205cc767008a1c5a053c0db0fc602c4441881f0e31022e36880db0fb1014604d805081130a043ee407b87420c8c3da4071874202ca028c6a10d460e84191869e804708ec3468897014d00760d5823b065e0ab412a82730066014415e82a9010e0dcc067807105ea022c044807b004600740c940b38476029e05380b3055a06d40d982aa816f098427f408b857a0aa417a808b082a0b7205ac30f0c6d012e21082730066014403481bf014a08bc1a280af00950266452800d013102a612f830505dd026e01386a08133009c3d8409784b221a402d801b0201015615c826106da125402a403784c200dc02a409388f620f441240818efe22ac343406d85720acc39a4063801a1a42018c8d70c9d) (ReplayFast.packedGroup 3 0x44010806108ba03ec00f8073000500ae082802a802f005c11c80c8805703c401581e1106e001c42b402b84de0db40be80cb00c900a6006800901ee0012000c001006100960008738804700043e2401f80021c3200ec0010f8d005600086e6802700043d540118002193a007c0010d9d003600087c2801700043c2400980021d62002c6930003001400088770d0e0004002887700a10016004800101221e840058005001a028439f80490d41003633980770d71002e022800580021a8400287d68013000400486a1002e003401a81af0f62098c01688c51165002600080810e9d001600b823880030014000865a800b))) (q (ReplayFast.packedGroup 2 0x7c0608001053a039c14985548027001c00e400f81ce0052005c00f0016032443a80048017002c00e80050046003400c801104b221a400d805b003e005c004803b00261084064810501de020c01240178176032200ac0e30029001e0138022800700a400280170006009407880c90472001c01583348007) (q (ReplayFast.packedGroup 1 0x540008039002609bc007801900360ae40398107019a11dc23084d70021006e0008024803321dc01140158072007a000c0c9001200e40778049059a) (ReplayFast.packedGroup 0 0x7001600040068007003a000c000c0050002005c01140018012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12647 : (runProg 6 (evenMask 217) (s12647,get4 s12647 0) p12647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h72 h82 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s12647 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1580 91),Z3158,Z6666⟩,⟨Z475,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3519,(R Z6931 u6 6)⟩,⟨Z720,Z2434,(R (R Z3976 u8 8) u72 72),(R Z7244 u30 30)⟩,⟨Z1182,Z2819,(R (R Z6054 u6 6) u24 24),(R (R Z7652 u24 24) u104 104)⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z3234,Z6760⟩,⟨(R u91 Z550 91),(R (R Z2169 u98 98) u108 108),Z3639,(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108)⟩,⟨Z759,(R u121 Z2525 121),(R (R Z4044 u8 8) u72 72),Z7285⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u120 Z2898 120),Z6198,(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z183,(R u101 Z1889 101),(R u120 Z3304 120),(R Z6824 u24 24)⟩,⟨(R Z613 u108 108),(R u101 Z2310 101),Z3716,(R Z7065 u54 54)⟩,⟨Z822,Z2632,(R (R Z4792 u8 8) u72 72),(R (R Z7381 u44 44) u108 108)⟩,⟨(R u91 Z1393 91),(R u121 Z2944 121),(R (R Z6322 u44 44) u108 108),(R Z7794 u54 54)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u37 Z1961 37),Z3386,Z6874⟩,⟨Z672,Z2379,Z3799,Z7169⟩,⟨Z989,(R u120 Z2686 120),Z5384,(R Z7466 u104 104)⟩,⟨Z1447,(R u57 (R u27 Z3015 27) 57),Z6594,(R (R Z7828 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1596 91),Z3193,(R Z6701 u54 54)⟩,⟨Z497,(R u57 Z2080 57),Z3575,(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108)⟩,⟨Z728,Z2443,(R (R Z3996 u8 8) u72 72),Z7261⟩,⟨(R Z1196 u85 85),(R u120 Z2837 120),(R Z6086 u6 6),(R (R (R Z7667 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1788 u33 33) u36 36),Z3263,Z6770⟩,⟨Z565,Z2207,Z3661,(R Z7025 u6 6)⟩,⟨Z773,(R u34 (R u18 Z2557 18) 34),(R Z4516 u36 36),(R Z7299 u104 104)⟩,⟨(R Z1357 u82 82),(R u57 Z2929 57),Z6214,(R (R Z7727 u30 30) u54 54)⟩⟩,⟨⟨(R Z190 u72 72),(R u101 Z1895 101),Z3319,(R (R Z6836 u30 30) u54 54)⟩,⟨Z628,(R u101 Z2317 101),Z3724,(R (R (R Z7111 u24 24) u44 44) u108 108)⟩,⟨(R (R Z878 u82 82) u85 85),Z2645,(R (R Z4837 u8 8) u72 72),(R Z7395 u54 54)⟩,⟨(R u27 Z1402 27),(R u57 Z2949 57),(R (R (R Z6466 u24 24) u44 44) u108 108),(R (R Z7805 u54 54) u104 104)⟩⟩,⟨⟨(R Z347 u72 72),(R u37 Z1971 37),Z3415,(R Z6881 u54 54)⟩,⟨Z699,Z2392,Z3835,(R (R Z7181 u44 44) u108 108)⟩,⟨(R Z1014 u24 24),Z2700,Z5962,(R (R Z7472 u44 44) u108 108)⟩,⟨(R Z1499 u85 85),(R u121 (R u91 Z3041 91) 121),(R Z6622 u104 104),(R Z7834 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1632 u24 24) u30 30),Z3199,(R (R Z6728 u6 6) u54 54)⟩,⟨Z509,(R u34 Z2134 34),Z3595,(R Z7007 u6 6)⟩,⟨Z734,Z2455,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7269 u54 54) u104 104)⟩,⟨(R u120 Z1245 120),Z2850,Z6102,(R (R (R Z7671 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z126 65),Z1854,Z3271,(R Z6781 u24 24)⟩,⟨(R Z588 u44 44),Z2276,Z3670,(R Z7032 u6 6)⟩,⟨Z793,(R (R Z2591 u82 82) u98 98),(R Z4568 u36 36),(R (R (R Z7346 u30 30) u44 44) u108 108)⟩,⟨(R u91 Z1379 91),(R u121 Z2933 121),(R Z6250 u30 30),(R (R (R Z7779 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u101 Z1903 101),Z3339,(R Z6857 u104 104)⟩,⟨Z645,(R Z2351 u38 38),Z3749,(R (R Z7152 u44 44) u108 108)⟩,⟨(R u27 Z941 27),Z2656,(R (R Z4869 u8 8) u72 72),(R (R (R Z7437 u30 30) u44 44) u108 108)⟩,⟨(R u91 Z1422 91),(R u121 Z2976 121),(R Z6510 u30 30),(R (R Z7815 u54 54) u104 104)⟩⟩,⟨⟨Z352,(R u101 Z1996 101),Z3441,(R Z6897 u6 6)⟩,⟨Z706,Z2406,Z3861,Z7198⟩,⟨(R Z1037 u82 82),(R u101 Z2729 101),Z5994,Z7477⟩,⟨(R Z1550 u86 86),Z3100,(R (R Z6637 u44 44) u108 108),Z7838⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1657,Z3204,Z6749⟩,⟨(R u27 Z531 27),Z2162,Z3632,(R (R Z7014 u6 6) u104 104)⟩,⟨Z747,(R (R Z2486 u104 104) u108 108),(R (R Z4024 u8 8) u72 72),(R (R Z7276 u44 44) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u120 Z2889 120),Z6146,(R (R (R (R Z7705 u30 30) u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z1869 u104 104) u108 108),Z3283,Z6787⟩,⟨Z603,(R u37 Z2285 37),Z3694,(R Z7050 u54 54)⟩,⟨Z806,Z2600,Z4728,(R (R (R Z7370 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1383 91),(R u121 Z2939 121),(R Z6284 u54 54),Z7785⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u101 Z1941 101),Z3359,(R (R Z6865 u44 44) u108 108)⟩,⟨Z666,Z2371,Z3786,(R (R Z7156 u44 44) u108 108)⟩,⟨(R u91 Z971 91),(R u120 Z2680 120),Z4941,(R (R (R Z7461 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1426 91),(R u121 Z2981 121),(R (R Z6574 u44 44) u108 108),(R (R Z7821 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z2000 101),Z3465,(R (R Z6924 u6 6) u104 104)⟩,⟨Z714,Z2421,Z3868,(R (R (R Z7231 u24 24) u44 44) u108 108)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u120 Z2781 120),Z6010,(R Z7483 u54 54)⟩,⟨(R u27 Z1559 27),(R u57 Z3118 57),(R (R (R Z6644 u44 44) u54 54) u108 108),(R Z7849 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u91 Z1584 91),Z3186,Z6682⟩,⟨(R Z480 u2 2),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3524,(R (R Z6934 u6 6) u24 24)⟩,⟨Z723,Z2435,(R (R Z3980 u8 8) u72 72),(R (R Z7245 u30 30) u54 54)⟩,⟨Z1184,Z2824,(R Z6066 u6 6),(R (R (R Z7653 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z3245,(R Z6761 u54 54)⟩,⟨(R u91 Z555 91),Z2170,Z3641,(R (R (R Z7020 u6 6) u44 44) u108 108)⟩,⟨Z761,(R u121 Z2529 121),(R (R Z4048 u8 8) u72 72),(R Z7287 u54 54)⟩,⟨(R Z1330 u30 30),(R u120 Z2900 120),(R Z6202 u104 104),(R (R (R Z7716 u30 30) u44 44) u108 108)⟩⟩,⟨⟨Z187,(R u101 Z1890 101),(R u120 Z3305 120),(R Z6825 u24 24)⟩,⟨(R Z614 u108 108),(R u101 Z2311 101),Z3718,(R (R Z7075 u44 44) u108 108)⟩,⟨(R Z824 u72 72),Z2641,(R (R Z4793 u8 8) u72 72),(R Z7385 u54 54)⟩,⟨(R u27 Z1395 27),(R u121 Z2945 121),(R Z6337 u54 54),(R (R (R Z7797 u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u37 Z1962 37),Z3390,(R Z6875 u54 54)⟩,⟨Z675,Z2380,Z3823,(R Z7170 u54 54)⟩,⟨(R u18 Z992 18),(R u120 Z2690 120),Z5619,(R (R Z7468 u44 44) u108 108)⟩,⟨(R Z1470 u30 30),(R u121 (R u91 Z3029 91) 121),(R Z6614 u104 104),(R (R (R Z7830 u44 44) u54 54) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1628 u24 24) u30 30),Z3195,(R Z6702 u54 54)⟩,⟨Z498,(R u121 Z2100 121),Z3578,(R (R Z7001 u6 6) u104 104)⟩,⟨Z729,Z2444,(R (R Z4000 u8 8) u72 72),Z7263⟩,⟨Z1232,(R u120 Z2839 120),(R (R Z6090 u6 6) u54 54),(R (R (R Z7668 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z116 65),Z1813,Z3264,(R Z6771 u104 104)⟩,⟨Z570,(R Z2219 u108 108),Z3663,(R Z7029 u6 6)⟩,⟨Z777,(R u34 (R u18 Z2561 18) 34),Z4528,(R (R Z7300 u44 44) u108 108)⟩,⟨(R u27 Z1363 27),(R u121 Z2930 121),(R Z6222 u54 54),(R (R (R Z7769 u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R Z192 u72 72),(R u101 Z1898 101),Z3326,Z6850⟩,⟨Z634,Z2325,Z3742,(R Z7114 u24 24)⟩,⟨(R u22 (R u18 Z894 18) 22),Z2646,(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R Z7426 u24 24) u104 104)⟩,⟨(R u27 Z1403 27),(R u57 Z2950 57),(R Z6486 u24 24),(R (R Z7809 u54 54) u104 104)⟩⟩,⟨⟨(R Z348 u72 72),(R u37 Z1972 37),Z3417,(R (R Z6889 u6 6) u24 24)⟩,⟨Z700,Z2395,Z3854,Z7184⟩,⟨Z1021,(R u37 Z2714 37),Z5966,Z7474⟩,⟨Z1536,Z3052,(R Z6626 u104 104),Z7835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1646,Z3200,Z6744⟩,⟨Z510,(R u34 Z2135 34),Z3613,(R (R (R (R Z7009 u6 6) u44 44) u104 104) u108 108)⟩,⟨Z739,Z2464,(R (R Z4016 u8 8) u72 72),(R (R Z7272 u44 44) u108 108)⟩,⟨(R (R Z1248 u72 72) u86 86),Z2858,Z6106,(R Z7674 u24 24)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1865 u98 98) u104 104) u108 108),Z3274,(R Z6782 u30 30)⟩,⟨Z593,(R u37 Z2278 37),Z3689,(R Z7036 u6 6)⟩,⟨Z796,(R (R Z2592 u82 82) u98 98),Z4664,(R (R Z7350 u30 30) u54 54)⟩,⟨(R u91 Z1380 91),(R u121 Z2934 121),Z6258,Z7782⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 Z1904 101),Z3351,(R Z6858 u104 104)⟩,⟨Z647,(R Z2353 u38 38),Z3750,(R (R Z7153 u44 44) u108 108)⟩,⟨(R u27 Z945 27),(R (R Z2670 u36 36) u56 56),(R (R Z4883 u8 8) u72 72),(R (R Z7441 u30 30) u54 54)⟩,⟨(R u91 Z1423 91),(R u121 Z2977 121),(R Z6512 u30 30),(R (R Z7818 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1997 101),Z3443,(R (R Z6898 u6 6) u54 54)⟩,⟨Z708,Z2412,Z3862,(R Z7199 u54 54)⟩,⟨(R Z1039 u82 82),(R u101 Z2732 101),(R Z5998 u104 104),(R Z7480 u54 54)⟩,⟨(R Z1551 u86 86),(R Z3101 u108 108),(R (R Z6638 u44 44) u108 108),(R Z7840 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u101 (R u65 Z1698 65) 101),Z3206,Z6755⟩,⟨(R u91 Z544 91),(R (R Z2164 u98 98) u108 108),Z3633,(R (R (R Z7016 u6 6) u44 44) u108 108)⟩,⟨Z752,(R (R Z2487 u104 104) u108 108),(R (R Z4028 u8 8) u72 72),Z7279⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u120 Z2892 120),(R Z6157 u54 54),(R (R (R Z7712 u30 30) u44 44) u108 108)⟩⟩,⟨⟨(R (R Z165 u2 2) u36 36),(R (R (R Z1870 u98 98) u104 104) u108 108),(R u120 Z3292 120),(R Z6790 u54 54)⟩,⟨Z605,(R u37 Z2291 37),Z3696,Z7051⟩,⟨Z809,Z2613,(R (R Z4734 u8 8) u72 72),(R Z7373 u104 104)⟩,⟨(R u91 Z1384 91),(R u121 Z2941 121),Z6286,Z7786⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z1958,Z3382,(R (R (R Z6866 u44 44) u54 54) u108 108)⟩,⟨Z669,Z2374,Z3789,(R (R Z7157 u44 44) u108 108)⟩,⟨(R u91 Z977 91),Z2683,Z4947,(R Z7462 u104 104)⟩,⟨(R u91 Z1427 91),(R u57 (R u27 Z3003 27) 57),Z6578,(R (R Z7823 u44 44) u108 108)⟩⟩,⟨⟨Z455,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3469,(R (R (R Z6925 u6 6) u44 44) u108 108)⟩,⟨Z715,Z2429,Z3875,(R Z7232 u24 24)⟩,⟨Z1148,(R u120 Z2790 120),(R Z6018 u54 54),Z7484⟩,⟨(R u27 Z1565 27),(R u121 Z3132 121),(R (R Z6646 u44 44) u108 108),(R u27 Z1565 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1586 91),Z3187,(R Z6690 u54 54)⟩,⟨(R Z481 u2 2),(R u57 Z2067 57),Z3564,(R (R (R Z6939 u6 6) u44 44) u108 108)⟩,⟨Z724,Z2437,(R (R Z3984 u8 8) u72 72),(R (R Z7258 u44 44) u108 108)⟩,⟨Z1193,(R Z2829 u56 56),(R (R Z6070 u6 6) u104 104),(R (R (R (R Z7660 u24 24) u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z99 1),Z1765,Z3259,Z6763⟩,⟨(R u91 Z557 91),Z2188,Z3642,(R (R (R Z7021 u6 6) u44 44) u108 108)⟩,⟨Z765,Z2541,(R Z4276 u36 36),Z7288⟩,⟨(R Z1355 u82 82),(R u120 Z2903 120),(R (R Z6206 u44 44) u108 108),(R (R (R Z7717 u30 30) u44 44) u108 108)⟩⟩,⟨⟨(R Z188 u72 72),(R u101 Z1891 101),(R u120 Z3308 120),(R (R (R Z6832 u30 30) u44 44) u108 108)⟩,⟨(R Z617 u108 108),(R u101 Z2313 101),Z3721,Z7078⟩,⟨(R Z828 u72 72),Z2642,(R (R Z4813 u8 8) u72 72),(R Z7389 u54 54)⟩,⟨(R u27 Z1398 27),Z2946,(R Z6339 u54 54),(R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u37 Z1969 37),Z3403,(R Z6878 u54 54)⟩,⟨Z678,Z2382,Z3824,Z7179⟩,⟨(R u18 Z1003 18),(R u120 Z2691 120),(R Z5954 u6 6),(R (R Z7469 u44 44) u108 108)⟩,⟨(R Z1495 u85 85),(R u121 (R u91 Z3038 91) 121),(R (R Z6618 u54 54) u104 104),(R (R (R Z7831 u44 44) u54 54) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1630 u24 24) u30 30),Z3196,(R Z6704 u54 54)⟩,⟨Z506,Z2117,Z3579,(R (R (R Z7002 u6 6) u44 44) u108 108)⟩,⟨Z732,Z2449,(R (R Z4004 u8 8) u72 72),(R (R (R Z7265 u44 44) u104 104) u108 108)⟩,⟨(R u120 Z1234 120),(R u120 Z2841 120),(R Z6094 u6 6),(R (R (R Z7669 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z118 65),Z1814,Z3265,Z6775⟩,⟨Z576,(R Z2220 u108 108),Z3666,(R Z7030 u6 6)⟩,⟨Z784,(R Z2588 u98 98),Z4544,Z7303⟩,⟨(R u27 Z1377 27),(R u121 Z2931 121),(R Z6224 u54 54),(R Z7771 u104 104)⟩⟩,⟨⟨(R Z193 u72 72),(R u101 Z1899 101),Z3327,Z6855⟩,⟨(R Z640 u5 5),Z2329,Z3743,(R (R (R Z7121 u30 30) u44 44) u108 108)⟩,⟨(R u22 (R u18 Z896 18) 22),Z2647,(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R (R Z7427 u24 24) u44 44) u108 108)⟩,⟨(R u27 Z1404 27),(R u121 Z2973 121),(R Z6498 u30 30),(R Z7810 u104 104)⟩⟩,⟨⟨(R Z349 u72 72),(R u37 Z1973 37),Z3420,(R Z6892 u6 6)⟩,⟨Z702,Z2401,Z3858,(R Z7194 u104 104)⟩,⟨Z1032,(R u37 (R u21 Z2716 21) 37),(R Z5982 u24 24),Z7475⟩,⟨Z1545,(R Z3075 u44 44),(R (R Z6630 u44 44) u108 108),Z7836⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1652,Z3201,(R Z6745 u54 54)⟩,⟨(R u27 Z518 27),(R Z2140 u44 44),Z3619,(R (R Z7011 u6 6) u104 104)⟩,⟨Z742,Z2477,(R (R Z4020 u8 8) u72 72),(R (R Z7273 u44 44) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u120 Z2886 120),(R Z6126 u30 30),(R (R (R Z7698 u30 30) u44 44) u108 108)⟩⟩,⟨⟨Z141,(R (R (R Z1866 u98 98) u104 104) u108 108),Z3276,(R Z6785 u104 104)⟩,⟨Z596,(R u37 Z2281 37),Z3690,(R (R Z7046 u44 44) u108 108)⟩,⟨(R Z799 u8 8),(R (R Z2593 u82 82) u98 98),Z4672,Z7365⟩,⟨(R u91 Z1381 91),(R u121 Z2935 121),(R (R Z6266 u44 44) u108 108),Z7783⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u101 Z1939 101),Z3352,(R (R Z6860 u54 54) u104 104)⟩,⟨Z648,Z2358,Z3756,(R (R Z7154 u44 44) u108 108)⟩,⟨(R u27 Z954 27),Z2676,Z4912,(R (R Z7454 u44 44) u108 108)⟩,⟨(R u91 Z1424 91),(R u121 Z2978 121),(R (R Z6522 u30 30) u54 54),(R (R Z7819 u44 44) u108 108)⟩⟩,⟨⟨Z429,(R u101 Z1998 101),Z3445,(R (R (R Z6910 u6 6) u44 44) u108 108)⟩,⟨Z711,Z2415,Z3864,Z7200⟩,⟨Z1040,(R u101 Z2734 101),(R (R Z6002 u44 44) u108 108),Z7481⟩,⟨(R Z1552 u86 86),(R Z3103 u108 108),(R (R Z6639 u44 44) u108 108),(R Z7843 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R u101 (R u65 Z1703 65) 101),Z3219,(R Z6756 u104 104)⟩,⟨(R u91 Z546 91),(R (R Z2165 u98 98) u108 108),Z3635,(R (R (R Z7017 u6 6) u44 44) u108 108)⟩,⟨Z755,(R u57 Z2490 57),(R (R Z4032 u8 8) u72 72),Z7281⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u120 Z2894 120),Z6170,(R (R (R Z7713 u30 30) u44 44) u108 108)⟩⟩,⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R u37 Z1879 37),(R u120 Z3299 120),(R (R (R Z6822 u24 24) u44 44) u108 108)⟩,⟨Z608,(R u101 Z2304 101),Z3708,(R Z7057 u30 30)⟩,⟨Z813,Z2616,(R (R Z4739 u8 8) u72 72),(R (R Z7374 u54 54) u104 104)⟩,⟨(R u91 Z1385 91),(R u121 Z2942 121),Z6288,(R Z7788 u54 54)⟩⟩,⟨⟨(R Z298 u86 86),(R u37 Z1959 37),Z3384,Z6870⟩,⟨Z670,Z2376,Z3791,(R Z7160 u54 54)⟩,⟨(R u91 Z980 91),(R u120 Z2684 120),Z4949,(R Z7463 u104 104)⟩,⟨(R u91 Z1428 91),(R u57 (R u27 Z3012 27) 57),Z6582,(R (R (R Z7824 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z459,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3475,(R Z6927 u6 6)⟩,⟨Z716,Z2430,Z3880,(R Z7234 u24 24)⟩,⟨(R u21 Z1164 21),(R Z2804 u86 86),Z6022,(R Z7486 u54 54)⟩,⟨(R u27 Z1566 27),(R u121 Z3138 121),Z6654,(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1591 91),Z3188,(R Z6692 u54 54)⟩,⟨Z492,(R u57 Z2076 57),Z3574,(R (R (R (R Z6975 u6 6) u24 24) u44 44) u108 108)⟩,⟨Z726,Z2439,(R (R Z3988 u8 8) u72 72),Z7260⟩,⟨(R Z1195 u85 85),(R Z2830 u56 56),(R (R (R Z6074 u6 6) u44 44) u108 108),(R (R Z7661 u24 24) u104 104)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1787 u33 33) u36 36),Z3262,Z6764⟩,⟨Z560,(R Z2193 u44 44),Z3645,(R Z7023 u6 6)⟩,⟨Z768,(R u34 (R u18 Z2551 18) 34),(R Z4432 u36 36),(R Z7290 u54 54)⟩,⟨Z1356,(R u120 (R Z2910 u104 104) 120),Z6210,(R (R Z7720 u30 30) u54 54)⟩⟩,⟨⟨(R Z189 u72 72),(R u101 Z1894 101),Z3317,(R Z6835 u30 30)⟩,⟨Z621,(R u101 Z2316 101),Z3722,Z7080⟩,⟨(R Z829 u72 72),Z2644,(R (R Z4831 u8 8) u72 72),Z7390⟩,⟨(R u27 Z1401 27),(R u57 Z2948 57),(R (R Z6462 u24 24) u104 104),(R (R (R Z7801 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z346,(R u37 Z1970 37),Z3412,Z6880⟩,⟨Z684,Z2388,Z3830,(R Z7180 u104 104)⟩,⟨(R u18 Z1005 18),(R u120 Z2692 120),Z5958,(R (R (R Z7471 u44 44) u54 54) u108 108)⟩,⟨Z1496,(R u121 (R u91 Z3040 91) 121),(R (R Z6620 u54 54) u104 104),Z7833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1631 u24 24),Z3197,(R (R (R Z6724 u6 6) u44 44) u108 108)⟩,⟨Z507,(R u34 Z2122 34),Z3593,(R Z7005 u6 6)⟩,⟨Z733,Z2450,(R (R Z4008 u8 8) u72 72),(R Z7268 u104 104)⟩,⟨(R u120 Z1236 120),Z2845,(R Z6096 u6 6),(R (R (R (R Z7670 u24 24) u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u65 Z125 65),Z1817,Z3270,(R Z6776 u54 54)⟩,⟨Z582,Z2222,Z3668,(R (R Z7031 u6 6) u54 54)⟩,⟨Z787,(R (R Z2590 u82 82) u98 98),Z4552,(R Z7304 u54 54)⟩,⟨(R u91 Z1378 91),(R u121 Z2932 121),Z6226,(R Z7774 u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u101 Z1901 101),Z3337,(R (R (R Z6856 u44 44) u104 104) u108 108)⟩,⟨(R Z643 u5 5),Z2342,Z3746,(R (R (R Z7145 u44 44) u104 104) u108 108)⟩,⟨(R u18 Z898 18),Z2651,(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z7431 u24 24) u54 54)⟩,⟨(R u91 Z1421 91),(R u121 Z2974 121),(R (R (R Z6506 u30 30) u44 44) u108 108),(R (R Z7812 u54 54) u104 104)⟩⟩,⟨⟨(R Z350 u72 72),(R u37 Z1974 37),Z3437,(R (R (R Z6894 u6 6) u44 44) u108 108)⟩,⟨Z705,Z2404,Z3859,(R (R Z7195 u44 44) u108 108)⟩,⟨Z1034,(R u37 (R u21 Z2720 21) 37),(R Z5986 u30 30),(R Z7476 u54 54)⟩,⟨(R Z1547 u86 86),(R Z3076 u44 44),(R (R Z6636 u44 44) u108 108),(R Z7837 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1654,Z3202,Z6747⟩,⟨(R u27 Z522 27),Z2150,Z3620,(R (R Z7012 u6 6) u104 104)⟩,⟨Z744,(R (R Z2483 u104 104) u108 108),(R (R Z4022 u8 8) u72 72),(R (R (R Z7275 u44 44) u54 54) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u120 Z2887 120),(R (R Z6142 u44 44) u108 108),(R Z7699 u30 30)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z1867 u98 98) u104 104),Z3277,(R (R Z6786 u44 44) u108 108)⟩,⟨Z602,(R u37 Z2284 37),Z3691,Z7049⟩,⟨Z804,Z2594,Z4676,(R Z7367 u54 54)⟩,⟨(R u91 Z1382 91),(R u121 Z2938 121),Z6270,(R Z7784 u54 54)⟩⟩,⟨⟨(R Z295 u72 72),(R u101 Z1940 101),Z3353,(R (R Z6863 u44 44) u108 108)⟩,⟨Z665,Z2367,Z3763,(R (R (R Z7155 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z967 91),(R u120 Z2679 120),Z4938,(R Z7458 u54 54)⟩,⟨(R u91 Z1425 91),(R u121 Z2979 121),(R Z6526 u30 30),(R (R (R Z7820 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1999 101),Z3446,(R Z6915 u6 6)⟩,⟨Z712,Z2418,Z3866,(R (R Z7230 u24 24) u104 104)⟩,⟨(R u22 (R u21 Z1051 21) 22),(R u101 Z2740 101),Z6006,Z7482⟩,⟨(R u27 Z1554 27),(R u57 Z3112 57),(R (R (R Z6642 u44 44) u54 54) u108 108),(R Z7846 u54 54)⟩⟩⟩,⟨⟨⟨Z88,(R u101 (R u65 Z1704 65) 101),Z3231,(R (R Z6757 u44 44) u108 108)⟩,⟨(R u91 Z548 91),(R Z2168 u98 98),Z3637,(R (R (R Z7018 u6 6) u44 44) u108 108)⟩,⟨Z758,(R u121 Z2516 121),(R (R Z4040 u8 8) u72 72),(R Z7284 u54 54)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u120 Z2896 120),(R Z6190 u30 30),(R (R (R Z7714 u30 30) u44 44) u108 108)⟩⟩,⟨⟨Z182,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u120 Z3301 120),(R Z6823 u24 24)⟩,⟨Z612,(R u101 Z2307 101),Z3713,(R (R Z7061 u44 44) u108 108)⟩,⟨Z819,Z2626,(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R (R Z7380 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1390 91),(R u121 Z2943 121),(R Z6318 u104 104),Z7789⟩⟩,⟨⟨Z300,(R u37 Z1960 37),Z3385,(R Z6871 u54 54)⟩,⟨Z671,Z2377,Z3792,(R Z7167 u54 54)⟩,⟨Z985,(R u120 Z2685 120),Z4951,(R (R Z7465 u54 54) u104 104)⟩,⟨(R u91 Z1429 91),(R u57 (R u27 Z3014 27) 57),(R Z6590 u54 54),(R (R (R Z7827 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z463,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3512,(R Z6930 u6 6)⟩,⟨Z717,Z2432,Z3881,(R (R (R Z7241 u30 30) u44 44) u108 108)⟩,⟨Z1180,Z2806,(R Z6034 u6 6),(R (R (R (R Z7636 u24 24) u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1570 27),(R u121 Z3144 121),(R Z6664 u54 54),(R u27 Z1570 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12647 ok12647)
