import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350985551916) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 9445615748240659480588) (lf 31338833158153) (lf 31338833158153)) (lf 5704933395) (lf 9445872513899808129212)) (node (node (lf 106507) (lf 109962705862684) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 87971265249306) (lf 4362477615) (lf 4362477615)) (lf 1135030266232520908) (lf 3162383)) (node (node (lf 12416393353) (lf 8265006135112823734324) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 103364830920736) (lf 35738222026805) (lf 35738222026805)) (lf 134705543946405) (lf 3457381)) (node (node (lf 53330676293661) (lf 9445804897225986129928) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 122060555403356) (lf 106115691421857) (lf 106115691421857)) (lf 137455329886418) (lf 837764098019508268))) (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 6936669404126758780942) (lf 828759099802173576) (lf 828759099802173576)) (lf 16443416773) (lf 1153061708313116862)) (node (node (lf 9961448981879698046982) (lf 954865381221548060) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1387172460663054372) (lf 8117360110635189665818) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1144037465621479638) (lf 3277089)) (node (node (lf 33537051025421) (lf 8412724220483030745172) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 9445804910420125663264) (lf 33538661785629) (lf 33538661785629)) (lf 16846282987) (lf 3219847)) (node (node (lf 1335331) (lf 7231817308207136849932) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 8191237171017337569328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443547861) (lf 1135043454868357240))) (node (node (node (lf 1613957) (lf 139652204838996) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 96766553096206) (lf 103915728511117) (lf 103915728511117)) (lf 8120967193) (lf 8658034785)) (node (node (lf 12147957907) (lf 1117015860944044060) (lf 12147957907) (lf 12147957907)) (node (lf 1564823) (lf 8781641055673546145818) (lf 1564823) (lf 1564823)) (lf 6510321697) (lf 3473719)) (node (node (lf 86441664369572614550798358) (lf 8117261021547782684680) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 8707709969688055742500) (lf 1564735) (lf 1564735)) (lf 1135037413930598572) (lf 11543863340)) (node (node (lf 125905692565667) (lf 8781370831999322030092) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404100) (lf 120958896275516) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16980598971) (lf 15033171996))) (node (node (node (lf 1188963496369373188) (lf 7896161310237346398232) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105015240155279) (lf 8117450176030667472910) (lf 105015240155279) (lf 105015240155279)) (lf 53332555816989) (lf 1157564758855778496)) (node (node (lf 14429659287) (lf 7896161319033439420456) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 96767761055776) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 3244363)) (node (node (lf 122608365592719) (lf 1114120) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1441840) (lf 12819325087) (lf 12819325087)) (lf 139654017630382) (lf 102263909990428)) (node (node (lf 1368103) (lf 6936768482219049484300) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 129757136912476) (lf 1925339) (lf 1925339)) (lf 141304224768237) (lf 94569274638376)))) (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (node (lf 10920724719606218145800) (lf 8781641047976964751372) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14430134419) (lf 14093889002893577404478)) (node (node (lf 1171595) (lf 1035922479140667420) (lf 1171595) (lf 1171595)) (node (lf 4362477609) (lf 8707583863400931000346) (lf 4362477609) (lf 4362477609)) (lf 69825498701911) (lf 3358995)) (node (node (lf 17044376608787) (lf 9298023806540972556346) (lf 17044376608787) (lf 17044376608787)) (node (lf 33539064504365) (lf 107762877497376) (lf 33539064504365) (lf 33539064504365)) (lf 1099004218327990436) (lf 3309933)) (node (node (lf 10625756967207516225564) (lf 78074720927756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744801) (lf 1818718) (lf 141300197744801) (lf 141300197744801)) (lf 8121131061) (lf 1116994971498381370))) (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 6493974567954688507918) (lf 26941055082509) (lf 26941055082509)) (lf 14430134423) (lf 8658083965)) (node (node (lf 86871016292486) (lf 1135009369000722460) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 8781442897289941483546) (lf 134702591025317) (lf 134702591025317)) (lf 1843297) (lf 3375401)) (node (node (lf 51129505521677) (lf 9298185957018279116896) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 120957285662756) (lf 106115557187765) (lf 106115557187765)) (lf 8389501029) (lf 3441021)) (node (node (lf 124255955353763) (lf 8707556834106585333772) (lf 124255955353763) (lf 124255955353763)) (node (lf 9445602263833815416992) (lf 8191345257408394657840) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1693423836756607032) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 1163278) (lf 130303739076749) (lf 130303739076749)) (lf 6376087579) (lf 141304359002337)) (node (node (lf 14295441541) (lf 1135032458745249820) (lf 14295441541) (lf 14295441541)) (node (lf 3825639465) (lf 129752707727386) (lf 3825639465) (lf 3825639465)) (lf 8657838113) (lf 3375425)) (node (node (lf 122606352326811) (lf 8781370829800298774536) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 120957285662756) (lf 8523358271) (lf 8523358271)) (lf 1135037413527748780) (lf 12886040640)) (node (node (lf 125906229469349) (lf 8191093036038052151308) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503908999) (lf 8781641078763290329156) (lf 15503908999) (lf 15503908999)) (lf 16846250171) (lf 16912449564))) (node (node (node (lf 92919001325703) (lf 9150548914451132366872) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458745999) (lf 9445615749340171108366) (lf 131404458745999) (lf 131404458745999)) (lf 68725718556701) (lf 3252619)) (node (node (lf 14429708439) (lf 9150548923247225389096) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 1310752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15504007331) (lf 3260753)) (node (node (lf 8191210140627843104910) (lf 96766150443016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 107764756545596) (lf 17114325151) (lf 17114325151)) (lf 909361) (lf 123154631229468)) (node (node (lf 11745435815) (lf 96766418878476) (lf 11745435815) (lf 11745435815)) (node (lf 14832738501) (lf 129757271130206) (lf 14832738501) (lf 14832738501)) (lf 139105067049149) (lf 123156577386536)))) (node (node (node (node (lf 1138821) (lf 13423247412) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 8781650055176219508748) (lf 97318121824393) (lf 97318121824393)) (lf 51132995625029) (lf 141304358887615)) (node (node (lf 1206988890263601156) (lf 837765192095219740) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 864788446912544936) (lf 8781388854094412939290) (lf 864788446912544936) (lf 864788446912544936)) (lf 105784551419033653416149022) (lf 3277083)) (node (node (lf 837756402512576650) (lf 9150593972437638709312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860077) (lf 8707854082677108604960) (lf 68723570860077) (lf 68723570860077)) (lf 16040911075) (lf 3482023)) (node (node (lf 123708011454623) (lf 78074720927756) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 1949806) (lf 106115557105825) (lf 106115557105825)) (lf 7852564533) (lf 1135012668542779456))) (node (node (node (lf 9463472261) (lf 15034024032) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 8707583856803861233678) (lf 59926672416781) (lf 59926672416781)) (lf 8120885333) (lf 8658083937)) (node (node (lf 1204243) (lf 123158724870172) (lf 1204243) (lf 1204243)) (node (lf 16443154597) (lf 8707709964190497603610) (lf 16443154597) (lf 16443154597)) (lf 53332690051105) (lf 3506479)) (node (node (lf 1302559) (lf 8117197971152999383048) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 6936768495413189017636) (lf 139101174472885) (lf 139101174472885)) (lf 13429788191944845590572) (lf 3383707)) (node (node (lf 55528357437477) (lf 87970325725196) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459212463387459588) (lf 122057602613296) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16712106168) (lf 11543085084))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 8117360104038119899150) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14832853147) (lf 141304358772929)) (node (node (lf 116560313385106) (lf 1135043453861691420) (lf 116560313385106) (lf 116560313385106)) (node (lf 3825541145) (lf 90170691190816) (lf 3825541145) (lf 3825541145)) (lf 141302345490593) (lf 3178821)) (node (node (lf 122606352326799) (lf 90169080578056) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 8707863092075386617892) (lf 4228243487) (lf 4228243487)) (lf 8523735143) (lf 15033524320)) (node (node (lf 125905692565637) (lf 103363488743436) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 129755526299716) (lf 13490495625) (lf 13490495625)) (lf 70926889492573) (lf 95668115193886))) (node (node (node (lf 110512261111941) (lf 837761893560287260) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410574) (lf 122055320911886) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12839492372788973043740) (lf 3211529)) (node (node (lf 1677910025) (lf 7084360466799689891884) (lf 1677910025) (lf 1677910025)) (node (lf 138001528627387) (lf 8117360113933724549152) (lf 138001528627387) (lf 138001528627387)) (lf 59930162274341) (lf 3277149)) (node (node (lf 18144022470681) (lf 107761266884616) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 129754989428796) (lf 35738221944865) (lf 35738221944865)) (lf 1657395038999380016) (lf 837756401438113822)) (node (node (lf 15503515811) (lf 7231970430594467725324) (lf 15503515811) (lf 15503515811)) (node (lf 14832738445) (lf 9445804944504986124382) (lf 14832738445) (lf 14832738445)) (lf 141304224522429) (lf 98967589650476)))) (node (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 8781713105571002810380) (lf 101716705222793) (lf 101716705222793)) (lf 14295916741) (lf 140203773386943)) (node (node (lf 112159649513604) (lf 864790088797028380) (lf 112159649513604) (lf 112159649513604)) (node (lf 105564995944616) (lf 129752707727386) (lf 105564995944616) (lf 105564995944616)) (lf 123710025162911) (lf 3522845)) (node (node (lf 8043618172539877081226) (lf 9372062987713613070400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 8781650066171335786528) (lf 68723839311925) (lf 68723839311925)) (lf 16040960235) (lf 3424633)) (node (node (lf 1008911880453079192) (lf 6051225687487578062860) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 7231970450385677025328) (lf 141300197695665) (lf 141300197695665)) (lf 16712114357) (lf 1008922874092453972))) (node (node (node (lf 1155205) (lf 17047289982) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 6936714440123032567822) (lf 59927477723149) (lf 59927477723149)) (lf 8120885273) (lf 70926889590849)) (node (node (lf 1728659) (lf 1117009263874179100) (lf 1728659) (lf 1728659)) (node (lf 1564857) (lf 9445615755937240875034) (lf 1564857) (lf 1564857)) (lf 6510338081) (lf 3522869)) (node (node (lf 52228882915351) (lf 78074452492296) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135012671898730676) (lf 8707655926492527198244) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 139104127590573) (lf 10201686040)) (node (node (lf 95119098552483) (lf 8117288045344570212364) (lf 95119098552483) (lf 95119098552483)) (node (lf 112713432342661) (lf 130853695766576) (lf 112713432342661) (lf 112713432342661)) (lf 8523833403) (lf 12885426204))) (node (node (node (lf 1171591) (lf 139654889193596) (lf 1171591) (lf 1171591)) (node (lf 61026049777679) (lf 8781442890692871716878) (lf 61026049777679) (lf 61026049777679)) (lf 14698569883) (lf 141303956119745)) (node (node (lf 2080579607) (lf 8265006123018195828766) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 8191093047033168429088) (lf 12416622745) (lf 12416622745)) (lf 1153045214564941984) (lf 3293509)) (node (node (lf 105014032031887) (lf 103363220307976) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 103365904662576) (lf 12953575599) (lf 12953575599)) (lf 140203773452463) (lf 83572212072472)) (node (node (lf 8412490009117514285188) (lf 1146892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328519692063621130) (lf 122060555403356) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 114852675792889672658419772) (lf 123155906297886))) (node (node (node (lf 900812293645844612) (lf 783720896249823260) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622125) (lf 140747018862606) (lf 35737416622125) (lf 35737416622125)) (lf 139103322218709) (lf 3195149)) (node (node (lf 10268893321) (lf 9298023798844391161900) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261210) (lf 8781442900588476366880) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 125909316706469) (lf 3318163)) (node (node (lf 53328528793625) (lf 122054918258696) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 122058944790596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007251) (lf 1144001176099864606)) (node (node (lf 8486285992611741450374) (lf 8117450174931155845132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 647183) (lf 139104127525053) (lf 116559775957036))))) (node (node (node (node (node (lf 155653) (lf 138550008840236) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 8191345237617185357836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14430150867) (lf 9335178535360133824700)) (node (node (lf 122891) (lf 954857684640038940) (lf 122891) (lf 122891)) (node (lf 35737416605737) (lf 6936696432321592819738) (lf 35737416605737) (lf 35737416605737)) (lf 1135028616763703500) (lf 3211535)) (node (node (lf 101715631349897) (lf 9298023803242437673012) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 8707709967489032486944) (lf 35738222026797) (lf 35738222026797)) (lf 1099008066820260036) (lf 3408231)) (node (node (lf 53330676293657) (lf 5682236762817187397644) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744829) (lf 1802332) (lf 141300197744829) (lf 141300197744829)) (lf 8389599349) (lf 1008900883859898412))) (node (node (node (lf 729663413244969092) (lf 13423345728) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 828759099802157192) (lf 8117261024846317568014) (lf 828759099802157192) (lf 828759099802157192)) (lf 1098999269653364932) (lf 1148555359906676926)) (node (node (lf 9961593097067773902854) (lf 1008908577555300380) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 8191147086930162090010) (lf 103916265447589) (lf 103916265447589)) (lf 1008928926708973726) (lf 3326241)) (node (node (lf 51129237069837) (lf 9150593983432754987092) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 96768029491236) (lf 68723570810925) (lf 68723570810925)) (lf 1126030764565946594) (lf 3375485)) (node (node (lf 11208532131) (lf 8117261023746805940236) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 107763951239216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443547829) (lf 1144050654123114616))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (node (lf 130304812916909) (lf 103363622961166) (lf 130304812916909) (lf 130304812916909)) (lf 1794139) (lf 8658034753)) (node (node (lf 14295441555) (lf 1135030259721961500) (lf 14295441555) (lf 14295441555)) (node (lf 1368215) (lf 9445723842328297963546) (lf 1368215) (lf 1368215)) (lf 70925010313249) (lf 3359035)) (node (node (lf 88521357615255) (lf 84671522357256) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 8117450188125295378468) (lf 4362592315) (lf 4362592315)) (lf 1067481769849749676) (lf 11678081070)) (node (node (lf 125906229436579) (lf 90169349013516) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 8781641074365243818044) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114816747) (lf 15301640220))) (node (node (node (lf 1188972292462395396) (lf 8265096191712208519192) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 8191237152325639897102) (lf 131404458762415) (lf 131404458762415)) (lf 68725987057749) (lf 1157563659344150720)) (node (node (lf 10671546515) (lf 8265096200508301541416) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 107762877497376) (lf 12416524441) (lf 12416524441)) (lf 15772459235) (lf 3178833)) (node (node (lf 7010483411371519295630) (lf 129751499767816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 129754184122416) (lf 17114325179) (lf 17114325179)) (lf 1144045712696983726) (lf 13422911516)) (node (node (lf 3154452519) (lf 7231916387398939181068) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 130856648556636) (lf 1794187) (lf 1794187)) (lf 141304224768221) (lf 95668786282536)))) (node (node (node (node (lf 548883) (lf 138550143057966) (lf 548883) (lf 548883)) (node (lf 10920724719606218129416) (lf 9445723834631716569100) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14698569875) (lf 14093889002893577273406)) (node (node (lf 1269899) (lf 1116987273641295900) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 6493992588950267789338) (lf 106114751783085) (lf 106114751783085)) (lf 53332690001951) (lf 3391763)) (node (node (lf 32437673631771) (lf 8412670162993851039802) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504349) (lf 8781532972581023940640) (lf 33539064504349) (lf 33539064504349)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 10625756967207516209176) (lf 6493893502061884063756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557171377) (lf 129757271130206) (lf 106115557171377) (lf 106115557171377)) (lf 8389566549) (lf 1135009370007896122))) (node (node (node (lf 2483134469) (lf 139650862661696) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 6936696425724523053070) (lf 59926672416805) (lf 59926672416805)) (lf 14967038103) (lf 70927023841345)) (node (node (lf 95667109314694) (lf 1144016568389681180) (lf 95667109314694) (lf 95667109314694)) (node (lf 12685058213) (lf 7231970438291049119770) (lf 12685058213) (lf 12685058213)) (lf 6510338141) (lf 3424553)) (node (node (lf 51131384602653) (lf 9372063005305799114848) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 1343524) (lf 106115557187757) (lf 106115557187757)) (lf 7315693613) (lf 3473789)) (node (node (lf 1351717) (lf 8781343810401557757964) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 120958090969136) (lf 565315) (lf 565315)) (lf 17181909236) (lf 136349643374616))) (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 129751902421006) (lf 130304812884109) (lf 130304812884109)) (lf 14967087323) (lf 141304359002305)) (node (node (lf 14295670937) (lf 1144039658134208540) (lf 14295670937) (lf 14295670937)) (node (lf 8120639541) (lf 130852219371546) (lf 8120639541) (lf 8120639541)) (lf 8657838113) (lf 3440961)) (node (node (lf 88521357582479) (lf 9445453616455050592264) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 8707854084876131860516) (lf 4228341807) (lf 4228341807)) (lf 1957999) (lf 1638539)) (node (node (lf 125905424130181) (lf 90169349013516) (lf 125905424130181) (lf 125905424130181)) (node (lf 14362935430) (lf 9445723865418042146884) (lf 14362935430) (lf 14362935430)) (lf 16846119099) (lf 17046683676))) (node (node (node (lf 110511187370119) (lf 9150593950447406153752) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697969049742) (lf 120955809267726) (lf 855780697969049742) (lf 855780697969049742)) (lf 12839492374438441861204) (lf 3547567)) (node (node (lf 14429642887) (lf 9150593959243499175976) (lf 14429642887) (lf 14429642887)) (node (lf 1414197357364871227) (lf 129753110380576) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15772442787) (lf 3342673)) (node (node (lf 8191210140627843072142) (lf 8117414143935113560072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751483038) (lf 120958896275516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1056877) (lf 136348770959388)) (node (node (lf 11342766215) (lf 8707655913298387664908) (lf 11342766215) (lf 11342766215)) (node (lf 15906480325) (lf 130856782774366) (lf 15906480325) (lf 15906480325)) (lf 141304224719069) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 129751768203276) (lf 101716705222821) (lf 101716705222821)) (lf 6241820741) (lf 141304358756543)) (node (node (lf 1206988891270258698) (lf 1116988373152940060) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318457409704) (lf 96767358402586) (lf 97318457409704) (lf 97318457409704)) (lf 105785658228184424664121374) (lf 3326235)) (node (node (lf 981871590588432522) (lf 9298167925027583557696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860061) (lf 8781641058972081029152) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3252619)) (node (node (lf 123708011454617) (lf 8781289767206029213708) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 2097280) (lf 141300197728433) (lf 141300197728433)) (lf 16980582645) (lf 1144019867797536832))) (node (node (node (lf 1122437) (lf 15302459492) (lf 1122437) (lf 1122437)) (node (lf 33538124849165) (lf 8781370833098833657870) (lf 33538124849165) (lf 33538124849165)) (lf 5839167513) (lf 8658083905)) (node (node (lf 1234031379621265427) (lf 125357748158492) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1098981675520925860) (lf 8781496940485470027802) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 794719) (lf 3391797)) (node (node (lf 18144022454287) (lf 8781280757807751200776) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472877) (lf 7231916400593078714404) (lf 139101174472877) (lf 139101174472877)) (lf 139104127639781) (lf 3408255)) (node (node (lf 55528894308389) (lf 6493974566855176880140) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 8707863098672456384560) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17181909176) (lf 11677319196))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (node (lf 1062952877763625100) (lf 8191147080333092323342) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14967070931) (lf 141304224751841)) (node (node (lf 954862087250788484) (lf 1144050653250650140) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639529) (lf 6936714450018637217824) (lf 8120639529) (lf 8120639529)) (lf 141302345474209) (lf 3195205)) (node (node (lf 122608365609119) (lf 8707601867903835865096) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 8781650068370359042084) (lf 8523341871) (lf 8523341871)) (lf 7449927727) (lf 16644137080)) (node (node (lf 125906229436549) (lf 107761535320076) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490487432) (lf 130855037943876) (lf 13490487432) (lf 13490487432)) (lf 70926889492541) (lf 102265185058846))) (node (node (node (lf 110512261243017) (lf 1026913080728420380) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 8781650056275731136526) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12839492374438441811996) (lf 3227913)) (node (node (lf 2214797321) (lf 9297969755648862617644) (lf 2214797321) (lf 2214797321)) (node (lf 138001394393243) (lf 8191147090228696973344) (lf 138001394393243) (lf 138001394393243)) (lf 13134604257418382426148) (lf 3342685)) (node (node (lf 35736342749213) (lf 8781532959386884407304) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567457) (lf 130854501072956) (lf 70922862567457) (lf 70922862567457)) (lf 1007733) (lf 864777999202385950)) (node (node (lf 11745419399) (lf 8117414146134136815628) (lf 11745419399) (lf 11745419399)) (node (lf 15906480269) (lf 130857722298476) (lf 15906480269) (lf 15906480269)) (lf 139104664527069) (lf 102266124582956)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 9445804899425009385484) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134705007206597) (lf 1153061709118554334)) (node (node (lf 918828891447050372) (lf 1135006070465789980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 130852219371546) (lf 1482805) (lf 1482805)) (lf 140202833862815) (lf 3490079)) (node (node (lf 18143888236557) (lf 1135030264822464608) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221912093) (lf 9445732852826087604256) (lf 35738221912093) (lf 35738221912093)) (lf 15906726115) (lf 3449251)) (node (node (lf 123158188531870) (lf 84671790792716) (lf 123158188531870) (lf 123158188531870)) (node (lf 141300197695649) (lf 8117414165925346115632) (lf 141300197695649) (lf 141300197695649)) (lf 16980549861) (lf 1135023663659057236))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 7231862345302922264590) (lf 103915728511141) (lf 103915728511141)) (lf 8120967253) (lf 8658067553)) (node (node (lf 10403111059) (lf 1135023662652096540) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 8191345245313766752282) (lf 1515687) (lf 1515687)) (lf 794717) (lf 3359031)) (node (node (lf 52228882915343) (lf 8781289765007005958152) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671898730668) (lf 8781442902787499622436) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 130307497500845) (lf 1138716)) (node (node (lf 99517145063587) (lf 8191075021639542636556) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377215173) (lf 8117450201319434911804) (lf 125908377215173) (lf 125908377215173)) (lf 17114833147) (lf 1638428))) (node (node (node (lf 1237127) (lf 1008889885857382424) (lf 1237127) (lf 1237127)) (node (lf 11142328850567662002214) (lf 8117414147233648443406) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846119067) (lf 1157564759124410592)) (node (node (lf 2080563219) (lf 8412670147600688250910) (lf 2080563219) (lf 2080563219)) (node (lf 16711622837) (lf 90170691190816) (lf 16711622837) (lf 16711622837)) (lf 140752589668512) (lf 3342661)) (node (node (lf 122606218076303) (lf 107761266884616) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 107763951239216) (lf 12953575583) (lf 12953575583)) (lf 139654017663206) (lf 86870746972188)) (node (node (lf 8412526037914533249156) (lf 129751768203276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794253) (lf 8707863122861712195676) (lf 1794253) (lf 1794253)) (lf 114852675792889672658288700) (lf 136350046027806))) (node (node (node (lf 7379454317793297612932) (lf 810742494416699420) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719405) (lf 8781713106670514438158) (lf 3288719405) (lf 3288719405)) (lf 9298167940976811344076) (lf 3244301)) (node (node (lf 88520954929289) (lf 7084387492795500675124) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451571470490) (lf 7231970441589584003104) (lf 137451571470490) (lf 137451571470490)) (lf 134706081079493) (lf 3342687)) (node (node (lf 53330676293663) (lf 9445732839631948070920) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288176160) (lf 1605700) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2056419) (lf 774711504212951080)) (node (node (lf 1384489) (lf 8191237151226128269324) (lf 1384489) (lf 1384489)) (lf 6375989263) (lf 9445872513900345131228) (lf 117659287601196))))) (node (node (node (node (node (lf 155655) (lf 139649520484396) (lf 155655) (lf 155655)) (node (lf 10920688686960707141640) (lf 120955675049996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14698586323) (lf 9445872510601273245884)) (node (node (lf 221195) (lf 1008900880973791260) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 8117288053041151606810) (lf 3288703017) (lf 3288703017)) (lf 1135030266232471756) (lf 3260687)) (node (node (lf 828750302635278472) (lf 9298167918430513791028) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026781) (lf 8781496943784004911136) (lf 35738222026781) (lf 35738222026781)) (lf 1099008066820260004) (lf 3424615)) (node (node (lf 10625612834976808796184) (lf 5903597691702104670220) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691323553) (lf 129757136912476) (lf 106115691323553) (lf 106115691323553)) (lf 8121131109) (lf 1135001673426501676))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 84671925010446) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 2105473)) (node (node (lf 9961593105863866925062) (lf 1026922976333217820) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685090997) (lf 96767358402586) (lf 12685090997) (lf 12685090997)) (lf 1144037465621479582) (lf 3227941)) (node (node (lf 51131384569883) (lf 9298185950421209350228) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 103365099356196) (lf 68723570810909) (lf 68723570810909)) (lf 1941613) (lf 3391869)) (node (node (lf 15235063971) (lf 8191048000041778364428) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 8707746005082144538672) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16443416757) (lf 1144052853146370172))) (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 107761669537806) (lf 130304007577741) (lf 130304007577741)) (lf 6376104027) (lf 70926620958785)) (node (node (lf 14295670931) (lf 1144037459110920220) (lf 14295670931) (lf 14295670931)) (node (lf 104465954029718) (lf 122056126218266) (lf 104465954029718) (lf 104465954029718)) (lf 1056865) (lf 3391803)) (node (node (lf 88521357615247) (lf 6936696422425988169736) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 8191237164420267802660) (lf 4362592303) (lf 4362592303)) (lf 1135037413930401964) (lf 12080734260)) (node (node (lf 99517413531813) (lf 7231862344203410636812) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909065) (lf 130854501072956) (lf 15503909065) (lf 15503909065)) (lf 17114816731) (lf 15435874332))) (node (node (node (lf 1188972293469052934) (lf 9150539907251877609496) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131403519221903) (lf 107761669537806) (lf 131403519221903) (lf 131403519221903)) (lf 53332555767837) (lf 3162371)) (node (node (lf 14429642899) (lf 9150539916047970631720) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 120957017227296) (lf 16711622825) (lf 16711622825)) (lf 15369789603) (lf 3211601)) (node (node (lf 8191075032088930599054) (lf 130851011411976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 130853695766576) (lf 12819226783) (lf 12819226783)) (lf 909421) (lf 116557561364508)) (node (node (lf 6912598055) (lf 8117360102938608271372) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 140752253354076) (lf 1925259) (lf 1925259)) (lf 139105067180253) (lf 102265856147496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266661453876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 122055186694156) (lf 97318121824421) (lf 97318121824421)) (lf 981902380739747986) (lf 141304358985967)) (node (node (lf 1155085) (lf 1135001672419213340) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 7231862351899992031258) (lf 106114751783081) (lf 106114751783081)) (lf 69825498701855) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 9150539925943575281722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 8191345248612301635616) (lf 68723570860085) (lf 68723570860085)) (lf 1099008066820014244) (lf 3375473)) (node (node (lf 106113677910169) (lf 7231763265011608305676) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 130856782774366) (lf 106115557171361) (lf 106115557171361)) (lf 8389566517) (lf 1008911878976176192))) (node (node (node (lf 4630618117) (lf 14228717652) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 7231844330904412749838) (lf 33538393350157) (lf 33538393350157)) (lf 122060220809366) (lf 8658083961)) (node (node (lf 95668115988618) (lf 1135012667535654940) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460773) (lf 8117414153830718210074) (lf 134702859460773) (lf 134702859460773)) (lf 6510338141) (lf 3457321)) (node (node (lf 51131384569869) (lf 76974940848136) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 129753378816036) (lf 139100906021045) (lf 139100906021045)) (lf 8389500973) (lf 3539325)) (node (node (lf 55528088969251) (lf 9445426597056309575692) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 8707854091473201627184) (lf 1613893) (lf 1613893)) (lf 140754200461496) (lf 10603446300))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (node (lf 846773498580074636) (lf 130851414065166) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853203) (lf 141304358969569)) (node (node (lf 98966248243332) (lf 1117019159478976540) (lf 98966248243332) (lf 98966248243332)) (node (lf 4362543145) (lf 140747824168986) (lf 4362543145) (lf 4362543145)) (lf 141302345490653) (lf 3522881)) (node (node (lf 122606352326807) (lf 90169080578056) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 8781641061171104284708) (lf 4228341791) (lf 4228341791)) (lf 8523735147) (lf 14228217940)) (node (node (lf 99517413499013) (lf 8781388846397831544844) (lf 99517413499013) (lf 99517413499013)) (node (lf 15436677254) (lf 122058944790596) (lf 15436677254) (lf 15436677254)) (lf 9372081034554964132026) (lf 92369580261406))) (node (node (node (lf 92919001325701) (lf 1026907583170199580) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410598) (lf 8707854072781503954958) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12839366271999406669852) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 9298167911833444024360) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 130852622024736) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1053968771944571042) (lf 3178845)) (node (node (lf 8191210140077751713934) (lf 103363220307976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 122058407919676) (lf 1581121) (lf 1581121)) (lf 892977) (lf 138547794247708)) (node (node (lf 15503532199) (lf 8781442889593360089100) (lf 15503532199) (lf 15503532199)) (node (lf 13758931085) (lf 140752387571806) (lf 13758931085) (lf 13758931085)) (lf 141304224653533) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 105565599039546) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 130851279847436) (lf 97318121808009) (lf 97318121808009)) (lf 121510330785989) (lf 140204578824415)) (node (node (lf 9887652997285959254020) (lf 1135002771930857500) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105564995961004) (lf 120956614574106) (lf 105564995961004) (lf 105564995961004)) (lf 123710025195735) (lf 3375389)) (node (node (lf 981886983952621706) (lf 9371954901322555981888) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738221977645) (lf 9445723845626832846880) (lf 35738221977645) (lf 35738221977645)) (lf 130857387704486) (lf 3375481)) (node (node (lf 105563922088088) (lf 9445372553860781031436) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197728417) (lf 130857722298476) (lf 141300197728417) (lf 141300197728417)) (lf 16712114405) (lf 123158725222496))) (node (node (node (lf 11074084997) (lf 16644636792) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 90169483231246) (lf 59927477723173) (lf 59927477723173)) (lf 8120967255) (lf 8658067577)) (node (node (lf 1237139) (lf 138551887888412) (lf 1237139) (lf 1237139)) (node (lf 466983) (lf 8117450182627737239578) (lf 466983) (lf 466983)) (lf 8657838175) (lf 3473717)) (node (node (lf 52229017165851) (lf 9445363544462503018504) (lf 52229017165851) (lf 52229017165851)) (node (lf 864795044787683500) (lf 8117360116132747804708) (lf 864795044787683500) (lf 864795044787683500)) (lf 139104127639725) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 6936696424625011425292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 8781650074967428808752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8523849851) (lf 12080021532))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 96766553096206) (lf 1433647) (lf 1433647)) (lf 16846151899) (lf 141304224751809)) (node (node (lf 116560313335940) (lf 1144052852273938460) (lf 116560313335940) (lf 116560313335940)) (node (lf 12953526453) (lf 7231862355198526914592) (lf 12953526453) (lf 12953526453)) (lf 140752589668572) (lf 3227973)) (node (node (lf 87421577519247) (lf 9445471630853560107016) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 140748495257636) (lf 8523341855) (lf 8523341855)) (lf 8523735087) (lf 16912572540)) (node (node (lf 6641602578041397330052) (lf 120955675049996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 140750642741316) (lf 745551) (lf 745551)) (lf 70926889361469) (lf 116558836432926))) (node (node (node (lf 756688309476966532) (lf 1134999473395925020) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 129751902421006) (lf 1450033) (lf 1450033)) (lf 123709890978005) (lf 3326217)) (node (node (lf 3825410057) (lf 7084387488397454164012) (lf 3825410057) (lf 3825410057)) (node (lf 104466222637210) (lf 96767761055776) (lf 104466222637210) (lf 104466222637210)) (lf 130307497681093) (lf 3162463)) (node (node (lf 53328528793629) (lf 120955406614536) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862469153) (lf 140750105870396) (lf 70922862469153) (lf 70922862469153)) (lf 2056437) (lf 1116979578335592478)) (node (node (lf 15503581351) (lf 103363488743436) (lf 15503581351) (lf 15503581351)) (node (lf 778319) (lf 140753327095916) (lf 778319) (lf 778319)) (lf 139104664527037) (lf 105564659515436)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (node (lf 828759099802173604) (lf 84671925010446) (lf 828759099802173604) (lf 828759099802173604)) (lf 14832804037) (lf 1153061709118554302)) (node (node (lf 112161729912970) (lf 864793387331960860) (lf 112161729912970) (lf 112161729912970)) (node (lf 11363716799950966136868) (lf 6936768489915630878746) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 122610245099679) (lf 3178785)) (node (node (lf 33537319477275) (lf 8265105231896812109908) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311917) (lf 129753110380576) (lf 68723839311917) (lf 68723839311917)) (lf 16846266603) (lf 3473785)) (node (node (lf 1008911880453079192) (lf 6493947545257412608012) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 8191201142220318539824) (lf 141300197630113) (lf 141300197630113)) (lf 16980549845) (lf 1117015862219309152))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 90169483231246) (lf 97318390243469) (lf 97318390243469)) (lf 6510256153) (lf 8658067521)) (node (node (lf 14161207443) (lf 1008923970718318620) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 120956614574106) (lf 1515671) (lf 1515671)) (lf 6510321697) (lf 3408183)) (node (node (lf 52228882882575) (lf 84671522357256) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135011022429913260) (lf 7231970443788607258660) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 139104127393965) (lf 10604339230)) (node (node (lf 125905424130211) (lf 87970325725196) (lf 125905424130211) (lf 125905424130211)) (node (lf 954875284611965060) (lf 107764756545596) (lf 954875284611965060) (lf 954875284611965060)) (lf 16980599019) (lf 14227767324))) (node (node (node (lf 1368199) (lf 1116976278524887064) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 103363622961166) (lf 97318524477583) (lf 97318524477583)) (lf 9224371956933029675162) (lf 1157564759124410560)) (node (node (lf 10268893331) (lf 9150539910550412492830) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8707601881097975398432) (lf 12953526441) (lf 12953526441)) (lf 140752589652128) (lf 3162443)) (node (node (lf 122608365592731) (lf 120955406614536) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 120958090969136) (lf 17114341567) (lf 17114341567)) (lf 131407344877742) (lf 92368305192988)) (node (node (lf 8412526040113556504708) (lf 130851279847436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925325) (lf 8781650099156684619868) (lf 1925325) (lf 1925325)) (lf 114852675792889672121417788) (lf 138549069316126))) (node (node (node (lf 900812294652502150) (lf 837764092583575580) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 9445804900524521013262) (lf 35737416622121) (lf 35737416622121)) (lf 1008927827197329612) (lf 3260685)) (node (node (lf 10805780617) (lf 8264979113515059462196) (lf 10805780617) (lf 10805780617)) (node (lf 137451705688218) (lf 8117414157129253093408) (lf 137451705688218) (lf 137451705688218)) (lf 134706081079461) (lf 3514795)) (node (node (lf 35736342732825) (lf 129751499767816) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268019740704) (lf 129755526299716) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2056403) (lf 783718703467708456)) (node (node (lf 22542605918217) (lf 107761535320076) (lf 22542605918217) (lf 22542605918217)) (lf 7449731087) (lf 9445872513900345131196) (lf 123156845821996))))) (node (node (node (node (node (lf 286727) (lf 102266258800686) (lf 286727) (lf 286727)) (node (lf 10920724715757726105608) (lf 8707854071681992327180) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14698602707) (lf 2089087)) (node (node (lf 1155211) (lf 1026915279751708700) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 87971265249306) (lf 4362477613) (lf 4362477613)) (lf 1826911) (lf 3326223)) (node (node (lf 1269787) (lf 8265006138411358617658) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8117450185926272122912) (lf 68723839311931) (lf 68723839311931)) (lf 1062975421309026468) (lf 3244397)) (node (node (lf 10625756950164884652056) (lf 6051171644292049518604) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744817) (lf 130856648556636) (lf 141300197744817) (lf 141300197744817)) (lf 8121131093) (lf 864793392365174842))) (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 87970459942926) (lf 33538393350181) (lf 33538393350181)) (lf 14967038163) (lf 70927023841401)) (node (node (lf 9961593105864873598986) (lf 1116994970222805020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622757) (lf 8707655920994969059354) (lf 12416622757) (lf 12416622757)) (lf 1144036915530088606) (lf 3309861)) (node (node (lf 33537319477261) (lf 9150593984532266614870) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 107763145932836) (lf 68723570745373) (lf 68723570745373)) (lf 8389501035) (lf 3416479)) (node (node (lf 15235080355) (lf 84671790792716) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933327044768) (lf 8781532981377116962864) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298276040562678857908) (lf 10200776728))) (node (node (node (lf 1006706695) (lf 125359358771296) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 120955809267726) (lf 130304812884133) (lf 130304812884133)) (lf 6241869851) (lf 8657838145)) (node (node (lf 12147957893) (lf 1117018059967332380) (lf 12147957893) (lf 12147957893)) (node (lf 4362543157) (lf 8781650062872800903194) (lf 4362543157) (lf 4362543157)) (lf 794657) (lf 3350935)) (node (node (lf 105014166282395) (lf 87970057289736) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 8781532974780047196196) (lf 4362592287) (lf 4362592287)) (lf 9298226494919463764140) (lf 12483387450)) (node (node (lf 125905692598437) (lf 8117306059743079727116) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794311) (lf 120959433146436) (lf 15503794311) (lf 15503794311)) (lf 17114816699) (lf 16643981340))) (node (node (node (lf 1188972293469052932) (lf 8265105198911463276568) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131403384938639) (lf 8781532962685419290638) (lf 131403384938639) (lf 131403384938639)) (lf 68725987057693) (lf 3195139)) (node (node (lf 10671546503) (lf 8265105207707556298792) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 122056528871456) (lf 16711622809) (lf 16711622809)) (lf 15772475619) (lf 3244369)) (node (node (lf 8191210140627843104918) (lf 140746616209416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 140749300564016) (lf 17114325167) (lf 17114325167)) (lf 1056879) (lf 117657073008668)) (node (node (lf 11342766243) (lf 8191147079233580695564) (lf 11342766243) (lf 11342766243)) (node (lf 128657491853450) (lf 9445804943405474496604) (lf 128657491853450) (lf 128657491853450)) (lf 139105067180221) (lf 105564391079976)))) (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 8707863078881247084556) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 141304358887647)) (node (node (lf 1206980094170578948) (lf 1144008871808172060) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751766697) (lf 8707601877799440515098) (lf 106114751766697) (lf 106114751766697)) (lf 69825364418591) (lf 3195163)) (node (node (lf 102815008776339) (lf 9298167921729048674362) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064438813) (lf 120957017227296) (lf 33539064438813) (lf 33539064438813)) (lf 1612349146651181094) (lf 3457393)) (node (node (lf 123705863954585) (lf 8117206980551277395980) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728441) (lf 1933420) (lf 141300197728441) (lf 141300197728441)) (lf 7852564565) (lf 1116998270033264704))) (node (node (node (lf 4630814725) (lf 14362935382) (lf 4630814725) (lf 4630814725)) (node (lf 59927477755949) (lf 87970459942926) (lf 59927477755949) (lf 59927477755949)) (lf 6510272597) (lf 70927023808577)) (node (node (lf 783713206178758790) (lf 116561655005212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443220149) (lf 103364428267546) (lf 16443220149) (lf 16443220149)) (lf 70925010329693) (lf 3440943)) (node (node (lf 10478164998020239958042) (lf 6936606350433440595976) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557138605) (lf 130852890460196) (lf 106115557138605) (lf 106115557138605)) (lf 68726792429613) (lf 3359103)) (node (node (lf 55528357404707) (lf 6051252709085342334988) (lf 55528357404707) (lf 55528357404707)) (node (lf 1459221260487139394) (lf 8781641067768174051376) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 140754200461496) (lf 11274616860))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025444) (lf 6936768483318561112078) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16846135515) (lf 141304358969537)) (node (node (lf 116558434287748) (lf 1135033558256893980) (lf 116558434287748) (lf 116558434287748)) (node (lf 8120705081) (lf 9445804907121590779930) (lf 8120705081) (lf 8120705081)) (lf 123710025212065) (lf 3547567)) (node (node (lf 105014166282383) (lf 8117306057544056471560) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 9445723847825856102436) (lf 8523341883) (lf 8523341883)) (lf 7449960495) (lf 14362435670)) (node (node (lf 125906229502117) (lf 96766418878476) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436791942) (lf 9445732872617296904260) (lf 15436791942) (lf 15436791942)) (lf 2072701) (lf 94568603549726))) (node (node (node (lf 110511187370117) (lf 774711497837576220) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071953480082833550) (lf 8781641049076476379150) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12839492374438441861148) (lf 3178761)) (node (node (lf 1253401) (lf 6862999537914772619308) (lf 1253401) (lf 1253401)) (node (lf 1414197357364863002) (lf 6936768493214165762080) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1876069) (lf 3195229)) (node (node (lf 1318945) (lf 8781496930589865377800) (lf 1318945) (lf 1318945)) (node (lf 35738356260897) (lf 1540156) (lf 35738356260897) (lf 35738356260897)) (lf 1056817) (lf 783713205909569566)) (node (node (lf 11745419427) (lf 9445525676248111906828) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 8781713150650979549278) (lf 15906611405) (lf 15906611405)) (lf 141304224653501) (lf 95669054717996)))) (node (node (node (node (lf 1138823) (lf 13423296570) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 140746884644876) (lf 101716168319113) (lf 101716168319113)) (lf 14832804051) (lf 140204578824383)) (node (node (lf 94567463469188) (lf 837768490630152220) (lf 94567463469188) (lf 94567463469188)) (node (lf 105564995961000) (lf 1261594) (lf 105564995961000) (lf 105564995961000)) (lf 140202833862871) (lf 3490077)) (node (node (lf 981886983751221386) (lf 9298276011418640646208) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738221977629) (lf 122056528871456) (lf 35738221977629) (lf 35738221977629)) (lf 1925227) (lf 3408249)) (node (node (lf 123156108132504) (lf 5903651734897633214476) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115288670369) (lf 140753461313646) (lf 106115288670369) (lf 106115288670369)) (lf 16712114389) (lf 136352864755832))) (node (node (node (lf 13221568645) (lf 16913072252) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 6493992582353198022670) (lf 59926403915789) (lf 59926403915789)) (lf 6510272537) (lf 70926889590881)) (node (node (lf 1269907) (lf 1026937269984591900) (lf 1269907) (lf 1269907)) (node (lf 1396149973103722518) (lf 107762474844186) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8657838175) (lf 3506485)) (node (node (lf 52229017165839) (lf 6936615357632695353352) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697964) (lf 8191147092427720228900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139104127590605) (lf 3473791)) (node (node (lf 88255274414894044026257412) (lf 7231844329804901122060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 129754184122416) (lf 117111747322053) (lf 117111747322053)) (lf 8389615675) (lf 12482723868))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 8707655914397899292686) (lf 61026184060943) (lf 61026184060943)) (lf 14967070875) (lf 141304224555201)) (node (node (lf 116560313385092) (lf 7822176178857304195102) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416622761) (lf 8117306070738196004896) (lf 12416622761) (lf 12416622761)) (lf 123709958095008) (lf 3260741)) (node (node (lf 122606218076311) (lf 96766150443016) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 8781713118765142343716) (lf 12953575611) (lf 12953575611)) (lf 131407411994799) (lf 17046790270)) (node (node (lf 8412526040113757855906) (lf 122055186694156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 9445804930211334963268) (lf 876635) (lf 876635)) (lf 68726792364093) (lf 117658348077086))) (node (node (node (lf 900803497552822404) (lf 1144006672784883740) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189365801) (lf 130851414065166) (lf 26941189365801) (lf 26941189365801)) (lf 139103322218715) (lf 3178765)) (node (node (lf 10805780631) (lf 9297996777246626889772) (lf 10805780631) (lf 10805780631)) (node (lf 137451705696443) (lf 8707655924293503942688) (lf 137451705696443) (lf 137451705696443)) (lf 130307497681061) (lf 3211615)) (node (node (lf 35736342749209) (lf 8781641045777941495816) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241712) (lf 120959433146436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2007267) (lf 1134993976845107230)) (node (node (lf 15503515783) (lf 8781496932788888633356) (lf 15503515783) (lf 15503515783)) (node (lf 909391) (lf 140753461313646) (lf 909391) (lf 909391)) (lf 139104664395965) (lf 13423181868)))) (node (node (node (node (lf 1335435) (lf 138550948364346) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 6493947546356924235790) (lf 792726454291169416) (lf 792726454291169416)) (lf 16443482325) (lf 1153061709118423230)) (node (node (lf 1171471) (lf 109963645501468) (lf 1171471) (lf 1171471)) (node (lf 1387172460931514421) (lf 7231916395095520575514) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 140202699579551) (lf 3211553)) (node (node (lf 51129505521691) (lf 9150548947436481200212) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311901) (lf 140748226822176) (lf 68723839311901) (lf 68723839311901)) (lf 16040943843) (lf 3187075)) (node (node (lf 123158188531864) (lf 6936669403027247153164) (lf 123158188531864) (lf 123158188531864)) (node (lf 7121298999747529801888) (lf 8707709976285125509168) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549813) (lf 1135030260728823904))) (node (node (node (lf 1351813) (lf 138552693194836) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 8781388847497343172622) (lf 130304007577765) (lf 130304007577765)) (lf 8120868889) (lf 70926889394241)) (node (node (lf 14161240211) (lf 1026943867054456860) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 8707854079378573721626) (lf 1564839) (lf 1564839)) (lf 8657838173) (lf 3424567)) (node (node (lf 52231030431759) (lf 6936669400828223897608) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671898681516) (lf 8117414159328276348964) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1135037413930598604) (lf 11275427880)) (node (node (lf 99517413499043) (lf 8707583855704349605900) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 8781532987974186729532) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16980599003) (lf 14362001436))) (node (node (node (lf 1122313) (lf 1117002668952191000) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 8781496933888400261134) (lf 131403519221927) (lf 131403519221927)) (lf 1810525) (lf 1157564759124213952)) (node (node (lf 10671562903) (lf 7822257249148155150376) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 8781388857392947822624) (lf 12953526425) (lf 12953526425)) (lf 6913040483) (lf 3195211)) (node (node (lf 122606218043535) (lf 122054918258696) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 122057602613296) (lf 12819325103) (lf 12819325103)) (lf 139654017663150) (lf 94567328481308)) (node (node (lf 8412526040113757855876) (lf 140746884644876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679499) (lf 9445732885811436437596) (lf 1679499) (lf 1679499)) (lf 114852675792886373586534460) (lf 139648580960286))) (node (node (node (lf 900812294652502148) (lf 864785690750451740) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719401) (lf 6051252716781923729434) (lf 3288719401) (lf 3288719401)) (lf 1135030266232520916) (lf 3326221)) (node (node (lf 12416458905) (lf 9297996781644673400884) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 8191201133424225517600) (lf 1548349) (lf 1548349)) (lf 130307497435301) (lf 3391845)) (node (node (lf 53328528777241) (lf 140746616209416) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 130855037943876) (lf 106115691421873) (lf 106115691421873)) (lf 1859795) (lf 783720902490964012)) (node (node (lf 26940786647049) (lf 8781532961585907662860) (lf 26940786647049) (lf 26940786647049)) (lf 22549364814) (lf 9445872513900345000124) (lf 125355869110316))))))
set_option maxRecDepth 524288 in
private def p22690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd2577c4cf09012a760458a9294a7011c527c0910cf21c843388060943f16bc63349e1875600b41ff83b10f031b4c372473981161ce4549476f805a1d86048875f87fe1d3e33f86c70dd51ce606e80870e7226cc0908aee8e730f7c1f180870e72120c240817d0022007404484cf09a62d9c3a78a4f173a04ec20f8c5f0e7a1d4c0c785af05b603323a7c0870242273a39cc739024a048c4f0473993ca04845cd432b86ba0e820bec17d0eaa1d3c0c9819106561cf439d808b0e721d1c0858a928e73004400e87388e9f1d541f183df0ea2120439d846716b91ce619480cc8e331c4c33946c584de1dba329c6530ec20c443af465386260c9c3c0432b989a1d1c04581910e761cf4189810b1539060613581f50ab505f657080dd830203740b7832b0ca605f406e816f0c9605cc50f432b865605f60be8755030203740b786570ca71c6439e418181ba05f40b78011003a294c39d81750d8a1d543a884cd08f20e9419880d482e70f8c2528c79094103760c0817d0eaa31740b9808b02de02240b2849918da037463e8b670ca61d4c3a7873898fb18946098c6698bb03740b9816f011602240be875502ca31745b384cd0d8a1cea62ec62518fa319a06ec16f01ba31740b94c7d85ce304a63cc08b01120d6c551c0e902c5037606e8748943f05bc045808902ca2a8a0bec17d0b9e0cae1f183df0e76120436241818ea21d240c0873a82fb0cac0be874886570f8c195816f143e0e9c1ae8b670b9e0f7c39d86c50906107c2d78c778ea6189c3ab4a1f86562d9c17082df143e294c3a987390c4e1d5c24b874f88721d3a50fcc770e790cae0be832b0e911b16045808718fa26741aac12915410cae32c86510c4a31dc39e87570ea6287c1aa85b50b06182c39787330e621c9c39186c50656313439d87470626042c176432b85fe176c2ec852d0e820cac39d8747023e0bb263bc17d02de022c0448165093231dc3a7874906b619640b1875301be10e439c4c7782de05f438c874898db022c0448771857a0ae40b1471981160224636417d82de05f45b3862b0e3231743ab471998f21cf2326c3490c4a1ae432687710eea0c1c16785830d970ddc365871b0e3216a21a4c34306921dc435c877882fb189463c8c7702de1cf462e8c7f0e7205f439d4c7f8eae16d4045816f01120594243808701be058c1a083610e8e182c183873b0e661c9c36282ed18fb046c08f89e498f71cc43974c7986da04c40b94c7798ee133431e8b6698ef31dc551c73d14a7022c0448a1f154604cc5294a1f8116022409a8137143d31de0b7808b011231740b284cd16ce18ac3ab4c7585ca16b2639c44902760432638c2c1074d31be34186d38e421b4a636c35b074e0af40b14c6b8d4a19da366c3ab005a1b340474c6987560244366c3b1030719fc36386da82f71b34367872c81bb05bc045801f0022005c044817b02ca127c1b4816301ba1d440c1873882f71cf40bd87508d871cc436149bb86ca09aa0b9c73b02e61cf23a1c08b0112021c4dd899702762612196c32d188509e613c874298cf1d243a9862f0ead31960b4829e98c70b946094c5b83d209aa607c30316b11e3e1b3855c8d531e3c32186410f19080e10182b7181e1aa235cc36318b519ae33586b898c316ec30d417382e61d2262fc7550c721d22356c7110d59317604580890936059262dc08b0b8e0bf262cc71b0e31166e2cd85fe989b022c626471d8d5a1c4438e41698d661c5a0b2c165058205a262bc1870cf23156390869e98a7167c2ff4c518b3e16ec2ff4c4f957a281408d8b0e989b0d5c17a4c4b8b320b6c2d646b38e4e1aca35dc5c70c3d19b633686bb056d1aae365871b0d551c3e388870e8f3b16ec2c0478f8f1e191c3ce4c4981da0b12623c5c70b011e8e5918b63046e273a3d0c7a10f4618ac3c7427184722d62137c26f057e09c2622c1a303f1181622881128c0318142ba86009887170417d4c4181c230fe201842c987b1654432450d856e303c364450783e213a428a43a98a0e15dc28643a587520ae41d24c3b85ca30e62cb85b0986f107423e4c358b42140a619c65118630d7430f42e385c60882600c08718010e661cc8387058930be043824907e600ec04d47078e0e1b5638986d4985b0b741108c2b857e0e82614c3f1180300e404c48eb85c216ca474c03d1801239e043803d07da026a472c2e50b65238e16e82e3033921ae2ba857d084521a611e809a84470384082421f843e0aec111486585ca16c206ec0df01ba128c1f1802290c7218c4328869085e21aa470c2e70b61219e43388e911d610bc472486790ce239c21888e290cf10d421d88e090c72184433843110c5218621a843b10c1309e04480aa984b07d4611c4e10a2930862ca85aa983f022405480ab00f201dc074836505c607b2334c0910cf619a436a83b2983b19f460dc70b0de130661d584f1005e0eca353c51907cd06de01783ab076606dc36c86f90d4d305e229858084af095c0524c1588ae0f9a0dac02b036a024604080909827164c2d740a581060292608c2e30439303e39886ba981b085403c4c0586d216ec6024c0b8cee302638f8680980f03ec16246a58e3e1a320dac1b50cf61c4c3524c058936192430f41ed83da0b12601c1bd0396008a600c3ed077d2ffe0f6851497fb137c2794bfb81c210b25fcc4df0a1d) (q (ReplayFast.packedGroup 6 0x341e38880749a0b0fbc681c5ed0a7d34061f583d109fe0d4a67fc03701fa33a2430c23f10c133f612288e68c47010c27f83c286c70d8c2e3862299f702a402a82c484af0ff412b4cf98a32150a430c035042a0a4c656829904be301c4304cf7888a11b2603c103180d33d621580ec99e719fc0474cf18cf2023a677c59d0bfd33b601486d519a533ae01d823d012d33a61e8805300ed339e30784a099cb0b14671c0e301ce008a670cc0901451a4634886850145337e00c807699bb0ef466dc5a10a09336665c83b299af014403a4cd587da00f404c4257808e095a669c413076133460d18022999f10642c0450189f214042c0477988ae1de2666c60f0cbd32ee01f8cba999700dc02983d100f1331e01a8cc69993011c0304cc7842a01d2662c0fd0339330e05b811299630e146584cc1804a023a651c0fd194532561f48041083a0f0a639c265184d307e01683b090d3011c0514861996201d2398c0f701fe0b1215bc70f056d1c9e02380a48e4b02dc06747218b8e0d8c17b40858276021438fc00501451c6e01080cc8e23084410c82c48e03016405446ff808e19dc60480a485a3009416846fd809a307a37ac08119291b3604086cc8cd30eac3344085810a31ca367c08710d11b1e220886087630eac1d843b587560ed21d7c3ab075d0ece1d583b2821b021408640a78106029a050c0830141028e04180a2811f020404740938102024a04ac08101291a6636786988d171c6c34546938d8e1a4a343c6c70d0d1afe39086be801b1c8400646978dfa1a5a370c7110e01199e39386668dbf1c9c39246dd8e4e1bfa059c73101651af638f86bc8ccb1c7c33246c18e3e1bd21ecc6e107b11afe36f83d88d7b1b741ec42b78d820ada345c6bf056d1a2635e82b681671a2405946678d1602ca006c66700191996332800c997f022c0448164997b02641ed811286a700dc1df434986a60d22326c4090c9918160458604822b022c08a41118116044208bc08b022d04660458118815f022405741138116044a04ec0870139025e043809681530224054409b810e026a04cc087013107e628981f899770b1407f82a7019932e63698670996f010c1f4841b0a020f0a501c44f1405311612e8c44996b09741624cb381fa067a655c0fd195532c61cb80508cd300b411b84f10cd132be04186710d06018405180ef0262065a028c04f00a132b61c28263052d014602882c4995732ac06742d18f0e018416882029957006403a4ca9810e0fc401880988ceb1b1c33a407f846e2c9203ec07d001e01fa0efc5d708dd062e07984bd0315075e0ef801503ad02ae044805704ce02aa653c2d7019931560aa82c4940711342c049f3805a19a2347c7210d1d1bbe62a86ee936b022422b815b1405267e57e89b5133e047c4f94afd95fa046c0948aac95fb2bf40918a82957708c44e847918ce219e6390867886eb0dd45ba470b81161e42378c6f10e161b5a501c113003202a24d2cabb140604944d24abb824204b455d45c58b8a187a346c0250d1932960268ca3806601d217cc36105f1328633c87210ce22a16079806093472a14093811d0256268a542ca85025a04944cb4a85937204845424aa386ca2a8a382c71b0e09327e15381d4993b100c2c04c9b8036076264cc01b03a91a6e37e869a992f12f4236471381e60192339c46d153a1b92033c7130ce60196033800100c9325620986cc9927107423d4c918cfa1a840c54c8f80820f0a646c2e705892bbe2258aee9853021c61446a38d8e1a8a28fc5210a3e1602056c0890159322e1b881889913076c15382c48ef313443bc4c878c321292642c5770af6180a641c60f0abd32062678c3787d230da63fc5c105ed31f616f839e98f312bc2374c6d82020b1233fc6c70cfd317e07e80ce8d431c2c3504a9d8e421bba514c125097611ba50fc44b09491e96225860f099a12923d0c08b016e18123c9c089009a02a23c8c0b708ae044a3c4c02501211a3604786770cf21c7c390868d0ce2043400280628f0f009403146918e161a423bcc60f09491dde01b807a8eeb014c1e883cc8ee70e241cd82c48e7312ec2638b0c8e5f183c32d47098dd61bcc1ff83d508d91be626284b309762f7a364c04107d210741de46c58296053c16246bb8df21c2235cc04307811936072842c8b5f0d8c35d437b816e008a172c2e504410d262da86290aaa182206ec17d01ba0f8c1ef80870022007439c8a9d06920a9419c80cd0d7203fc1738c5d18da18bc2408b670eea1cf21a4c73905fe05f406e8089143e16bc31287890ee61ddc1a4837b0d921cc439787870c9a1de42da86090a961554362478782fa287c06e8a9d07c60f7c04387868f1316bc50f8a9d02fa03741f183df010e1dd43c3c481033631723bac0dd010e02243ba8a2918ba04ec2668af28eeb022426884d30eea048c528813b17511dd60438089131604ec4f345af943e2a740be8b670b5e1dd4085862f0d721e1c3c586390f1118be3d0862f0f22189c3c945af8e72004400e85af055e165c06a462f8c5e18e43d246818d021c7c3374a1f943e317c04389ce98bf2a740918b5c98bb26cc0918af0943f05f41f183df0902120c20f8c5d099a126c50f8b6698bb0f7c1f18483083e1204045808902ca134c5b3817d0b5e2e6a5cec2bd057205b25cdcc5f0ea51dd63b987770c72) (ReplayFast.packedGroup 6 0x4dc0228d7a9cbf0ec4378846a9cbb03a42164e5b828a1c02679c46f19e61bca72cc1510e01395e36a83ae98d731ac0474e558bde1502729c2130531367e22584cd1b3d381670280929ca300946dd4d4780b6351a727c3ed0779393604286769c97037c2514e4982420212723c021002a034a6e7cdcf0541391617b81169b330ffc1128d989c871a84720c6e907fd38fe1fa83fe9c17011c1fc88690d02382a71ec11b0a9138ee02c83ca9c730b7c1d14e3785820ae40824e358f8e1ef421887be9b77011c1fc8dbb00c1352e0078d4a949f011c0128a4e9c671f1c21d87c09a87045c6a181129c63131c1ff4e2f807e034c01081da9c5b12e41ff4e2b8606203a714c3e9006e0f0a713c4a91c4b0fe41ff406780ce19ea711c13b10d1388651e8a6509e229d2064c3f10135030e06480c30045387e216843291df140402183c290ff0c6c190830f11f521ee4778e1d10f60c0443f4e1d91de0c1418588f09c1b08e47064e1b847e376270cc04719c2018a70bcb8f1c2b08e45b74e1387ea384625983fe91eb10b41e748ef90fa23bc18b88f49c1f08b41388b629c1b08cc59648f79c1a23e4479830111ed383670688f5061a23c2706c307063223ba705c02900c1376e01680909af30fe40524d338be211fa042c6a518120fec0424b9f805a34ca5a0c0e500452ce628883ce966308e411b8b308ff71fec5cf823316711fee1168229168110d63fe87fb086a20024e5c0e300451cce4e584f114250d162f585a108fd028602380a084fb16d46ed85db0dbe1cca104c34504fa078c1044c6987f2029a493c781075d248e2c48d788cd719ac396491f8d861c8a48ec02d18d1218e01386c7808e018a21bc03f019910ce43186c7123a10dc2198922923b247c21e89268d8f10fc36384391239363e01f8d8f019d38263728da09c0f1c7c0864e05983a11b2701c6e51bf9380622283f50d7d121633d86790daa1b941d883ff081e12a423fc47f07b612126ffc36504d937f625d83fe9bdb19e46048ded011d37ee0168dbc8a1b00c42864df987220a526fbc03707a21bf26facc071a0d11c637884709be70ec4378846c9be303f4019838507220e5c68d8051016a341a13bc025008e1c9c051878700c20d4406c827703c60b426f7c101054a03326f6c001014537ae25d841307fe1e041d84de982461526016808e84130b34104450d87e614322a0c54107ba1522619c1f50a291aae22b811486fb125c619857d17f507be01181ef0589082610486ab06f9379e2de85bf07cd3796007801b03b9378e134814f015937861f483e69bbf198432f859310c927ce1d589f29bbb01646134ddb8b6a18226ecc5190a89375e2dd861e98f3111463c4dd588960f9a6e9c02b046e02426e8c001011d366e0948d9b1b41145e28b85cf0a891b3e01d86ce9b9f1ab435a4d739ae6330a6e6c3e10a85372e1f0847c9b9313346734dc78a36333e2108cce9b8b131c6dd8a849b8736fc6e0c74f1b4136fe0128dbd8252023a6ddc68907fd3386670866e9b7305246614d1d8a92150c2de8d1c9b6f08dc5b84db582a202a26d9c5ed09a612046d8c3e10a7d36be2bf85229b5b147428d841b082a16026d5c39d053136a667086e29b4f0fe46d183fe9b4b1a1c3754da38dc630244344da189820ffa344c6750dd5199e00686670d11367e2f6847a9aa313fc6a84d9d98fe04626cdc74f011d36663a780909b2f05442524d9589c20f326c9c45702d5334e0148cd29b2314642af4c6f98de0eca6bfc5a31afd363e05a82c49b1b03bc0694d8b8826325c37883b09b1307ec149415f996a057c0544d8788aa114c6b74d8589ca07bc0d443b5805e13c41da4d8390d60bda6c0c6d3076535fe0e782b29afb13840f881c1035135ee2488425079534ee08b8d3b02251bf602983cd0dfa0f2a6bcc2cb0b5135de161826c9aeb120423e859d0b7a16026b9c361022d1436122809a86ef14341bb4d7188b611646b7c4f509f616026b6ccf71a8a1a1c3794d6b826621a264bc413192d35a60f884e90351359e1e886c89acb013465a87110202329265ac0a9196a309a133c26704d20b126b1c4171a3d3586219818682c3057c0b082c4996b0d9465a4cf7896233da6afc0b7022d35761f381170b920bda6adc6710cf233026acc0b91aaf109c2064d558386008a6a9c1350892043269cc3eb1a7131560ac8c549aa308fc0eb4d4f9a3e0f9a348c44702661a440864d4d820201426a5c01b03b5147e28f8c149a9300d403b4d4780ba0b126a2c3fb026e028a6a1c36105ed302e0518c0b011d35061f785f3083e120a69fc519182b022c60a4d3d8906045c69dc36118fd34e627f8d0a9a6f0f44020841d019e035406f8d3585b20412699c183011d026601880989a630fcc6004d2f87e634b6122809c9a5708a40484d2987f604ec05345a5819a169406742f98b820be2693c1510f25349605586c50f25348e26984809a4302440c1c1830765347e28e8d1d8a36160268dc0cd019e16941594d1981fa331a68bca030b0214741f34d1587d60f9a689c5151a2315fc2164d0f83f6018a06bc02103b1034606b801301a11e4611481ff036b1e243c88786800f001c0da470387d613d427d83bb1406120c29983e68dbb11642c044f38e061b742794d0d8be6280c1f34d0b8a3208fc2a14d0989fe3252674c03719d1))) (q (ReplayFast.packedGroup 6 0xf4c1e54f678a260f3a7b2c0b702cd088e32680d5019e0b641114f638c2a1732287c0d509e700840ee44df89be13cc2874d8d8da6398a058c0b11b193d861b8811d1e8610f40c24f5182023d427afc0030d4a04326bbc2c11aed2b6e2788ada817702ec0114f5d89822ea27adc02f1bd53d6601980f9016a033a7abc101054a03427aac217041e0b127a9c0df05893d4615384369e9f03e405a80ec9e9b15945dc4f4b8ad22fca7a4c413161d3d1e20783ae993f00d410b8c9e9e8b00840ea4f43823a322a134c26901593d06223811f08d9181606f80bb0c091aee35d85309e7f02dc21b4d759aea0f9a6ffc7011bfe377279ec4511abd130e261837303113cee13080ad06b60a526aac1d31aa9035e00980d69a1f084c15381d695fb01146878c9a934702344d18afc812b307404a4f3985563cde1c8833e9e6b0f6c1f085449e67015c65a4f3180b21c040a58cb49e3b3c74090812d15813c76559812317853a8e582812d162539f620184229acb3594597414f84c2053c0574d6584662dca4a5c2431e0125264a4856712952c6e1f785f91e3a3c124e5cb21096e2c6237ec4ad097e2c6a038c0711bba098473e8d6480e337741308701009a086437e8071079a0f2c07481ec8dfb08646ee826104ba1c04751804d0dfa3c2c1e785071395345e1f78d169e5f04a467b4f2d87de14fc1f0847a9e5714646414efb9df638b2794c2131e193c9e26084b91701038e07180df086d29fe56b812314fd32e601f81d703ba07ec010843701aa03bc20780651972398a5efc4b909962f7a792c0a902aa32d2791c4131239056e0ad80a89e43085c03a415988a2056278fc0b7007e0aac06a46dd88b61b7278ec3e109013c6e0ad87a09e330fd46f54f1787c2151a0acc08902b21e8278ac1471d6232ea789c3d307993c460a880ac9e1f006c7394f0d8546075a737c5a3056533ee3628cfa98e72ffc1e740e784ca14647378c730abe0a4c14a80ad01ce0da416e81ec9e1703a41624f09858a068c739466f8bde375a332c6650cdd3c1e1f785f915dd272e02680890e2201c44e54e7d81f2329270ec3b30f023b3a072c0e51cf91a4608f86909a6f34dc36446cb85121b2a0bdc63902f521fe43f8e1c9b670fbc6d94ea180522a120b4c2cb02d13a4e6108e928c27134430943798c6a0de2707c2ff1c1d2cc61188b3084e308c41384def806637ba03fc23900fd39be132855c99eb016c67a409b87e6026a069c03301a51de601a8e6e829305243bc409d87e20272727c3311d4100f601e8e4e8b2b165463a4f058bf20fbc12185449e070aac0eb4f018bf2150277fc581055a077242cc857105618e442c479b87de1e6a77ec39105313bee3c083b286f7022c1bd4ef987f213144f04ef788a2120277ac6e51de7131c7124ef18bf23b72248c44509213bbe2aa84929cfb03842148e7c9ddb00cc07e87248f1f1e3c2ad4eeb89c22ffa774c44b099e11f2773c02d1dcb0fe46f54e73807e39ca771c731086d1b3e1f686ce9dc30f441a94edf889e35ba76ec4510905026e125809a981b00d46064edb8dca3b5a76cc24d19f132ae0198caa9daf0fe46fe4e0987f23822657c047195d3b5606c82d09da70fbc23e4ed18182008a676cced0cf53b3e1fa84ad07fd3b36207891c9c5b0fd47164ecb808e3512764c1290de934f605b84511a7a330a763c0291bd53b161ea83fe9d871ea421c88429d83165c2d54d8984aa36226dcc4571b713afe1f58c8e9d7b11b41fa8e419836390275dccc11c0719e4701462387d6188a75cc03707a20ef26d1c3f91b46368275bc6d10db6302433a80a504fe018a73cc13707f612c42228e789d6b0fe46d04ea3809a31ca0b4cea302d2248a759c0b702213ac602e8cd095ff14241f5850495072a0c09d8afe8bb716dc2ed4bf98116021c4cfc9a3133d154e0f2855317f13abe1f18173031a1292756c2d30b5106061f28089030209ba0b6c0e902d93aae15581dc9d530a24753c64316cd1b2e16685890c861b2a752c35f04d50de62c185a882f70b3c2c183070b6e0de40bd85d89d47162414e4ea185aa3a7e2cf82b29d3b19541708c129b6f2c946db89d09d3702245134e8f81163a3a74cc3670c41182e2da860a9d2f0d7c17e4e9586be157a749c01f0022312c47281da9ab705340a98d068f3f00940238d5b00c50b6e2cc82db0b611e6616d859905651abe1f283df047e1512345c68b0d5e096a3a8c7510f3e11a43cc4e918bde1512747c35f05e91d6e08d81330eb51e6e2fc85448ea31d4423284670f351d463b284630ed9193e3a8802286570b84327832a997b051465e801901513a362cb88e08c27184c0a984a49cf339e424846fb8d0e1bea745c12901253a2601a82a3042e0752743c031012d3a1609680929a5700ac69545f78bee1602741c45309411a36040868c9c470fec711415982b202dc6ae4e8184ca3772670cce100c139fe05b8cc308b2181473ec5a50846033a64dc00f193539ee00d8507079939e637d8687014539de1c8819e9ceb090404b41438176050c0894e7385560752738c395067d39be10781a303a9034e05a80f901a539b660e80929cd7085414c4e6989fa13dc2c04dcd87b63732199c3330c01399e26380f31b7539961f9824b01390436223811f0219398e01483b09cc313141ff4d7b888a1b0460484b11a8a) (q (ReplayFast.packedGroup 6 0x3f4019805300e9028657483f9044a03f41c88195033e04c42548e250dc6302405382550529020658d84ef09520ecc3c08e24801b00b4006808112da29741fc80a1173e023c3cf867903623b8a040c00d1492089404080db07f200b45cf808f09de19dc33d867918121c643728eb512960b444ba40db81422582040c3f902f200b44be8081014206ac6788ee281430fe4016817101b60ffa040c17912c60fe41128179005a05c471280810766036c047879f0cf206c405040db82ea05fc670400d801a2dba040c6d10db6302433a82d0801b0894016800d03560aac06d8a2f0102251a06dc2ab044a05e479c8391066a11842f785f901b6170449c8cb91cd20a6414a80b9041a348206dc2ab005a036c27783b30db61b5433a86e71c4a06bc016826503f61b1a06dccb901b511860d58225005a25f453a808199720fe42778d811dc5018e1fc8276801b08940168401149200341d98b9f0da21b6c604867500c604244a3400d801a2ba2031c6d50dce0e4471284a916360202006c40109de0e44112802d1296003404786790dca38942a085ef00c606c43cf81af92ea12fc4bf400d89de10044a5896107f213bc112802d165606bc0d8800d1c3204c46e68cc2880305e45c7436f8bf20fbc2a342d18d8e36243934109808e1b1c1fc8d890149020636a86e70db619d43688225005a0eac04083f91c4a042412a829103f61b1c4ae81231d9e12fc23086bd0a9e259c49e895f02922592084c3f90da23024016872701b73b944ae40b38e4e036c36340a187f23b8c4a94063805a023c33c86e500c625544a784bf1c49018e016808f0cf21b9433d87190cee302466480a101de04c47138198801b0b4401683ab0102011c03186710e321b4c00686e70762100405984651c4902ce1fc80b28143011c050806301b709540fd82908167011c0318671001a386408480db025e02cc34a42d1927a048c4ae4109808e386403181090cc905e60bc807106de0b4401680910cf21b946a6cef31491328601980791a9a01f2168c2d11c292d56149829906b20e6471c4b49858a1d3c14b8ad186ba157a3a7c25f0e9d0b460bc807105a128f601680910cf23bd2168ca3d02f208541688f90947b0b44568802d0cd2024448e8a3d0cf2103c2b583f90dca2d543b78da1095234cc5a44c8987260a6261ac6e71de50b460bc8ed5042a0b423a7c26305890ff675a874f1bf50b461128525075a30d202ac03f003601546444265805a25441558e7309de00841d984370db603bc33a8cc8830b3284047417992c20ff41328179188a00b4048867d06de3eb416886a10cf61c64334823b04ea2dbc056813103090b4601680910cf21b941b78e2d1f5a19ec38c89f309de2bf40578d0f17120b440b04c458aca2e4258bcf99162d0b4602c820d0a2631120bcc3fd005a0dbc0bc8a4884cb159412a82d104ca29220bcc0910cf21b9433b8c0907f2294c43481791c490ff61fe8fae986b00fc15589511ce600840d28c3501a90ff61b783fd149200b47508b9f1df6046c5c489b5152d3a862928e17055608942778cb887fb00b4733436f87fa2ba2101c4cd1999061609380f31d421c4c0c2804900960b341b782029f233e444a84fb987260a42568c66907fa2b427dbc2e107453ed621e876e82e30fe437286e30dce19e46048719198221a40b88cc88dff131c3b742d1805a0fe416886ff01210ff62b283fc9f6711741f343fd87fa3774132c26517213ca611d8f288a6313c42984fb18aca2cba68ccd4708560f3a64dc21519363462658ccb1198d0ff61fe856b172533860238ce09f5f3b547d6cfa913e53eae222846a9f5313c45954f158dc61b9c604871904ed0056010801501a93b8e338868304ed34861af8ee2828711440a1803f0116114466180b71e2932b62778d20981b014c606425981fa09624a8c23b1e050ff64a883fd149232b476ac237165532b61ce83f90ede12a465943fd92a20e7410a8e6b052e08945248255042a00b404883f90cee15946048b91014a32b412f8045180e331a12cc053198d01861fe80470cee19ec60487190146029412c806098df08ec79c4951873a29247d48ed5046e31bc4a84ed5949209d43348ed49f533ea452447f186321fc27d4c39d1f5231bc4b04fa9835609d476ac02d012219ec38c867718120fe44b080470e4e028c03181e306a2011c0518ed500c1046636e81189f4f0aec1394fa5846e28d27d1ce7305563dba637c047044a00b41688255052207ec031852b19b10b4601683f90e4e14ac637425981b20d4412c82d09f4315945264f9f83e607ba79fc2ab1e7d3e767b28b609ac3133c23f406783fe019c695442f885e35827cdc04d1eee34927ccc3f509661dba7b2c56d171d2c0e090811b1605354e05a8f6498d7046c6358d529f2f06940114d538236354a7cac2d505893e4e1fa8bee9f2313bc4f94f8784522cb26ffcddd03ea37fa65ecf8719793e3e05c84229f1b133c2258c869f170ce443582fc9f130fdc6f54f87801e05140544f858152006406682d503293e0e15380d09e9b15b47a64f81838a03427bfc40f08fd3df63728ece9ef7175c092846e9ef319341e74f77806a040c790470786b20e82298c3b30e0e14c27bac0591ed13dce09887a09ee3100c5fd80cc9edf008421b4f6d86ba18827b5cdeb16b917262e482fa9ed3) (ReplayFast.packedGroup 6 0x23c61f58eb8828b05143c945df808235bc1df45dd8966369a190c1350236315c71e431f86b60e8218bc317063e0c9c1908902863f0c5c47c832511e10c5e18d831f062e23ca176c91f05d915ce2ee85730bbd23ee16b82c48eff0c8c18888fa8efb162463289228ef71dec142827b0ef91dee3bd827f0efd23fe181831d062a23fa6a2ce2d1b4a35127a5c03707a2014c03d4e4183fe2caa707ce0f1c81348e1f78d22923308a448c46fd8ada3d2a1a1c4c10df905ee1a1817a9e8f13dc7a34d73816e35ca771c34f1dc533461f98cd09ab3114c6ac4f2d82a63e3273cc04f1e9d37462cb8e7c86f30b4c1bc4c3f81d230fa6aec08b1ab912f625e8e04992f04cc25e8413088e325c6f98f5f0dd90fb605b8d730b4908f61f6823d1e5935ee6bd8e790cee37427dacc57198138461fa86e31c213eb62288041083a1e8461b818f0e493e463858b6c8d7b02dc22b8131022500261fd808318121af40048d449f0f01f466f8d1b038a03327a4c0ab1bc633ea76dc6791db50dae30c838506d539061388b7099b739042364485844a1212124c6e519b61b8a04ec24901393d1e0d28f398a223ce2431c1ff10c53cbe2ad878f0b8930fe24c8c3e96d317445b44cdf8026337a118c2311f0d2e7640185290ffd2cc607e81948ff72cc43fd4b4b845208c45a549178c5a18cc314891691c72e744714d6d806639fa2abc55703ea139a379cf2f025235b437980010cfe36f2179c45b05e53cb677083d100a636544954d238bda348a271c03706a60ef42d084e30a09391628e80531d723cb420183ca9903112c640424b849603226cfcf430d3e1a7466dc68f18121c7a12bc053079a3bac03c40618cee302412b8060999b13446664cd184962e662f78dd8966700c404d492b9dc2336c75c49158246330235bc3ef1b3d1a5e038800c853f0a7c09786970d6d22760c98e39074a0d64149487f90fe08b41148b3c90ff2e641198b328b4b02dc7a8808b006a01442d280f919a20b122d2c0b710d6169479f8423080a391243dc87b10fe227444b83031131227618a83091139191e48a8647122218cc495491984662d62323c6310c8e246248ac6430c8218b448a4eab807e3aaa79cc51b09d93cb66b78ee09deb309c1b280a89dc716e41754edf87de17b46ec47e78246023a140c7e705021f8a76ac3dd07b60d741ab85cc981b0f446064ecd80b20f32750c3f90e4d375628c83ef1ba938660388f9c8e1b1c347308570890b00b424280909c2b0f546f9480f901e205418688289bdb1b946f686e29b4336843718eb49b632a741fc80830982047c22386bf0a4e11ba6d7cc090dc63bca6d0cc090d4a1c7a6c9c0251ccd36260148ee498d70104011418587de1a9a002c02518d6046c0028184915b22b4186889c9b031edc3da83010f71358608280cc9a9b033c16c80d49a3b0fbc68e85f30a8117a620e8c9507d2112c6ac8de10906138c2f44d218d3a061a179c0b705e6045a239c12b08e5344626b87c099e33784216857d1b5d139e273851499c300ac6cd4cb989de3d1a287c6d30a1d32c6364870319291c6e38d8e72993700e473a4c898482239a63cc5f90d292f7e2f68f2c978b113476f4b698bae2dd2239c5d708e52c6e28381a91a220f3a291c4e30a4615d4282417f82fe0242581cb27046e274a558cb6904662c9a0bfc67902fd29fe1fb83f5142128f64fa811d137928d62a285410a3614224bdc12914fd259e08d8ac08f031e045954695805a1b4c34a495f88960fbc26684808bef090c64444818bda12022f4c5e90bed1eae2608bde80ff01fc3d5495d85560cd24acc4170172033a287c2ab0a1d25563dc86330f95143e01f850e92a71684211857f0a11253e1b984c9031125365818ab1024e2a2206bc79f01ad251e6c981168f5738345b8479f84260834162471f82661c7c086450f87660ec4277840f0a1d1e061198b6e8da32f142b38b748d2b0ecc27785408ceb290c1198a348ce317b42698f2c897f2564119894c84e70a4415d8272843304b437a40db87de3cd4240400d805a003406d8a49097e32b410c8671123a28f47a446718432247420783f90ede12a479685ed07f200b404886790dca28f47308b1e84330864332c02d1dca2e0a10ccecd12960fbc07e8cab01a2085410c82b31d3e36c46a044bf801a00b46568a49001a12fc1fc80630ede12ec4ba44bf801a036c52484bf00c628f44a344bf923a103c1f78ee91b6612fa139c2b904e512fe1fc876f123a00b47cc843d098a294c4bd4095805a04b404a84618baa31e2200c3ef1e7a1e841b0840082af055c162440192960bdc63f851d0a7d0b461218e54835f0f84241414387ee29ca06dc00d01b606bc0a1426581fa32c46f841af82f200b41fc8ee51f3228f43b7891d17c22fa458e84a9087a10ec2078d6101fa1eac74e8cb2828705e453a40db801a05e453a897d00c724740168a5307f23ed2006c00d035e018c06d8225005a2e7c04784ef0cf2326c3728d4d15d1036e093821501b62ba2031ca49001a08cc03181270285018e016808f0cee19ec604871900c625820a1c1af001a04840968ae9152e050c5c141af801a08cc595417f8dca38c2040cb1102462a22006ca49001a2dbc040840082eb13bc77d408181020ff45c14081805a02044a540a19b9a34ec2a0400d949200340508b6e81b7)))) (q (q (ReplayFast.packedGroup 6 0xe643b2c76508761da252dc20d05b20e74082806b05b602bc3b583999ada068c1cc4a23837635b2199c10f05b20304759818d1fda1e12146c07113221a5c53240af815e043c0608f3d022e0f6c14640af815e24fc0578333147a0e1406380c114430b647ca8ed11f3e0a4a4bac7d3118a2dba49fc0c7012d1a460d181d8815f083416c86911afe22740578c951f9d22761068cd51f9d02be0878691031a3acc05787d393ea269c0928a04815f1a440878385031a3acc07e822501de1f4c0968123127e3e5401280af14a628823e9c691021e0e140c68eb301fa089416c80ef0fa604844a08f95004a02bc5298a228fa70b144b580af004a294c52d4691821e1a441ed87d30182045a3e9cfe70d220ccc10680cb05b20fc41f787d308fe3a7c0df8d6d00d604123e9c20d05b23f8c6b681bf04a51a4634887d31802267c34887d301960b6423f8fd5013228f23e9c0cb1dba0a3608782d9018230047eb828d1f291a4608782d90b3e3a7c11f80c10d223cf408b845b0c051a4616c8e9f19d628f2199c08701161a441994751878a129a199c7d307c60f7c045808701960b6423e899f073a1d4474f823f06651d46045808707c60f7c065847d133e0e7404480ef0ea203f44ba8a0517ca29ac2628e508fa70f8c1ef808b010e043c06587d30906194c4cf81930ea22f023e9c2d9019608341f183df0116021c74f87d31faa195c039889c8fa711f44cf839d0c02188c7e7420d8e9608323e7c7cf061e1f4a527c7fd061e206a462c121025a2af2421cc9117790a36759818d1e661e120d7c3dd035d083608780cb041a167c1468f3d1852210c3dd48af8f621edc18887c89107220c45083111175210e23f8691832628f2193c327103e0c3c4014327864e0c4c3f945038e6627f2146c20d0b46032c28180c70782043c077828d070a06346f8839d1f2a3acc05787bb16563fa4017869117ca25d453584c51b751a4634881251dca2972348c943144a12ec6dd428d90860304063820d0b32167c08782d9051a0e1c35c8104851b38e4457828d048a3fba146ce3906ba0db40778fd70c760a3434848af812e2312421c19305b204140c986b9070e1372146c0710f0a3acc14646b98e223282281c2b104190a3651e87ba841b0b6442183850182031c14682b3047e3e540d1820d03b23e1c0f98292851b0b641598843070a030406385030d720a2c1468f95034607cc6aa81d88d73210c1ce860105b20acc087818d1d66064c07e8385019603bc35c8fd11fe91ae66758fdd0f3e02bc1498225039e1ae45278db1134e27d409288ae9feb15846758ff11c2e1e7c7ca8293015e073c35c8a4f801a293c4b8450385b20acc421839d031a33ac0c98385018e032c23f86c90bfa15ec16285bb0f3e140c0d180af03b207c414585611fe200345bd4ff194263fae2b28a1490870b647f58104891f213c421848f0fb13fae16c8feb056633ac3648aaf9fe22dea51ecaaf147a269a557cff5155e3fde0938a869feb048408d8b009fe72adc5de812113f93fc634b89d89fd73fac0878e3905b20acc67588c59fae1eea458c8d10c5a235231dc8b10c7618a446248b191a2190446148af915e22d423188b09fcf3f9c5808aaf023e2f027f3cfe7150e04945874fef972615ac5c74691963e2f944bf8a1709821a427f5c2d905663fac10a81049fdb01c40824feb870e328469a4fe9956e2f1c0928bbc9fcf04ac08e8abc9fcb2fe43b1478b916a227c18888808a2b3ac428a478586b63f62329c6530f0a1e2c187876c9fc701ac7ea4fe1890613727efc40d0b9a16027eec35d1f293f6e1ac81f51f293f664a381629faf0d6c1c28eb3133d3f560c981049fa70f440824fd183e23e527e7c0fd07a53f2e5fc873a9f8b189c5ba4947928e0442443c8c9114a0c4444341f183e23f2a6dbc3111b6d043e16c8357021e3f141594a4f949e3f360068a649f9707dc6b64fc988d2119c41d4db1940a00345e3410f989a0b641ab82c51b620bd408780c71d6136c61ab8db119860bd27e3c35705ed02be02b825d015d3f162ba82f69767283c3e084630f79283e3e4883f08ca2132117c22f045a08e45d9422f93ce08bc5074f879aaa39ba768c2d9058a07ac0f38d6d818e3b423dfc1eb0f7d337e09d8da6994f03f46b6407d80fa337c6538f8682e300940b845218a420f9a7e1c02d1f653f0601587609ddf00bc77246f7826e11141fc84c10d061bdc77780a69f7f3b947dec0011a893eee2608fb3825238522eec13b0bb936c61ed8d5c9af70fec6bd4c91801a27d20c1c02903061e22491c5ab1842164c29f46919b7e04a4648400b87f204cc34880a3001636c434144418f8e11047d987c28b531f142d487ba8f7f079c01145a9878a38d2220c7c70882248c3da44418b4616a42c185870f921ef406587a7088210e43dd87c10f7e0eec23c8e7c9f6716142d445c38b86186a70ac4131c2a37aa240c44b09013e3604486a69b970f746e54f7d89ca06a2482c9050602244a7afc57f0af6117256dcadb16393d3e5648c9717c114c6017853089d706a42bf857b09d63eca6d2c57f0aee108a541c13702662b12515ca831455368632683c900451cde38787369abb0bd417b80b708b6357210dc2bf0572086a6a7cd871a9d31966c38dcc98af0fe46d0491f829a054c7aa48f98a323452479c6791ef9) (q (ReplayFast.packedGroup 6 0x207c09c8a0f041904e601d812f0f32068c09c87ec841b086c08587dc827303040638755004609fc0d0880a825f04e4097810f103a0b64057803b057e0e7c0c9810f0876206a097c13905b202bc01d82bf073e064c04c83a10c4a063411784690b160c4c106872d0d3205bc097810b05661f62117c2d9015e00ec15f839f0326213421a813884373acc5504139819620fc16c80af00760afc1cf8193019611fc41d809905b202bc01d82bf073e063408780cb08ce04e446e890d02160c4c7598aac8273026423382d9015e00ec15f83a10c4a0e7c0c6810f0196160c09c862508ce160c75687170dbe2064106c3130bb504e646b88df069a042c18985b705da176a04cc2db015e00ec16c82bf073e064c06581390f8100ee16c803b0b3e026432a85ac813302bc01d821b041a026406587c108761ef210dc1930cae0e92106c0990f8d04e61dc87bc807700ec7ee8139015e083407e865b0749083606580991f2a0b64082838907e100ee16c803b013216643cc81bf0b5a1dcc082820d0e7635b2106c06b0f7504e601d80991f2a0d6c1068fdd015e043c0c983a50c4a19643d982d901960d046bf822f0622229443688cb116e231c25a813910e6071410d8073116504e62db81e305a63ab438a86c318f619b4305813905dd0c4616c80cb068235fc11780cb0f960d2439a87050aa616a2117c8a911aa225445d88c911a216e42c785550c121cd462c8ead10ea041403988b4807700ec04c820d1fba02bc087831109de17f42df8653045e064c1d285410c4a14a4446852b16c514a6294852f1c1e27aa294c88f0aaa0d2429487370ae108be065888309de11fc117871d08c62d7238ec88d139e15047074653821e083404c803b015e0c442fe85bf04f602643d846378f921f2c31387c68bfb2d6427787b1157615045b8431196de02647ca810f0196221c44185fd03260e241178c4b08760c422fec2d91cde070c08780990ca60b640828d6d00d61e2a188c8a711a20c4444545bf912222541888878896b161c2c588d08077026405780cb00760e940c983f18f7a312c71943b988761f1a01dc099077234c405780c1018e025c127803b0f750ee616c8773020908be451876d118500ee01d808700d6008c0df809681333e541ad810f1d6608bc0c98a3d1f2a026411781931fcd02661f880991c6d08be7ca835b021e08bc75983b91479123e247811d024226c2247cff7133511f61ef83e308f912262448b7102560494544448b89661ce2232c48b08ca119c492448b924211a4494448996e22c4408e8abe877330a4117810f1f2a0d6c7598fe687333f245074333928224c4090896a85372d640968125133908be08780af1fba3e541ad8389045e312c75980cb05363abc1c3839906660ee42448de718a5122641f8435887621521dcc3b90626206421d881c8773119c5ba8aad0c6e042c40e43999896206c425884f094a1154629884d06263f121c3c3db09490a6e759829b16da094469886010df2206c189884c85370a6c5fd85790afa17fc1c3881b10761f64426810b08d20c4c55643878666123442b843b10810cce3ea82b388761f6a14dc48f05661f7c24487d684a326945b6422f9896032c16c8c2908fe167c74f8a1f04a206fc0d28a031da617f42be8bfb045e123c5278b6c845f08bc145cb75096e2db2117c22f0f9d09460658a1f08fe167c6148c4b05160a6c76982510bfa1f3c2be8a4f17f608be159822f08690ace245848d10890a6e16c80cb08fe3a7c2cf8dcb18960f8c2df844d140635b42fe8e6909da0f1c418882d087620d2145cb7516da12d4065847f053615f4145429b8b3e032c2fe8ed3089a0a2e5fd848e841b0d647ca41b7815209aa0d0c35903e63e52057c20d0e3a0e641ef82d91ada02bc1598a23037e0a2c14940af87320f7c6b681a105b20ccc1dc8387015e032c14d859f196a11fc158876907e624fc112889d16f606dc5954769877208341e98aaf077303041dc820d0e3b0b640358105070a351a2e9c6f90f810ee61cc820d07720f7c01183db07ba34541f48cd5070e02bc08780cb05b203bc65a8fd307a20e141ce82db1f2a18040d18b2b04a61c744428b6f046a174c3b4888a910b2cac5b8897d142629d4706802714a5174e5b782350ba622323c2c18d0f090e1e10682d903263f4c442838707320f7c16c820d01823f540378a2107320f7c16c820d1fc6064c6b681a11faa01c419980af053608940df8b2b155e2dec1f883f3036f06dc7108adb1f523d3a442c39907be0b641068fe3032603047c38fd509ba30a464a8aae8ecb1d943b5476d862222123b4cb750876220a38ec8a3118636dc442439985b20e640658e6f191e300438e839d155e04123aec05d1ecd1c7616c8399019639bc6478e4f0f323004057871d0eda1d743b483851c6e2f5434b8a168ed30e6410682d9019639bc64787688edb0b641cc80cb1cde323c106835d0ed33f3c71c475d8c6a22c238ec3990f3202bc3e34399815e0e64625875d0e3a1f1a3aec0af01961ef2145c0c1018e0a2c1ac8a208e3b10ec38e80af0f811c7616c80af041a064c7ea8fe300e61cec3b48d6c87330b6405781ab0182031c1068275073a041402f807300d6296c1cc86570ed2008c3ae876d05a60de438e820a8ed306fc0d18b548733296c16c80cb015e08341ce810500d6) (ReplayFast.packedGroup 6 0xafc0f7406980de168c01d832f06620b640e4806d00e6032c0608069077a28d41d4406983d601a403683df03df3df401141eb857e08441d3410b8216064c065806f0b4600ec197833105b20aac0f58fd500d607bc26e84db035e0b4c2258de10a1613946b641ef9e6a3f841f784dc83d700ec197833100de064c06582ab03d6042c26e41eb835e1b243cd83a8827307ac09c41b1835e1e6a097c8e71cca0ea2085c19305b2041401d832f1d0e030406382d9021606c422f8193065204bc0fb41b185b200ec17f833106520cbc16d80cb0c4a194410d81ef1116223444785830b6e0d3c0d8871518f618241a4855110f23f6c44441b191163ab443781b1110107be0f982d900760bfc1988329065e0b6c06586250ca2086c11588d503e21c540f78875036222d20f8c5b9069e1b0c63d81f10c1222542a88fdb119d08ae2db852d0bb212d42c188b883e70b6401d82ff06620ca419782db01961894328821b0e521c8c3958c590d861c3c0f9822b03de16dc1bc81f111263f6c11b41ef8076189406582db066223440f788ba846f0a141bc852d119a234c2a885708457222c1bc888c83e71c8c36182d900760bfc1988329065e0b6c06586250ca2086c0f982d903621eea10dc87d115222ac45088a70a5a16d425a85d90e5231641bc88710362227a0f9cee310ed07c61a582ea83df161c75641b180e63f52085c10b00760e4c0c9832f05b2041415581b11d0e06320d8c03b0706064c065832f06620b640d781050f3600ec19882d305560304063806f0b460b640d38504821700ec06080c70ca20b6c197832906620bfc16c8741021607c20c6c9d516ba08a4594413986fa2752085c359034207ba04cc9ef0ba227aa037c0cb00dd020601a821a80df07cc040803b055601bc06383c1065e025c281803b066204e404c8193018e0cbc04b806f07820aac060808106520b6408281b10f0a3acc0c689b7132e104c45b88db0216242a0c6c83d082626844c6811f026621b2097ceb30f0a04bc62a40c98f4608ac4e1408185b206340c9810500de00ec198832f02720bbc0c68193019207cc19482d9018e030415581b10f0a3acc3dd812912f608dc04042ef90061ec423487f883630224038804d00f21efc10e413980de20cc01d8331065e01bc3fb81b10271063616d803b065e0bb401d833103ce06320d8c52f106d063616d806f00760cc44188837027214bc1958850827303240f98b8480df0b6c0378139019200ec197831305d901be1778139019207cc01d832f06620c84188834100e601bc0c680970732282c4f28a07072214bc4dc82ab0992271c0d888ec873303240f9803b05560df6594823717090d0606481f300760cbc16c8105018e0aac1c88097166a2eb411b89e4831b04e41778321062203245ae803b03e604e4190807307220dfc06082ab065201c43c2894706620634423832b887620f2190c0c90627064c26e431180760cc40f3409988ca0262177c0c903e600ec197833105de064c06382ab012e0bb40f3831085df04e406481f300760cbc19880c70556025c177831306232d2c188431389ba079a177c4dd05d904e606481f300760cbc19882d9072a0e4c08280c7055601cc035813905de0bb404b823103ce0c46503822b138d0bbe197809705561e8c176c7fd100210ec3fc417d826637b209cc03b065e0b641ca80c7012e0aac06083830726032419483310ca205f40f78b2b184e251c09c417d82fa06043bd42b38ef605f2157c3e5004509f65818b7c831b21543f58851031a14bc0d88a8e83e309f43f7834b0fe5032606082d900760cc4106819301960b4c0f882ab018e0ca479e82db06fa0cbc15980c91c5206bc25481f301de0abc17784db00a60e0c0f7855f16563fc411882ed173a2f42177c37d0192064c22f82ff099a0e9c1a08359165609f43d182310456284a13ec7ef1006200440285550b0618a413e42af85b200ec198820d0326032c16981f1018e0ca4157837d056606bc1c9837f09b6069c24a85cd1ab21602117c2291f3107c601d822f06ba0acc7ee833101960b4c16c805103e20f3a117c03b055e08ba064c031019108be01d833101960b4c15981af065208bc063805305dd08c611887a285df008c27483ce85db19a45648be906422c720d3cf9500a2069c01142d387be0f8c24142b3841a064c69a422f94063f7a10dc20f0d21083601d8331019611fa09cc13903ef313c0f5c1eb134e04a454341eb83d6313a0f9c03b065e0cc42a041eb823e048c4de412f80ae04ba0f3c399176506363e3881d02161f6a09cc7af0f8606c43d8412f857e02240f78c26821f0fac1e140dd80ae02a2057c3871e2e129204cc8c9116e118c45f403b815e0b6401d82bf073e064c04c80cb03ce07ac06380c105b6008c327875308761d3204cc2d9015e00ec15f839f031a064c1d0810f0196026406e8e9f0c96068c06380c11d6601743278023010e3abc3ab847d0e7a123412840dd81320b64057803b057e0e7c0c68193021e032c23f812f0f320cac759813901ba07cc1cc81f683e7068c15f81f3030235b20fbc1f706262ab408587d104fe1f320fbc7e504fe201a06ec2d9015e00ec15f839f0346064c065847f021e2d6406e83131ada06840fb8561073220844038555175d04e616c80af00760afc1cf810f031a064c065847f0132))) (q (ReplayFast.packedGroup 6 0xf9a02ac1a5007e022402a8f9703b635b4062876885e7379c2ff4043811602dc021823b05560bcc7cb84f91bc90cce49e812306650c966e08324900f089411c8fa316b12016155843685e70bcc6678f1e90032dcc0968b868fff04a40938bc287070e0c15580fd1edd1fe61168b6a8fdf0fbc77847ed848e0dba3f5c2471ca91cb61f7872c8fcb105c62f47e18826249a3efc4ad1f551d5e2238f7a8b8714743ab425b926601c44c9414184b6170c0a047dd92de01c452f47db9bbe36aa3ecc5191dbe3c145ba47d78c5a20e23eacc07189101466f780508ce7111c339456184ca15823e8c2431bf11f3e52e8f0714e11f3653c856714ed1f2e6f58a088f7f2d3c72a8b3e8f4719e46de478b825a11823c2ce8516791dfe76d8dd28d7f1afc767427f84fe1b1a3becdd517611dee11a87fe8edb03f47c08caa8ed33e0c6c74765888e175c514475788aa0f9a3a6cd5f1ae6360a39cc2471e05046605b81190e42311c78f840519851cde1b48d90875f13bc1d7473580523bea396c5191a050dc61b88b6706e62d62395c4cb09722fc2027c04f05891ca607787768e171c2c59b47238aca2e1a38eca8f0e162d422b8c50d13a50ade15b857086eb3d647ab82c486e30dc41ba471b982e0f9a38ac23b1f711c3e12185e71bb11c1625987608df712ec7e046ed8c1e135a36fc34316291b6e05e8e6885670acc58746d78dae2bc21d7c413075d1b5e15989b28d87267c3d84673897619cc76b46bf810a1b8a35cc5cb05f51ac620984bb1be51a6e2058e688d33112c6e446918ad22b820efc12d03bd1a2e0fe868a8d0303e4034466d816e31aa242c4a90bda13d427d83ef1406324a06dc5ed090a036a335ccdd06a50fee09d83fb0246302a32cc51b1a2a369228ac40708121a9c28a46558b423272329c3ef1de234f2328ceb31986116c7e3430b861a0c2c3e442d785ae072473743558ca2046c1aa465198ba2a02325ce41176118a618c81f0864b049c11c8092814f04dc0534105864a041230ec1e90ab907c62c681f10bb319ac2ec460b9e9a2eda161c2bd058608820f7c35d03dd18261218e908bfb014c1e5431d863a1dfa2efc02d07650de6203837880c3009403045db81fe3e1202bc3dd1c89015602b80548ba30af468c423d848a08f22e6c11f192d130e09584c28b871a6c35842b586b22b42105c35904d5081610582b5040916fe15d8c2a83e30b1c0f8422790fe27c44f18227138916e60918aaa8b5319e4704459f801a2f522ccc56917ed148622a852080db0fac03641cd837e0734011458b857a31c22c3c8ad06020c6445444e387ba138a2b9c08b08a206122b0c4cf1965155630685cc817f02fc6a1455381a23e3c0664551807e0aac123871a8a9b04ac23040bf817e39a2246c445091912be22284af1cbd14ce22a8e688a5f2dd41168b668a5b3f3452a45298fc209fc3f743bf87720fac1df45178a0e308c0ed450b84c6320a282c2b905760af46fa40bb993e00847a8404f8116013c05d43d99cae0f620f9c2df06b207cc16280e1094d0a762b9866b053901f6019807c851f0b7414783a08a070b74147839e8a03351c1e744e9803a004406640f781ee01a2272c55b03ea157a264c3eb09fe150a25ac02b04660242258c3eb0bbd029e22283f90106130437b8e010a9e153405386fb0925127628c855a84631a0436340c9819208c44ed40c984620322248c3ef14063e32246c4af0826397a23ec2291e4511be2f782ab048e39c20d8c5f90f360c4c0d842d189de0b42234c3f90ec1119e426884b0c72209220dc3e91d72105420d8ee100a60f442278d950b0111961ca8ccc88c7024433c86e51c2510d65018d7487e31b94112869482d70af415c816a878714cc29b83e6877b17e40d843b99b0e23e21ccc2d505ba076a1c1c2471d550dfe15f82b904410df601685f90f3614fc1128cac86f3127472e434f8dae1b5460d86e71d8a11aa1a5ca9d0d7e145c237400187f23b946fe80011b510d2625684451d79095e01b82568683011c1fc80291d6d0cbe02185011dfd0cae20483ce865302143764321850e1ee2189c3e11a82358a0b3cef502cd0c460148cd90d8d017602e851307990bbe25d876085db146478242b38566104c60f86d50dce3b3c57342eb805a048c2238df28567104c60f86db0cfe00b477287e70566289a087c3eb0082043c6ac806c856726d454042378a32135c64184dc84571ebc14487b884370b842d6420d86ba1712103c36519c907ce1b28f5283e3163418c829c83df192c19883a081d703ac5a041b38b2206cc6e7820683d7170c630854483cf0fe41fb8992834f0e74666418d8262253a0b9c4bb19e504e602c8f12825f133c0a88a1e821712c4248410585961df2063c8130602207a037c35101b219b2036c4fb1a9d01a603482d9020a00ee01d832f127e00ec1c8806f02160b6c197833101960aac036406f82160832034c0fd00760aac034406b95e612b457840698196042c01d80691a6601ac1c982db065e0cc4036c1e7031a0bb2035c03b065e3a1a034c03b055600ec16c806f01820cc419782db021601a406580c700da07ac03582931b0a0cbc09785a306620abc09c8aff0a8a141209cc32906fe01c44a3833108fe0cbc2bd81a70e9e18741ef876502e6151409c86f90f0507ae1bf86b880db0e9c1ac82b300a6) (q (ReplayFast.packedGroup 6 0x106e0178dd509723bec277872d06e20e9420d425f8ae62a945d8825f16b1106e26d88d886530474085850d02da0ca4595802f08363b945d58abd0266131c77986eb1cca1a8c7f38c8b1781106e194810b07e634fc20d8bd909723894194810b07e634fc20d8bd90972146404383e70dc6302436084928837127408e432987f204740b68b2b1eb62c3a08ec10b023a0ca4532411d8a32042c1f9808707ce00c4286816d0a0a15cc1258dd508362b8c5d18ab7177a2f34541811d0972021434e8f428a0b0fe4085850d02da0ca42828bc7174613042848ab7026615bc5ea8cd11b3e2ef2284c4c10a1a2e8c1f98519020e2ccc69f8785177a04dc0958c8b0d421ba475a449387f2110c09b8c69092609543038d908a0b2c24194c08700620ca41dfc3d1077d0ca628c83f3010e0f9c28680531d720f4420288730795042e524810b02da146419489d915d2081c1fc87810dfd11b60b68ae88653042c6b38b7a8217042c194846d0a0a3b24523450582162642236c10b02da289a194c10b08da0ca4522446d8a0a042c0b6846d14891416085816d0a0a26345168a3b14c2298c177c02b02ff0fd46cd410b87f20bbc085817f0cca281459584c70a1119962608fc318ae3bbc43c86bd133105fe08582ef07f205fc5028b2b17b212e4284c6970ede08a45d5449d9dde2caa0bfc10b05de0ff40bf422f80660dea0bfceef139204dc43c410b82fe0ca45bb82ef02fe0ca4085822f02520fe475a8d9b18ae37b401586bd151908be0bf832913a5042e5bb810b02520fe476b8d9b1bda00ac09b8b4482170fe402989fb1dae04dc62b86e313421b04085842500660dec0c6cd69079d05fe17783f902da08bc0c6846d177627e45a1823302fd0636177818d07f23384595418d82da0bbc117846d07f2014c4f88ed702561b8c375824918121a8c4d08457093a06342848d3f0a321994098849f10da31a2332c3870e421aaa0c6cce709460634500449d87f20bbc76b82491342014c0b684dd0c1e1274284c0330a1111b628c83eb006e0f4460a899f0e760efa117c22f05de0fe40b684d71e4e11b42828bbb0cca2d0a236c46d13f108be3ca82ef07f208bc0948505168a3b5c09b8dec8f2b0bbc1fc8ce1045d1e165e6847d158908be177816d09ae13041fc8ed70dca1b8c3758a9d0d821a8c23689f113f604ac09b822f19ed11b61e887950ba10bbe0b682ef161e3bbc3c242ef82da0bbc571832980a60fac75c8ee107a213d41e5805d0caa1c3c6748c1119950bbe19483f902da146423682ef0f9e2c1a177c16d08da0bbc5698ad5025a0fac77083d10ec60ee2177c46d005620cc1778afa906714643e7c3eb006e0f4460a83bf13461cea236c9b707d63b841e88fe507710ca60b68b0f065205b423687859dce26ba284cd6906f511b67778329865205b4571821d80a60fac75c8ee107a213d41e5805d08061954387821c865305b428c850915ae26bc56c8ad3095a04b41948ad511e61522194c44507d63ae423e840f15020ca42364665805608cc3b045d180a614641f580371d720f4468a83cb080a19345fd842d057a346a284c16d0a123bbc587450982da2b8c282c05307d63ae41e883cb188233a223ec3eb09f23b82217cfbd1df50d166d78c6882ff00ac0bf425f823a0214708422f885e042a0b6cd3102d9081e1f7837c82db33fc12f816d040e0bfc176899116562954532822f0f9d081e0b6825f040e20cc52a82278ade29e20b6c25f00a633fc11382ed02da27641a283ef0a320df21a2cba30ade2f520b6c5f91e0e15cc39684d3072a0d1432f86630a1223843088b3902da0662113c25f040e20cc1fc857319fe089c4ec8b2b1232376c33c86e51f3211f46ea84cf049a141223ece6117d9089e11389d308fa3754267824d1dbe14163c184c5172511f65958ba3156e3fcc5e68e4d1a5508460a68cf4840f014c01980fd194614141088d1b003a008405a820684bf33fc43f866504be21dc5358a65165611f452a425f8cca21fc67f85d104be1e1241dcaa51762048c7268de88f0b3b9c5958bab04523e642b78bd908ca2f9237dc75d058910fe21f883a8ba321fc3328cff04be2f1c2e88b2704522d6a2e8c6fb164d097e12187d11dfa1f7c12f8c070e22174443a466590fe33fc33287850d2e29ac4418f228f0b33fc43f8a450ccb19945bb83f9156212ec71287610dca00ac33c87849107246451c822d146d22067cc8bd890ff33fc4fe8b2b132221f67778a0490f3271c000898690ef090c3e88efd0fbe097c3888c070ba233fc43ac87510ed174628c85d1029a10ac288855919ea129c00e83db1e6a17d4290487789aa39da43ac2431caa254c7ac46fb87f21bea439c05d043b31047a5821d10e30af421642ef84660bba3efc263070a0a52132c6e5153a1f7a103c0fd006609940ca82070e6e341a437c39509a911962f7846490db09542b14851848e3c32422c5411b9a3672420c3ef08a23e3241fc03501fa3bb473f81470b49045622b8d910e4204521a5c34b0d3d20f6106855e89231cb427b84fd092120ce1268ede8e371c6c6474821848e20140108eaa903f054c643471b9bce333a290c5210e35206e3f38dbd15012066132819490270dfc62d44bd825212f2275c45d09d6102c01146499ebe0f9a2ffc5bb0c9217fa405c73f05121d2227cc08b1ae2) (ReplayFast.packedGroup 6 0x1eac36f40e7800e08fc07341458bea151a0a0c2651d9d04d60238d44821704d4085413d824a1ac2055c7211d2a0bda003cd31000d024636e86a680df0fac38d853e800f001c5954067811232c2003c007028a019c00380ab027a05b4048806f12f237543a5895b02e217e422583ef02820eec2414171923209343a0406f82e20fd4015851900de1e6a0b8c3f50056246438240918ae614641d68091044e25e2048c3ef06fa00ac48c809102e219da0b6c13d0056019c00380ab05da00340b684bf08c625e20b8c939128639244b6416d8a323754225814102da007400b8e8f12b613ec27a813f0bca3d8a09ec067000e0fbc0558f8d1d02113c226813d12e225a46b7872d0ade25fa09ec06701563a04003896907de146411489f309de0df41004007800e2762037c2250e09001e03380ab00de06b409e821f036a15cc00381ff0309001e226844f0a3207f4226844f07ea009c3c480070ec219dc39684b7181229e47118acc827b019c03780ab043e05c409e81ff8e7e07fc5b0413d87de14641f38dd5089e113409e4171815605c41d682279baa08761e9874a835b019c03781ad036a0fbc7c6844d089e146410e81fd844a08a448c81fd174508761f78f8d089a113c28c80070a7e17e4100400789de35bc00381ff174508061f78ed8836b14640da82250f3624620dac3f50ede12a425b80db172506b603383ef1f1a113422780891baa01bc28c81ad036a08941148919174207f66b7836e836b019c03780891baa192c0d6800709de32545bc413d97622f346b7813c835b02246ea8171976208a40c184ef027b1cb42b78bec80df01bc17683f5004e1e04382406f9d0201bc176813c800f001c0da416d8282375400b801d089614641f78d910aba1854288813f0be613ec2d083d308f6125c1e541419baa007c00b801d0a320fbc29f85f30bca3ce409fc44b0b02109c1e5840d082a0f4a09ec44b1baa0fbc28c87810f1219dc33c8c090dca29241fc80471c4a3a8405184a904aa04c4795855d0946248c1e287970c822e4a037c2ed04ea2db425a86790dca19ec38c86771812009c292854b14e20fe40238ea10d8e332405181e3040201bc38640d9804a3b92052c7610dc61b9c1128c090e320422033cb2b1706019c055896080cf019c25683f513b206b405280d9027a011c3c88b60827b00ac09f8a5481b312b41fa802b1c261d8437186e7044a302438c8a491d421b1c12a81fb05220e443c040a580ce12b41fa89d9035a029401587611b8608a457a40a5895a0fd40158519001a05fc5178b09008e0fac1fd8a8109f2366467c4067897606b405580d913b2019c0b7854b043e02945388a5503fe1fa42688226814b0fe4015813f0149019e0d680d900ce2bd409e8a2e80cf27640d680d9005636f433c86e51dae03cc0338a5481b312ec0d689d902e205bc28c82750056152c00680a514ca29c41f58d3f144a245409184470cfe1c24679840f0b9e3afc0d384f5077229e4491816d18ed029601583f9008e36ec71286e50dc61b9c33c8c090e321f9c05180a50d8e03641a881fd028105b6532816d14e105c64ec81ad14922ba40b88e2483ef18d442541ad93b206b474084ad07ea00ac3b0822916c106b6055896113b23a045c48701026201640ad8b61152e07fc09184470d1905b630a8ccf1ab235bc75f4145815624b209fc2290ec104f61fc8dfd0d12218a09ac13b095a369a085c3ab004e011c04184ad1d9e369c37286e7027a04fc36987191cc60ecc3638411040207f40d6866681572cac698810b028a02ac0b6813502de01c4044821d1a5608a433c86e504be37540fb8b830056092a12fce2d1e4627cc2b78bd909de1cb45f6421d80562a9408d8e3d098e19e470a86e5175638b43be416d8156042c044813502da349c6ea82b282db04d4055802b021605140b682290439059e0b380a8843b2c5c177804d00e202246f187931a4a097c10e888085df3e64562416d826a02ac085814500e22bd402680710112378c3c98d2504be05b4177832884bf0614227837905fa097a194c07116b90bbe015821d888e048c358416d80e22a4a09ac10b1bee2dea055c14502160224055816d026a3754502802f02de087209ac16d005e02ac085814500e20bbc4f489a7140a283409a84b907ea05bc77d849307fe13bc4fa86e50e5a17e436984db1efe0ec2177c02f02de117c10ec4c103ee38520b6c10b011208740b689fc843b042c04489d3043a1742055c10b0156349c4de416d806e0efa055c145021605b405589bd009a01c40448de30f2634940a582ef140902ae4de8de31a4a02ac22f802f075a28344d38449095a1ac420987d31cbe0dd41c682a50b9e3e2a177c185089e113417e842d04bf061422683ef0a322ce468b8d0d0a7e37642d1824d071a0ce20b6cdf713a5051608589b502da00bc0a2810b1082097c1778bd9140a0fd411486fe85df00bc2608fb3005e3c64506425f80e227a47dd8baa8497130470a416d8a3205b460a83eb16f505b60a2810b1082041c28c847d13fa1e141778bc6828b042c42081450a3211f458482b3137901b639d806c823b36940d4410b949204740858087006214340b683f9065215cc1258dd502ca11b45958a8304be106c24e45058d3e1a743478c091c0d12760438dd50ae62b14018824b16da131c249ce431e85))))) (q (q (q (ReplayFast.packedGroup 6 0x351c65141e3854e351c158803f03763d540e280f91eb2150c1ef80b519c6098a08bc0070006045c037c5191e8e0fac311806f0a7e106417281e18302157a0ecc00700b60a9c0ec80b503bb0b141e9805c83b3000c02d8007054e077428c80df02e2351c01f80cf081e078401181d90e75078600382a703c2037c00f81a3037e089c13585411b2230140f7819e83b300fc0ec837b044a3fcc48e87d283c3146400381e1016a0b1413385130ab90786044803f1d621b1411341dd8a32000c02d8007054e05c47a382c7022d05c616183230441045e003805b054e000c7a381ab0a4a152c08b80b5016e0314162899f0f7a078428987c30f8a163c26f4117854e0e7c6a3803f01ca007c0df82270a8205c436182f9133e1edc3dc822b181d03961bd8023133e1cea050c7b506161eda03ec053007e039202dc519000e000c14780a10572080403e805b01fa0654082c3890e0e03361ae8d9081571c1c2af405b85720afc01f82211a96076c00a83d300b60f2c0fe87bb106e204441a8635020901f605082b9057e0b040038003051e00fc08b80ab00fa15040ee8021002a03340fe80730bf901f600380030a4a0a3c05082c1057e0ae408b80530a3202ac01f81ab037208bc4cf807d00e60f2c102864d03c6186447288650abe18942c9835906be07c63da87b70f921ee42c385b703e1081639d802283c7146400e864d0c32157c1ac835f03c6377c4aa8d8116e9078e26e84950cba14f4353407d8a321e3c003803f01a2154c03e8c3b0b3a0f1429f83db0366135c24588bd118210e442d41b38402186406b40ab8a32080402f8007007e06ac0ed801510d602ac759899f0f5e1ed43e182c90b220a840d986b503c61ab43d9820506b208aa100c36906ca157a08bc03f0442076c0108d608143001c001828f007e045c0ee802103460334050873104010a3e28c803f1e8e0fac3118ee100de14fc20c801f09d20b940ed84e505c5045e08b80070a3200fc06f843701a2006401080b503b63d541478195033e30fc7b4428f851e0e6c3b9832383da187212fc32304be282a191c12d02422b0a18ec66305df2d642b78b7485cb16743ce41178a32001c7a38117058f3f2c0374117800e00fc08b8503058e014c7aa80e5816a039407c80e301d90b1e003803f000606ac29282c7133e2fe405b80cd1d620b8a163c7b50f861ee42c882c705421ad435986e10e2e2ff43e2851305ca1f1c3218440822f1464003803f1a96076c01081a3002a21ac05582011d66169408b83d306f20f2a100c03f133e0bbc100811485df038c16282019ea2080206fcfcf01bd044e36e81128597139408a42b390d619547b442639cfa03b202dcdd11ed1000e003803f00b6000c13181c3047e072410f81f9054e351c01186af1a720acc1ce80f718a621ac06742b3800e016c0018263047e072414c429f8a6e00fc2cd8de7052b007c0ea4263800e218411f8d390fbe084601f81f9019a0f4c06fc05d0e61016e001805b000e08fc685854107be310c06f803f1a1e098c0fc8eb104220b12131c26302a60daa108c7310421099630784d10cc107f62ce8e7c81bf001c11f85411a7202ec0fe80de84bf04944d641fd84c636443088c5081bf001c69c823f1a1e00fc68583df000621840fc82271d6207f205dc03f09e602ea06bc7510ab5000e02d800701ce07fc17a899f047e34e400181f904be035c003823f03fe07e401f87711fb2351c21580df01c6033c6aa8c390ed61d9c21c875884bf059406b41f9807e006401080b50f3e075415382c50e9e07e206bc73b044e0464153829905be10da001c007007e039c0ff805b133e08fc69c8d0b1a1e15046e683df0b9e035c7588227058a04c40b28f0b01be033c207886b19de3cac67382550952097c132870900061a1c634898c84cb26e41a2898e80071c241a786870d260ec46348003130a04344c1425f8d9a097c37587091c4a298212fc68718d2291206bc0b501ad089e01f8eb1022907fe003823f03fd04561628d4701ca0f2c73c83d2817700fc21b8de503ae035410a8c411ed1016e003808b00b6045405b803f1d6202ec7a38d39047e115c05f415d844e23dc18e8903061224220abce7d079502fe05b803f02e202fc43580d4817702dc11f8d0f01750456131815d022902ee0ab884480b7001c05d886100b509362cf8a16828f245c42c41198426351c601405b800e08fc69c8f47016e016c0508263028e13f408c8d908177001c11f8f47017605c4126421f84c6087a126c0071a7208547a3823f03ae13f436e81068497391c0698c6c844f0db447f88f6820f02dc01f83ed01a902ee003808b007e02dc75880bb047e34e40ff8227000e08fc0ff8d39020d089e1538d471aaa21140fec3d303f9041e1e987f710220c8c184883718fe205a02dc0b7007e08fc0b880d5019a0f4c62083cb0036016c3cf81d48177001c07381070175087e6c8835d052102ee045803f016e3ac45b68519047e3d1c0b880d5019a103c05d8937125e2514379896a8177085405d80f9169108061e987ba820f001c11f805f1a723d1c08341ff84c636441ae829483fb06d41318736836b3c2c0d6cd470795041e05b803f16da041c0b880d5019a135c74683d30f7620c44088835097212b42c482cb053d05c605b808b05620a9c36e8d731a76351c6aa854082db) (q (ReplayFast.packedGroup 6 0x2ec68580030e1e39a405c80071a72091c0ff829902321e7c00b84291ed10466003824703fe046414c41d1989631d40eb41c1884a35ea0dac37f058608840f681e90ac5038e0718528832b18343088e691a8e008c05e84090df505ae14082850a5101ae03584b91eb904564128633109d039e320863110ad038e142827b0fc502fe0fb884c8037017400384fd007e0fac1ef824703fe07e408c8e7300360f2c14c838b036a0b140708263019d02ee0038003048e0aac05d833d07be0f6c1f580bf007e3d1c28c854101c613f42728eb10172311a05dc003000e0aac1f582470bea14dc75580bb0042045a071c5190006001c15582470a820cfc27e80e303e207ba071c003000e091c155833f067a0d5c01f82110716039c0b28114817f0aac01f8f3f016e330c78f8d731d620f4c0718c41036a32ec71d816a8007001c6178002814323840298c3d00e901ee029803500461a6c353405b80a600d403d83cb037a03ac7aa40038142014c003803500b602fc0018681039201d2001c0a1017e001c02d800300a600d427e84ff0a320ad407280fd0aa5039601a839f18fa3c82060c0350aa502fe0508053000e00d402d80bf0392070c03a8ca301820392083c195063902fe003805b09fe0284029803509fa000c05f8c210aa603f426e81c1020e14dc2cd8de710d6007406a4107800e146479a810704a221ec18e41c18a32071c0e0853906f609440e840bf800e028401a805b09fa13fc0018f470a32154c47080fd041614e429b809104a2267c43d80bf16b1082e33186ed0cb9081619388ae83df004c08bc03f01aa0f4c21b805d05c6075400d815681db10a407640f78e920a1c3a040c78e8e1d1418687548027004c7a240bf86421ec2050c0a10a32016c0018007017e031c1028251054e146415a839f01ee3d246a384fd041607bc14781168417146415a8dd91e6a0f7c15385191a8e0e846aa80b90aaa39a2102c00700b6031c0e480a1000602fc105832d040a089e113822b06360c3c40a422b8fe60c143fa42278f6e1ec418187b88417016c00380c70392028400180bf0a32094410283270f6e1ee418387c8840b2d644ba822a818f02840018007007e146402d84ff1e8e031c0f881d500360acc00a41f186fe0b740b840c7800e016c0508003007e13fc063853701be39a42f08de70b760a7c749820481bf02e406a83d3080a1d2c1e140c78142000c06382ef062e0b1c3dc83150f69031e050800700b602fc28c81ab0a4a07c205fc4fd09fe3d1c36e80be8143001c7a3805b09fa146429d80910006037c06385bf044e1a9c29080a1107a0164105422792ea1cea050c0df000e016c27e80c70436000c2df81c7039e14e47a385190a76024412882270d4e148441e820d06b206dc0c880a112ea18ea063c0df0a32001c7a3805b09fa14ec04882510a72073c00180c6844f0e940e8c99f044d037e28c80071e8e016c27e853b0a4a13fc04882510a7207440e781c70356189415082c90712037c2a942c98a4a001c0d5805b039e14e47a384fd0a3214ec04881f184a218944ba81f08543267c3da87c90f5e1edc164858d05420c342db85d88123022c04841fd828e2dd40ec81fd0fea200c0bd87f282830504321863310ad0b960ec82c78fea1fc4401428f89ca26ec2af42278456089c5ac41b580ba06d2134c65f0cc61844646425f840209a2128c7211d2a0bd2113c587112e226c1838898840b30b43a08c6703b107f640e8855060e209a0f1c197063e067a0cac6f90329076629789de839b11547b141a1906e20d4313883881432dd412f80a0833b131425d8be48337066c1848e2a8337203418a8814832b0654482890e832b065418c830d120d065647e830712010506413862d1055045e08b84e5036e157a08bc1ef0bfe0672089c53f0a820f7c0e640cd89ca09ac2af40c780de0bba055cb6d16ea12dc418406f901e031c18383191019016e28c80071e8e016c158806f0f1e08040558113016e02e406085810c2e157c1ac819500a600fc4cf80cd1a9207141e285411b9a129c2f084d70ba5044e003805b0a3202ac0298d0100de0804134878f054e0ac401f80031e8e044c08b82db019a03f403d80cf081e108c20281b30336094408283f50402066425484d507fe184432e86e50dc6157c2e786d3181209540a081a114c234a455a41a1983e27520cdc19b0d9a2f341a48bc6833728341a48a0482ef2eac4f48ba310762952066c99f0199045e0dd81c500460f7c2a140cd85b6014c03c8075078a032c71a40ab80de1464100800700b60a9c15880031e8e045c0bb80cd017203042c0819501563b5429f41778a320fac311853f019602aa066c0071e8e016c28c806f04020ac4089800304d2045c1bf878f02ee0f1c1e480cd032a032c470882d105e10c441a40cd8582068406641778a32001c15382b102ee066c0e683df0a7e02ac7e7874a8337001c15382b10a32150405580ef01ee066c2548ff30fa600b446283331b762972055c197032a195c2ff80aa82ef1cec3d781cd0f620a145b04117800601bc1bf851904021e3c003805b05623d1c08b80b7017203044cf85810f4e1eb430b855f06b21ee4115817715e9045e3808113133e1cec3d787ad022e07341e387ba822f1b0c1428ae9154a04cc52a406f80b6001c28c82a7000601bc0ec81e3022e) (ReplayFast.packedGroup 6 0x1c001824700b6376203ec00700fa091c02985190136179c3378e6909ca157c16280bd053203340c08f8d1aaa1014069409b8136001a03ec2a301ed01e6003801300b6000c1238b9900f201f407d838101ae146401d81d31eaa0f9c0a6801d19e9035e1c080d681f7001c43080fb01be083c0298f9b0a32074c1f3801d0206179c734842703e21f5424d80cc8207091c6ec40fb800e3d1c27e8091048e037c0de85190a8a179c03d83e3103e0bf44ae40df848e14640e983e7003e39ca03ec00300b6004c03e800710c23e6c1c080be81af091c01d8550817f091c28c822b0a8901f60038003048e016c5cc84d500f902d635385cb00f5026e01a8f4709fa0244155824703aa0cdc00f82fd0b961a9a03ec0070006091c02d8b9900261be427e80790b5a218428c85450bce01f40de807b0f061e34354828716cd01f6001800702e2004a03ccc210169016e00384fd0026000c28c83df07b614dc03e809b00f208dc26e860f09ca02fc2d8820b056a0e4c0f9805b01ae05844dd407980a600d4123851900f20ad401d819100ee01d406b8c031eaa185436d407980f2072419f407980a600d403c80750366063c60380d7092e1d7205ac21705460e3408182e88137004c03e8537000e13f40018519013602fc2d880b5056a037c39783a681bf1464001801300fa001c05f83db048e085406f40b5800e014c29b83db07be091c28c80df0392300c19b80b9016a39a41788f5481bf014c01a807900ea06cc784842b1c9502fe0038003002600d40298537048e085c151833f05be01d204dc3db07be1194430881f01be308430a8e69084e1d742518c07023205347aa82c5071a0ba203ec003013601f443784d680fb001c27e8177002616c428c809b056a00d429b83df1a0202fc07d83a70cb606540d181c300fa0b1207dc0bf02ee146404d82b5000e004c02984fd1a02000c1238071042a0aac0fc8e730ef20b1412580f904c63cfc0b240bf800e13f40bb8003002616c428c809b056a00d4029853707be091c43083950df200ec2a8820f037a3d5467181b7017e045c5b3403b81f600ec3bc8c0682ef026c00380130006091c10b82df1f45026e00380030136135423784d68137001c27e809b0006004c2d880530a6e0f7c12385190cc605dc10a81c9041e300c19b85af0abe02d41338ea482ef001c27e809b0006004c2d885370cc6091c28c8177055603e43bc8337058a16bc74a41778026014c003803500e905c607e85508137004c029800701363ddc26b409b800e000c29b824705460cdc15c82bb057a026c003801300060a8c10b8c2101ef0404174409b8cbe09a42e38f3f05f9006e48881691201004e0038003048e146400985430136001c001801300360fac1e9805d04421ce204dc0070006004c00d82bb10a20b8c41040138136004c00384ff07a61d2c0e986a68177148407b87491d4e1d4a009c00709fe004c04d85190a6e05c415a81f702ee02ea0fbc00300260e341c784dc82e31464003853707b613fc009809b02e205dc05d81f18402186425341778a32001c27f8497084e05dc2af8e6906be07320f7c1ef0c7a190c42a41ef904e18d44144171800614dc003824705460cfa009c0070006091c28c80130a86001c00180130036026c0b881dd89fa091c7a3851903e21514290833103af00fc14a4171800e000c12380131732006c04d80071e8e05c20e9c4530a6506b6135827916cd05c627e85190a4207dc07b8b66828b0b7442840138036001c00182470026026c1ed8f470a3215042fa85e70b02109c2518201028a05c439c41458136001c0018013048e15042fa8f470bce160421383eb028905de21581dc82af312c47281d6828b0a8c6f28f68822f1ff413d88088027001c001801b01360fac1ed83df048e146427e8117056a07c40a2875d0946128408c8615002639a420683d31e1e055a0a2c519000e0ad427e809b085639f41e9805d058a0b7c3b44117803614dc003800301360fac1ed83df048e146408b875d0946080419f81198546070c0e98ce4822f001c28c842707a639a40e685c70cbe30843238b6710460a1c3fb40df87b6146427283870abe365c4dd40bb87a606b200dc003013614640038d391e8e006c3878d0b1cd213f42138521002e3da200dc0070006026c0ff8d39048e3d1c00d85411e5217d42f38d470b02109c7b4401b800e000c69c83d30035026e06f809b000e000c12380bb1732146408b85470bce0cc4618811903ad045e0038003048e02ec5cc809b09fa13fc06f8519022e1a9c10682ab03de046616e81b4822f007408b40df8136001c00180bb1e8e34e43878d0b1c3613f401f833101be160204dc0070006091c05d8b9909aa02ec0038003048e14642a18119000e000c12380bb028a026c27f84fd02ee08442f3845d0816045e15581168423001c0018247017637620bbc0070006091c05d8b9902322d9c28c83e71f1a007c3a487411ce6204c13c4145800e000c1238f470a32022c353845908b61b7473481448137001c0018247017614642a18119000e000c12380bb1732146427f82110bce07dc73486a7080e3cbc7ba8007007e13fc1238519013605dc60982b9045719bc06641778282375c2ac837f02d705ac0bb4211800e13fc1e98837106218fc41141f79d261aa20f6c4cb068612dc5864119800e))) (q (ReplayFast.packedGroup 6 0x2e46aa4007906e204441c88230b6a18ac3144003800600446ea8007002617942f9801d08963d1c2c084171aad004e00180111baa02242b98013002e1e9434c8aa31e55005e00180111baa0fbc0038e1b00261d5428c801f1d261d243a986390b060b3c5b3801706e22c7a00bc45f0356149417f82470fda0a743a087450506072439f401380060fbc57780118026004402980070006005c00d85ed0bf2016c1d2401b802e004c00880530006001c28c801b003e3b7c15a824701c9007e003807b0005006e00380031e8e006c39684fd1406348a00dc0070022014c00180170026006c0c2801d003e016e7bb81050741007e12383810076201200dc00700060fbc28c801a802f004c0018573002e007c02d85ed00fa0044001805b0be6001c7a385e50b02007c00e80350fc9016e00f8017000e004401a80030ae6146402d872d1dbe094427e81c7039e01cc65f873d01421d2403787530e7e1d143a3834d0d9501ce001805b003e0f8c691405b80060fbc28c853f000e13f400f85ab17362e4a00fc00700060fbc7a385191a1a0f9c00dc44f089a39a429f4017800e000c28c8076802700440298007000615cc1f78f470a3208fc038821510c2342c70d80730522059427e85e51a1a160400e80130e9e03e40764013803e327a008c0130006006c6ea8081002e007c008801d000e3d1c28c805b00f231340e6813f09fa1cb41cc83a51e5a0e8203cc3ef0a3207743f640138006006c02d82030006006c6ea8007002632dc10e40138102004c001801b1baa001c02d8017003a15cc7a38519027e073417a837f00f1016e001801b1baa005c00e80071e8e17cc02d40818006006c6ea8017003a0fbc0038f471a16386c27e805b8bca04fa00dc0070006006c02d80730ae60fbc7a381ab0a32020431284910e5a3b7c2f682b5017e13f40e78a0305ea0e7c0c282e10ea6031c0b487448103001c001801b00b601cc03dc519074a01de123879a80e70fbc28c823f05da342c15a8edf09fa0e8c109807280b701dc0018573000e3d1c28c807b0e5a3b7c2f684fd048e071c0e7805a80f701dc00d80030ae60fbc0038f470a32004c03d8d0d00fb32fc39e874906e23a6c540813b15cd01ee00380030ae6004c03b801b1e8e01ec50186b9196e136c1e980ab056201ba03dc57307de06147c68cbf0e921cf41b88a810e8628ac090873a8027000c0038f470a321fb427f84fd002501de001857307de001c7a38519047e0bb46858e1b04a23b7c0ff84fd0bca343430f85ab18ce0a643a087d90392066a00dc077000e006c001851907de342c3968f4700f617946868c3101120ad4066407b8036146400183ef0a7d01de003801b00060fbc685872d00ee0dfc03d85f300f101ee03b82b90006006c39685b307de001c685837f0a321fb40b785730a4a01e42ba8cb705f60f4c03e4077800e006c03b80030ae614643f683ef1a161cb40b78f4700f6071416188e501020f8c2268a030b8a34342168cb70b4e06d41e984751c76238a040c57305ea14940c287530e8e1d243a2817b06021d545ba8dd7028101ee003801b000615cc28c87ed05ea0fbc685872d02de149403c85f3196e0f4c03d85b300fb205c411883702f620d203dc579057a0aa42168d4b079501e600380031e8e280c2d581850ea61cfc754874880ef000c28c83ef0a8501ce7a382d51406075c0c2405b84a2280c0c280c710162d6200dc00709fa13fc0018f470027280c1e980030e960612001c0070a32000c009801b0fd6024402d8073028a1ce410a807a80e7001c3f584dd1e8e01cc30c807900ee16042138e8280ef091c15685f5066e0d840574073800e01dc10b82470102014c68082c508560f2c03985410bea0aac06040778e72001a02dc0070006006c3f5809100fa1364009809b00ee0b0405a884b017601cc761842d0806016a05dc0070006006c3f5809100fa136441840778136001c001801b0fd6024403e84d9002600d4123808100a634047a385250a9602d410a8f5500ee0f2c03985410bea179c2c080bd01da32fc67181bb018101de0298035035603840748077078a06dc424884b108e20240f2858509bd02d6003800300361ce204dc0070006091c00d87eb02ad024600380130006006c1c140798a32179c17881cc80b7212c21f87a88037004c0038003048e016c5cc80790036308426e80df042a085c04883a706ba0d6c0e984a48123001c1238b9909fa3d1c28c80ba80f70ad41d3401b8036146415a807a80fb07b40b6407b800e000c123801300b62e6427e801b043601e426c8d0100f6162c1d38e8905be007c353807d1cd2101c202843280fb15f44358e1e80f7001c001824700b62e64009803509fa006c03c8f470122340428c807107161c3c0b28c310595006e0038003048e016c5cc807909b2004c0298035003607240de859500fa026c03d801d0c9e1d243a9864502d9026e2f382f1066d01f60038247042a06f45cc84d90a321be403e85e70cde078403d407d800e091c5cc8595037a083c0e48215066e16bc05a862f01121e340d687828037001c001824700b62e6403c84d91e8e004c27e80911a020bfc28c8c210df201f410f809b0bce097c3c7801b0c8e0d9c732816a803739a46108b6700361e341438782803700d47a381ab0d4e01ec28a84050386219c144801a8137) (q (ReplayFast.packedGroup 6 0x399412d404f87ea00a473287ca807734bc4e040358ace27fc6978ba6802f159c00b8035175e27b452c8af9026e399401d8b58806b159c31280350756159c25b804f00e601a42868a09132627dc09b803b825600ec261407387ea12dc1ff86e50dc62a746048ecb14de153452f406987ea12dc4b7893312ee24ec1b9812b07e609142228083026e0d2c0c4404f80d2013c2868a091f7e264a034c3f507fe1b8c6048ecb1cca264a027ce65126500d64e08b13146614344a4810b185e2b7a00bc3f514ce27fc5e48b0b174e04dc286897310d21a1435084c31cca2efa002c069006a001c2b3804f002e159c0018aed005a01d41fa84b7000600140938072800b027c1f787dd000a01f60ac8ab280eb05d44a54069800602bc006804f8ace000c5e940358ace001c01a800300d2013a039c75f0a9101a60018aed170e00b40bf404f87ea2c2c5d38bc900e2370c4b94035800e189426c84b7006900ee3778460806b000c5e9800d175e2be4009c1290f81001e00380118006159c5c640078ace15bc00380350022000c5bf8013002f000c5b2401387ea12dc0018d2f142a001c038800312ca00b41f7862507fe1dbc37286e7044a359436987190d2a07ac2ef85f309de074457e80910281004600180170356004c01d8baf16b2004469889ec807700ec0178d3100d100ee03883f5096e00ec4bb801112dd004e0098d3113fd005e0018b7f009e2ebc5ac8b3b002e30bc4f640178baa005a027c09f009e34c412d802900d328244fb85d50919013e03883f5096e259401dc3ff0dca19e44008cc0806b000c5b286250006090c1c887d11d320a6431288e50281001e6988035000e000c0274007800600d431280070076159c59780730ade2e9c4f6806912323e62034c5f91df2081c20781ae809f159c2b78bb4807700d431280070076159c001804f00d201ce2b78a5880d3000c017856f00c33b945d7404f8ade2cea01dc003006a159c2b78ba6806b34bc01d401397922d1c5df84b5183a1e2a008c2330129001e617804f0026001c01a85f903b2018400840358026013c008803503b2018668080bc806b000c137824716ce1be426a81168027004401a804f000e03f400985e50bf217cc4ac85811cd2069468e876d08f232cc1cc81e28027001c008801300060182009c06918c6004a034c0350a7216546098c4b018100460278007000600442fc8d0900d22d9c0ec856900e501a600880070006318468485f300d216ac0a0407394362fc47cc8bd680d33a741e9807c8023013c001800718c2004405a84d501022e4a008c003015e0042027c04f1a12093401dc0030075013e003804f0c4608fc26485bd1b8d013e1268007009e000c74e806198c202fa027c0070006318411f804f18c609cc609404f89aa191a01dc567142a00345e9401196ce15a450d8a7d17ce2f5c06c8980800f30bc02783ef000e13fc3118415196e347c29f40078142001c01d80031eda013c4758011044a01a403080bc80d316fc1f78053006a3ddc1d082c100e601d40c9806908fe145c62083ce80e7071c0dc853f055e139c7bc406187a60682008c00307de15140558010807708fc003854109ee0e141cb86af000601841e9838500a600ec66340619a8e026c0544011840a1b42003c007014202e45ba8073009e00440d58003018a089450b8bf714f225fc0308788818b0fbc0b7852503d6151405581fc8023004411280bd942e2fb47cc8bd48023014c1f785410a8a13f41f280ab1a3e00440ae40b980e6000c0574007800602e405e8c4b0356149400340ab8a3a0bdc1b087a10b9101ce02783ef047e150427f800303d601cc05540c199323dda05fc4d5010102be2b785671771013e61780030142013c4758f6d1726020431b81910ca225d2054c3cd18660a4a027c0a1000602a411f80af006a02f405f80c10372071410b820f09aa041c02783611989030611f8035000602f426a8d0100a603f441f80c1037e031c32680c50865031e1578112818313540838e2f10d60bea05fc003015202bc05e805f047e09bc0b781c70df213542338809104a08243f4404f809e0bd205ecc2111ca312c01a805303b6141c2d585b3079e15e443840af815208fc00180af03de02ee2cc8b66815f06ac0018525016a02bc05cc6210c360ae42ba85ac816b3b0431140af9896001e1e98006815302a42a084fd01420bbc0578c7505ae07bc17240af8a8213f405785ab03dd02be054800316ce09bc07140a98a8213f427b84ff0142000c3578e6b015207ec63a82d7013602bc0a3836302ba0a2c26a8466815f15042778f3516ea057418b8361198602bc5cf893506222652057ca69179e2f2c35f8ab88153150427e84ff00060a4474c80a9057216b4055c147049902a6001854105223a6427e80a9028e13fc12640a99f4e16b2050c2470362000c05482470a8213f468f83e509ee13fc37c84d50142014c0b88bff0656300a054c2470a8a0f7c2a084f709fe000c37c84d50142014c0b88bff1ef2300a050c3d31061026e0de821317fe1e7c0e580eb0a01024605481910103039c427862d109501f63eb883480f702341aa40798e56272a03bc7ff1d4501ce610815680b7022c33640578776095a00fc4bb1c2900761e8805680370d245b64017888a00b4256812d19e5004e01a8c4b1826352c17380748023) (ReplayFast.packedGroup 6 0x3c543b04047804a011c1fc84bb1dae1d8472886e30dce03c407a8c090e321c9c051878706a21a2c13b403b80762dd200ac01500062e3a00ac01501aa1dfc595401581aa019405d8003002a000c02383f91dae1b9437186e70cf2302438c8cc10e4e1e1c096825503f61c545b8401588be3b5c3728679198204b400a8b708177019406a80250006011c07080bb171212b422283fb01be2a5c0218b6e8177069c0a485cf01762a5a070c45f01c2005470b40e188be0674012846881ab33544ec401587220052067cb7b00ca3354067401598de08ec155895d0b8217ec2bc85770842005419740cf819e29344c480e101ca038c06a40e5897600947d2876101c70fd453840e1804a12ec0708447024615ac67985cf034e29e2070cdb91449037e11c809481ab12ec0128dfd0ec21b9411c8679122a035450e40cf819e29da032ccd51492019406ecd9315d101964d8804707f201946e2802716550196023845f1dae03cc6d186e30dce1bac0988c090e321a8c6bc806504aa07ec6a28293052e08ec1b6818b02563e444cf40d9812a0f543b040d58086290a067c003149503365188003146500262228008818f04b476d8cc0818b04b475d40c1847e3cc41cb8e5281631bac35186e50d1e2a7408f8f41021a061c20780b08177111c0918172815f396c74b8ddc8137175c27883b501361b641eb86ba813711c41da406187ee296202ec233164501361fa80d48043013400180af004101360268b630ad60082026c56f004301340108c0107e603645b3404d804234c402680cd0043008400180bb0042000c04d805d0042000c0268d2713d2257c03083f7017b031c5d1406180c22e9a02ec0210006026c010800300ba15a450a405d809a00840018d2700ba02862b48a7680bb15a406283f9005a257c6f58be280430134050802119022eac026802101422d9c02e80fd09a20e5405e819880bb00840508b67009a36e407e8033053603044f58aa7088e014c1e887751e9601741e58eeb097610ac77083c107b6103c3098e051eaa1fea060c0a1009a00845b38db9053603f44f48b5904e2024c33e8c1b0aca01743b28aa8804301340508b67019e0e540608021175a17c4666860a804327a407e84d1072a06640a9814d1746349c3348a5501fa00845958f55100d030607e84d1072a06640988d2701822e940008a568183117c1ca80c104ca3d32067c0a1009a36e407e8d2716b2033c4f58ba514ae2a9c1fc81210a9219ec33c86d50dca307c1ff840f087a10ec06882db10b9033e06e804d01422d9c4e78d2704e229545d1802187f2134407e8033123a27cc3b7840f087613bc21e8bab08fe3ba46ac85e30bd60f7406880cf0b020b6c01084ed08660f1442f40dd8142013469380dd13d62e947738a5681bb02840268db90536349c06e89e313162674209867281bb2d6413880930cfa306c25d8f230eae2a7a05ec05307a23d2c1e5849f1bbd028605e804d0142036205ec0bd01b315b45fa40bd81b2013405e86fc81b3037c06e804d0ada284c06c805319461bf45f0891f0f49037606e80df8ada2dc206ec56d142608b47918bd081b308b45e884d101fa2f8448e840f08fe03443cc8e4f04ca1bf2066c4d101fa067c1ca84d10062300407e83db033e065c04b86130736335c48f824e818300cc07e82db01a2165c2a940bf857e308a050c4d1014102f607e805d8c1e014c26883d11e960f2c02e8ddf08561dca026cf9d1a623e74001804d013703f41f583d11dc23d2c02984f517fe0f32026c09b13d2026c4e98f9d000602fc02680bd0b3102fe04d8f9d000629fc50b80bf018212cc1ff86e50da617b4269847f197236ca05fc09b1f3a000c05f80c18ad2284205fcf9d0136000c2b489931412000405f813b1355026e0608f9d0006026c06680bd16cd03367ce8003018a3e7400180cd01af0fdc069c3f517d503367ce80030136034c2cc409b8182026c7ce40c19f3a03040668b6709a62e8c00180d707ea036a066cf9d0182000c0628f9d000603345f684d301af036c06ac3f90285034e26980da819b3e741fa84b31f320ffc11286e50d2a17e42f6852e818303045d880c117460fd4063c02d1ed503067ce800301822de401680c707ee37ac5c040c797ba3b9453940c19f3a030400180c58ad22f4a060cf9d005a0fd42598f991bd60ffc112822d04521b9436985df09de1efc1c187f8817f329c098856914ee00045f140bd89a603f46528cb31a4636cc0cb838907360de477585008137000c026c04d006603f46528ddd0e023bd40f4814b11f6034404d8da518e502e62778e5480c300b40308a58816b02d45dd8121156902d609685b8815708b45e140a9826a262a050c3951965024620983b50de2024204dc64d1ee2035204ac12d1cda077a048c4450956175c2354081888a12f203ace5f0a4e0f62039c41f082e10d202bc3eb1dc2015c47840698e060eec169404f81ba33ea01dc5670023000c5c84005800a004201ac00315d900162b78004800f0c4c1f34005800e001400180af0ace0fbc696801780062772003c0070c4a136400284b70006159c00b8089006a00ec5d789ed15f20fcc7328b59074a0dc42ea891318c2191c2c982f28077159c02784b707ea00ec31283ff0dca2a7403483f3048a07ac0408f3b1f6e0452034ca090a9a27da027c09f009e)))) (q (q (ReplayFast.packedGroup 6 0x12c00a807f00ca293203fc0151b12012e025802280d300a47338ae480971c8c023cd2f1709008e00a8023008e3a04006404780463a044ea801500523b944c8402380d2008c00a804b1706011c03f40a58a1e1b9203bc3ad0099011e032804700520eb4052800519da15246fd807716322c841688e1c814b019402389b5014700a4676881a80ff2e0c0328b9480df259c01d404b80d2005401489d500fe01944e0806f0052012c00f407f802a01a44ea80291cb201be53f8dea80d300540068069002a00a40f387ca80d30054006801513aa01961fb8ec6804b10f46c6868280470054011817900521594504802507aa29fc72c89c10096362a012c1791d8e2822011c01502f2079c01485650f9500560128957004a2d6c00a802500b5005600a8023004a02243648c950e06182a011c065004a016c0128a4100d20054012802316be384c3718c0910d2388c09887a1152501a60128a41004a005405289ce802b00545ae8025804a2582033c11b02f900960128065802a33546148b76807703cc2638fb4804f000c575402580763a045bd80270076005452480dd00062e0c0128a4b1902000c7d68b8b0bba2a62012cb83190201a452483f9004a2e2403384b300c901a66e986790dca019e7098b88804f005401d89d31d02275403380271322283409a89bc804f0fa44c889bd07f23bcc73386e3004e30245958d6b196e028c28f89a680cf27546408fad00ab264405f89a719be2832026c3d31e623b3471d82bd0576344a01dc03b16f50106267844b1da6112c1f783130e960f9a01dc03b002a2e0c622804d0182019c012805500b2010420e8c95044601a41e78c25015901a6020841d044634dc03783ce80ab02ec02c80891e6201546ee8701057a0e5c03483cf0162155c6198de10af602bc03f40bb87ee3e4a058c0b10ec101fe112807f067611dc05d40c180ce276a05fc4b314190136044844b1bc2030405f8b951cb20fdc044844b1bc23c6c051841d192a17a4291894d009a3304254875e818302242258de1142602fe6d6810e8167112c21384991a2e17cc23d406f992a02fc6a9405580b20224798814f1bba1c0415e82bb042601a41e78c33184a0152034c37919e101361f488ef1bce11ea01dc03b002a013403780b3148e293401283f71496030468486750bf201a2060c761018a1f32059c015007601345c180a5804a32047338ae880df3e8402680250e4632042b28e6715d901367f589d513b6325420e80a307d213ec27a85810bca02ca01dc01500763e847f5804d0aca2e32026c04d004a384c25980a4807700ec03780c7142600940268a7501621d8411280c0818f090c7828dad077901be02680c700dd030606083fe80df281c0128bdb14da01bc0528e12818f090c02680cf018e0ffa067c2430952122c37c83910bde198c16d8f36818f29ac0608a0480772e0c4ec803b004a01340588e170ec1030637387190dc6302401281088077342402680c70076009459582330ec212a406040c7804a03146cc85ed07d2151479a8dad090501a636480691929031625484851a0a36b45ef40c1992a2f1461b40b39406120a058c4b317d101be2598bda80c304ac0928a8080b7000c7ce4015802a2d82024cdc315c1008e1fc806080133024004401b8b523a2a00ac01512c1002609b80090a9e31a200acb7b19aa2dec00a80490036008c0248565097601640af82a50e0204c44da8041016602241fb805b00de0094701881a80df26fc4d480b11bf9016e22f824318ca0302011c0490166152c02c8ef50e0202240208d530046016c0b380e900dd02ee19a82d9033d02ce72c8f3108be152c72d8ddd00b2053c15d82bd00b2022415287310166034471d83cf076e02ea059c731016502ee61985570c9102ce020864d085a008c2bf841903520a9c723401b8aca006a02dc15500b226d402d80b300df141c1e7401b803601bc05d80c515d60fdc6e189da818b022422f899f07ee043c060840f088612ec66d40c187d6170c0878659199d02ee22f899f09163442059c04104461064216406f8036152c4da80b700b2016c02085071cf60f3c11183b7083210b416081551aba044200dce5b0a96117c4ba80411e620aec15e8ddd1cb20164044845f00de2dc40608b1b0036008c207864d1d7e30941e7406f81fe396c02c814f05ea0e5c15d82bd1bba39640598213054e0ba46a8806f0b2632143018c330afa23d2059c04100b202243db8227033e1ee412984d5060e0fac3e485350bc213ac1f3404999aa0122051c4191ab101264ec804907ee028c0628a428147031c5b740498aca276402480a307ee370c51740a3809200942b380a31dae1b9c73387190d8e2c7c0fd85f6814701240128e6715d5010e0218a96809315944ec83f7149200941c88b8f04863b5c37186e718121c64059401596f6005406780490145012e08f89b51355012605d80d5004a2bb42608dbf025219ec33e856b0e321a840798713150a062c06c8187059a012c024834706ed036611c80d881ab03545f98cfd142903560128aed098236fc094867b0cfa19e438c86a10dca03cc5428713031637f40c3804b00920d1c16683d519e618f415b40cf9d02005205dce81008e028e66a89dc808f396472d80a30cf21b947678b8c802b2dec66a80cf002a011a051c9151595011e0238a1480cb) (q (ReplayFast.packedGroup 6 0x4c03a802900063b1c1fa803b16322db4095801e8077000c014803b136a007c030811f156500ee0208b04802701d4003803b0052004a01dc007000634c450440139a62000c4fb8deb003e29fc0928db91355001e00280030026001c2b480630ad200a400185250f1219dc33d867918121c64372804b007603347168a7312be011a01dc0290f1219dc604867b0e32012c48e840f0ad20fbc001803a808f15bc53e403b9f323ba45394007800a01d400982750006001c5748065171a0fd425c807c800f001401d8075002609d41d68007044a09d4001856f171a0fd470980690dca31e4297403b800a01d400980470e0237743c486790dca2474207805901120fbc13a80030ade384c01d87ef040e35dc6ff851b009a059a01dc7010262000c0378b6d1632049c01d406f92be2e5a023c005123a103c0c184ef00ea004c13a83ad000e000c2b786711f322fc2009c005002615a40234063949a00a41fc827b050a08c4393404b84fe3a82023c5250072011c7648ae8808f000c0238229009600a42b780031dca28fc2378a7c8097011c1168a5f0682012a023cf2300c629ba009c07500de01cc0028525008e2ba424584d7002600e2023c0770452089401480030a4a01e40238b4d014a384a03cc56f000637ac1fa80ad08de2d4a03bc5250f1201dc48e406f80b2001400180790e02056c0988569014601bc589407980ea001403985250072000c7918229082612ec2b782eb1b722b3c2378a9080eb15a4002407380f2023400280750e0204c402c800302b6267c66086cd0cf619f436a86a10ad20014039804b08263d84589407580ea01e60028569000a00a4001852500f20fd47cc8deb015501e65b68219008d01de33c86e51c26104c0234075800a36e400185691e3a1b342098b8680e7334c560404b99a62f0a024c4bb08260eac01784f100e900960028960801f04dc25c802d1c7e1dbc77d8ded044a13bc0938f0116b1001e025812e800b003c7ce80251852003c001804900ee009400a83ad000e01cc03c8069000901e64f380a9136501ce1d68005000601dc1f784d30bda01a477b89e7133a17744c5406b824e17e45ac4007801e0124012801500d6001c001807716ce159c4f68af900f201f2003cddd00b202240248003004a003c2f680071aee059a003c3ef08a2001c76e406b801e01240128015075a01ac002c00516cd01ae04483ef075a134c2f68d2308fe0f8409c807309c23412024c04918520092024c049001e0054035802915c2399c520406b801e0094032c00308960fbc04483e70a361c0402c8dff0626013605983ce8093009400780490029012e0018ddd06ce09b40fa813880933c1c5ac844b07de000c7748db9081e348c5b3856713da2aa409086cc804b003c0128f9c808326d4030801e804b34c400789cf001e0094020806b002a01245788ba907ea1cd4716876f1f3a13bc372822500ca19e42a481271caa2d62024c05b00ee0122020c00f004a005402089e51f3a003c00a80290006012a020c04100b62ebc1fb8af10052399c6e28e3114a20114372815b0cf201ec2a4404180523eec36b4025809a003c0128b67002a00a41d6804113ca279c20984af000a0262020c04d001e005401480411752384c7cc86e50da60ecc03f852b175901fe00a804d001e0094032cb67075a0012020c00f1f3a003c00a8029009a000c03b8dea804b01040078015009a000c03b802900ca00947638ba91c263e6437282250da602e41d9407787ee0fd45da402596b200a40128b5c809b0104001800f002a00a4026806580962792026c00f16ba0104001800f002a00a46f583f71b721bd40918aa880973e244f64041801e3e72012c12d003d003e0078c29004a003c00a8041009a012c001806500ee01fc39580d300fb0fbc001876f07fe089437286950cf217e42a48e3d024e01f203fc567005201fc3728e2d17d901fe33c86d30a920ecc09384ef12962dd203bc00301ae01a2032c04b009a0eb400289df000629fc01485ed098e0ffc37286d307620ecc20784ef035e3412026c04b000601dc57680030096019402680770ace2c7a026c003075a013403f40ad87ee0fd45f8407f80d20fdc1fa8b1880d317b406d84a907fe0fc43b7406580960192026c0030099019600183ad009a26f202ac40f0ca5012e1f7808908960f9c28d85c3062635646a08580808300540128b8f02f23a047f54025801e30a400a800d13120054007804100aa3dcc0124041802a00344c48041002a00a473389b08083012c0078015075a0f4c02089da804b0fe46d38e0b004a21a2025c01502f22762023cbdd00062f6a01ccb850047000c5c3400f80963a0401c80230096005469780470052003c05d8dea801f011c0078c9b00b2056c0148d2f0912007a01cc04b1d02008c67580150046012c0328069075a01fc02c8ddd1e4a097402c8039016e353408e837a80ff021c01c80590e02059c074818d19c501a60328023009600543918c9b136a159454d85650052007c08f8061160901960118c9b004633ac00a80230096003c3918cbd0052019470e84f11f6101965b680650aca2b1a032c029009f111c09e400f9b6a003c788826102a2176c027404b949200540148ee50096008c00a8a4700d2000c675806517c200a47d483b280cb0fe401486d50da61b9c7138cae8097) (ReplayFast.packedGroup 6 0x14009850d001e005443e8b2a801f009401980310ad2007c1fc8013006a003c5af40358ad2006c012c025006715a45b08031002a0014009850d003e05bc4eb8e2d085e1b8c277894b080227444cd848f010900c62b38569002600c44af8b668063009400983ef0ace15a400280310a1a2d9c2668480806315a44f48b2b0ace007c1fc8013098e005401783ff0dca1b4c1d8840f0d6e277a015ca8b02621c2a00ac007002a001200fcae9003e005c0028021001b027c006401f8056004c00289bd0a1a1a4400f402b800a004c01080298a1a276200fc035002500562b880139eca004c5b18005002a38640068039000a005470c80130056295c1fc8029003e023406486fe805700540028e19001a007e0098b630026007c01b8b70803f00a40028e19002600ac0958a4b002a104c00985cd003e00041a4802f02621c72015c013006200aa014c005002a3864014800d005200cc01ccceb005500ce0148033006f326c01540338056001400a8e19002600cc01b8a311dde2b7201bc01316e20054015803318020f6c01b8039005e013c54c403980262cb201bc0051952001c3a68eec8067004c018c00519522e12015c013142500a6009800500422bda00ac00716fa004e2b68013000a386400a80070a5900562b68013002a00a4015800500420fe457a802d0dfe089413880a51de500ae00d80298026009604f8019801a005a00ac0151f5e004a00ac01b0026027c0068013003200541fc8007165600ac3828bcc8033004c00a8019000e131c234802b164d006600a8005003a00640028013000e36e42b080b5012619e43728ed7178d0056009808d000e09f2009c013002e27647ce8b8919d600140188e7516de2cac048800519522e0a009cf9d002633ac00383a9002e00140098031004a00540148033012e00140388241164a306436a86e714ba3ad458040339f5200cc3bd8b2a806708945958ae90256104c04d4029800a01c45238b2918321b5461a8ae4802b004c00280530062005200bc00716f5005607e8d5b1031004e00b8025002600140198215002a00dc0148e250dca1b4c01c83af12a100e654e800500e2001c4d8841308e6210a01bc02513a900ce00a8017004a1ccc0098a0500521f847124029800a001c1464017802e009e12c8004802f001400c8007002a1ccc1d4802513aa009c00b860116d2214a013c00500e2079c02f856504b627dc4e680830bae08d402483d70a6100660198018804b30a44ec401d800e2b8a00dc00716b5005600389d2801300140108ae0800f002402d8006801300140038003002a01c40048a4a80330e4459880fd02a600646ad401784a6005a00ac005181a005400e800507a2001c3ba8511000600dc33583db0036002409483f91dae09246f68d9b026200ac6618a8e803b001c0128009004d005600380090a96005401c40098012002e00280711491002600283d10052085467f800b003a2ba42608009008500a600e801b07f2001401b8cff16561dd46e98d690cee3024352805315d21c7c1bd8a968017006c0028071000e000c00e8e1719fe00ec52e8a2f00521304005403b8036001467f801d07f22dbc014c32515d100760028d671705002e1ea809480130fe40028447023e002c09985050011006e00d8c8913b1006600c80508037006c36789d88037006c002823d11cd006e003800313b627440028015004a004c4ea80070006014c1e883cb006e1dd46b4851112560f7c6d080eb09c6175c00d8c830a161d3c38881011e95006e30084dd1235005e1ce860f09a21f6a00acd670009001e0028d67000d00260c380450e51001e6228009172a311400380090ad22d8a004c0570009001e5c18007004a3114014800915da0014038801511e2103c52686f317190056094805307a229ec5f781c1079500260128ae90052001403880070012007447883eb1a02103c00a87cd165629c430480810466297200ac00511e2103c3798b88801300a40028071000e311452581290982001402983d1002a35240778be9001204dc690401596562fa401587a30ded001e62280170072005c0128aed004a311400b8007000a0f4402983cb084e04a400a83eb09621d8c2e14015804a311400b8007000a01c453d803b002a089400d403b800a01c40128c45002e29ec1fc800719c22d5a003c005000e01c402f81e704b6270450c801d08fa3b5c12489aa802f009401d8ae50076005c00283d100a60f2c213842b0eea01c40128c45170a00741f584b108fa0d4c2e18c23057e058c523875b152900ee0028c0d004a2ba401483f7000a0f4402983cb084e01c46228129007639ec595802b1b7a19dc1178c090d4a01b453a871f159100ee0028071188a014c1e8803706a60fac53a8b2b1cf600ac6de867718121a9438f837b159100a6002800713b1009667f8004802f001400389d4802b00141e88053006e08546a48e7b03aa032c6b683df1d71004e25d84c71371001e1e880530eea021c474803d1dd61ddc0618d7d11cd001600380051eca0052003c01300210016002856d0049001600b8005000e3d92011c451011602dc01f8d731d62353439286050589005e4b180078006001c4b280138ad20092003c0071852004a003c00700ea005a009c01300ea008c002802900063b940504013802601d40038e65002d004e0018075170e))) (q (ReplayFast.packedGroup 3 0x19c02a8a9a800300040098c2f0026000c50a8005800a0fe40038015001a15a405e400d8ad200540068005002200041fc84c713c23bcc207806700462a9200ac015002630bc0004015800a15a44f4400d800a001c2b48ba2800b005c006801300520012008c0150d22006400680108033007400ac001000a09640104011800a00440108001002630bc4d84011800a004c28689b1004e0006000800f8022004a000c001002a15a400f80190756003c0538eef166d003e00780150ad22d72000c4870ad2005400783f9003200040178f6a800300540078569003e0fe459a8dfd0002092401540198ad2006c00ac09f0032) (q (ReplayFast.packedGroup 2 0xc1fb800b001200b400984c70dfe0ffc11286e50cf21a54035808e8017002c04e801280170014000800307ee30a40048013098e1bfc1ff82250dca1a542fc805d16b1002600089e8800b000400d4003801200060058017003e0004002801300060ff45c38017003e000400283f90026000c2638ef313c2) (ReplayFast.packedGroup 0 0x1e15a41fb80070002000c05e80131a620022001c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22690 : (runProg 6 (evenMask 217) (s22690,get4 s22690 0) p22690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h56 h72 h74 h78 h85 h99 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u40 := (R (R (R (R (R Z7608 u21 21) u52 52) u85 85) u104 104) u116 116)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s22690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4810 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,Z7000,Z1003,Z1003⟩,(R u57 Z2074 57),Z3208⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z5092 u36 36) u78 78),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u56 Z1210 56),(R (R Z7294 u21 21) u85 85),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2379 u78 78),Z3382⟩,⟨⟨(R u74 Z605 74),Z5601,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1501,(R (R Z7440 u52 52) u116 116),Z1501,Z1501⟩,Z2587,Z3780⟩,⟨⟨Z793,Z6883,Z793,Z793⟩,⟨Z1635,(R (R Z7618 u21 21) u85 85),Z1635,Z1635⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4322⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4848 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u116 116),Z7057,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u74 Z2163 74),(R Z3262 u123 123)⟩,⟨⟨(R Z321 u8 8),(R Z5129 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1331 u10 10) u25 25),Z7337,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,(R Z2429 u103 103),Z3472⟩,⟨⟨Z679,Z5796,Z679,Z679⟩,⟨Z1517,Z7488,Z1517,Z1517⟩,(R u101 Z2740 101),Z3868⟩,⟨⟨Z830,Z6922,Z830,Z830⟩,⟨Z1654,Z7647,Z1654,Z1654⟩,(R u121 Z2980 121),Z4722⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4875 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1135,(R (R Z7095 u21 21) u85 85),Z1135,Z1135⟩,(R u44 Z2242 44),(R u56 Z3281 56)⟩,⟨⟨(R u74 Z488 74),(R Z5175 u78 78),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1388 91),Z7386,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u40 Z2450 40),Z3577⟩,⟨⟨Z747,Z6773,Z747,Z747⟩,⟨Z1553,Z7519,Z1553,Z1553⟩,(R Z2801 u120 120),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z916,Z6944,Z916,Z916⟩,⟨(R Z1762 u97 97),(R (R Z7719 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z3138 121),(R (R (R Z4761 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5021,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1182,Z7131,Z1182,Z1182⟩,Z2333,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z548 91),Z5382,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),(R (R Z7411 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2516 121),Z3665⟩,⟨⟨Z770,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),Z770,Z770⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2857 u103 103) u120 120),(R Z4142 u78 78)⟩,⟨⟨Z936,Z6971,Z936,Z936⟩,⟨(R u101 Z1901 101),(R (R Z7837 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3186,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4819 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1014 u52 52),Z7025,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u121 Z2106 121),(R Z3233 u59 59)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5097 u78 78),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u56 Z1219 56),Z7304,(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2388,Z3401⟩,⟨⟨Z619,Z5661,Z619,Z619⟩,⟨Z1505,(R (R Z7449 u52 52) u116 116),Z1505,Z1505⟩,(R Z2591 u116 116),Z3816⟩,⟨⟨(R Z801 u8 8),(R (R Z6888 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1642,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z1642,Z1642⟩,(R u57 Z2950 57),Z4502⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4857 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z7070,Z1107,Z1107⟩,(R u99 Z2211 99),(R u56 Z3266 56)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5136 u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z7341,Z1348,Z1348⟩,Z2435,Z3508⟩,⟨⟨Z686,Z5841,Z686,Z686⟩,⟨Z1527,(R (R Z7495 u21 21) u85 85),Z1527,Z1527⟩,(R u56 Z2764 56),Z3876⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z6929,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1658,Z7673,Z1658,Z1658⟩,(R (R Z3074 u52 52) u59 59),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4884 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z1140,Z1140⟩,(R u37 Z2291 37),Z3293⟩,⟨⟨(R u74 Z500 74),(R Z5181 u78 78),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1396 27),(R (R Z7392 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u44 Z2454 44),Z3614⟩,⟨⟨Z754,Z6791,Z754,Z754⟩,⟨(R u27 Z1560 27),(R (R Z7553 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2805 u120 120),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z924,Z6954,Z924,Z924⟩,⟨(R u99 Z1811 99),Z7757,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u121 Z3149 121),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨Z175,Z5033,Z175,Z175⟩,⟨Z1194,Z7136,Z1194,Z1194⟩,Z2348,Z3322⟩,⟨⟨(R u91 Z557 91),Z5394,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),Z1446,Z1446⟩,(R u121 Z2529 121),Z3692⟩,⟨⟨Z774,(R (R Z6825 u52 52) u116 116),Z774,Z774⟩,⟨(R u91 Z1598 91),(R (R Z7578 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 (R u40 Z2869 40) 56),(R Z4162 u78 78)⟩,⟨⟨(R u91 Z967 91),(R (R Z6978 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1936 101),(R (R Z7843 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z3194,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z7029,Z1021,Z1021⟩,Z2122,Z3246⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5103 u78 78),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1249 u120 120),Z7318,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2404,Z3446⟩,⟨⟨(R Z665 u78 78),Z5735,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1509,Z7476,Z1509,Z1509⟩,(R u99 Z2632 99),Z3830⟩,⟨⟨Z813,(R (R Z6897 u52 52) u116 116),Z813,Z813⟩,⟨Z1646,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z1646,Z1646⟩,(R u57 Z2955 57),Z4546⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z7079,Z1111,Z1111⟩,(R u44 Z2226 44),(R u56 Z3272 56)⟩,⟨⟨Z406,(R (R Z5150 u36 36) u78 78),Z406,Z406⟩,⟨(R u74 Z1353 74),Z7350,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2439,Z3542⟩,⟨⟨Z724,Z6725,Z724,Z724⟩,⟨Z1539,Z7501,Z1539,Z1539⟩,(R Z2778 u38 38),Z3881⟩,⟨⟨Z896,(R (R Z6933 u21 21) u85 85),Z896,Z896⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7678 u52 52) u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z4753 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4891 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u85 85),Z7112,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z2311 101),Z3300⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z5190 u78 78),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u27 Z1402 27),(R (R Z7398 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2471,Z3632⟩,⟨⟨Z759,(R (R Z6802 u52 52) u116 116),Z759,Z759⟩,⟨(R u27 Z1570 27),Z7558,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2811 56),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z928,(R (R Z6960 u21 21) u85 85),Z928,Z928⟩,⟨(R u99 Z1848 99),(R (R Z7763 u52 52) u116 116),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3172,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z5076 u78 78),Z183,Z183⟩,⟨(R Z1198 u85 85),(R (R Z7163 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2354 u38 38),Z3352⟩,⟨⟨(R u44 Z574 44),Z5432,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1477,Z7428,Z1477,Z1477⟩,Z2560,Z3746⟩,⟨⟨Z778,(R (R Z6844 u52 52) u116 116),Z778,Z778⟩,⟨Z1620,(R (R Z7585 u21 21) u85 85),Z1620,Z1620⟩,(R u56 (R Z2881 u52 52) 56),Z4206⟩,⟨⟨(R u91 Z977 91),Z6982,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1940 101),Z7848,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3200,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4840 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z7034,Z1032,Z1032⟩,(R u74 Z2152 74),Z3257⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5116 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7329 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2415,Z3458⟩,⟨⟨Z670,Z5751,Z670,Z670⟩,⟨Z1513,Z7481,Z1513,Z1513⟩,(R u101 Z2729 101),Z3860⟩,⟨⟨(R Z826 u78 78),Z6918,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1650,Z7633,Z1650,Z1650⟩,(R u121 Z2976 121),Z4594⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1115,Z7084,Z1115,Z1115⟩,(R u44 Z2233 44),Z3277⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5162 u78 78),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1379 91),Z7361,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u40 Z2444 40),Z3570⟩,⟨⟨Z737,(R (R Z6744 u52 52) u116 116),Z737,Z737⟩,⟨(R Z1549 u78 78),Z7509,(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2797,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z910,Z6940,Z910,Z910⟩,⟨Z1751,(R (R Z7683 u52 52) u116 116),Z1751,Z1751⟩,(R u57 Z3118 57),(R (R (R Z4757 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4903 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1167,Z7116,Z1167,Z1167⟩,(R u101 Z2320 101),Z3309⟩,⟨⟨(R u27 Z518 27),Z5261,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z7406,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2485 u104 104),Z3639⟩,⟨⟨Z764,(R (R Z6807 u21 21) u85 85),Z764,Z764⟩,⟨(R u91 Z1584 91),(R (R Z7567 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2850,(R Z4050 u78 78)⟩,⟨⟨Z932,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z932,Z932⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7833 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3180,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5088 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1203,(R (R Z7169 u52 52) u116 116),Z1203,Z1203⟩,Z2367,Z3373⟩,⟨⟨(R u74 Z593 74),Z5462,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1496 u89 89),Z7432,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2577,Z3756⟩,⟨⟨Z784,(R (R Z6874 u52 52) u116 116),Z784,Z784⟩,⟨Z1629,(R (R Z7592 u21 21) u85 85),Z1629,Z1629⟩,(R u121 Z2933 121),Z4250⟩,⟨⟨Z985,Z6995,Z985,Z985⟩,(R u40 (R u37 Z1962 37) 40),Z3204,(R (R Z4804 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4811 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),Z7022,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u121 Z2093 121),Z3209⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5093 u78 78),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1212,Z7296,Z1212,Z1212⟩,(R Z2380 u78 78),Z3384⟩,⟨⟨Z608,Z5606,Z608,Z608⟩,⟨Z1502,Z7441,Z1502,Z1502⟩,(R Z2588 u116 116),Z3786⟩,⟨⟨Z796,Z6885,Z796,Z796⟩,⟨Z1636,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z1636,Z1636⟩,(R u57 Z2947 57),Z4342⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1041 u116 116),Z7062,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z2164 u108 108),(R Z3263 u123 123)⟩,⟨⟨(R Z322 u8 8),(R Z5131 u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1344,Z7338,Z1344,Z1344⟩,(R Z2430 u103 103),Z3475⟩,⟨⟨Z680,Z5799,Z680,Z680⟩,⟨Z1518,(R (R Z7489 u21 21) u85 85),Z1518,Z1518⟩,(R Z2748 u85 85),Z3873⟩,⟨⟨(R u65 Z859 65),Z6926,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,(R (R Z7648 u52 52) u116 116),Z1655,Z1655⟩,(R u121 Z2981 121),Z4726⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4876 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1136,(R (R Z7096 u21 21) u85 85),Z1136,Z1136⟩,Z2276,(R u56 Z3282 56)⟩,⟨⟨(R u74 Z489 74),(R Z5176 u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1390 91),Z7387,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2451,Z3589⟩,⟨⟨Z751,(R (R Z6775 u52 52) u116 116),Z751,Z751⟩,⟨(R u27 Z1554 27),Z7525,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2802 u120 120),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z918,(R (R Z6946 u21 21) u85 85),Z918,Z918⟩,⟨(R Z1763 u97 97),Z7721,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u121 Z3142 121),(R (R (R Z4762 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5022,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,Z7132,Z1183,Z1183⟩,Z2341,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z550 91),Z5383,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),(R (R Z7413 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2519 121),Z3689⟩,⟨⟨Z771,(R (R Z6815 u21 21) u85 85),Z771,Z771⟩,⟨(R u91 Z1592 91),(R (R Z7575 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2858 u103 103),(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R u27 Z941 27),Z6972,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),(R (R Z7838 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3187,(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4824 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1015 u52 52),Z7026,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u121 Z2109 121),(R Z3234 u59 59)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5099 u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z7308,Z1229,Z1229⟩,Z2389,Z3403⟩,⟨⟨Z621,Z5674,Z621,Z621⟩,⟨Z1506,Z7451,Z1506,Z1506⟩,Z2592,Z3823⟩,⟨⟨(R Z803 u8 8),Z6889,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1643,(R (R Z7624 u21 21) u85 85),Z1643,Z1643⟩,(R u57 Z2952 57),Z4506⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4858 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z7071,Z1108,Z1108⟩,(R u99 Z2214 99),Z3268⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5137 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u74 Z1350 74),Z7343,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u44 Z2436 44),Z3510⟩,⟨⟨Z687,Z5851,Z687,Z687⟩,⟨Z1528,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z1528,Z1528⟩,(R u56 Z2766 56),Z3877⟩,⟨⟨Z883,Z6930,Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7674 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4886 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R (R Z7104 u21 21) u85 85),Z1141,Z1141⟩,(R u101 Z2304 101),Z3294⟩,⟨⟨(R u74 Z501 74),(R Z5182 u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1398 27),(R (R Z7393 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u40 Z2455 40),Z3616⟩,⟨⟨Z755,Z6792,Z755,Z755⟩,⟨(R u27 Z1564 27),Z7554,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2806,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z925,(R (R Z6955 u52 52) u116 116),Z925,Z925⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z7758,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u121 Z3150 121),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨Z176,Z5039,Z176,Z176⟩,⟨(R Z1195 u85 85),(R (R Z7159 u52 52) u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2350 u38 38),Z3339⟩,⟨⟨(R u91 Z558 91),Z5400,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7420 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u121 Z2532 121),Z3696⟩,⟨⟨Z775,Z6833,Z775,Z775⟩,⟨Z1603,(R (R Z7582 u21 21) u85 85),Z1603,Z1603⟩,(R u56 (R u40 Z2873 40) 56),(R Z4178 u78 78)⟩,⟨⟨(R u91 Z970 91),Z6979,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1937 101),(R (R Z7844 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z3196,(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4836 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R (R Z7031 u52 52) u116 116),Z1026,Z1026⟩,(R u44 Z2128 44),Z3247⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5112 u78 78),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7320 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2406,Z3449⟩,⟨⟨(R Z666 u78 78),Z5736,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1510,Z7477,Z1510,Z1510⟩,(R u99 Z2639 99),Z3854⟩,⟨⟨Z822,Z6899,Z822,Z822⟩,⟨Z1647,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),Z1647,Z1647⟩,(R u121 Z2973 121),Z4550⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1112,Z7080,Z1112,Z1112⟩,(R u44 Z2227 44),(R u56 Z3273 56)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z5151 u36 36) u78 78),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1355 u89 89),Z7351,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u44 (R u40 Z2440 40) 44),Z3564⟩,⟨⟨Z726,Z6729,Z726,Z726⟩,⟨Z1541,Z7502,Z1541,Z1541⟩,Z2784,Z3882⟩,⟨⟨Z898,Z6934,Z898,Z898⟩,⟨(R (R Z1735 u36 36) u38 38),Z7679,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R (R Z4754 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4892 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1146 u85 85),Z7113,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u101 Z2313 101),Z3302⟩,⟨⟨(R u74 Z509 74),(R Z5191 u78 78),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1403 27),Z7400,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2477,Z3633⟩,⟨⟨Z760,Z6803,Z760,Z760⟩,⟨(R u27 Z1571 27),Z7559,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2813 56),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z6961 u21 21) u85 85),Z929,Z929⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z7764 u52 52) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z3173,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5082 u78 78),Z187,Z187⟩,⟨(R Z1200 u85 85),Z7165,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2355 u38 38),Z3353⟩,⟨⟨(R u44 Z583 44),Z5441,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1483,Z7429,Z1483,Z1483⟩,(R Z2563 u52 52),Z3749⟩,⟨⟨Z780,Z6846,Z780,Z780⟩,⟨Z1622,(R (R Z7586 u21 21) u85 85),Z1622,Z1622⟩,(R u57 Z2915 57),Z4210⟩,⟨⟨(R u91 Z979 91),Z6986,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1941 101),(R (R Z7849 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3201,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4842 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,Z7036,Z1036,Z1036⟩,Z2160,(R Z3258 u123 123)⟩,⟨⟨(R Z296 u72 72),(R Z5125 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,(R (R Z7330 u21 21) u85 85),Z1307,Z1307⟩,Z2418,Z3465⟩,⟨⟨Z673,(R Z5772 u36 36),Z673,Z673⟩,⟨Z1514,Z7482,Z1514,Z1514⟩,(R u101 Z2732 101),Z3861⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z6919 u21 21) u85 85),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1651,Z7637,Z1651,Z1651⟩,(R u121 Z2977 121),Z4614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4869 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,Z7085,Z1132,Z1132⟩,(R u44 Z2235 44),(R u56 Z3278 56)⟩,⟨⟨(R u65 Z443 65),(R Z5163 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z7383,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 (R u40 Z2446 40) 44),Z3572⟩,⟨⟨Z739,Z6746,Z739,Z739⟩,⟨(R Z1550 u78 78),Z7510,(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2798,(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨Z911,Z6941,Z911,Z911⟩,⟨Z1752,Z7691,Z1752,Z1752⟩,(R u121 Z3132 121),(R (R (R (R Z4758 u8 8) u36 36) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4914 u78 78),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1170 u21 21),Z7122,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2322 101),(R Z3311 u120 120)⟩,⟨⟨(R u27 Z524 27),Z5279,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1424 91),(R (R Z7407 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2486 u104 104) u108 108),Z3641⟩,⟨⟨Z765,(R (R Z6808 u21 21) u85 85),Z765,Z765⟩,⟨(R u91 Z1585 91),(R (R Z7568 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2853 u103 103) u120 120),(R Z4122 u78 78)⟩,⟨⟨Z933,(R (R Z6968 u21 21) u85 85),Z933,Z933⟩,⟨(R u101 Z1891 101),Z7834,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3181,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z5089 u78 78),Z191,Z191⟩,⟨(R u56 Z1205 56),Z7170,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2376,Z3375⟩,⟨⟨Z596,Z5587,Z596,Z596⟩,⟨(R (R Z1498 u85 85) u89 89),Z7434,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2584,Z3757⟩,⟨⟨Z787,Z6877,Z787,Z787⟩,⟨Z1630,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z1630,Z1630⟩,(R u121 Z2939 121),Z4254⟩,⟨⟨Z989,Z6996,Z989,Z989⟩,(R u37 Z1973 37),Z3205,(R (R Z4805 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4812 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1012 u52 52),(R (R Z7023 u52 52) u116 116),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u121 Z2096 121),Z3210⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5095 u78 78),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u56 Z1214 56),Z7301,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2381 u78 78),Z3386⟩,⟨⟨(R Z616 u108 108),Z5636,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z7442,Z1503,Z1503⟩,(R Z2589 u116 116),Z3787⟩,⟨⟨(R Z798 u8 8),Z6886,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1640,(R (R Z7620 u21 21) u85 85),Z1640,Z1640⟩,(R u57 Z2948 57),Z4362⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4852 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z7064 u52 52) u116 116),Z1095,Z1095⟩,Z2170,Z3264⟩,⟨⟨(R Z323 u8 8),(R Z5132 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1345 74),(R (R Z7339 u52 52) u116 116),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2432 u103 103),Z3491⟩,⟨⟨Z681,Z5805,Z681,Z681⟩,⟨Z1519,(R (R Z7490 u21 21) u85 85),Z1519,Z1519⟩,Z2753,Z3874⟩,⟨⟨(R u65 Z866 65),Z6927,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1656,Z7649,Z1656,Z1656⟩,(R u121 Z2982 121),Z4730⟩⟩,⟨⟨⟨Z88,(R (R Z4882 u8 8) u72 72),Z88,Z88⟩,⟨Z1137,(R (R Z7097 u21 21) u85 85),Z1137,Z1137⟩,(R u37 Z2278 37),Z3283⟩,⟨⟨(R u74 Z495 74),(R Z5177 u78 78),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7388 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u44 (R u40 Z2452 40) 44),Z3591⟩,⟨⟨Z752,Z6782,Z752,Z752⟩,⟨(R u27 Z1558 27),Z7526,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2803 u120 120),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z920,Z6949,Z920,Z920⟩,⟨(R u99 Z1799 99),(R (R Z7728 u52 52) u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z3143 121),(R (R (R Z4763 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5026,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1184,(R (R Z7133 u52 52) u116 116),Z1184,Z1184⟩,Z2342,Z3317⟩,⟨⟨(R u91 Z554 91),Z5387,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),(R (R Z7417 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2523 121),Z3690⟩,⟨⟨Z772,(R (R Z6816 u21 21) u85 85),Z772,Z772⟩,⟨(R u91 Z1596 91),(R (R Z7576 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u40 Z2862 40) 56),(R Z4154 u78 78)⟩,⟨⟨(R u27 Z954 27),Z6976,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R (R Z7839 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3192,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4826 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,(R (R Z7027 u52 52) u116 116),Z1016,Z1016⟩,(R Z2112 u97 97),Z3239⟩,⟨⟨Z247,(R Z5100 u78 78),Z247,Z247⟩,⟨Z1232,Z7310,Z1232,Z1232⟩,Z2392,Z3441⟩,⟨⟨Z640,Z5677,Z640,Z640⟩,⟨Z1507,Z7474,Z1507,Z1507⟩,(R Z2593 u116 116),Z3826⟩,⟨⟨Z809,Z6891,Z809,Z809⟩,⟨Z1644,(R (R Z7625 u21 21) u85 85),Z1644,Z1644⟩,(R u57 Z2953 57),Z4526⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z7072,Z1109,Z1109⟩,(R (R Z2219 u108 108) u123 123),(R u56 Z3269 56)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5146 u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,Z7347,Z1351,Z1351⟩,(R u40 Z2437 40),Z3512⟩,⟨⟨Z691,(R (R Z6718 u21 21) u85 85),Z691,Z691⟩,⟨Z1533,(R (R Z7498 u21 21) u85 85),Z1533,Z1533⟩,(R u56 Z2768 56),Z3879⟩,⟨⟨Z887,Z6931,Z887,Z887⟩,⟨Z1712,Z7675,Z1712,Z1712⟩,(R (R Z3100 u116 116) u123 123),(R (R (R Z4751 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4887 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u85 85),(R (R Z7105 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u101 Z2307 101),Z3296⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z5184 u78 78),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R u27 Z1399 27),(R (R Z7394 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2464,Z3619⟩,⟨⟨Z757,(R (R Z6793 u21 21) u85 85),Z757,Z757⟩,⟨(R u27 Z1565 27),Z7555,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2808 56),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z926,Z6957,Z926,Z926⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R Z7759 u52 52) u116 116),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,Z3155,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R Z5067 u78 78),Z181,Z181⟩,⟨(R Z1196 u85 85),Z7160,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2351 u38 38),Z3341⟩,⟨⟨Z560,Z5401,Z560,Z560⟩,⟨(R Z1470 u25 25),(R (R Z7421 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2537 u97 97),Z3742⟩,⟨⟨Z776,(R (R Z6835 u52 52) u116 116),Z776,Z776⟩,⟨Z1606,(R (R Z7583 u21 21) u85 85),Z1606,Z1606⟩,(R u56 (R u40 Z2875 40) 56),(R Z4182 u78 78)⟩,⟨⟨(R u91 Z971 91),Z6980,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1938 101),(R (R Z7845 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3198,(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4838 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R (R Z7032 u52 52) u116 116),Z1027,Z1027⟩,Z2148,Z3251⟩,⟨⟨(R Z272 u38 38),(R Z5113 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7326 u21 21) u85 85),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2409,Z3451⟩,⟨⟨(R Z668 u78 78),Z5737,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1511,Z7478,Z1511,Z1511⟩,(R (R Z2642 u116 116) u123 123),Z3858⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z6900,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1648,(R (R Z7630 u21 21) u85 85),Z1648,Z1648⟩,(R u121 Z2974 121),(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R (R Z7082 u21 21) u85 85),Z1113,Z1113⟩,(R u44 Z2229 44),(R u56 Z3275 56)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5155 u36 36) u78 78),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1364 27),Z7356,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u44 Z2441 44),Z3568⟩,⟨⟨Z728,Z6730,Z728,Z728⟩,⟨(R Z1547 u78 78),Z7506,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2788,Z3883⟩,⟨⟨Z906,Z6935,Z906,Z906⟩,⟨(R Z1737 u38 38),Z7680,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z3106 57),(R (R (R Z4755 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4901 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z7114 u52 52) u116 116),Z1148,Z1148⟩,(R u101 Z2316 101),Z3303⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z5192 u78 78),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u91 Z1421 91),Z7401,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2482 u104 104) u108 108),Z3635⟩,⟨⟨Z761,Z6805,Z761,Z761⟩,⟨(R u27 Z1572 27),(R (R Z7563 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u56 Z2815 56),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z6965 u21 21) u85 85),Z930,Z930⟩,⟨(R u37 Z1879 37),(R (R Z7765 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3174,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5086 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,(R (R Z7167 u52 52) u116 116),Z1201,Z1201⟩,Z2356,Z3359⟩,⟨⟨(R u44 Z585 44),Z5443,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7430 u52 52) u116 116),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2573,Z3750⟩,⟨⟨Z781,(R (R Z6870 u52 52) u116 116),Z781,Z781⟩,⟨Z1626,(R (R Z7587 u21 21) u85 85),Z1626,Z1626⟩,(R u121 Z2931 121),Z4242⟩,⟨⟨(R u91 Z980 91),(R (R Z6988 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7850 u52 52) u116 116),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z3202,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4846 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u116 116),(R (R Z7055 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u74 Z2161 74),(R Z3259 u123 123)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5127 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1329 u25 25),Z7332,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2421,Z3469⟩,⟨⟨Z674,Z5789,Z674,Z674⟩,⟨Z1515,(R (R Z7483 u52 52) u116 116),Z1515,Z1515⟩,(R u101 Z2734 101),Z3862⟩,⟨⟨(R Z828 u72 72),Z6920,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,Z7638,Z1652,Z1652⟩,(R u121 Z2978 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4870 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R (R Z7091 u52 52) u116 116),Z1133,Z1133⟩,(R u44 Z2236 44),(R u56 Z3279 56)⟩,⟨⟨(R u65 Z447 65),(R Z5165 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),(R (R Z7384 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2448 44),Z3574⟩,⟨⟨Z742,(R (R Z6766 u21 21) u85 85),Z742,Z742⟩,⟨(R Z1551 u78 78),Z7512,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2799,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z913,(R (R Z6942 u52 52) u116 116),Z913,Z913⟩,⟨(R Z1760 u97 97),(R (R Z7693 u52 52) u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z3136 121),(R (R (R Z4759 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4918 u78 78),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1180,(R (R Z7124 u52 52) u116 116),Z1180,Z1180⟩,Z2325,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z541 91),Z5282,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z7408,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2487 u104 104) u108 108),Z3661⟩,⟨⟨Z766,(R (R Z6812 u21 21) u85 85),Z766,Z766⟩,⟨(R u91 Z1586 91),(R (R Z7572 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2855 u103 103) u120 120),(R Z4126 u78 78)⟩,⟨⟨Z934,(R (R Z6969 u21 21) u85 85),Z934,Z934⟩,⟨(R u101 Z1892 101),Z7835,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3182,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5090 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,Z7172,Z1206,Z1206⟩,(R Z2377 u78 78),Z3376⟩,⟨⟨(R u74 Z602 74),Z5591,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7438,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2585,Z3763⟩,⟨⟨Z789,(R (R Z6878 u52 52) u116 116),Z789,Z789⟩,⟨Z1631,(R (R Z7594 u21 21) u85 85),Z1631,Z1631⟩,(R u121 Z2940 121),Z4258⟩,⟨⟨Z992,(R (R Z6997 u52 52) u116 116),Z992,Z992⟩,(R u37 Z1974 37),Z3206,(R (R Z4806 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4814 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1013 u52 52),Z7024,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u121 Z2102 121),Z3211⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5096 u78 78),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u56 Z1216 56),(R (R Z7303 u52 52) u116 116),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2382,Z3390⟩,⟨⟨Z618,Z5656,Z618,Z618⟩,⟨Z1504,Z7447,Z1504,Z1504⟩,(R Z2590 u116 116),Z3813⟩,⟨⟨(R Z799 u8 8),Z6887,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1641,(R (R Z7621 u21 21) u85 85),Z1641,Z1641⟩,(R u57 Z2949 57),Z4470⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4856 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z7069 u21 21) u85 85),Z1106,Z1106⟩,(R u99 Z2207 99),Z3265⟩,⟨⟨(R Z324 u8 8),(R Z5135 u78 78),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1347 74),Z7340,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R Z2434 u103 103),Z3495⟩,⟨⟨Z685,Z5820,Z685,Z685⟩,⟨Z1520,(R (R Z7491 u21 21) u85 85),Z1520,Z1520⟩,(R u56 Z2755 56),Z3875⟩,⟨⟨(R u65 Z872 65),(R (R Z6928 u52 52) u116 116),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1657,Z7650,Z1657,Z1657⟩,Z2998,(R (R (R Z4733 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4883 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R (R Z7101 u21 21) u85 85),Z1139,Z1139⟩,(R u37 Z2285 37),(R u56 Z3284 56)⟩,⟨⟨(R u74 Z499 74),(R Z5180 u78 78),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1395 27),Z7390,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 (R u40 Z2453 40) 44),Z3613⟩,⟨⟨Z753,(R (R Z6789 u52 52) u116 116),Z753,Z753⟩,⟨(R u27 Z1559 27),Z7529,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2804,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z922,Z6953,Z922,Z922⟩,⟨(R u99 Z1801 99),(R (R Z7755 u52 52) u116 116),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u121 Z3144 121),(R (R (R Z4765 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5029,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1193,Z7135,Z1193,Z1193⟩,Z2345,Z3319⟩,⟨⟨(R u91 Z555 91),Z5390,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),(R (R Z7418 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2525 121),Z3691⟩,⟨⟨Z773,(R (R Z6817 u21 21) u85 85),Z773,Z773⟩,⟨(R u91 Z1597 91),(R (R Z7577 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 (R u40 Z2867 40) 56),(R Z4158 u78 78)⟩,⟨⟨(R u91 Z964 91),Z6977,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z7842,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,Z3193,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4827 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z7028,Z1018,Z1018⟩,Z2117,Z3245⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5101 u78 78),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1238,Z7317,Z1238,Z1238⟩,Z2401,Z3443⟩,⟨⟨Z656,Z5691,Z656,Z656⟩,⟨Z1508,(R (R Z7475 u52 52) u116 116),Z1508,Z1508⟩,(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨⟨Z810,Z6895,Z810,Z810⟩,⟨Z1645,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z1645,Z1645⟩,(R u57 Z2954 57),Z4542⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R (R Z7078 u52 52) u116 116),Z1110,Z1110⟩,(R u44 Z2224 44),Z3271⟩,⟨⟨(R Z352 u103 103),(R (R Z5148 u36 36) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u74 Z1352 74),(R (R Z7349 u52 52) u116 116),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2438,Z3539⟩,⟨⟨(R Z694 u10 10),Z6720,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1537,(R (R Z7499 u21 21) u85 85),Z1537,Z1537⟩,Z2771,Z3880⟩,⟨⟨Z890,Z6932,Z890,Z890⟩,⟨(R (R Z1733 u36 36) u38 38),Z7676,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z3101 u108 108) u123 123),(R (R (R Z4752 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4888 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u85 85),Z7107,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u101 Z2310 101),Z3297⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z5185 u78 78),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u27 Z1401 27),Z7397,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2465,Z3620⟩,⟨⟨Z758,Z6800,Z758,Z758⟩,⟨(R u27 Z1566 27),Z7556,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2810 56),(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z927,(R (R Z6959 u21 21) u85 85),Z927,Z927⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z7762,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,Z3158,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z5073 u78 78),Z182,Z182⟩,⟨(R Z1197 u85 85),Z7161,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2353 u38 38),Z3351⟩,⟨⟨Z565,Z5431,Z565,Z565⟩,⟨(R (R Z1473 u21 21) u25 25),Z7423,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2541,Z3743⟩,⟨⟨Z777,Z6837,Z777,Z777⟩,⟨Z1609,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z1609,Z1609⟩,(R u56 (R u40 Z2879 40) 56),Z4198⟩,⟨⟨(R u91 Z973 91),Z6981,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),Z7846,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z3199,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R Z7033 u52 52) u116 116),Z1029,Z1029⟩,(R u74 Z2150 74),Z3252⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5115 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2414,Z3456⟩,⟨⟨(R Z669 u78 78),Z5750,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1512,(R (R Z7479 u52 52) u116 116),Z1512,Z1512⟩,Z2700,Z3859⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z6917,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1649,(R (R Z7632 u21 21) u85 85),Z1649,Z1649⟩,(R u121 Z2975 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z7083,Z1114,Z1114⟩,(R u44 Z2230 44),Z3276⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5159 u78 78),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7358 u52 52) u116 116),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u40 Z2443 40),Z3569⟩,⟨⟨Z733,Z6737,Z733,Z733⟩,⟨Z1548,Z7507,Z1548,Z1548⟩,Z2796,Z3884⟩,⟨⟨Z908,Z6936,Z908,Z908⟩,⟨Z1749,(R (R Z7682 u52 52) u116 116),Z1749,Z1749⟩,(R u57 Z3112 57),(R (R (R Z4756 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4902 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z7115,Z1158,Z1158⟩,(R u101 Z2317 101),Z3306⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z5199,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u91 Z1422 91),Z7405,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2483 u104 104) u108 108),Z3637⟩,⟨⟨Z763,(R (R Z6806 u21 21) u85 85),Z763,Z763⟩,⟨(R u91 Z1580 91),Z7564,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2845,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z6966 u21 21) u85 85),Z931,Z931⟩,⟨(R u37 Z1885 37),Z7768,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3178,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5087 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1202,(R (R Z7168 u52 52) u116 116),Z1202,Z1202⟩,Z2358,Z3372⟩,⟨⟨(R u74 Z592 74),Z5452,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7431,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2574,Z3752⟩,⟨⟨Z783,Z6872,Z783,Z783⟩,⟨Z1628,(R (R Z7591 u21 21) u85 85),Z1628,Z1628⟩,(R u121 Z2932 121),Z4246⟩,⟨⟨(R u91 Z982 91),Z6990,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7851 u52 52) u116 116),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z3203,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4847 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u116 116),Z7056,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u74 Z2162 74),(R Z3260 u123 123)⟩,⟨⟨Z300,(R (R Z5128 u36 36) u78 78),Z300,Z300⟩,⟨(R (R Z1330 u10 10) u25 25),Z7333,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2427,Z3470⟩,⟨⟨Z675,Z5793,Z675,Z675⟩,⟨Z1516,(R (R Z7485 u52 52) u116 116),Z1516,Z1516⟩,(R u101 Z2738 101),Z3866⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z6921,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1653,Z7640,Z1653,Z1653⟩,(R u121 Z2979 121),Z4666⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4874 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1134,Z7093,Z1134,Z1134⟩,(R u44 Z2239 44),Z3280⟩,⟨⟨(R u65 Z450 65),(R Z5172 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z7385,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u40 Z2449 40),Z3575⟩,⟨⟨Z744,Z6768,Z744,Z744⟩,⟨(R Z1552 u78 78),Z7516,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R Z2800 u120 120),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z914,Z6943,Z914,Z914⟩,⟨(R Z1761 u97 97),Z7695,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u121 Z3137 121),(R (R (R Z4760 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5018 u36 36),Z141,Z141⟩,⟨Z1181,Z7126,Z1181,Z1181⟩,Z2329,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z544 91),Z5354,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z7409,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2490 57),Z3663⟩,⟨⟨Z768,(R (R Z6813 u21 21) u85 85),Z768,Z768⟩,⟨(R u91 Z1590 91),(R (R Z7573 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2856 u103 103) u120 120),(R Z4130 u78 78)⟩,⟨⟨Z935,(R (R Z6970 u21 21) u85 85),Z935,Z935⟩,⟨(R u101 Z1893 101),Z7836,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z3184,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5091 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u56 Z1208 56),Z7293,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2378 u78 78),Z3380⟩,⟨⟨(R u74 Z603 74),Z5596,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1500,Z7439,Z1500,Z1500⟩,Z2586,Z3776⟩,⟨⟨Z790,(R (R Z6880 u52 52) u116 116),Z790,Z790⟩,⟨Z1634,(R (R Z7595 u21 21) u85 85),Z1634,Z1634⟩,(R u121 Z2942 121),Z4314⟩,⟨⟨Z1001,Z6999,Z1001,Z1001⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z3207,(R (R Z4807 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22690 ok22690)
