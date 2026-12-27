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
private def s38538 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8781650056275731136526) (lf 155655)) (node (lf 122606218043535) (lf 1135014321366990912) (lf 1153042459476590672) (lf 122606218043535)) (node (lf 8523341855) (lf 999897532962947084) (lf 8523341855) (lf 8523341855)) (node (lf 860261) (lf 78074452492296) (lf 860261) (lf 860261))) (node (node (lf 17985404941) (lf 3244337) (lf 8707854076080038838292) (lf 17985404941)) (node (lf 3825541129) (lf 123157382692916) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 1153002877057654804) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 9127460872) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5838659603) (lf 3342685) (lf 8560081971703559094304) (lf 5838659603)) (node (lf 12953460911) (lf 6862945487022662680606) (lf 12953460911) (lf 12953460911)) (node (lf 134155184283858) (lf 1044931878560006192) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 6936696424625011425292) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 13087703092) (lf 8191345257408394657840) (lf 18143888187405)) (node (lf 16711622809) (lf 1008922878186094676) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 14765416540) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 8117234003248553295886) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 6493974571253223391252) (lf 9463472261)) (node (lf 53330676293661) (lf 95667712540696) (lf 127558247841886) (lf 53330676293661)) (node (lf 35738222010401) (lf 666610818162524174) (lf 35738222010401) (lf 35738222010401)) (node (lf 108203214755541699262988326) (lf 8559955857719852957704) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 783713206178758790) (lf 3178813) (lf 8707583863400931000346) (lf 783713206178758790)) (node (lf 1044936279962468488) (lf 15302459492) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925259) (lf 990890334647713818) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 8781641045777941495816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31338296188937) (lf 3178861) (lf 8781541979780278698016) (lf 31338296188937)) (node (lf 7852171285) (lf 900825489865179176) (lf 7852171285) (lf 7852171285)) (node (lf 1794139) (lf 999902477677985843) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 8781442889593360089100) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230805) (lf 16644595832) (lf 12617121852) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 806225706286743560) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 999920075568562268) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 6936696425724523053070) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355786375) (lf 3162395) (lf 8707655917696434176020) (lf 13355786375)) (node (lf 123708011454617) (lf 11544018974) (lf 9445777921807710224476) (lf 123708011454617)) (node (lf 106115288670369) (lf 990869991333789710) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 6936696422425988169736) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3293509) (lf 8191246166121964421146) (lf 14161207443)) (node (lf 129754989961356) (lf 6641584554839210524696) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449731087) (lf 87966299349024) (lf 7449731087) (lf 7449731087)) (node (lf 17248936169) (lf 639588118269378572) (lf 17248936169) (lf 17248936169))) (node (node (lf 828750302635262088) (lf 3252619) (lf 8707854082677108604960) (lf 828750302635262088)) (node (lf 1515687) (lf 1026919682630516788) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1112516664597741638) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 990868890010124300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615939732) (lf 963877533110681628) (lf 1071965570347958342) (lf 8117414157133615939732)) (node (lf 11658900736126696718364) (lf 12013600776) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332689952801) (lf 1071978769118249054) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808577) (lf 8781442890692871716878) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110511187370117) (lf 3227941) (lf 9445624759837960749076) (lf 110511187370117)) (node (lf 6912598055) (lf 11678351406) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 81371847065620) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 8707655911099364409352) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108525670547) (lf 3293521) (lf 130852219371546) (lf 117108525670547)) (node (lf 131404458745999) (lf 900815593455075356) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 891809487940640816) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 8559955859918876213260) (lf 2023669) (lf 2023669))) (node (node (lf 6862900449933387776138) (lf 3506559) (lf 8117459201921619902512) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 8412670159695316156468) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 122057803939920) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 9445723834631716569100) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614550798358) (lf 125357413204068) (lf 9445732873716808532038) (lf 86441664369572614550798358)) (node (lf 7084401006900703232156) (lf 806241099718197260) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140752589652128) (lf 6936606350433440595976) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249050849) (lf 999877188910710798) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 8781713106670514438158) (lf 1204357)) (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 1153043558988234832) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 1044912087350706188) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 8707502788712033533960) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 918820095354028164) (lf 3375413) (lf 8707863083279293595668) (lf 918820095354028164)) (node (lf 57727649128457) (lf 105565599039546) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679555) (lf 806241100657721370) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 1062924286098538504) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893319) (lf 3375457) (lf 103364830920736) (lf 10268893319)) (node (lf 12953460905) (lf 8265006123018195828766) (lf 12953460905) (lf 12953460905)) (node (lf 134155184283796) (lf 1071955129416925232) (lf 134155184283796) (lf 134155184283796)) (node (lf 8121131061) (lf 8117288045344570212364) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 13087801408) (lf 8560289146082511536176) (lf 51129505521677)) (node (lf 4094124059) (lf 1035953272043389028) (lf 4094124059) (lf 4094124059)) (node (lf 53332690034719) (lf 16577708126) (lf 53332690034719) (lf 53332690034719)) (node (lf 139104664527037) (lf 8781316789903305113614) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3490067) (lf 87970862596116) (lf 1105927)) (node (lf 10625756967207516225564) (lf 13423018008) (lf 129757942218856) (lf 10625756967207516225564)) (node (lf 70922862469153) (lf 846775145766289422) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 5903651732698609958920) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574514024582) (lf 3309885) (lf 8117360110635189665818) (lf 7600842271574514024582)) (node (lf 19999309870) (lf 138552693194836) (lf 19999309870) (lf 19999309870)) (node (lf 15906480269) (lf 1044919782925033498) (lf 15906480269) (lf 15906480269)) (node (lf 17114718443) (lf 8781650052977196253192) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520954929301) (lf 3309933) (lf 999887084515360800) (lf 88520954929301)) (node (lf 846777897163571348) (lf 1035937876733116456) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6241869851) (lf 1071960072789655603) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8560136003903971360780) (lf 974951) (lf 974951))) (node (node (lf 88521223348365) (lf 17047249022) (lf 129754989428796) (lf 88521223348365)) (node (lf 68723839311931) (lf 720650710592782344) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 1062970470351863900) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 8191075022739054264334) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355901063) (lf 3293467) (lf 8117414150532183326740) (lf 13355901063)) (node (lf 1008911880453079196) (lf 138549069316126) (lf 9445777922907221852254) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 1062927584633184270) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257865) (lf 8117288043145546956808) (lf 15638257865) (lf 15638257865))) (node (node (lf 29138736029715) (lf 3227975) (lf 9445624763136495632410) (lf 29138736029715)) (node (lf 7449485359) (lf 774706007795548188) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 10737836064) (lf 16040845519) (lf 16040845519)) (node (lf 15906709681) (lf 8559928838321111941132) (lf 15906709681) (lf 15906709681))) (node (node (lf 50031738740763) (lf 3449251) (lf 8707863089876363362336) (lf 50031738740763)) (node (lf 1466535) (lf 1144019870012129344) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1112519963132674118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 1071933684510752780) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302559) (lf 1116979578335592478) (lf 127556637229126) (lf 1302559)) (node (lf 139100906021037) (lf 999873890375589896) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 1071984262045827123) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 8560136005003482988558) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 900803497552822404) (lf 3457321) (lf 1044916484390387732) (lf 900803497552822404)) (node (lf 15503515811) (lf 1638572) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511622) (lf 9933086740) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 876643) (lf 8117414143935113560072) (lf 876643) (lf 876643))) (node (node (lf 117110136316053) (lf 3539285) (lf 8560289133987883630618) (lf 117110136316053)) (node (lf 1071961176731410574) (lf 900825489059872796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 98418102501424) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 6493947545257412608012) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 10201686040) (lf 8781541988576371720240) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 1135017069743407162) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 127555362160720) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 9445732841830971326476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357615247) (lf 878300895061114926) (lf 9445795924111591833670) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 891811141905858572) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181492323) (lf 8117197971152999383048) (lf 7181492323) (lf 7181492323)) (node (lf 17248821441) (lf 1152999578523009038) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 7305604288900155785236) (lf 1204359)) (node (lf 1318945) (lf 1117015865977405536) (lf 1071986461069115472) (lf 1318945)) (node (lf 12819226783) (lf 1062926485860220940) (lf 12819226783) (lf 12819226783)) (node (lf 134155989721314) (lf 5903624711100845686792) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 1171471) (lf 3408183) (lf 8781713109969049321492) (lf 1171471)) (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 846775146571595802) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 122054918258696) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3309923) (lf 8707709967489032486944) (lf 10671546503)) (node (lf 483379) (lf 109962706878504) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 891816088298897468) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 8781370831999322030092) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569877) (lf 14228676692) (lf 8781695110963702595632) (lf 51131384569877)) (node (lf 8254873627) (lf 9298276029010826690656) (lf 8254873627) (lf 8254873627)) (node (lf 52232909938719) (lf 15838576691) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513900345000124) (lf 693632413309550606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 8781370836397368541204) (lf 4764803079)) (node (lf 106113677910173) (lf 11544002588) (lf 140753327095916) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 78070694699022) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266394278) (lf 693629114774667272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5570207763) (lf 3408193) (lf 8781442897289941483546) (lf 5570207763)) (node (lf 103915728511117) (lf 136354743648356) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1112518860668239898) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 9445777875628221857800) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715631349909) (lf 3285391) (lf 1153009474127659040) (lf 101715631349909)) (node (lf 1098981675319574676) (lf 8412670153098246389800) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6107586587) (lf 108859637760070) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 108861046964236) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682637) (lf 954870333587488792) (lf 8707854098070271393852) (lf 121506840682637)) (node (lf 35738221977629) (lf 846775145363636232) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 1071977669606621276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099733975230) (lf 9445453619753585475598) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188972293469052934) (lf 3490079) (lf 8781496937186935144468) (lf 1188972293469052934)) (node (lf 6778429481) (lf 102265856147496) (lf 8781713156148537688168) (lf 6778429481)) (node (lf 9445602263833815416992) (lf 806229005626982420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241449) (lf 8781370829800298774536) (lf 15638241449) (lf 15638241449))) (node (node (lf 46731190542357) (lf 3244363) (lf 1044919782925271066) (lf 46731190542357)) (node (lf 7449468967) (lf 7822176177757792567324) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580942) (lf 999887084515123232) (lf 184724396580942) (lf 184724396580942)) (node (lf 130857723297968) (lf 5682263784414951669772) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 8781695102167609573408) (lf 10404369013426501156891)) (node (lf 2023615) (lf 138551888281724) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 655411) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 127552744914956) (lf 8255135803) (lf 8255135803))) (node (node (lf 34636831121423) (lf 107213927809064) (lf 8191345269503022563398) (lf 34636831121423)) (node (lf 139101174472885) (lf 1062947927477813256) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 1071986461069115443) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067261) (lf 8117459183229922230286) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 900812294652502148) (lf 3244331) (lf 120956211920916) (lf 900812294652502148)) (node (lf 1384489) (lf 98967723868206) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 999897533499818004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 891787498379329544) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309074) (lf 3473751) (lf 8781713113267584204826) (lf 7822230220957885309074)) (node (lf 167129056133160) (lf 954873082634993692) (lf 167129056133160) (lf 167129056133160)) (node (lf 6241820755) (lf 11812134960) (lf 6241820755) (lf 6241820755)) (node (lf 2023603) (lf 84671790792716) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 10604339230) (lf 1044931877553176624) (lf 33537319477275)) (node (lf 12416622761) (lf 9298113881832055013440) (lf 12416622761) (lf 12416622761)) (node (lf 123709890863261) (lf 129750358917200) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658419804) (lf 8781713105571002810380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 15570108496) (lf 122606352326807)) (node (lf 4362592303) (lf 76973800554508) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 8781280757807751200776) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597579) (lf 3326221) (lf 8559982885914686996500) (lf 1597579)) (node (lf 53328528793625) (lf 1144050654123114616) (lf 127558113624156) (lf 53328528793625)) (node (lf 35738356260913) (lf 1112519959240359948) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029942616135) (lf 666607517010395144) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1216014783430647814) (lf 3522871) (lf 7305631313796454940698) (lf 1216014783430647814)) (node (lf 128105521160329) (lf 138551351017536) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794243) (lf 98416626106394) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 140746616209416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 13745439023113) (lf 3457383) (lf 8117459193125526880288) (lf 13745439023113)) (node (lf 1466531) (lf 8264952085320225423400) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 12617441340) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 8117360102938608271372) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914654638235) (lf 15301959780) (lf 8560181066288524214332) (lf 103914654638235)) (node (lf 855787295844221082) (lf 129754385539180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 15972810803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 8559982882616152113166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 96766955749396) (lf 4764917767)) (node (lf 123708011454623) (lf 13423050780) (lf 8781650099156684619868) (lf 123708011454623)) (node (lf 141300197744801) (lf 12013649934) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 8707556831907562078216) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3178821) (lf 8781496940485470027802) (lf 10134659219)) (node (lf 103365905588364) (lf 139654889193596) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449731143) (lf 1153006175592538138) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 5460875833932270125068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 720660063086346376) (lf 3359091) (lf 129753110380576) (lf 720660063086346376)) (node (lf 417815) (lf 837768498280611892) (lf 417815) (lf 417815)) (node (lf 14832853203) (lf 990900781685899334) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 8707754992490189996044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730837) (lf 878307490923020316) (lf 990900775847329862) (lf 121508719730837)) (node (lf 11658630518499585720348) (lf 74772159815688) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332690051153) (lf 1044957171353976926) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8117360104038119899150) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 145138219417609) (lf 3293473) (lf 8191246162823429537812) (lf 145138219417609)) (node (lf 160535408967720) (lf 125355600674856) (lf 160535408967720) (lf 160535408967720)) (node (lf 21744091220) (lf 846758097833058324) (lf 21744091220) (lf 21744091220)) (node (lf 9150634525732254580904) (lf 96766150443016) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981046451145187346) (lf 3178833) (lf 120956614574106) (lf 10182981046451145187346)) (node (lf 97318524477583) (lf 837764099160358940) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1112518861070893088) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 666609716033650700) (lf 958515) (lf 958515))) (node (node (lf 102815008792731) (lf 3383707) (lf 9445804910420125663264) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 8264979113515059462196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 120952453726259) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 8191345237617185357836) (lf 16980598971) (lf 16980598971))) (node (node (lf 34636696870927) (lf 107214464712756) (lf 9445723866517553774662) (lf 34636696870927)) (node (lf 103915996946589) (lf 806222408020246540) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668572) (lf 5460866824533992112136) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067201) (lf 8781541969884674048014) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1155085) (lf 3408175) (lf 130851816718356) (lf 1155085)) (node (lf 26940786663433) (lf 125356003328046) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325832) (lf 1062947928283119636) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3178845) (lf 792721500716531744) (lf 1237015)) (node (lf 106114751783085) (lf 1135017067730141212) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433429) (lf 999895882286219312) (lf 7852433429) (lf 7852433429)) (node (lf 1859795) (lf 8707556834106585333772) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069845) (lf 1409163) (lf 127555160834096) (lf 51129237069845)) (node (lf 12953526425) (lf 9371954901322555981888) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 135805658841168) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180253) (lf 6936642382528994508814) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 1008911878976176192) (lf 999920069864292432) (lf 87421577519247)) (node (lf 4228341791) (lf 9396215820) (lf 4228341791) (lf 4228341791)) (node (lf 7315693667) (lf 6493893499862860808200) (lf 7315693667) (lf 7315693667)) (node (lf 3318163) (lf 8707854072781503954958) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 17314234374) (lf 3178761) (lf 9445732842930482954254) (lf 17314234374)) (node (lf 122608365592719) (lf 1144019867797536832) (lf 1044957166320730192) (lf 122608365592719)) (node (lf 12953575611) (lf 1112511163147206668) (lf 12953575611) (lf 12953575611)) (node (lf 7852630117) (lf 8117206978352254140424) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3260721) (lf 8781641052375011262484) (lf 95118293049477)) (node (lf 7046897705) (lf 125356405981236) (lf 7046897705) (lf 7046897705)) (node (lf 876635) (lf 1153019920830693396) (lf 876635) (lf 876635)) (node (lf 200119438647396) (lf 990866690986868744) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 5838725143) (lf 3162463) (lf 8707655924293503942688) (lf 5838725143)) (node (lf 106114751766697) (lf 837764099294576670) (lf 106114751766697) (lf 106114751766697)) (node (lf 120960574963860) (lf 1062946276330856496) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389599349) (lf 7305631306099873546252) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 12483387450) (lf 8560280138883256778800) (lf 33537319477269)) (node (lf 1531963) (lf 1026937276695609428) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 16577691740) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653501) (lf 8191020979543525720078) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 6936696429023057936404) (lf 10000343173)) (node (lf 53330676293657) (lf 98966247473176) (lf 129757271130206) (lf 53330676293657)) (node (lf 35738221944865) (lf 806229005224329230) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118569510) (lf 8707529810309797806088) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 927828394254614662) (lf 3195197) (lf 7305703371390492999706) (lf 927828394254614662)) (node (lf 8560118009301034123400) (lf 16913072252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634058124478226382986) (lf 999883785980239898) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 9445723832432693313544) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10330428900450345598996) (lf 3195245) (lf 9445624766435030515744) (lf 10330428900450345598996)) (node (lf 93091568025198314593337364) (lf 8265006128515753967656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376104027) (lf 999902483382517820) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 7305757406889440149516) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386186381) (lf 16912572540) (lf 120958896275516) (lf 103914386186381)) (node (lf 1548349) (lf 666607519627640840) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 1044956066809086003) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 7305631307199385174030) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3195163) (lf 8781442893991406600212) (lf 10134610055)) (node (lf 864779649745649816) (lf 98966650126366) (lf 8781713149551467921500) (lf 864779649745649816)) (node (lf 141300197695649) (lf 999877188910473230) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621353597059760168) (lf 7305631303900850290696) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14161240211) (lf 3342661) (lf 8560181047596826542106) (lf 14161240211)) (node (lf 1062952877965025420) (lf 954857689203769368) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 98417028759584) (lf 14966972615) (lf 14966972615)) (node (lf 16040927409) (lf 78074720927756) (lf 16040927409) (lf 16040927409))) (node (node (lf 1269787) (lf 3375481) (lf 8781641058972081029152) (lf 1269787)) (node (lf 1515671) (lf 864793394579767354) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1062958375723958342) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 999876089399083020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 107213927727134) (lf 1153030364848586822) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 990866690986631176) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329633) (lf 1062977062656868403) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 7305757407988951777294) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110512261111941) (lf 3309861) (lf 9932767252) (lf 110512261111941)) (node (lf 11745435815) (lf 12081004596) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 135799618797588) (lf 56630687948871) (lf 56630687948871)) (node (lf 893035) (lf 8781442887394336833544) (lf 893035) (lf 893035))) (node (node (lf 86321931657349) (lf 3342673) (lf 140747824168986) (lf 86321931657349)) (node (lf 855780697969049742) (lf 900818891990007836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150867) (lf 891811144321777712) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 8707529812508821061644) (lf 2056437) (lf 2056437))) (node (node (lf 8043492070650799079562) (lf 3539327) (lf 8191246178216592326704) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 9298113875234985246772) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 122053777408080) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 8560289126291302236172) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550765582) (lf 126456924831846) (lf 8707908146763358076998) (lf 86441664369572614550765582)) (node (lf 9298023808194401697964) (lf 846753699786547212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1859683) (lf 7305541231908302716936) (lf 1859683) (lf 1859683)) (node (lf 17249050817) (lf 1044913185855504398) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 5903651739295679725588) (lf 1335429)) (node (lf 8191210140627843104910) (lf 1026937276360065108) (lf 1062977062656868432) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1112516660705427468) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 8781289765007005958152) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 918828891447050372) (lf 3391797) (lf 8781650059574266019860) (lf 918828891447050372)) (node (lf 89464347826477860678582280) (lf 13423296570) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794253) (lf 792718204798894106) (lf 1794253) (lf 1794253)) (node (lf 16980484325) (lf 1071931485487497224) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 3408225) (lf 8117414157129253093408) (lf 14429659287)) (node (lf 864788446912544936) (lf 810742502201393192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 1153018270220443696) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8191075021639542636556) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384602653) (lf 1638539) (lf 8707863098672456384560) (lf 51131384602653)) (node (lf 8254890043) (lf 1117018065336205412) (lf 8254890043) (lf 8254890043)) (node (lf 69825498701911) (lf 15570108467) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664395965) (lf 6493947546356924235790) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3522835) (lf 8117288049742616723476) (lf 1006706695)) (node (lf 10625756967207516225560) (lf 125354526933016) (lf 130857453863016) (lf 10625756967207516225560)) (node (lf 96718788228421268288241712) (lf 846754803257671694) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 6493947543058389352456) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3326269) (lf 8191147086930162090010) (lf 1204243)) (node (lf 163834346553390) (lf 125359358771296) (lf 163834346553390) (lf 163834346553390)) (node (lf 129757137707148) (lf 1044933530176258074) (lf 129757137707148) (lf 129757137707148)) (node (lf 16040943791) (lf 9445732839631948070920) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122774184073) (lf 3342701) (lf 1044923081460154400) (lf 84122774184073)) (node (lf 1098981675520925874) (lf 1117002670025932840) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087635) (lf 1071960077420576828) (lf 6376087635) (lf 6376087635)) (node (lf 974935) (lf 8707709956493916209164) (lf 974935) (lf 974935))) (node (node (lf 103914654638229) (lf 878287699444989976) (lf 130854501072956) (lf 103914654638229)) (node (lf 33539064504349) (lf 806232303356608520) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 1062970466325332060) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 8560009904213916385294) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13356032135) (lf 3326235) (lf 8191201126827155750932) (lf 13356032135)) (node (lf 1008911880453079192) (lf 11544100904) (lf 8781713150650979549278) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 1062947927880466446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257833) (lf 8191075019440519381000) (lf 15638257833) (lf 15638257833))) (node (node (lf 46730922074131) (lf 3293511) (lf 10335420442) (lf 46730922074131)) (node (lf 26941189316623) (lf 774711505353768988) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 12013797408) (lf 14966972559) (lf 14966972559)) (node (lf 17248919729) (lf 8707502790911056789516) (lf 17248919729) (lf 17248919729))) (node (node (lf 50031738707987) (lf 3473785) (lf 8781650066171335786528) (lf 50031738707987)) (node (lf 1466519) (lf 123158725492832) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 1153030368271532102) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1152998479011381260) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 1134993976845107230) (lf 129755660517446) (lf 18144022454287)) (node (lf 139100906021021) (lf 999897532694511624) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 1071984266676387944) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 8781496933888400261134) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 900812293645844612) (lf 3522857) (lf 1062930883168305172) (lf 900812293645844612)) (node (lf 11745419399) (lf 14228488276) (lf 11745419399) (lf 11745419399)) (node (lf 7896134315035445444742) (lf 990873288056397844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007723) (lf 8560136001704948105224) (lf 1007723) (lf 1007723))) (node (node (lf 117110136348821) (lf 3359063) (lf 8707863086577828479002) (lf 117110136348821)) (node (lf 1450033) (lf 7896071240443822080028) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 135801497845808) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 6936669403027247153164) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 13087473688) (lf 11811815472) (lf 1286173)) (node (lf 8120639529) (lf 9298167921729048674362) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 135805256138832) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 8707908114877520871436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014166282395) (lf 1026927929101942830) (lf 9445804931310846591046) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 891789700019830796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1594332549051351139) (lf 8190984947447971807240) (lf 1594332549051351139) (lf 1594332549051351139)) (node (lf 9482770506747171569856) (lf 120955809267726) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 693635711844433940) (lf 1597575)) (node (lf 18144022470681) (lf 1144037459983581280) (lf 1153051255569743952) (lf 18144022470681)) (node (lf 17114325167) (lf 1071933684510515212) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156770) (lf 6493920521460625080328) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 25840603750407) (lf 3424567) (lf 9445795896623801139220) (lf 25840603750407)) (node (lf 101716705222793) (lf 13423345728) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794255) (lf 891797393312735258) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 127552476479496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429708439) (lf 3359079) (lf 8781496943784004911136) (lf 14429708439)) (node (lf 417811) (lf 1008900885806055464) (lf 417811) (lf 417811)) (node (lf 122609976631447) (lf 1112497972228702268) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 7305703363693911605260) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569869) (lf 14362894422) (lf 108864268189756) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9372063005305799114848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 15839158380) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513899808129212) (lf 84671925010446) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 9445453623052120358932) (lf 1543626759)) (node (lf 123705863954589) (lf 95667980976156) (lf 140753461313646) (lf 123705863954589)) (node (lf 96718788228420168508112928) (lf 98415820800014) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9076843046387410583718) (lf 84671522357256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3440961) (lf 7305757414586021543962) (lf 1812127763)) (node (lf 130304812916909) (lf 138553766936676) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 1071941381091909658) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 8781713103371979554824) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094446217) (lf 3309935) (lf 120957017227296) (lf 101715094446217)) (node (lf 516153) (lf 9298113868637915480104) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 13289021510) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 8117459182130410602508) (lf 2023639) (lf 2023639))) (node (node (lf 121508719763613) (lf 878288799225069596) (lf 8781641074365243818044) (lf 121508719763613)) (node (lf 68723839311925) (lf 1112492471180820488) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 1071977665580089436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881518900173848766) (lf 7305703364793423233038) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 145137145552902) (lf 3178785) (lf 891794095449096212) (lf 145137145552902)) (node (lf 19596214312) (lf 105564391079976) (lf 9445804952201567518828) (lf 19596214312)) (node (lf 1630403) (lf 693635714461679636) (lf 1630403) (lf 1630403)) (node (lf 16712016073) (lf 9445453616455050592264) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801155093) (lf 3260747) (lf 1062934181703188506) (lf 46732801155093)) (node (lf 7449600047) (lf 8264898035527627112476) (lf 7449600047) (lf 7449600047)) (node (lf 22549241934) (lf 1062937480237834272) (lf 22549241934) (lf 22549241934)) (node (lf 140753462198448) (lf 6493920523659648335884) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10404369013426366930962) (lf 3391869) (lf 9445777888822361391136) (lf 10404369013426366930962)) (node (lf 1368215) (lf 1026943871886327904) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 1466448) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114833147) (lf 129751768203276) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 878297596123529256) (lf 8560280150977884684358) (lf 52229017165839)) (node (lf 106115557073053) (lf 1071931485487259656) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212065) (lf 1071986465699643500) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002337) (lf 8191246159524894654478) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1155211) (lf 3260715) (lf 122055723565076) (lf 1155211)) (node (lf 3288670247) (lf 105564793733166) (lf 3288670247) (lf 3288670247)) (node (lf 128106595147913) (lf 1044916484390150164) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 108860778528776) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 9445795899922336022554) (lf 7822230218758660702340)) (node (lf 167130062790702) (lf 1008916278163537948) (lf 167130062790702) (lf 167130062790702)) (node (lf 5704933397) (lf 16577331248) (lf 5704933397) (lf 5704933397)) (node (lf 2056419) (lf 8117261023746805940236) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 13087522846) (lf 1062946276331094064) (lf 51129505521691)) (node (lf 12416622745) (lf 9298122889031309770816) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 135805524607056) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 9445804899425009385484) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014166282383) (lf 109964250529850) (lf 15838576720) (lf 105014166282383)) (node (lf 4362592287) (lf 135799081926668) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 5460875831733246869512) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 130851414065166) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 8707556838504631844884) (lf 1597587)) (node (lf 53330676293663) (lf 1144050657881211000) (lf 129757136912476) (lf 53330676293663)) (node (lf 35738356260897) (lf 1153019920293822476) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808365639) (lf 81372987424776) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1216014783430770703) (lf 3391803) (lf 720660608143589402) (lf 1216014783430770703)) (node (lf 828759099802173576) (lf 139650862661696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925315) (lf 10335182874) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 8191345235418162102280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619768329) (lf 3506535) (lf 8191246169420499304480) (lf 18143619768329)) (node (lf 1466515) (lf 7084387486198430908456) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 16577429564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 8191147079233580695564) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682651) (lf 15302418532) (lf 8707755018878469062716) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 806221308240166920) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 15973376110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 8707556835206096961550) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 8117360107336654782484) (lf 9597689991)) (node (lf 106113677893785) (lf 116558702215196) (lf 9445732885811436437596) (lf 106113677893785)) (node (lf 106115557171361) (lf 9530433550) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 3195205) (lf 891797393983979546) (lf 10403094675)) (node (lf 129754989985965) (lf 774704908015468568) (lf 129754989985965) (lf 129754989985965)) (node (lf 5302181903) (lf 792721498770374688) (lf 5302181903) (lf 5302181903)) (node (lf 16040960233) (lf 6493893502061884063756) (lf 16040960233) (lf 16040960233))) (node (node (lf 828750302635278484) (lf 3391859) (lf 130852622024736) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 864790096044884020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 990900777659367494) (lf 16846135515) (lf 16846135515)) (node (lf 13872496543863466164280) (lf 8781541968785162420236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121508719730829) (lf 109961632899100) (lf 999907975236288582) (lf 121508719730829)) (node (lf 11658900736126696767540) (lf 98415418146824) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 70925010329693) (lf 1112516666208354398) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 8191147080333092323342) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 92919001325703) (lf 3326241) (lf 8560181044298291658772) (lf 92919001325703)) (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (node (lf 2654292) (lf 846775146168942612) (lf 2654292) (lf 2654292)) (node (lf 1925227) (lf 8117360100739585015816) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645553156114) (lf 3211601) (lf 122056126218266) (lf 10182981059645553156114)) (node (lf 105015240155279) (lf 864785696924631068) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 1071944679626792992) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 81373255860236) (lf 1007667) (lf 1007667))) (node (node (lf 120407194837147) (lf 3408255) (lf 103365904662576) (lf 120407194837147)) (node (lf 1515577) (lf 8265006135112823734324) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 120954265763920) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 8560280119092047478796) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915343) (lf 107215270019136) (lf 8560289158177139441734) (lf 52228882915343)) (node (lf 139100905971885) (lf 806225706555179020) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709958095008) (lf 5682227753418909384712) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050873) (lf 9445624756539425865742) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 17985404941) (lf 3440943) (lf 140747421515796) (lf 17985404941)) (node (lf 3825606697) (lf 102266661453876) (lf 3825606697) (lf 3825606697)) (node (lf 127556839325832) (lf 1112518860265586708) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478821) (lf 8707754990291166740488) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 3195229) (lf 96767761055776) (lf 2080579607)) (node (lf 11879702701) (lf 9298113862040845713436) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879316) (lf 1112511165563125808) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 1597612) (lf 129754184122416) (lf 33537051025421)) (node (lf 16711688377) (lf 9298185939426093072448) (lf 16711688377) (lf 16711688377)) (node (lf 8265136760400524181660) (lf 140746078945331) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719085) (lf 7305577264003856629774) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014032031887) (lf 1008913531800387648) (lf 1044956066809086032) (lf 105014032031887)) (node (lf 8523341883) (lf 990868890009886732) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 6936615357632695353352) (lf 827491) (lf 827491)) (node (lf 3326211) (lf 8781641049076476379150) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1106053) (lf 3211529) (lf 8707908115977032499214) (lf 1106053)) (node (lf 7010483411371519295630) (lf 1144021520621748288) (lf 1062971565098647632) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 1044912086343639052) (lf 12953575599) (lf 12953575599)) (node (lf 893029) (lf 8190993954647226564616) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 3309873) (lf 9445723839029763080212) (lf 112711552966797)) (node (lf 7046766601) (lf 138550545711156) (lf 7046766601) (lf 7046766601)) (node (lf 181426532859982) (lf 720660606197432346) (lf 181426532859982) (lf 181426532859982)) (node (lf 16980484331) (lf 999873890375827464) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268893331) (lf 3277151) (lf 8781442900588476366880) (lf 10268893331)) (node (lf 11879686313) (lf 864785697058848798) (lf 11879686313) (lf 11879686313)) (node (lf 134154714497172) (lf 1062946277069520944) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131109) (lf 720652911562194956) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521685) (lf 13087752250) (lf 8707854091473201627184) (lf 51129505521685)) (node (lf 4228358203) (lf 1026943873765376096) (lf 4228358203) (lf 4228358203)) (node (lf 1826911) (lf 14898937907) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 8559955861018387841038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 7305631310497920057364) (lf 10000375941)) (node (lf 10625612834976808796184) (lf 102264782405656) (lf 130856782774366) (lf 10625612834976808796184)) (node (lf 70922862567473) (lf 1112485874513608718) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 8781316786604770230280) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 927837190347636870) (lf 3244349) (lf 792718202181648410) (lf 927837190347636870)) (node (lf 1044936280432255112) (lf 123159530176596) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15906611405) (lf 999897533902471194) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 8560289124092278980616) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10330428896601853558792) (lf 3244397) (lf 10738073632) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 9298023796645367906344) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 1044938479656304700) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 103363488743436) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 16913031292) (lf 122058407919676) (lf 121506572230797)) (node (lf 35738222026805) (lf 693629112828510216) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 1044956071842349148) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711701987074490430) (lf 720654011073822734) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208351879) (lf 3244315) (lf 7305757411287486660628) (lf 11208351879)) (node (lf 1008894837821505688) (lf 102265185058846) (lf 8707908159957497610334) (lf 1008894837821505688)) (node (lf 141300197630113) (lf 999877190588547086) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 720650712538939400) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 8707755000186771390490) (lf 7748434236364146507923)) (node (lf 1433647) (lf 9298023787849274884120) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 87968916832288) (lf 16040714439) (lf 16040714439)) (node (lf 17248936113) (lf 8117206980551277395980) (lf 17248936113) (lf 17248936113))) (node (node (lf 32437673631771) (lf 3408249) (lf 9445723845626832846880) (lf 32437673631771)) (node (lf 2023609) (lf 109963646435386) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 1112518863621029958) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 1044912086343876620) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 878300893987373086) (lf 120959567364166) (lf 8117414155484147122316)) (node (lf 103916399665325) (lf 990890333439754248) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010313297) (lf 1062977067421630568) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 103363622961166) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 990873288056635412) (lf 110512261243017)) (node (lf 15503532199) (lf 12483657786) (lf 15503532199) (lf 15503532199)) (node (lf 1468220762757849094) (lf 9932529684) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8255299691) (lf 7305757404690416893960) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339658901) (lf 3391829) (lf 8707854079378573721626) (lf 99516339658901)) (node (lf 1071961176731410598) (lf 7084387479601361141788) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 891809491229130800) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 3211649) (lf 8560181059691454447664) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 9298167918430513791028) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 135804584968272) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 8707863078881247084556) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572064459407374) (lf 136352529481848) (lf 8781695123058330501190) (lf 86441664369572064459407374)) (node (lf 9298023808194401697948) (lf 846753703746043916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 630578719991365640) (lf 6913040483) (lf 6913040483)) (node (lf 141304224555201) (lf 1062927584633421838) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 6493947549655459119124) (lf 1597573)) (node (lf 8191210140627843072142) (lf 1144031966183538774) (lf 1071984262045827152) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 1062926485121556492) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 9445372551661757775880) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 918828892453707914) (lf 3473717) (lf 8707908119275567382548) (lf 918828892453707914)) (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925325) (lf 1112485875318915098) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 1152996279988125704) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 3440993) (lf 8191201133424225517600) (lf 10671546515)) (node (lf 1466419) (lf 837764099965665320) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 891816085010481203) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 8560009903114404757516) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 1638595) (lf 8781650074967428808752) (lf 33537050976269)) (node (lf 67624059232283) (lf 1117019164847833190) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332690001951) (lf 15570722920) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104127525053) (lf 6936669404126758780942) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 8560009907512451268628) (lf 1543577607)) (node (lf 10625756967207516209176) (lf 126454038577176) (lf 140753058660456) (lf 10625756967207516209176)) (node (lf 96718788228421268288241696) (lf 891811142040076302) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 6936669400828223897608) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3350935) (lf 8560081968405024210970) (lf 1543675923)) (node (lf 19999309882) (lf 126458870415456) (lf 19999309882) (lf 19999309882)) (node (lf 1695823) (lf 1112516661644951578) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 8707908112678497615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929289) (lf 3162479) (lf 1062937480238071840) (lf 88520954929289)) (node (lf 9002857885867424759956) (lf 1135017068535447592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255168603) (lf 108857020432435) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 8781496932788888633356) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682645) (lf 107213927677976) (lf 140750105870396) (lf 121506840682645)) (node (lf 68723570860085) (lf 792708304630841352) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 1112518865097424988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106334) (lf 8707583856803861233678) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3408159) (lf 8560136008302017871892) (lf 1122313)) (node (lf 1008911880453062808) (lf 95668786282536) (lf 9445795937305731367006) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 1071955127135223822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712016101) (lf 8560009900915381501960) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801122323) (lf 3162443) (lf 990876586591518746) (lf 46732801122323)) (node (lf 61027123601455) (lf 7084306414808068325404) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040714383) (lf 16577200160) (lf 16040714383) (lf 16040714383)) (node (lf 17248886961) (lf 8781289767206029213708) (lf 17248886961) (lf 17248886961))) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 9445732852826087604256) (lf 10404224882845128286226)) (node (lf 1564839) (lf 125357748748388) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 1153030364848906310) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833435) (lf 120955675049996) (lf 8523833435) (lf 8523833435))) (node (node (lf 52229017165851) (lf 1144001176099864606) (lf 130855172161606) (lf 52229017165851)) (node (lf 106115557138605) (lf 1044933528968298504) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450695200) (lf 1112519965414375528) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14167680482238421270592) (lf 891790796914212878) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 7379454317793297612932) (lf 3162411) (lf 1071938082557263892) (lf 7379454317793297612932)) (node (lf 15503581351) (lf 15033794656) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 990890334245060628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 3408215) (lf 8781650062872800903194) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 8486367050803601473564) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 11811577904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 10470121500) (lf 990888681219424304) (lf 18143888236565)) (node (lf 8120639513) (lf 1008916280579457088) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 129749620490291) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 8781695091172493295628) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326811) (lf 109964250480692) (lf 14764703824) (lf 122606352326811)) (node (lf 1564735) (lf 76971183071244) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8559919828922833928200) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 122055320911886) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 84672327663636) (lf 1204363)) (node (lf 35736342749213) (lf 1144037463741677664) (lf 1153052355081388112) (lf 35736342749213)) (node (lf 17114325151) (lf 1071955127001006092) (lf 17114325151) (lf 17114325151)) (node (lf 134156258181349) (lf 6936642379230459625480) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 1215997190170861574) (lf 3473719) (lf 6493974574551758274586) (lf 1215997190170861574)) (node (lf 128105521225897) (lf 123158187999296) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925327) (lf 891811142845382682) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 891800692518862880) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1135001675372658728) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 12616958003) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 792710505600253964) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223397525) (lf 15033524320) (lf 8117459208518689669180) (lf 88521223397525)) (node (lf 105016045559963) (lf 9372081019704308629600) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 15838666860) (lf 69825364418591) (lf 69825364418591)) (node (lf 9335178535360133824700) (lf 8117261024846317568014) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 7305703368091958116372) (lf 2617368583)) (node (lf 106113677910169) (lf 102265050841116) (lf 8560289170271767347292) (lf 106113677910169)) (node (lf 106115691421857) (lf 135799216144398) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 8117261021547782684680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570256915) (lf 3522881) (lf 103364428267546) (lf 5570256915)) (node (lf 130304007577741) (lf 138553901154406) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 1071955127940530202) (lf 5436465167) (lf 5436465167)) (node (lf 131407411994799) (lf 9445795890026731372552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 3342703) (lf 122056528871456) (lf 101715631349897)) (node (lf 516147) (lf 9298167911833444024360) (lf 516147) (lf 516147)) (node (lf 104576584825608357357961242) (lf 13288529990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 107213927710748) (lf 8707908141265799938108) (lf 103914386137229)) (node (lf 68723839311901) (lf 891811141637423112) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 1153042459476590643) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 792711605111881742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 145138219294726) (lf 3211553) (lf 108861583835156) (lf 145138219294726)) (node (lf 19596607528) (lf 13423149096) (lf 19596607528) (lf 19596607528)) (node (lf 1728707) (lf 792714901700608020) (lf 1728707) (lf 1728707)) (node (lf 16712016041) (lf 7305703361494888349704) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801187861) (lf 3293515) (lf 1071941381092147226) (lf 46732801187861)) (node (lf 7449468943) (lf 9297915703657241051164) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 1062947929088426016) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753462165680) (lf 6936642381429482881036) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10404369013426501148690) (lf 3416479) (lf 8781713116566119088160) (lf 10404369013426501148690)) (node (lf 2023591) (lf 954873083842953262) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 974928) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 130851279847436) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030448159) (lf 109964250382376) (lf 8707854103567829532742) (lf 52231030448159)) (node (lf 139101174472877) (lf 1071955126732570632) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 1112519965682810988) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 8560181040999756775438) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1171595) (lf 3309867) (lf 127553281785876) (lf 1171595)) (node (lf 2751782921) (lf 13423198254) (lf 2751782921) (lf 2751782921)) (node (lf 15570903238) (lf 1044933529773604884) (lf 15570903238) (lf 15570903238)) (node (lf 16846282987) (lf 8117459179931387346952) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957683957892) (lf 3539287) (lf 9445804907121590779930) (lf 7822230220957683957892)) (node (lf 167130062790696) (lf 1026930676673052700) (lf 167130062790696) (lf 167130062790696)) (node (lf 7852499029) (lf 990888681219186736) (lf 7852499029) (lf 7852499029)) (node (lf 2056403) (lf 8191048000041778364428) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 11275427880) (lf 120958090969136) (lf 15944730714125)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 130849266335795) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768221) (lf 5682263785514463297550) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326799) (lf 1144021520219095098) (lf 15972810832) (lf 122606352326799)) (node (lf 8523358271) (lf 9395658764) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 5682236760618164142088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260675) (lf 140747018862606) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 8781343814799604269076) (lf 1597603)) (node (lf 35736342732825) (lf 86871619387416) (lf 130856648556636) (lf 35736342732825)) (node (lf 70922862583857) (lf 666610813599121422) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029808136231) (lf 8117233999950018412552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9961593105864873598982) (lf 3440955) (lf 87971265249306) (lf 9961593105864873598982)) (node (lf 1044936280432255142) (lf 14228717652) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925339) (lf 12013748250) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8560280116893024223240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619751945) (lf 3539303) (lf 8560181050895361425440) (lf 18143619751945)) (node (lf 1482805) (lf 900822191330246696) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 990895278289027123) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 8560081960708442816524) (lf 16980549845) (lf 16980549845))) (node (node (lf 86322065875085) (lf 15436636262) (lf 8781541995173441486908) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 806222407751811080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 15972884590) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 69826438225983) (lf 8781343811501069385742) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 8191147083631627206676) (lf 10134560903)) (node (lf 123705863938201) (lf 125354795368476) (lf 8707908158857985982556) (lf 123705863938201)) (node (lf 106115557105825) (lf 990869989521514510) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498665) (lf 9445426594857286320136) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3227973) (lf 108861986488346) (lf 14161191059)) (node (lf 129754184654988) (lf 6641530511643681980440) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 846764694902824992) (lf 7449862223) (lf 7449862223)) (node (lf 17248936173) (lf 6936615359831718608908) (lf 17248936173) (lf 17248936173))) (node (node (lf 828746454143238280) (lf 3506547) (lf 8191345248612301635616) (lf 828746454143238280)) (node (lf 1515699) (lf 109963243782196) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 999907980940656710) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 9445624755439914237964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6936696433977169445004) (lf 109964250284060) (lf 1044943972181082182) (lf 6936696433977169445004)) (node (lf 11658900736126696767516) (lf 135798813491208) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332690051105) (lf 1062971569863491678) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 8560081961807954444302) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110512261111943) (lf 3178789) (lf 8707754996888236507156) (lf 110512261111943)) (node (lf 3154452519) (lf 136350717116456) (lf 3154452519) (lf 3154452519)) (node (lf 2654308) (lf 891811142442729492) (lf 2654308) (lf 2654308)) (node (lf 7449976939) (lf 8191147077034557440008) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645553180693) (lf 3244369) (lf 127553684439066) (lf 10182981059645553180693)) (node (lf 131403519221903) (lf 954857689472204828) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 846773490995847216) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 8117234002149041668108) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 3441023) (lf 891809488611885104) (lf 120407194820755)) (node (lf 4362543157) (lf 1026930678283665460) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 135804450734160) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 8707854071681992327180) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 116561320181844) (lf 8707863110767084290118) (lf 52228882882575)) (node (lf 139100905971869) (lf 806229005090111500) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 5903588682303826657288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224751841) (lf 9530114062) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2195469) (lf 3178801) (lf 8191345242015231868948) (lf 2195469)) (node (lf 3288670217) (lf 105565196386356) (lf 3288670217) (lf 3288670217)) (node (lf 15570903176) (lf 1071938082557026324) (lf 15570903176) (lf 15570903176)) (node (lf 200118431989860) (lf 8781541966586139164680) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 5838675991) (lf 3277149) (lf 8117360113933724549152) (lf 5838675991)) (node (lf 106114751783081) (lf 9372062967922403770396) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 1044931877552939056) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 9445426597056309575692) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 13087653934) (lf 130853695766576) (lf 51129237069837)) (node (lf 12416524441) (lf 9298194946625347829824) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344028) (lf 140746079264848) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 666610815545278478) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076303) (lf 1116998270033264704) (lf 1062970465587003472) (lf 122606218076303)) (node (lf 4228243487) (lf 990890333708189708) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 7305550239107557474312) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 8560289127390813863950) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1138821) (lf 3227913) (lf 9445777878926756741134) (lf 1138821)) (node (lf 8191075032088930599054) (lf 125357748936804) (lf 1071978764487606352) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 1044933529236733964) (lf 12953575583) (lf 12953575583)) (node (lf 958565) (lf 8559928836122088685576) (lf 958565) (lf 958565))) (node (node (lf 774704907278172292) (lf 3326257) (lf 8560289130689348747284) (lf 774704907278172292)) (node (lf 31339370061833) (lf 139650057355316) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695949) (lf 792718200235491354) (lf 1695949) (lf 1695949)) (node (lf 15906726061) (lf 1044909887320621064) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671562903) (lf 3318163) (lf 7305757417884556427296) (lf 10671562903)) (node (lf 12953460909) (lf 7084387480700872769566) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 1071953475719815216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131093) (lf 87970325725196) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 12886040640) (lf 8781641067768174051376) (lf 33537319477261)) (node (lf 67624193466427) (lf 1135030264822464608) (lf 67624193466427) (lf 67624193466427)) (node (lf 69825498701915) (lf 14899634270) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664527069) (lf 8707529813608332689422) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 81373256810629) (lf 3391763) (lf 720657309608706068) (lf 81373256810629)) (node (lf 10625756950164884652056) (lf 105563317338136) (lf 140752387571806) (lf 10625756950164884652056)) (node (lf 70922862567457) (lf 846754799298174990) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 9445399573259522048008) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927837191354310794) (lf 3277117) (lf 96767358402586) (lf 927837191354310794)) (node (lf 19998916654) (lf 125358553464916) (lf 19998916654) (lf 19998916654)) (node (lf 14832738445) (lf 999883787658313754) (lf 14832738445) (lf 14832738445)) (node (lf 16040943847) (lf 8707863076682223829000) (lf 16040943847) (lf 16040943847))) (node (node (lf 10330428900450345598984) (lf 3260781) (lf 990879885126402080) (lf 10330428900450345598984)) (node (lf 134702859493557) (lf 1026930677478359080) (lf 134702859493557) (lf 134702859493557)) (node (lf 8255152219) (lf 1062952878165819452) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8117414146134136815628) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730843) (lf 17046790270) (lf 127555966140476) (lf 121508719730843)) (node (lf 35738222026781) (lf 806229004821676040) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 1062970465587003443) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 87970459942926) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355835527) (lf 3277083) (lf 103364025614356) (lf 13355835527)) (node (lf 8265006124671624773784) (lf 13423067166) (lf 8781695136252470034526) (lf 8265006124671624773784)) (node (lf 7121298999747529801888) (lf 1044933529370951694) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016103) (lf 87970057289736) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 3211591) (lf 8781541976481743814682) (lf 1220629)) (node (lf 3288719375) (lf 9371954879332323426328) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 135800424103968) (lf 13893165199) (lf 13893165199)) (node (lf 17248919785) (lf 8190993956846249820172) (lf 17248919785) (lf 17248919785))) (node (node (lf 50031738724379) (lf 3424633) (lf 8560289137286418513952) (lf 50031738724379)) (node (lf 1564851) (lf 1135012670757371968) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1071965574978715718) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 1062926485121794060) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615890572) (lf 954870333990141982) (lf 122059079008326) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 990866692798906376) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555735073) (lf 1112518865902731368) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 8117414147233648443406) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 756688309476966532) (lf 3424553) (lf 999880487445594132) (lf 756688309476966532)) (node (lf 11745419427) (lf 12886310976) (lf 11745419427) (lf 11745419427)) (node (lf 1468229558850871302) (lf 12013699092) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 909419) (lf 103363220307976) (lf 909419) (lf 909419))) (node (node (lf 117108525703317) (lf 3490133) (lf 8781641055673546145818) (lf 117108525703317)) (node (lf 1071953480082833550) (lf 900822190524940316) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 96762392371248) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 5903651734897633214476) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 3309953) (lf 8707755012281399296048) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 8265006138411358617658) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 127550328799283) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 8781650055176219508748) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615255) (lf 139651064365182) (lf 8781713137456840015942) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 891789696731340812) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181475939) (lf 76974940848136) (lf 7181475939) (lf 7181475939)) (node (lf 17249018049) (lf 1071934784022380558) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 6936669407425293664276) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1117015862219309152) (lf 1153049056546455632) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1062947927746248716) (lf 17114325179) (lf 17114325179)) (node (lf 129757943210210) (lf 5682263782215928414216) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 8781695095570539806740) (lf 7527046286980775231620)) (node (lf 128104984289447) (lf 125356808634426) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679499) (lf 846761396367941658) (lf 1679499) (lf 1679499)) (node (lf 16980484269) (lf 120955406614536) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 3514795) (lf 8560136014899087638560) (lf 14429642899)) (node (lf 434227) (lf 864785697729937448) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 891816092325429308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 8707583855704349605900) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237020685) (lf 14228217940) (lf 8707908134668730171440) (lf 51129237020685)) (node (lf 4228341787) (lf 9298185950421209350228) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 15570231400) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 7305604285601620901902) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 8707583860102396117012) (lf 2617319431)) (node (lf 88521357631641) (lf 139648178307096) (lf 130857722298476) (lf 88521357631641)) (node (lf 96718788228421268288176160) (lf 1112497969141694478) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266394310) (lf 7305604282303086018568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 3375425) (lf 8707655920994969059354) (lf 1812111379)) (node (lf 163834346553390) (lf 136354475212896) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465223) (lf 1062947928685772826) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 8781695088973470040072) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954912905) (lf 3211631) (lf 1071944679627030560) (lf 88520954912905)) (node (lf 1098979476296319124) (lf 8265096200508301541416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087579) (lf 108863664291910) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 891789697402585100) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638221) (lf 878300893584719896) (lf 8560280145480326545468) (lf 103914654638221)) (node (lf 68723570860061) (lf 806241099449761800) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 1071977664975962163) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106302) (lf 8781370833098833657870) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 22541666164743) (lf 3440927) (lf 8707709960891962720276) (lf 22541666164743)) (node (lf 124256760676515) (lf 98967321215016) (lf 9445804944504986124382) (lf 124256760676515)) (node (lf 9445602264933327044768) (lf 693635709898276884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15638241481) (lf 8707583853505326350344) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004497941) (lf 3195211) (lf 999883785980477466) (lf 29139004497941)) (node (lf 61026184060943) (lf 900812294920142876) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580942) (lf 990879885126164512) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753462198504) (lf 9445372553860781031436) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 8707908125872637149216) (lf 10404368998033204142098)) (node (lf 1564823) (lf 126457260376166) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 1153057307581481030) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523833403) (lf 122055186694156) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 1144021518340046878) (lf 140750776959046) (lf 18144022421519)) (node (lf 106115557138589) (lf 1112516660436992008) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450596896) (lf 1153049059969204328) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14167680482238152835136) (lf 108861181181966) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 900812294652502150) (lf 3195179) (lf 1153002877057892372) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 15302230116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 990873289868673044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726115) (lf 8781496930589865377800) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822122132367603810436) (lf 3424599) (lf 8707908122574102265882) (lf 7822122132367603810436)) (node (lf 1369129474381430824) (lf 9298023790048298139676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 12013928496) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 693631313797922828) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 13087506460) (lf 999895880608383024) (lf 18143888236557)) (node (lf 12953526453) (lf 8412670166292385923136) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 129754385449040) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 9445777877827245113356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357582479) (lf 954870335466537012) (lf 14898937936) (lf 88521357582479)) (node (lf 4362592315) (lf 98415686582284) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 8707493781512778776584) (lf 15772475619) (lf 15772475619)) (node (lf 3195139) (lf 127552879132686) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 8117261028144852451348) (lf 1335435)) (node (lf 35736342749209) (lf 1035953271707844708) (lf 122060555403356) (lf 35736342749209)) (node (lf 1581121) (lf 1071933685114978316) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455))) (node (node (lf 1216014782356905990) (lf 3506487) (lf 6936696432321592819738) (lf 1216014782356905990)) (node (lf 128104984289417) (lf 125357211287616) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695883) (lf 84667764465690) (lf 1695883) (lf 1695883)) (node (lf 69826438324327) (lf 130851011411976) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1253401) (lf 3424615) (lf 108862389141536) (lf 1253401)) (node (lf 1532083) (lf 6862972514117985091624) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 12617932860) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 96766418878476) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223397517) (lf 15033983072) (lf 8191246184813662093372) (lf 88521223397517)) (node (lf 138001394393243) (lf 98416626425882) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 16577822828) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872510601273245884) (lf 8191048001141289992206) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 792714903646765076) (lf 4764852231)) (node (lf 123705863954585) (lf 105563585773596) (lf 8707863122861712195676) (lf 123705863954585)) (node (lf 106115691323553) (lf 9529876494) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 8559982879317617229832) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 8117414153830718210074) (lf 82814444134824463330082835)) (node (lf 130304812884109) (lf 139654620758136) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 1112519960179884058) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 9445804897225986129928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 127554087092256) (lf 6789122479188201341064)) (node (lf 417831) (lf 1008901985586118702) (lf 417831) (lf 417831)) (node (lf 14967087323) (lf 990900775847247923) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 8560181039900245147660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572181645) (lf 878300893853155356) (lf 13288210502) (lf 121506572181645)) (node (lf 68723570810909) (lf 1112497968739041288) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1153042462899437660) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 96766553096206) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972293469052934) (lf 3277089) (lf 8117459186528457113620) (lf 1188972293469052934)) (node (lf 19596607540) (lf 123156577386536) (lf 19596607540) (lf 19596607540)) (node (lf 1859779) (lf 806241100255068180) (lf 1859779) (lf 1859779)) (node (lf 15638012073) (lf 792708306576998408) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182836931263069331474) (lf 3342667) (lf 1153006175592775706) (lf 10182836931263069331474)) (node (lf 91277957943850287122137102) (lf 810742501396086812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 22549364817) (lf 1062937480976498720) (lf 22549364817) (lf 22549364817)) (node (lf 140753327947952) (lf 7305577262904345001996) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 87421711769747) (lf 3359103) (lf 9445795903220870905888) (lf 87421711769747)) (node (lf 2023575) (lf 900822192135553076) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 2023504) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 140746884644876) (lf 16980599003) (lf 16980599003))) (node (node (lf 17044242358287) (lf 107214062059566) (lf 8781641079862801956934) (lf 17044242358287)) (node (lf 139101174472861) (lf 1071931486091722760) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 1153052358504087662) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067233) (lf 8707754993589701623822) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1269899) (lf 3326251) (lf 129752305074196) (lf 1269899)) (node (lf 7046766631) (lf 116559910174766) (lf 7046766631) (lf 7046766631)) (node (lf 13490503816) (lf 1112516661242298388) (lf 13490503816) (lf 13490503816)) (node (lf 1126030764565946594) (lf 8191246156226359771144) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7305703374689027883040) (lf 7822230220957885309060)) (node (lf 97318524526761) (lf 1117002669220626460) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241820693) (lf 999895880608145456) (lf 6241820693) (lf 6241820693)) (node (lf 2056371) (lf 8559982881516640485388) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 13087604776) (lf 122057602613296) (lf 33537051025429)) (node (lf 12953526441) (lf 9298167925027583557696) (lf 12953526441) (lf 12953526441)) (node (lf 139103053652125) (lf 130849870561360) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224768189) (lf 6493920524759159963662) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365609119) (lf 109964250579008) (lf 17180917840) (lf 122608365609119)) (node (lf 4228341807) (lf 12013633548) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 5903597689503081414664) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8560280120191559106574) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 9445426601454356086804) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 11543969816) (lf 140752253354076) (lf 53328528777241)) (node (lf 35738222010417) (lf 806225706689396750) (lf 35738222010417) (lf 35738222010417)) (node (lf 108203214782563847118798886) (lf 8191020976244990836744) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198828687) (lf 3506491) (lf 8117288053041151606810) (lf 113811198828687)) (node (lf 1044931881915957384) (lf 15034024032) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1794187) (lf 990876586591281178) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 8707854069482969071624) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 31337759285257) (lf 3309929) (lf 8707755003485306273824) (lf 31337759285257)) (node (lf 4094074901) (lf 8412553059507934543912) (lf 4094074901) (lf 4094074901)) (node (lf 9076798001593970114710) (lf 990895284127760444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8707655913298387664908) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186389) (lf 16644137080) (lf 9445624781828193304636) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 666607515064238088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195679) (lf 17181335680) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747998) (lf 6493974567954688507918) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 8560081965106489327636) (lf 11208302727)) (node (lf 123708011454621) (lf 138548935098396) (lf 8781695135152958406748) (lf 123708011454621)) (node (lf 141300197728417) (lf 990890333842407438) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500754985) (lf 6493974564656153624584) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403111059) (lf 3260741) (lf 8117459189826991996954) (lf 10403111059)) (node (lf 1062952877965025420) (lf 7822122132363240767512) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 846775146974248992) (lf 6375989263) (lf 6375989263)) (node (lf 16040960177) (lf 7305550241306580729868) (lf 16040960177) (lf 16040960177))) (node (node (lf 828750302635278472) (lf 3539315) (lf 8560280130087163756576) (lf 828750302635278472)) (node (lf 1564857) (lf 1008905284121002036) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1044943977214443590) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 9395896332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 954870333855924252) (lf 1062958370958999622) (lf 8117288054694580748428)) (node (lf 11658900734477227950108) (lf 9127223304) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 70925010329681) (lf 1112518865231642718) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 8707655914397899292686) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 92919001325701) (lf 3195173) (lf 8781541973183208931348) (lf 92919001325701)) (node (lf 6912548903) (lf 138549740404776) (lf 6912548903) (lf 6912548903)) (node (lf 21744091220) (lf 81369229582356) (lf 21744091220) (lf 21744091220)) (node (lf 7315742819) (lf 8560081958509419560968) (lf 7315742819) (lf 7315742819))) (node (node (lf 86321931657363) (lf 3260753) (lf 129752707727386) (lf 86321931657363)) (node (lf 131403384938639) (lf 1008900885000749084) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 846775148047990832) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 8191020978444014092300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 3473791) (lf 108863462883376) (lf 120409073901723)) (node (lf 3825639449) (lf 1135017069340753972) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 122052099571763) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 8781641047976964751372) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 123158389948512) (lf 8781650087062056714310) (lf 52231030431759)) (node (lf 139100905906333) (lf 1112477078286237708) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668512) (lf 6493884492663606050824) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224751809) (lf 990869989521752078) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 17985404941) (lf 3211569) (lf 8560280123490093989908) (lf 17985404941)) (node (lf 7046832169) (lf 13423247412) (lf 7046832169) (lf 7046832169)) (node (lf 745551) (lf 1071955127537877012) (lf 745551) (lf 745551)) (node (lf 200119438647402) (lf 9445624753240890982408) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 2080563219) (lf 3293533) (lf 8191147090228696973344) (lf 2080563219)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206549) (lf 1044933531652653104) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056518695862450) (lf 6493974566855176880140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 12080734260) (lf 140749300564016) (lf 51131384569883)) (node (lf 16711622825) (lf 9298276011418640646208) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811278492) (lf 14764703795) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719037) (lf 81373390077966) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592731) (lf 1116999922857476160) (lf 1071977664975962192) (lf 122608365592731)) (node (lf 8523341871) (lf 990868891822161932) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 639585919246123016) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 8707863079980758712334) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c07283a31306267c4c7897f06ce1c1c92b88b1064510560038211082a4c3c4d187d304224c642f0532187024a42969c5b126791f2603b8075080e044c1024415882a261a215c4090fb2113a003c42b132a1f249698007268225a2003d33d25a61f242158211000e4c8299ec21100ee01d4103933ca683084410c8971259e101c22383d312f1001e1bc800701ce04ea969c42b0ece006624f848f12da15fc9a140078032005c003800f092e042c9695321885626543b3849f091e15e44c7855522e91f262158211132a261c3e484152642088c11092cf12d225b40839341027510ae215934580ee01d47db81cb214d10ae2158970a68701dc03993431dd24ce60c490a887270c440a28392a65f0c441c9442b88564cbc3f48986a65f084421588af130d4b3e03b807512b70d0c19f8204915f01dc03a932e88570844215917f0f7a22bc98789a6915f4ce44b8442b8f6e4ce4967821100ee01cc03a8971261e081c2c289a70e4e1d1c4ad83f50f4625a44ab821d06ca25644b688af03860e8c215495b934e1d1c3938077042201d4103858500e6041c102833f07da103409d898326821e8c18883a912da256c4aa889b07264d0e0b781731e314d0603b8075020e08141f682070b0a269c99987270e8e1e8c457933f92b2255a99cd2cf082e084403b807303920fcc99c87b7263e08540e181bf0746031c07280e712fe263c1ae8711064622c42155339a59e08442f052cfa6724cfc2e8917f263e1ef43e389a7133e1cbc1c092cf0e7e1954326871912ea2664128897ea67f4ce499ec971267701dc03a933b2156072c7dd533b80ee01d40e681d31f154ce6108807700ea4c3c10385d122fe1ef44d353378a5e076c0a75335815e053a999c07700ea041c072820512fe1034203898324ae261a45dc95111754cc696f845ca65f101c227834304094cb60a7932ba4de203a992d32500f54ca6089932789c61472992c45b2647206445688c28b53240c4a788d8882b084403b8019002e001c007849700ea4c8410385a9082a08149698995044625a2990c9710436265298fc971042e25a298ec26305c60cfc14e531b88220b8a98cc573042b25b410a897084cb192c1325317930e267c3e089a684cb099431942fd880a0bf2983d30706450bf613182fd05c50dfe396837f0e26195439e49fd86ee1024184844893f327e44fe4a0f81d215ea475d31111d5280e19d8a0f109d27e64fc8a02a62b064c826531383223bca191c30f0645085610a898691cb2554472531192b2250a434c36b0e4a21a2987c07700ea1694103530d862e1d7c1d04a138d1e1e4a501ca030f96284a459c8b31292251a198c315066127e63df87c113f124de3a9878e90d30a2c39d8869126e252a985c68f057d4c260b7900ea60f222c4a2420b882a0812103c207069e082a824d00f02fa412245ac71f0f211ffe3ff88b4a60b23c448cc937123124e641c81229003200449c86de916322c4445c95511154c0e3af87b0911f2004447833a90cf22cc4a4886692272564489530182464a0619d92811071402e0c4900aa5ff1bdc1ac483d86d20a2c0938869126e20f2390c721065d20fe0be816f20551ff63fe883ea5fb0c5c397875f0dfd4bee18a832a865f0c5419752f99226256441c52f78cc619fa97ac95911d50ba63a987ae85cf0b9c1a682e8a5e706b412652f188b60364977c8bf25db24c441952eb89c614123cbc53d02c50ca618a83288f271e5c3718792a5d30c5c3ac839ea59b0c5c1cc46158e3a1e52307c72d2599114639882690be218c20a0c60f0dca185209cc141068604e2226c451067e1132973c0bb02c54b960d492e380e6009404452e1827e07dc1ac491f9182190c3fcc7f9123d4b7e49292dd928222f296dc34d08914b562538025036e022250cc37b0e8521ee16b833b10f6283e4a4889288db114c23649fd9432283c3e189fc8a134b541a787b28a07140c3738508a5b31b8c37a8500a5af042c09f52d58e5e146c37a87ac854b099431a429f853e0d0415252d3820e04142d6849f003d4b460748504a59f0e043a152cd87021d02965c07501494b2613685ed0c614b1e03e82f1258b20444a8887ea58701d405180a500d601a4089841106fa498295fd2bf2583253c43652bf901e22e422d84ef010205ac2c052bd8bfa117295dc1930ede01fc2b092b9902a4ade49888fca56b072c959c0370976025a958c60508b94abe3fc8874a55b19b425152ab825e03b2954c45d0fe71fcc45e52a788ba095c952c8c110c7241c43152a38f0e1bfa950d26b05514a7e4a8886ea53b0b3c04c529b813249ae935886ea533150c251529784fa4a560188054a527199c16482a8a5231c4c39f528f84fe4a363008254a5170a5c035528986fa0a72943c50f0dbe23b4942c9551275218612a88610fe71fcc409807c918b253c46252838cc619f2444c33b11124a064ac888ea4ff0474113527d90da253c407527b806e026293cc09924ef12041545275901e49ce4a7881aa4e304b41ac526f929e2102936c84324d7254440e526985aa0aa2933c929120e205a932c94110c1498e2ff867c81c7136428740df81be038c00f52618e6209941ac525f899a02a292ec3f3043610c235bc72f0d6e496e1368636852b042c28d428f852a0a3c1ac5259809211c292bc35d074a10aa92ac5e50c3d) (ReplayFast.packedGroup 6 0x47549bb88ff10fe23ee4a888faa6d7108c4938931114e23f41de88ff071242fa6a6c623039211fc9b79353223224840bf934a9107188c0fe8d4d03922ad4240847f26d619fc9b790c5084605c49bb887f1106254449888431146215c0a783c1044a02ac057831d022e41740db802501d94dde17a82890d82478a9b5c4a70f4e12b429b85d10b562484491894f12a221fc5db88410e6614dc10081c908fe4d4c1c4815502a202bc0b590250af6476e27e851c9a9b4dac4a8887f1a9a2edc88f4d4da6d6254443f933b1e062ede21193a2956b12cc8e64623896a188c7e748ff88fe4eb2311c4b3270612c4256848100ea188c8cb919f2336467468993770cfe4e4c4939195126223f447f91070baa2ad247fc4b1232e11fc2e3856102d605cc0c290b326fa4112311c07509664e0c25884ad11fe4e143118e771cfa2edc73f85d50f4e2ad62d885af0a7e028c021851c8c4723fc03a84b3096212b4311939523be4dd4491895110fe029c16282f105121b048ed4623896612c49c1939b00ea0bac256848123d647a46a687930cfe248c0538951058a1b5c35786b310fe18e455a8ab905e60bc412f862307ea1e9448b894912b94e5625988ff00ea12b42ea93950146029c0228043058a4e9c3d385b1276316bc29f93af8e6614729d3c48108fe35248f38d47087219fc12582491242248c492811702d606a40cb894f12a2250482f90c7108221fc41880af01ae0bcc1d28152a72b01d425984ad26d64e544a887a7100a16c42a193a71e72431403e8817120e21d49d4d3a1015200a436080550512478a9d3c4810cfe4cec4928941117a1b0495e8f36a73712b49c8939527364e4c8ee933b1e694e6e8f4933b1e794e568f3933b1e754e4603a9373000a028a47fc4b509664e0c25884ad090211fc9cd8079270223fc9c88e7b273219fc9d38e7491ff4b4c88b84232706120423f939511fe19fc493893111fa4ea49d691d8a753120421188ff0cfe4ebc9d448ffa3aa171c47f53af884611fc491892712a224c443f88fd05ea0a2436091d3275b171c9c553ab9246254446d84d691ff23fc8ea53a98966120423f91e723ae19fc9d3c5c70316249c95b8560a72b445c2599383239e12b42118481272a1e9c8f393a58cfe248c4a8887f274709f417a53a189020b149cfc38905554e7629b85b0a73701d4256939708464dac4a8887f26f54e6673b8e7d1cfe4e4e29b87a727254e5e25884b3095a1204891911b22424d543d39119272b14dc9c9c5d10b614e467d18f032702390a9c1c4b527063f3a9c7c4b51f9d4e3638e878ea70301cc9c0538b831615829c1d38300e612048e5867f1246254443f84ad014e0b14179842523254e2603b938781761e5a9c2c07527014e0e8e5933b1e614e0601d80a2a6ff061c03f48ff896a3f5c03a919b0962477447f816b02fe0644862905d26fb02ec2a1816291ff12d47eb8075095a11fc2b088ff120e22149bdc2f3058a029a9bcc57315314dde8cf87a723394dd6240867f23b94dce253807526e306c4044536f890219fc88f536d8d521b4a9b5c8111246120433f807d1e714da626b936785ea4d964e688e0a677120499d53638e661cbc2da53618916121c9afc7330e5e16aa9aec3490df618c29adc601050a247e48f845ca6b301ec4078811129e25444208805029e000402a5357836609329aad11f26663c0a9a9c1f503fa42629a8c931108d280e2e3921c81ff05440a980ff1406078a9a7c07f269b203c9a5c94f269321049a3c38902a14d163d385b08eef1ddc3bf86fea6870b8c35c534184fe4b1a99ec81700f54cee98b807ca6671dbc0c993218cfe110e933807e887310e42218358a63f1224247931986360c6400f5317a4ce19fa988c27d04a54c3e90b85c722694c0e25a8feca5a712c48e352cf89664892948c289258d27e63b3867e939b241c44249cb83ea16b24e4c8e31202134423f855e802b005400484a9011d269e14c813300d9268e0c0807a933f01ac034837d0275263e0f781f306b1261e12f92548d63171c26b45b3920e24a22d7c5b3092616ba354c6b10d52128a4c1c10f0a3525fe397840f26051ec639787b092e30f243ac878e86570c5c1e2832a92db0c54072837306590e6618b839892d31804953496380a6206e40d894f1005235e77f817d21f922c61a1833f041d22be2e9857e900f235c24247e59176236a3eec07d0fa713443e4c819115a238a1ccc40d07311cfe396873e8e8701f44098055092f250440342158e5a0dec3298742803313bc2bc4007800e268c00c821504220f5c24b844c80334d1410a821100321f2424bc7d3042a08443ea84972679006600c87d3800e268c9a2821504221f943e4c8af12e1125e24f84970b621f242d54215800e08544d14415a622255a1f6c9511245085620a8211042a4b3c3ee87d3042201dc03a849f040e125c2d58113040a10341f68585259e26544c389a71306088411187270e9e25b44b487a30276258c3ff93328fa71edc3e989f88fbb001c4d1821504224b3c20a87dd0fc245fa3eec7b7262e1f4e3969290842b105410a898722fe001c24f84970fa64cec2da89a70f821ccc98f899f2642268a3e9c9cd13961f044e4872d26424c7a10ac415093e125c9698987263e1edc003821100ee01cc99e8971042a268c2e883f3037e070c1e587dd018e)) (q (ReplayFast.packedGroup 6 0x26e427f84fd264f39c42514833a66a21044a7887d10a60bd41128271022e04744198e7ea5cf14dc2e887a70af216ac863c733264d39c633a86730dfd353629b84a723d6448486385d1084605c42bf81b720be4cd4420894f10fa214c17a822504e2045c08e8e7d106700ec01080669013188c3b3848f10121dac8e548098a6e01cc17584ad10124e4c2269123084620cc0b581710306432497390609067129c03984ad106606940b189b90022128c35580a8906701cc25690c9272a029a404c4ad096612c49c093990a6e129c03991eb22421744211857f0af205ac0db81a509de417c863811d015e03644188833128224c4440880905e60b14054802900a5123e31184ad0902123c7389361096a12cc2588d4d267a4dd403a936b27924e5c0fa936f270a150c9e3807d102e2044483895110ea20149de9333275243129dec075095a42fc9d080a900521b049e991d2a72f12049e5536f83ea4f3a9b5c76b0eda47529b0d1bf0ede46e26a6c623091e39c4256847f096a3534211818726fe205c4078811120e253c4a888851082215417982c5267a4b4c9aa81c903fa34b42e39347217d4d5603a80a6a67b3f5c3b78fd09ce33ce43b78f329a9b12049aa91189a5b108c114448f8c4635342478e711a59465e9d983891f4721cc9a881509ce31d9c23f85370ba615fc2bc816b035a066c2778fa31e5e414c73890ba9f4714dc25684b509663e8c7eb8ebf1fb23e3c7bd876b00fe3f6c40793cf129e07249de4fa3896611fc7d1876b1e7241748628e7180fe02bc4078813129e250442088311ce13e8e25681f50a6e11fc9cb807f101e204c4a78941108220c48cb939320c23e8c864519788fe417c8638fa3815e39c60a983ad01b5123e311848f1a5b46ec96991bf1e5e1dac8e184811f4601f2247cd4d0c46120499e91bf1e5e1dac8e1848f1f9a130403e8fa32381123e69785d326c2161424784ad012207d49c280a3014e39c40228043058a01f421c8817101e204c1248907129e25040b58885108220c46988d2d0916123c108854b0ece11fc17982f1083e0ea420c83b304f203fc85d819b0afa465c0b184ef0156036a99ec5d30916123c25684b509664cf47eb91e703ea029c35985b0a67b12cc25a848b0c4612b4240876b26d63afc7ec8fdb279e07b47c7817b26794dae311876b0966174c9b0848b091e12b40fa80a3014e16c42d6939700220114021841326d605ac0bd818d048a058c9b79010a72f3cf49e78f3aa6d712049cb53499fb6174488ed3930f4e15e499485aa9a9b188c2408d4d096a13048df8f2f222a47043b5937f23863e8e40b89071252498c36091bc9a9b12046a692d3237e3cbc88a936b26fd35362408d4d1f4646fc9cb8f2e9f47353417584ad08fe12cc88e8fd7223e3ce48f3842300fe4f7440781c903fa253c9a490c49a9b35347d181871d7d4476311876b0966120488e8ebf1fb23f6c99ec07f102e241c49492630d823f5288ec6230ed612cc17584ad0902447421193db27ba07240fe933d26a54f769c9844d057e299a9edc4811e764e5e03f936b902e241c49493538c0a19f288ec4b3272e44849a981c926d644728ddd3d9238212f48dd53d9896612c48ef511d8902448c93186c122394f5e05780d6926f14dc9c989370b614f560d6857aa33f06c48cf53d3851201529e8c11701dd4f3e2ea9344a79b1eac2d853cba3ba4ccc8e853c989023cf48f4933323b14f1e2408de31cf64ccc73a53c58eb20e6a9e1c4570dfd4f06010808890df254443782a8a77f045c02853bd90824cd29d5c197275602229ddd3b3275a19fa9dcc87f1147254445153b786f2111a9dac5bb0ac14ece240939ea75b4b0449053ab8916058a99ac47f26694e3e0978068a67b24a49b58907267a3bb29bac48123ce3cec99991d6a6df04c41ac86fd0a39467e15d808c8c47188c8db519d858a0aa28cdc03b2595465e85d9053270e46e284cc4ef0ac53c0e1c483bc9daf07f49c34d4d80ea35340fe936f213205ec7814d4d82d63534781936f0306150c9738ed69a9b05ac0c3819302f6063488c9099270e4092689c931114d216645688188c474e3c31181c9096221640fa81e9232e4dd48608921129e210468988ff1e69344e03a847f071205440bf817723a24b5482c48598c4607242588859232e466c88381fd040242cc240867f124e24c447e892312a2236c42a8921129e210468984b3233a12c48cb84ad26763c8c6a6817302da46548228883233e476e2e584d69a9b344c259919d0962465c256847f029e02bc8228d4d232a220c8cf85cb085208a2441c7a71105353623f85c70ac1220e29b84a7036e17442bd91db0b5521669698623039212040fe8d4d1106445c42c8171218a432433f85cb27552166211848110b24314864867f0b96249c11488579262215a42cc48108fe21649a5d34b0cfd216621191e90b9608a442c939b920e22149d14d4d8c4607240fe8d4d08464eb40b8939aa75b01d42568481218a38bc33f803b124602944a882c5274f21fc179539b884601d4256848126d619fc73d803b014a4e5616293a105e64e0e4369377929e21f29b7c18702e23bb29b5c47f26974d2c4904d4d8c4612b49b78e4326a6248401d894f10da4e8496548ff82f6110a441c62303fa2ad44418d4d11fe05c40c590be91ff108c240936b0cfe) (q (ReplayFast.packedGroup 6 0x211c2e884af095a3b5c21185711e8e061c354937e8ae312bc2db88470ba23b5c211853705d612b42408571039207f49a6876b0cfe248c4948951120e215440b937f1a5a05c4777457180ea11349aa857102d6061c0b881831dde4e1c76c457180ea1b4c15f89db15b61aac2b884a2908f12ec25b84af095a3d0c7f09129030e108c88e86a9902e20444838951110a215417982290ad30b140e493548887123c25d84b7095e0bac2408443089a4c5c03984a70ad23f847f28fa51fd214dc211876b0cfe249c49888a70d5205ac0b881830afe15ec7c88f7d0e3a02ec3c7875902cd1aa625b84af09763f8429b84b91fce30cc61a84a700e612b41de83830712211c7c84569a62e129c03982eb089a12dc25784ad09021aa4904920522521dac212867f1242248c493894f12a224c4420887f114e4f4c0e4856902d605c40c193c7219e419c29e8025017615ec04781670e3a25c22b4c4b7097212bc90384ad08fe0ef41e0831d1ac214f48679335029e419c0558025036e03d42b48aee9ac30e0c6b28d61094e01cc1c490cf108f069457789b902ce15ec25180c30e3a39c2354d317095e1aa48968423095e12e49088537095a11fc42381c903fa434c0b892f10ece0e241de815124de2282978c171095e129c256857f0af206dc277906b266a02bc42492f1120e3a2443a93a12335211e2d886b327951aa629b931700e60bac22684af095a12043548423108e19fc491892712a224c442a887f114e4dec0e481fd27924b549ee53c9895e4f229edc4b9095e435499a906ca793108c253807305d612b436993db036e2bbc4dc857b09461c7433a878e908f129c25784ad0ece1dac2bf857902d606dc0d284ef20de435c05792f11d1a4e048cd81c9058a4cd442393b3126221ca354c537262e12e425784ad090244c4897876b084a19fc4918925124e25444a0893110fe22f445386a903fa426c2538f0302d615ec9dec4ef08b51aa625380730a6e16c417982c50152004c3545317897612bc24093c9277a3b047f28fa51fd21dac98b937ea79312dc2578481241248143b5931722394ef625784ad0a6e3b5c21192e7274f3d1c9bf8817120e221417982c526aa07240fe88ff21a54b9e21184af09024b9c0e481fd269a1dac33f8927125224c448388a7102e4dfc77781711e054d367a588ff21ad4b9e21184b9095e12b424093550b620b14973876b0cfe248c4a893a6a5cf1acc90a4ed780ea120489691311e0a1dac33f8929120e205c03f816b02f6063484d8ed7204d110e24784b9097612dc25784ad088635cc9028fe5242244b49c98423039207f410090d302e223fc7a384a711064b9c8358767266a21044a788a11e0523fe0b8847f269a4dfa221c48f097212ec25b84af095a1204221867f1242249c4a789311082229c47f8073094e4ef461a8c331fc23f9c7d285370f4e4e4c21185ab0392044c4418f7d03064cd41de8f91070606940b3857f0036030c3be9326a77b4f249de53d388464dee039937aa793120433f89271262229c491895110fe2154490894f108212e425784ad0a6e4f249e987a7272616ac0e481fd04021ccc44193dba7ba108c25682f3058a466c9ed53dd82e2060c80953db877a08941c49013023a38c29e9c423095a0bcc17a82c5233609f474553cb80e6029a9e4c4b9095e12b4663912f272607240fe82012136220c8138177266923fe24084430cfe24a44838817091e12ec257911d11fe3b049bf8fa4a23b12dc2578f4326fe44a247fc48f0902110c33f8929120e205c88e8921129e210425784ad08fe4e4c0e481fd11fe4dfc7778171268d4dde23f937f1dde05c499a814f0782089476c80ab063a045c07848ff9e0a23fc84d511d897212bc897937f1e91110e24784b9097612dc25784ad0ece110c253911d08861d9c247937727794f1e0b581710afe14f48675377894e12e425784ad0a6e4b9c2bf8579225e05ac0db81a5084641b486a80af09de12e4257937725e23a2a9bbc4ad2702466c0e482c5266a0bcc9bb8840a5e30474978511d986a3f847f385372239110e221848ea77b12dc25791ee888712e425d84af277a3b047f38fa5030e110c3608fe2a77b12dc25791ef097212bc24093bd1e921b049988f44a77b12e425784ad277a4e4c0e481fd0d8212bc240847f00fa205c4078907129e24a44209263225643440c39346a77b12b423f912f0846061c9bf8817101e241c4a7888510820bcc1629355039207f49a390d4a75317f4954539b820e267a9ccc8fb11b54e5e491895111b54e5616282f2a5cf4e4c10092e6891f123c8c953759242253c43682a8a6d72014417c951105d4cc693185fd2661110e240844324c54ca63999328a6c3036c9a4c94110614cf60578152a5a721048cfc94f117123be4a488eea193098c172506180fe4e6c40b4d4f862e0e6a247c48f236d20262538073233d188e420894f10a5123e311848f23961dbc8e2448f891e01cc17584a7233e2022457c537115d202640492d29a9b00ec010806a90b708b44718833915a216a404c48f094e12cc25a86230ece12b429b88091fae30bc7ec876b26912026259848f0c461d9c23f8809039207f410088330ed6447c86285cb02e234b442a895110864d1a419c537094e01cc17584ad1a9a4b9c22691231a96353c864842302e220cc83081b70b02) (ReplayFast.packedGroup 6 0x1fc2a1880f1022434c4a789510712210440280ff04f24a52418c48f095e120433f8925128222f499d8f4b0d824af47a24819895e20c43b78f47242601fc40886c112a220649054831895e3d04900807f10221b044a891fb103320142b846a9884a12dc25784ad0d523a149c98e8c8d53106420f8425082e12dc25786a91e864814904933b0bae01fc3b383a9101e2044409894f12a22504420880510622064867819b0a7a15f43cb824709de02ac05d811701b2419a40cc4af096e358c6af8031042212ec23f80ff02a609e40578051108e419a354c0310832107c2128211097612dc25784ad08fe174c29b939324263d2c6be8d7b267601fc3b383a91032203c40888ad129e25444618841100a116c02a84ef04f215f407f819b21ad110e03a84b9096e12bc24092111e92481c0fa933323fe110c0b5817b031a1aa2221c481095e12e49088f49095a12dc90381f5270a3a2c03e8817120e204c4a0883110222544402880f129e2104442933b266647fc03a93a3096e12e425792070ba600c46ba8d77042212ec23f8417083e0ea420c83b3088603fc0a98279015e01448368847822e06b41234443a1aa066c3cb82470d5202ac08b80d681f3123c07c84428ae30a2494a4443895e46821cdc93b0dbd03e624784bb096e12bc256848108fe110c07c839b23f248147f091290ede062c211867f1246249c4a8893110aa21fc45388fd0782158c18e84ef0ae2072442388ff1252419a423c4b7095e12ec4848fe08ae3108c9c093a31d090e6e247839b095e47ca231c481058a0bcc43f929f05550e6e07c8443091e12ec257848108fe0e6c21184630392211c7ef876f031619fc491892712a224c442a88a711fa0f041de8563063a13bc2b888ff1efa24a6069822491ff00940ce80bb01e915c625d84af0ae1211e23184af03fa211c0b8818b2199211e23181fd039212bc240884711fe19fc491892712a224c443f88a7121124361c48e309213108c25784ad05e60bd4162919b04fa3c0c71848ff884611fc3b5876f2402433438081511082253c43e88ff0d8247ea47fc4ad05e60bd4162828923363a0a423c423097212bc240847f23fe43543b7867f1242248c493894f12a224c44208855114e23f49ed814f0782158c01280ab063a13bc07981170449118e2118073097212ec25784ad090211fc42384631fbe3f9c3b7867f124e24c445388fd077a15842db85c91fd21e9c2d885430ae1211e0b581710306062c3d2d0cd26fa4192231c42300e612e425784810f4a150c42384630cfe248c4938951126221fc45383bd070605a4008939524bd211e21184ad090247fc3b7867f1246249c4a8893110fe229c17983bd058a0e0c054801102d11e962569381084612e4257848108fe1e94211848123fe43543b7867f124e24c44538f028f4b118c33f8923124e2544498887f114e23f41de87010ac217243d2838921ad1e9621183891c620bd4144879f8d824342380c3892199118e3b784af23d90e6e221848f097612bc240847f224e3e943b7867f1242248c493894f12a224c44208805114e23f41cd81c903fa426c0bf93468737123c25784bb1f4a110c89380f900e612b4231839b077a0e0c1c4909b0a8605a42e7c0110145118e0b5817f0322426c9be90268737123c25784b9225e109489887a70832107c6628443224e03e425b84ad08fe158c2b084ef0b6e16c42a185410736173c4868909129225644a389570f4a2bfc3ed879515fa1c0439c439b895e426c20c841f095a12ec7d293811c8a00c46608cc5096e11fc0e0802507120efc07f8153063a09e405593bf01e503e6221848f096e12bc24080f903cb47e47a19333240903e6221848f097612bc24080f91d823f7c9998fe481f3123c257844308c6108c25693a7091e12bc221846312e2108c240847f01f207240fe81c303ca1dbc33f89211246249c494894f12a224c4483884110aa229c47e881721324dda0f2cf4111fe433207cc48f095e12e422184bb08c6211c03a8971084612dc17584ad26aa0b8415f896501f211343c98b470ed61dbc90040f98f6e1e9c07c87e915b503e60e181c70286150c05d93630b6a05a418b839b0dea1d1428e80f90686111c5828b4908021c9c3cf81e512c22146487885092cb0bac25784b908c6211c2569355057e0b844b8842312ca070c2a1934525cd25c60c3818b1e81259656d8ac915be111c10c83791575211e24091ff26663d22231c481225a449c9998f048887110c42385df091e12bc8f9848f097612bc2318fdc8ae30e247c84463891e110c2b8884712e216dc257846302e225940fe90ca92cb060c0b8816b084614dc039848f095e12b424093630d561dac33f892312a225943e687990b6a26e49ee8797018602fc28e49b9894e01cc17580250576023a355d06f270e435a354d0d5270e41b2231c48f088615c442382eb089a25c42118537094e01cc25784ad0da61aa42d186ab13722bac25184630d4e2bb2355c4a700e612bc256857323ee1dac5008b730946118c3538b7c8d53108c29b82eb089a129c03993630d5226e4251936d0d5619d42da80a90086147437384e30f1e1602354c4230d5247da4b8c4af2249211e2478443096e12bc2e891ee8ae316dc25d84af05d6211c2e8844d0ae23b047f28fa51fd2061c2118a370d531dac9bc45718b6e)))) (q (q (ReplayFast.packedGroup 6 0x212a41bc8ad106d20964568824912f254444b47ef92a21fba42fc95110bd14d64878534816f243c05b48f3921e23ca473c90f11cd0e6e4aa839a8feb25543fa48f792aa254a44dc955113517ae48385ea91ab241c4b348a9920e22a23f8c9410fe123264a088c89127253c44947ed929e1fb2469c94f125923464a789028dbf24fc36f48cf927a1b7a2f5c9110bd514d647b8534890b234c24248cd91a2121244bc8cf0909225646a848491272334242433b912e0cea448c895067520ae449833a9053224419d40b7905202da413c82b016d1fd641380b680071fd400147ef8fde000a3fdc7fb00051fde3fb80028fe31fc400147ed8fda000a5a4c1970112122c0b147e7897649ea10ac7e7042909963988264930713a44c142e98e5e0ba24fec7d913f91e5e03b879694331cb450c4b478e624b22152c7310549059603b816482c301dc0b0416780ee059a0b4c07702d111c62298470814301d40504b0580ea497a054c07501512bfe22992588f5b1cbc3d643a1862e0e821cfc317073d1ed639787b48f5f1cbc3d7416380ee058a276c45509d90236039808c811f01cc047408780e6021a3a0c72d0e811cf6396873c8f671cbc3d940c586360312196c315065918ce398863295fb1cc492d46378e6218da317c7310c5d18c639886308c6b1cc431a446f88a611ba235c45308d517d622b85f4849f0c6412740a380ea028a045c073011502260398088852b1ccc14a45198e66146228fc7330a3d146e399851a814b133405246f18de24d721bfc7db06fd2bbe03992d4926313bc2bd490592622412576c175015e4cb40404aeb9176201256fc4c5094514e629d8538903301d440c4ac9890e124c2bd4a3785b20d62499c907126528163cd86a29397132c29b85d3139525c609789709403181495449ff900a20740298097022e072412249fb807a00fc1ac497192e203ba4edc073094e4dc24dcc4c90a6e174c2d649718022019a4b2c45d25be19f24b0c073094e06c49e0480d915a20324acc4d312af236c038c81100f501be037800500e1251e3b7856092770cec36f9285112124a623f9196814b01d402282df0149249e1b880ec8a7314e437f4923a37612dc25c9206922f0a641ac4909a55e212247ec31f01b5226619d88b71131210e4a88842917b22f40bf818b213522f689381712199173e03a854303fa173a453c8a71e023bac0b98f26914f229c0b78189216d229e885817d212d221e402881192a22042442c455094521d621491ac90db01dc9be484793f628143df89fe908323f449888be906313dc7bf45cf8b9e058a40cc1e9270d20263b7867e8f4b467c436479fa58a0bca380c03b0a3b008c033439d862e10341ce448f891e061c0b8818b1de5123e247819302fe3b9a247cf0902f6427a231c1a50409110e18b839c883f1bfc73884570945079642080d9129e20b207cc42305e5029e24784af2342123c25d84af1fba03e424784b7095e0bac0f2841f014e07d40f490cf101205fc8fc441f81f2079424784b7095e0bac240847f014e07240fa81e9240a433c40491f90ede4d2a053c0f903ca01d424784b9096e12bc256848127224e1405180a70022001416293ab0886107c28e84631d124eec718441f890248148fc841f219d118e24784af01f2079425c84430e02118a28ec79f23fa1db428e4463891e12bc03a81e501f212b4051800500224eac05382c527221204179887f12a2248c231879f0cfd118e231838921a51e7e3b5876f0f3e4802380c07503ca03e425680a3000a00449d580a705c2123c25784250e0214723cfc0750146010c2ea87a727624dba380d2cd058a0bac24087010f3e19fa28ec0750146010c6b992130baa1e9c9b785af0a7e14723cfc4251242248c4a7895110da21fc178828927661e7c86b470187520aec53246a99292245a221c075095a028c00280112756029c1629391090248448ff90d5083f1dbc9dd41e581f2123c25b84af03ca07240fa81e9219e3d0c0bd847f269d079624780f9088601d425b84af095a4e140f2816b0d52107c6f2817b031a38c49c38e188d531aa48fc81931e851aa60b586a91e8205fc0c88eef26fa3b62354c16b02f606340c987a4883f107c0b580750d523d0c0bd818d219e4e1c83346a980ea206425693930e021aa240cc16b1e8e05ec0c690d3270e41aa380c4810ed64e92355c8ad110d1aa60b58f4b02f60634355441f876a109425686a9083e1c0499d819323f91c067a08f4b02fe4dbc2a18eee8d533d0c99d9204883f12b49c98f4b2676484a0f2c4ad01f24e1424784af088612dc24081e51bca3a14744841f26663a0a20fc4ad270a12049c98e8d0ed64c820f2c1e5091e12bc07c84b7083e1aa48fc8f43240a1dbc99d46a9891e079425786a9091e03e40f2841f088612049d284af095a12043b5876f1e82480403f936f102e150c483870110ea0ab220fc4af088612dc20f8f43240a4cec03f876b102e4824483888505ea0a243609202883f12bc22184ad2726107c354d0611e8d107e24093a5095e1dac7a5807f10222544402929683cb12b407c9385091e12bc221807509021aa40f28de51d064ccc74441e5891e03e403a8443095e12b49c286a9096e12040f2848f01f201d422184af095a4e143548419083e109410884bb096e11fc40c88311ada35c47a3921326de) (q (ReplayFast.packedGroup 6 0x533e45d845aa99b2094403486d83fa21b286bd0d71129532e43d845ca9934f240a95469858a51a2a63c7670d25110e3ac8442a98b198c964487ba54a09521fbc3f710f5530e25c9414a98328dca5fc201014552f6331867d0b662252a5dc60508bd52de3318892a7a3116c9e880528a4b149c292846500a603f4a5b54b98c5a1ae29e8c4ef27a152de22d845d08ca119c27a85e5250d52d63318896a9674e04208919a8407132c1019380a64f131499354b1859e026aa57c663055152b60b3944102c52526263804108da2524235529d89824a72a55c4a7034a0222a54c4f727d221049df54a786c21cdaa52c2d50fcd528e1a982e4a94307240a7549f8f4a1172a37d46f0f2d527645f88c325da2034a4dd49701b152662bf857b0e3a1d5437f54978002014aa4ac0af28c9524e57593e8a92310340b3529ba53649a2a47c4cb03fa4e02a46c2b5011551ae0fe854301464d54251801105b651ac0b4548ba56e1212a27c02b28762014401884324e6513a9cdd39b00d152260e58ee6a6f30e0c0b345f1806e072c3f7937884d309a42f8824ea90f1814a245483807628dc4a99482a90b0d64a41c1330e01245e1488916a4c7198c93154818a5e51fe25e8892946f028c51b92caa8fb151ca3dc40b1a9d508627e9420a8f308041018358946f104451b547789d24eba9dfc5bd277d51d616292caa8e70684a38c0bb02cd51be0fd946d8946059ca35c7611a9d144e28984eca8d3072405454678a2213b2a32c1cd0a5e053aa31c18127fe50eaa30c6670551418625c9060a8bf059c0fd89068a6314c4299945d89f6516e47388cea8b3136428784fb11ca23b247ac89911ea143c07185250abd515e3118226a8ab048444c88f4a8a749ac04d543788a650daa28c04b06b1512e25f944aa89f072c99a8096a89b02bc06c544b83a6025a93ac09724ea01eaa24c65d0cf9511e252878709fe1602a22c66d253301dc94c54438b02059ca20c40d120d50fe1429294a87b00ac0295323a64601eaa1dc11d00a525562628954a4f30b1c93c5439804202221c8d2af0fed0e3e1c783911275032612980c90fe150de3368adea86b12a4a19c2b50119503638c940ca863508c3f3542f897e076c04d542d81da1c8c077439d8eb20e72a15c1f509964e12a14c4cd014a263c9c254278bae15fa781c4cd1e05509630092a8a6474c8c22e5423a7f62072a10c6710cde1bfaa0fc0ed01de1c8c97d541d83da058aa0dc0af02ea4cda934c66724d103de07b8252a5471294251857f0ce24a8aa0cc5390dfe19c425154178cce224aa0ac667112d504e31886f90a35504625c93aaa81f497c40d8050a7f312fc9fc540d86ea1cfa07bc31d01e303dc00480f0a8170a149d8940995d60152a03c1e9015150162a286fe910b1e1c3bc8539110a1bfa92cc1e924b1500e13e8742a803102c48353ff910e01ea9fec18f09ee4c929fdc81100f94fe60ed8096a7ef49cc9f053f5a55e20d29f9c4cd27014fc627b80d8a5ab072496a53ef8d4224bc9f6d29f25254fae4a98066a7d313dc22d53e78fda1d7a9f2d2c10ebf203c040440f881e1d7c3da53e38bda18c29f0c2c70fcd4f7e2608d7b85aa35ea9eec91911214f6e93e82a8a7b3263c051935500860b6c1ac53d38146010c1ac53cf89c6146a9e6c6c90c214f2e97680daa4bf130492f53c9a6a212129e3c031278b1fec461845aa78314a40a953bf8a46157a938c13524e14eee28b8114a7671fc4422814ca75718049d553b18c0211729d5c45d0c3222e44628466a74f231440153a58c0a4dd434044e589ca03129d1c7fb11854e8695782a8a72b1e9c2d55393815e05e40a753878c0a02bc3318485100e23349a8886525ba053c12b80d508bd4df63b1839ca6f70434088801ea6f3207404b537783d6059c9b8cd4f120e1bd49b7c6e30a0a160204ed2a101394db613882f0a6bb1da4341534f802201a29a6d06f11714a662649298a697010400f53478ed219fa9a2c66326670b1c154532d8cc61fec403531795d61172978c37325f54b9e2669390a5c3121c04452d5858a0282968c60512c94b2693d82a8a58723e42af528585ce28ca93dc877100d497e015929ca4b70e6c48a5259832a3e9292bc2db1a9d4956263804723770b14054519f8a5205428cbc18f0101358e0ca8d62927b150c49e511d89ee117a86bc9330d414266415895ca0df14a444950618c32119a7d2c0bb02c51476097851c9e070b749654f018a5e2bb2773c02b012d04a6094813106b13b5e262846a9d1b0b746bec4cd26a935ee01580989acb131c02380a89ac702ec0774d618cc60b1c1554d5f8ebe103c6a74c35859e1f9a4d3c1db266e261e000809692cf197416786a292ab189c2364953851a0a4c1ac4951898e011c0514937899224da441c4c91105253e08392e0929300ec9614941895e134a49fc023134d24f626493ce925b13249e649238e52261a41fc175107d244639192d08a131cbc284490f8e524952310c7290c41187e394861e8a1f1cac28740e38e56038a39cc7250e711cde39287368e771c9439d47a38e4e1e8a3d0c7270f410fbe1f792569033065440c4907862e4f12481c8b71245173e26585ce916f12bc9ec48ad89924e4a413c8b7104d21ae45b886a9057252441547fb915a1fea455c8ad115521de456887690cb22b4432484b915a) (ReplayFast.packedGroup 6 0x50e20f3c0bf03ce058ab0ec3710651586e0d78086ac33062c6965617833e21b2b0ac0b9025603cab09c2c70131578633395e0ac23132c051560f8fa6465ab06c4c711c2236449988d10b36165c0e4850b015211c416286170d4908ce1198950ac1716e425884d4ab470b54ad15609887e10f436a421f895e087ab03c4b327d21f9436e560584be17943105603899a011c315846ca9b7236c46c88dd1176231424b94db08b9580625984d4aacf12ecab355ff8cc64cc24aec95d0f4557f6ac792bcabf7198c1c488952bf34abcaac55f7a562230495785b30c0a198c95395590d020c741c1876707d157d625482b7011957ce21182f4aaf714a40b9814e928f062c2de8523128d15a693792c102a215a4153525b8bca17f4330925b121d559e4629273006e559c04b850b2af5502e015940aabe3129424e86850b0157be0188466926305ac49855ed8226146a276c5430a22030c27655eb84fa0162af4c1f512a153ae29b85d129d50fde1fb82ac96570d7c59555e78206038aaf2c3610e7151460249450aa530694a9455e383fa05a2af0c79b0d3d16ae29b84c30b55577e01584b5101e204c93984970132025c02a805301f60ff412e83692601577601584b52a2f545c02955db8b7e488aaecc03100a5575e017888eabab12bcaab55d38712437a27dc4d909f5574642b88df09a1573e20382090686112aae6c7d300f52b7e2298ade957b0c7c55e55cb805612d44b1c9631dcd57260b7807aab8f53cc02c55c5808e131c23555c382164ebaae0d2c1054d56fe2e084d0ab7b12ecab355bb896a1342adcc1db1dcd56de0c6807aab6b1e1c3be9230ab67129c0d8808cab6306e407855af8e0e1ce2ad6c6010c0a4012a69c4a70376023a59dd3af29a6146a56dc72506da03ec415447b80ca195c23d4ad995b22cec56b83a515b52cee56c83a707562cea5a1c51b08e12b6656c8b3907622d0aad5c1b307cd56a62c69458ab2b4c5c02940e981d25652082c109020a007aad3c7e509a1569625a8098ab4712d40158963013156860d987850af9269e9379273097e269aacfd35111bd5676408959b91b6134a952d265108909669528258ab3309fc13e8e20ab2f18ac23855958e460cbaac9c10d003d10c63028f6a87e30fc4176825d08612da625a809a876f0edc1d58b68ab2312d4269558f8fca134aac6c4d30fca1162ac5d55509a5529e38494a6ab131fcc22d5587896a3eca47ec0af11f956160158054ab073ef49d48ebaab0349b499b557f901e01f2abec65d0966224a2cec1c90a161672abdc1c90b5955e60108068a573063c8cb92b90abd55dea7d88db11764fa2abac5230962225aab9c81310224b7446d845b09a213bc2db857caae312d47734583806e119a2bec57d0916160aab7c41105c9513e0b6944e822304440838068a51301a40358263251151ae0fe946b0026028aab6c021291955ae0dd82b1011955a60cd8796aacf00dc23253938a524e4aab2c4cd2709158e4208562915722ac480556390962402155c389100e21dc155556182621104126555f88b65576420855e93f704bc0118437087a1104a0f89fb01724faaaadc4a925c54dde9bb8162864b04cc19280ecaab3198c156467b8cf61582aabc03108c9075e29488db11b2237445d889724e6125c22d865f0cc2025c029805509ea13c41cd81d703b20da412e8828aaab1f9422d555382fa01ea970c02125c2466a218c3630861554626692caaa23148ca88548d89525232aa7c4cd2335219e357826d0c611d5e2a1816488630a2c4338430824f03ec10c81268eab1d543ab84a28f430ffc3d042e185c207cc9aa554d85920aaaaa5c52311292556239804112a9552625381b10af5551e2ff94e4aa8b1c2439d470b8e16156c3b95543808e131c9654b8d8fa2104c35982e8885b0fd42164b8b8d5a1eca5c4c6e10dde14124b6c3dd12d92cae069812296532e245958b290c762c9a5c4cb8b0c8218fc5c44b8b971a18f45c548b38f8e0d9c39c88b308595506240953f91ba134aa9ec4b509a6541c04c53b58a464ed2a9dc1db0a5e533404b55398a6e132425155378966134aa9ad5070fcd54ce018953191de4182a97c6430ff2232a477d4e912811b762e284ce8d531aa4477861f0dba143aa96c49727a1149601885230a495246a488fa4843f00c4a318805118e236c029846509a2046c2e0821f00f64c94409945925ba1c3c22e552ba886058aa94c53d0af5549e24e857aaa4b17449ca5523804a06dc04755218a86547e0ce8fa4aa3b54643e494faaa37142c9ca5519831201eaa8bd4f309a154560d89434aa2714f40b3539589924e52a88c485256e1572a87c19503da3e92a0ec5432839543626581f50145522e291948aa8d7132ca3546778df219daa85c5c70396542625a94ff09a1541e41288e2aa0b53eca81c5292a03224c46c54ff91b249cc77345f1815e17c2a7ec1cb012d53ee2e384d090cb198c2ff867d04aa219449554f991b2133aa7bd43f29eb2504a79c80d11c553c63f794ef8fea20a2a6dd4db08cd21861428860a9db00c4a3154eb8f0215e2a74c8c911b9539e47084d2a9cb19f4933d26700f9538e4a094e18f9201f2a6fc529112d53760fa8e8ca9b718f494a54d985e2026ca6bd27310f953562e8857ea64f114c99354d3898611b2a68c5430419025695788230129))) (q (ReplayFast.packedGroup 6 0xb8626682e0927b07b449e49238c7a248a4c1c4a72a4525b61e896ac92d31c7c4b645158e66260a049c093062625a428a82b300fa2eb4407802b0fd914564b480932e325c44252878d175a00ac28a8d990cda1a4c2fb8ab6975b5c1c5d64969ae2e5c64b83896919f92adeb838ab719cd5c5e18986c900fa205c40792af0fda00dcb9689552e523662b84c66705592efe2db857e957317dcb844ab7896a2ea254dc79b156e2a6c3e38ab897535c842694093ae0e5c645d48bbf2e5a12940498c8700ee14f4a1b9716ae5b5c1c670572b8fda200c02a4ba9975201f440888db2b223562b94c6672e255c9e29e8adeae4b0c44333972380fa49f415657218fca1172b8fc8170cce58925dfc313006e2efab8ec6012e115c6e16a81d328a55c6603e88170d7e4abc9348d98ae2f01f4b8acd99102e199c957971386220ab2049c09302f63452049c31306225c1403d8817101e4abc937814d02a6024c24182aeae232ea4b838cf4ae1f14f40cd857eae1b13bc1df87670b014d86189830f26c201eab83d70724fa01f2b85c42905e55bf63c696fcae1301f440b88632e1158ee22e93c18fca54da995c9210d01361629185988a2b33b418985148d37465c63245a98a4616e434d960b0b52166a5e4c7f1103d14563f8881f2539042e08585152c7525a61878968977305f4aa9932b27812ea65d48bb9031205f40c78bc91b0a116c277970a9b0b4b7446e960b18ca326c664950f1b092f265d48bb9031205f40c78cc118be325cb4a8d6297730c4c5dc8bbf8fda55fa5dcc02b177d2ea6b86970500f6465c015880f10222ee45cf926f11b612d4b0594fb27822f245d4950f17495c36b8695191022236cb638d50ae1b4c9403d919709de203c93793c12e17326c6328cc91ac7008c0978d62a7830c4c18893c0ae0b0c4c9f3519786260c3c8cb84f72e095c261878256ae0f0c4416382a6ae0b063c9b0d361102524c622d893100f55c0e0a98cb28ff712d4189802b09a61fec4714003a5da000a9c4c1a127114fd69fa80d6a6230c3c988570186220c3c0c3842307715bfe25795eeadfb14f40d38580adf712ccad393b0a9530614a5456f983da150c0cc8162adef0adc04556f5836a50e2b79c52325715bc63009322a71f008c9c756ef859e4b1ab76c3810e7d5bae30c891e92e3008c4b8533582da4cd2b74d6d92b3e5252b73c4c309455b9646d9345a53e4d12b71c1630926028ab70d28f2dbf499443856dd910e01624ffc02b13fd5b6e252857aadb312c4adf56d78056512a430c60110c15b5625193c388aa4f0aa04c28928124af2a37c009001a51baa21c4a7036e02ec29e94432a3d52560b69494a7a3067405d93d09393158432d94c6906f171c27b811d030a2724406883729355b4e0ce886ca89b05b4a2656d184fa58aa440d26511015b3e29184b71125495e2a3935524ae5af2432c28510c9543e2a1950eaa530a14b1654ff896a53fca7d537d894e54a20afc15f26f95b3613e802b2d860152b65c27d2c595b269f48122ad8f12d4a7d56c5804a023ab61c80324e6201494f9278ad8300ec78156bf8952023aa64c3890cce5322b5ec0bb02c1229e0c7818d1cd1123e24788a6ad771634af356b98e0a1904b5bc36b0e6d5ad61b695ae841f044c10756b381fa048ab58d27d295d5abe3868322ad5b0dbcb55c71f25f55aa62b985e0ad4f06ccb4f55e58e125792b52c71f0f1d4fae3a387a283e307c40fb93eaa8a71304a299268ad47541ca1756a182f6063480a48b38e0622cab4fc7850afd1d3e3a787a2a7ff00ac9ff80548e831c643a0569d806600d4415444b880e112a3a0c3750e814a061ba871925f504969408124ad370f6c2c0569981020efcb4bcd1310295a562779588ad274e5c33f56918cce0b549d2568f8b8a3d5ab46c4f721b15a2e46d84d4ad1316dc26a40e986e603a2990c66326415a1e96e88ccad0b114c22a95c2932b265c4ca801ead0707a40cb8b490112004424380a282231044034806b02224e6c099826306b15a0638b860eacff14a41c4962112125532b3ec3d3089959ee0f493f2ac370084b0d5535aa6a25021b1c2f106c60bcab3cc1a5011d59de034865700cd59d613e82f0ace702cc07d814eabaf00b4aeb5671808e007ab37c19d25c556e625f95b8a9af584ca6b82f0acdb1bfc73884572a71216e08e885aacd714a41c48568acd3126c35c566783f602eca365665830a49faaa6c6672a9958ae018962b128159862659660acc71f8c126566183ea4e42b2fc3730651597608e95eaacb7093c00f565984e24b1ab2bc6a1126a0aa2b06c04711c2583449984830d3d5956020806aaca7142c2385651806e4182b27c03b25c208bc050506f8cce41bab26c0af105e210c451964b81ae053410b83b8ac934e642b056478c9e0502b22c6f50dc61412b21c49b003d590616e9542aa035404267563f8066073c04b563d8056134c46d88d911ba2044939849700f6025c029816b0392045c123563ba85a14040775639800a021ab1bc9330d4558d625c95ee926b21dc49a5633808211b2b18c5ed0c5d4dae02b936b01ad4e9e9d38056ac5f045c2db824aac5b12d401584d32c5753cc02a529580624a549d39060ac5300ec149828d131e02829abc43d26ad589e4249625a55e0ab2b11c1af0562021ab10c38902fe054ab0fc4a7034a) (q (ReplayFast.packedGroup 6 0x14f42bf85b709aa1a6a16bc2d7061e0c4c03e880f0fda00a440b92af06220cdc5dc833525260a9c65982c52aa10cde189807d101e1fb4014926f102e4abc188972325260a9c2418daf058a2c140e481e902aa327a187c2d705d60c3cba98bb90ee20cdcb989751191d1dc6660975123410cde1759753062601f440787ed0052204446d881711524abc188972325260a9c24082c5066e5c0466d8b0503fa334219bd4fb19790c3e03e881111b6205c957886305ae0c3c5dc83372e62325cb02929326225c746498cb3174a2554654433780fa205c95783372e521a6eb8e8d750d76359a19bccd12c2e1a6a187c07d1022236c6ac97230902134a16bc2d7061e33b4189807d101e1fb4014926f102e4abc1888f03066a2ae4b89972909065c0a19ac31300fa203c3f68029102e4abc18881e92e6e0282187c31303c601f440787ed0052205c957831105665d9c62a81e924b20a9c24991ba85af078c049807d102e204495788db061e5d9cb9882b305ae2ee4b898c97090253ea187c07d1022236c40b809318b20b5c1878ce719765814670960b12a207f467b430f98b2024c03e881705ae213440888db10264b7445492af06220c3c19a83bf066e1afcb8c46db89961b660fe80a2866f116c2aa84d109025c4a19ac07d1022236c40b92af06224684bad8cbc85af22a495786db066e0cd436c8311061e19e468e8ccf030e0efc1dc9729054e109c16b877111ee21e262cc1e3056633b20f1c09303c630da00cc5b7003130c60cd81e90f2e2e7e00880a295732ae45dc8193191d2ae668e817b193d21360c9973319790eee2a39404867300ec9c741e3957230c4b9e81e3067233b42528311109a2e7c03e881711520eec3498671073e29921ddc311061e1d9c3c083bf077605ec2128cb8973f30c46768313191e01f440b880f255e49bc3f68029173e0c4494982a72ed234a25cfc313062207240fa81550a5e3482426c1e306721294188830f033614f40f4881902c6006c426807d102e4abc4548b9f031a5c349b04b9f894a01d4b8997290cb631f426684a2909b5cf468a4339ae7a30c46768d1500fa205c45497011991078eb9e8d0703c646846ac96991772465c3b38c9718be5d8c92c41e39a0e5cf46188cdd03c62ee419c8c8f2d3201f43b688111972236c35e961519650ce68cb81e9067231640c996992e0a1d9c3b680292e8a320405493850d8e0b145cf929118e50ce692c848b093a1a4c3b396991a29078e108809306720c4c36d83350db20c4418786791a3a01f440b880f115249bc67a8c9f02f605340a983bf077214bc21281e30ee223dc4264cf58626347403e880f0fda00a440b88a906220c3c0f48cf518d606341df83b90ece1094ba28db5270a02a43638bc3058a4a446d14cf583d20c4c03e880f0fda00a492c81950926122c24e96bd015250043494cdd99ba33d4bb38c550326543cbab807a9a172044baa4d07ae7a30c4ba98d0719ce468466095192d2e5c02683cc312e7a5d4c5dc974f1a0e01f440b88a91a16323cb808c849a1701f440b92af0ece5d141888cd103fa5cdc9aa4d0799ba32ec3b695191a16204435e88db1a0e5d8625994faae7b5d84b9e576588b65d763f284d6ae7b5d7418983112e7a35645dc8c9703d201f4b918817101e199c95787ed2ed635d2b9ed7652e7a35fc5dc9197189d5cf60f48313062201f4b918817101e199c95787ed2e7a5dae15380292ed30b145824c5598aa465c67a576598625d94bb39769177201f440b881110c6236c988960b174a50ac651576986260c3c03e8817101e218c3f6931104a600a45e182710a395d9e6438bb919e95d96189831103d24964249807d102e203c95787ed00525cdc054575daeba5d86252878d0d26196cb91c3112e455d76bae8d5919822ee48cb8189192e5d8462f5763891612743495761833e28c2baecd7f17721a6c64d819f10da3346bae8cd12ebf5384b05575d8622546440b8811255e236cbadd4fb2eb312041565757902233dcbaac8db2c151f4e2e084b10fa55a66188830f2d315d3e188830f2ea65d3c65e969983265a62b33c07527120684b3357539a3a33d46679751ae025a5c03e574faa3206242e388152a3a4adc6e4c47f0ac130c63648c310d7e3722ba6c87711c55c9623e846c9b935c946e4574b80fa12ccace5749899607d49aa5747817605a2ba2c487092a1a4aba1c6e30de61842ba0c04712a25ce423853d3931e4f4ab9fc8dd2c155cf66d7919718f95cee3378630ae731ccc08983589b932f4c4308dc8ae6f0b14153573586de112ab99c18703123472b98cc851772333ab97c4a50f1a06cc457572d91a62362502c4bd1409564e01d807512a6018cac957199aea3564660972903124f92b8bc12b0e0130c604997170d7e3664618953711b64a7cb945717ae4a1b24b60971d1b915c46b908940ae0f255ca9b4a8794e21a7454356f788ba5ab63f2960aac771804b1d5621820e04eab0ad537192d16a624085a88217043c085553b897e54ea2f8c4bb0be1514e16a9452abc312f4af05605895e53eaaa5c4b12a95568625986dca77714a4b10432580460c92024c049277502de18980b6904f0c4c41347f586261fd2acbc4a92ded1d3e01196148b0712ec2c143fb87f61d3aab5c63d2c0955162629596aa47175cad04bad894e55aa55bc3612a89) (ReplayFast.packedGroup 6 0x553aa51c34f29455dce46085b30d055dc630294caaedf569c958576d8a5e5322bb4c66327495d5e33192d0ae631814b8f53cb807601a4b3b8474a5ab181462f91769a9b12049684965895e12c48b1422b8b8e4602032c0652271089645f831f015e4f2a032c06522f504469a480d680cb2594b9897712eae08ac138803b2ede238447189cd1066353408b80650222121ca1c816b044a4b541784d4d804200ecb3b4aaf895e55da115c9652e625dc4bb6822b25ba2374a9b96d9249508ae4b297312ee20084bab976f11b6238c94f88330456121c04582bb2ed25bd4556d76b20ed08961129719044d08ae01d802100ce045c6a686392702466c0e482c5044a5c642ed822b14ae193c324865308522aac5568aaf04be1794b5c89431226518430f576daeda4b7446e976eaedb1334a5993f3007600840338107014a5db2bb8d17b0996010c10197572ee2230445f92dd255e215c46e977309964e040e480210076019c08b82252eea1204265919d23355dd6a7d921aaedf5dbc2695771aeae132c08897710cae00ec0108067022e132c8cd82c527020724a479774aeef12cc25791e6844b129ca1c816b03760892bbad769239612bc26988db11c64a7c41997750b8e089c0b990deaeeb518492157718996010c10197712ee7364c48b5771899602940218203004200ecbb68066aedf12bc8e54225844a108c8d4576daed25dac83b81331b260d62bb5d3e924355da601084a72872022c0dd82baaecf199c3505757aeae1b42badc1b5010d5d5e26684750223008401d80750222263498c575592821f963f293b0ae633d4cb989753895e5d46b9184d2ae9f22ec958419f833e059ab9ec8f301c55cde62c88d8ae6704ac05c8114ae6325947985727839a5c52515c1831a5925962638965233651cc8bd84c7233600ec229807500424c644a4847328e644e40a0922904fe180452c845d00ca098c14e837725ba28ac54b88dd0446135aa39c2c526e925967a98f1712ca131c01d847308da185c4aa947292cb3d442fe95fd09022592b91c7e525615506958860525ba55044b2571f8cba2592b8ec5292bf54cd699a90dea75b498c9d694aeae331704987440b88160b92a0cc667283149560e49254ae2b05c46964e8b898e3a2ab89c5b325054fc60b9811d015e4fc25cfc4cb03fa2e7c0b4570d8ed619fab81c2c52a855a6e302899a914b4d24452544391fe0674253853d13065a6ca21548ba916251a05fc107017e1e5ab3cc4a72cf14dd63319374ae035b3c961c5230b7a061427b92c2ad3314a4a7d9697aafa23629bad37526a5599e0d296178a7a1602b0ac5b30d01564e0e6852f0b3155ce29793c9292955be1f6887eaabb108c1c482f32b8221f244dd32f113620a29dfc185277d554605d819d01dd12162918185090a4adc9dfc4f7277d530629e8164a97f51849d69486a907150cba3547f92a255bcaa15473a8e63dc425993ef8cce0b249f754739eaa517ea4393ad2525506616486a0a80b07246b24111807600849c08111233550060ce96bca7b310a417a536f894e5c9a9b0c6a111a621f2988c53d2ccd427e29e9472a017061c0c69026907f20fc8058181031e427a805c83f2016405a984c18703024c22945c1870326449a930c1c72e8e070a021c043297d46eea3091fea32f1cbc39981f50b69453622984791319442e21e83eaa0574f641a98045146d3e96023895103de28da745c7310e66011c2384e0f83d205926dac4a52be21a4a6d1cda30326063c8114da3a21606348154d7589ee55749f44d6789c614026acc17b031a383a0a3c667253e225c0a39708903307a440c853d03361e5c0b28011018634746a7890726dd34a687685bf21e934860bd83892e3e020268ec2db03e60282683c06300dd33d69f492d32725339e25984b1247133762dc85c51d55336e6c084f718cd33460978700999f12bc2588e76999353842694cbd9ca617147244cbb896612bc8904cb9a2b216fc8a54cb38b7217148a64ca98c02532a64fc0632a860b6c16c8951098e114c01d807500465c5c38093190266520cb9c8c978e6211c2031d54305b6254426396c100760a5c1498c9700c611b423586f10226498264bc293052e550c16d82d912a2131c22996c1007601d498c89492e7211c439884512b25324e01d8023191f11d40354c85a8c2450a640c4a5283131f625c955698e702eca2f8fa498bf5c84b6c4c5989623156297889297733a147458ba58a46199ca3f4ab98062418243cc4b3095e475a426c5290a46433a3b8c4cb0076530234dc52f039a05422b0c03b00464a2a19bc56108fe1342187c315062e0fa216bc31b062e059a0f1c4b320f105562e085cb2475054e05181f9146d024e0498c3702a6055417581e300f20ae20aacced062601f440787ed00523c0cb8a415385ae054c0d9878d06260c4403e8817101e4abc93787ed00525c8c15397290902120c162830f066a0c4c1888d75192e2c140e48154866b55cc03e415385ae0c4c188807d102e203c957926f2e465ca42408483066a054c1878cb32e3a1aec654430f834e0c3a19ac31100fa205c95782d7094a1e3415382c52e46120c24097290626203c3f680291022236c937816b061e0cd4660816f192d0cd6189831109aa16dc2bf84930a6e02a40e48155190a5b64651430f80fa204446d878d094a))))) (q (q (q (ReplayFast.packedGroup 6 0x174c29b892caa9b0e24aa64111815e05dc18f814f2f92211408b8110955b132c0fa80a885333514ab1939280cb0194bc38aad053155563318c552f852ab6aa0917b2ca600140129555245e54dc46d88bb08b62ab427795b30576548c3695555aa1a133496582c52aa9594ebe584b12f765f442dc960b2f9e236402388d12ca55eeebe585852d06013426682e1014a5f442dc960b11b65ee46c98d9721be23ec45d91cb1a8a116c023862720ee13bcbdd57d1a6e6486abddc51503525eeabe7d1cb245e5f36bdc9536af97488caf496d123955f0e45c92b0aeeb16e4420d3e910823512b71c005001207a40cb96e2aca7131c4a8954328fe072413696531b0959ee3339502aceb13bc2db8d4caaab488c25884d311c22734b3a54c581460044076836f0485351629484f702f2157a14cc0652f0e0a646a294c51cb20a646a294c528be3a5aa62d42b00422584b4194c522ea45dcb0588d9214e5dec8be54c580425a0caaa942b1b7e489486d84b3059214a4a62555592c2517c90e4d4585323a544b08d449a9b55542674d45a856486c91185b90962133c46c8ba5245d0a6626682991a8a0014a3992ca9a8b5dd49b98d4d2cf63514747567bad0659ec7489749058a53142948e32acf74dcc7474dbf8962351629197a32c15245e938891700cd0a6674a803b004225849f9967b039207bcbe197cb1b7e16e425882e1099e236c45d976b05325f344aa8d4520ba245c66857cd9b7e12c4be585b9099e236c45d976b053200ec05282e12f9a3a2c938806704e232a491457cd8076417423a938e853300ec05282e108c2365c83b835919a24e3c14c84749b7f00eca1580a505c236fc938835900ce09c414c8ca924895f2e01d80a505c236b4938835900ce09c414c8ca924795f260bb80af048a09340e48417029e212442288a926920f0406d876709de15f2be3c2c92f8b199c96457c3995e36a498f8cf525ca31e20f9c4c708da254431481f303de5f0648b927100dd5efeb4392b0af7b171426b57bb825203bab64c92325f25b22993c031264d5ee646e8497252d4c9e993805491cf13ec4738922a64f555c23395d901fa4c9a3eac7d505d15ede0f49568ae4f569c9f44c0384c60a724c7c405089103366018c01131d019603280cd2e4d5ec618f92a6a7af05c408e831f27ad5c9ebd8916aa8cb117496f8680a8bb109489846238ece15f21c6c17125ae188cb9340b582e2519434d838d016a5172bdac5b726f95ece94993832f155ec674093f123e55ebe08e9062af5b50ec83157ab918a1494449549d8cba12e444b53f18c0a4a1e13e94ca89eb13d42789286a5df04749f484f7030a527296ad3e925de4fc23d9c7e90899080620487b2819b0194bc380cd04024b54bcec4b322f94b56ba8979c8a6b14d44674201819a43ec066979d04024b52bd4c8db0d615e8ea5a88da93f306dc4fc570d8cc65c32100d7a32f3a033410097a921f54d6e30b935aaf535ea4679975d25615ea62298075094e54e432d92d084030804ba990f6af4f4b74441c8dd1281080695892dd11ba0804679888309a159b63ba877d2cd95e96018811d2b2957ae0bf966aaa375b4c8534cf38b8e45d2100c201110712bc8af4201a2be161434a803119e6198caf584d10b6e172c8bf88ad2a360804a1d88832071546e4028803112e2314290951b2aad5e8e0668e58af430e24b84579f839a14bc2cd579d819a45ea313c46b08e2189c23e57978c5a11c2bc0c17125af0e2434d40cdaa820332166c4b12bf9033689c9781059a0334aa092d6abd7236c45d845d08b6237424b88d9118a12bcb1595d92aae57bc08d932781c64c1449152d7af2e236c46e884310be22ec24b827d00b2015408b811d000209f422d84ef04a60c7490d907701e223fc0da90df277646a2066d54101992c9e23e8b2693f3145407a80ef06e64b5a1edc9f92f19033616684a700ea5e7ca9b96d9019a0f6c9118537245e57ac6c9907709fe13f499355eb8a6e5e7426b43dbabd6116c27783daabd70474461880d2bd50f6e08e827d00b2201442f83db266b094c926c31f23510f6e08e953704fa01644028843245e06ecb6c84d309ae16dc2e5857d266a1e1492640cd819a230c406929723950336bcf80cd2db2116c27783db100a200c42f827d2f420aec4c19076af43094c18e81bb20ee009407a80ab2f410f6e1ed8537252e4772066c11d2bd62014401885f1176116c13e8253019a5e863f6803123950f6eaf58117023a5e844c181b72f1a0aec1ed80f0af3f236c45d845b09de5e7c83b8983057606ec07bc8dd092e236c42f827d00b2045c07b57a1a52e4172bcfc8dd092e59720eac1d50b355066a0c861708d95e7625385b70af606dc83b579b88465e2abccc2c92ab95e5e358921a95cb0e240b88ae4a66b48c445681c903fa4cd2bcad22318b2437abc9c5b91c95535629b94d4859b550474a41258846062caf980f92c3208b413d8273059a03ec09257918c4e11c2bc7c4d928b7516c27d467f8cba19fabc6c4a7036e1602bc5c2c905e55e2606587eca8e30674a385787aa823d4a4a5c919129524561cd891512455e16a1d8edaaf07098ca3f48e791ce246a032c0651aae0194bc0d5411b2d0196bab8064aeff14bcafd577da7d247b2032d1f32eae0192bbdc5292af9425684a90212ef3072467a5775a8e6) (ReplayFast.packedGroup 6 0x4de2574cae915e62ba416283f114025b04649806f314629a403e8a550566204c96e845d2cbe094453f57eba8c240c2aedd82927614de63088b2895e70bdc5344561a42260a42b04ae980764b2c2658493090e12b45748af326f256243ee84ef0b6e17042e597190af21e04913537987e24de41388ca9226d4de6574803b0142550c1f896c1192601bc083813b06820de41c0863506161a34594913695e70fc45798271195247c2579cae900760284aa183f12d82324c037810702760d041bc83810c6a0c2c3468b2923e12ba61f88a0102825f7c5504ae18f1a5faa32cd3792e1115869d8920a87e3280401d829700de61c468e83f105b21b2432c8d9324e10fc6c38942b052e01bc01d82110ac218e450096c1009a02840f48235046e08bc36490773142437c0ba8acf15e62ba4aed83f115c12bde5678af715ea1c1443458718ac22804b609871058a1b24c51d13920ee06040408817255e51849175871852e01bc2b08a0100f200ec96580a1095a132c08386c90d9a177c09d833f06f208241859683058244e40c0808110264b7422d84ef30e2621ab41d06b205e5a0c84458a1a4224814869989f8cce5fa293ec08124fa5182c35c5c130d502fe0d380be8cb31cb439886e10dda19620aac5c702a917262e491f8b13b06040c49064a25f449c8948ba5225d4bfe37592fea21b44348d0589b8926121c564938d0afd626680598978102205c957946123e962569289245174a48f2c27c1b9309d4f5625293d49ab3356471681751c29624e0a88483055962463358892b11f00aca1d588d884e0ef2c45d07727fa486ac44d42530ad621e27b921ab10b00dca085883940244e2c40c1db211161fe1a0813c930f072c4c3957aac5f46840c3912c81b34fa445f92b725da13dc67a80af1a8a0724b1780d8b0fb117422d8db58bee13bc6da587b84a2298ac3cc4af09a161de1298001009e035ac3ac4af0fb961ce5348307152561c60d38ac8b0c7072cbfd5857b0ae61c4c3152f1a5e203bac38d80123e161be1599844b0db172c8e7586b8b96489ac34c17b1c654c061b4802b2601619e05d819502cd337666e8e9b0b7e3a8a886d1ad0b9616fc886586590be094ac31d8571fdd61861c19708b0af1b24c2b4c2f985a30bc37f585f893a1602c2ec4b32001615ec2b8a01300247cabfac6672fe94c0613a8099012e03ec1fe9300b0b7280474a45658eda1592c2cc16f21c9615e5008ff0b0ab02ec0ca80ecb0a745040be90a0b0a3072cabd584fa64a4c8c27785f73089613696e88dd2b21612e239846aafff04bc011806f2ffe019ac24ca0123515d76bae845cb08f1e3425286928ddf1bbc28058458f1a36d2c21c5832b7a4acc3f38261121e4c14b5d500ba0164682beac31b2fa96106809982720cd324e64f8c92b07f5b1cc1ec7c92a3160ee1428254b07317bc2515441a712427ca2080feae8f07f4ba3583781fa5162be5c3152f95221e03e881111b6203c93984b5110e60d67739833843256ea918d2311c6160c61c49558b05f12d446d88d911ba2044939849700f63b9c109943cb05b06641214c5598aa203ac15c5490945206640c8c308ebf2e940c9875e9033121c40c58298f4a51829d2c6630ed24e92683c03b1a3a5b042638e8b2a86341c23682d90de249c2c13c52f259160962a9845ab0471814a32582188ee29a2c0fc5bf099d60763b4981ca4cf499c341581da4ce4bda65bccb5196e0d62c0dc4bf112560669168e9912aa473ac0bc8bf25da0372a72c60529c960562d9867e8cb3184c32c5813808211ba9a6d3fd24312f3e9a693e8979b2f3c5e68358a62b4c5483f49638056258ac08c1c902995a5eb4b9536b01f16dcadd580d9c324ff4741580ba58252babb9c6052ee64ac2443c07d110e50f2c04c8db300f0fb433f5805863e4682c01d31924e1600625a8cc8afff010423a57fd849a041c12457fb8712467abfcd1ed09ee418abfbd1ff27fa41b2bfac2d527b74f6c03e56b1ad6201f2bf9c4ef2b1559562399654a5e704bc97954cf89de533abf8c38902f657043af4931902222ec49857ef808e11aabf6c5790e4f15fc277816b26491a7e39387290d3d5fae29e81a70afd585e71284f71d4103fe0d0961680cb03fc8bd8a0100c9539632e94e4afd305d4a40875eadbb09f4b6e807c81ff019407f97e7940247cabf1c9cd2f3548c61c1909e84f33c0487040ffafc648c403280ff2a823324a7184b123965f9c91180471d2a2ab413e82c5258d03fe108809100fa3324ac494e3102e203c408847f096612c427789cd24de236c9178d991b3a473491284d72676011ca1585b70aaa1d9c5568e97243a0b14be8857d05e60d8c17891ab02d6066c1d4841904f203fc87057e7a85625548e357e587125702918c065140244e4bf1806500fa204446d9537245e135c2e586c124615f8e0328a0100ca01f440992dd2fbe1172bf0c1a110d95f7e30092288a6314a429854c18336530205bc0b7119d5f760d6857cafaf5f5c8344e0f833614f470757db870a24eabc4d78900a55f6625b8c54afaf46f489594ed1d0d5f5618a80f28a5b19942968892afa74ff48204dc98b8e06246e457d1836615f2be7d08d02ea43babe5c36f06b15f2696e93b0af77192c36856e38962492ab41c5c10fb9594eaa1826d28fd558eb71968280cb5d5c03291f2925b)) (q (ReplayFast.packedGroup 6 0x1b2c44981bf0ac10336030956d098e1b2413b88b90de211d40378135095a50acb6080cd0072199c62c8ef0822333d47a78f251e9a14bc08846f1aada018479f956d00c25b047aa80610d921b2cab684b304ee3c1c96e8f5711ba17ae2e584ce8ac33bf45028ef48a5752047a74327974a22e2190c6012dd50b06a4f94608507148486b42798b8e5bea13bd3b11ea100e65f68ed91e922fc47978f431e8a199c9d593b10c0232a430c82770072230445c92a7050617ac957852d11260c84a30852b05a624ea12cc4b309623d9a0dfc52f1e9d057eb2f806e828f4ec43008258817f05d485b409f83126162030c15f00c2334464f8af7013d018603081bf1402622a030c15f04f206cc21e81bf00763474a15809f14025b0403084751d16131c4a89543186207bc16282d90de21584938922f0966051a030c1bf14025b0405f8061245d02fe0df97e680c30b040af8279087a06fc01d8d1d013e28040f483272f6e02fc050806106360b646cb89168583057ca1581bf1402437c83b81750102203c3339794828f280412685b721be5a2c4088147010109e650081bf311606fc0af942b013e2804b6082c108ea131c4a8954318620724162827921222d7482742c1ad82057c14b81bf00763474500807915e6019c09a812d05820fc416c92ff1a9e383c5748b859ba637541ac4b43b13659145644af382be0024bdb96c1037e28049178ae99402437c69091a8837f057c04f81bf193e28c657b8cd08883204445d8897304a0202193c1e9305908ce5d288d8837f057c04f86c908ea2544aa182c503d250acb6081bf046641b48338667097a6102119c1bf2d8200ec0af942b0d92027c23a84c712a207bc378806300ea34742298e8b2a860b645a38067001207a49fe8af323421b2c1199357195a5fda0dfc15f013e1b2423a8e8b098e5b0401d942b12a207bc3788fa5088201d468e84532a860b645a382c503d207240df86cb04f2078c119824d02d641e483990150102199c62a423385663a2c2638fa50882114c03a82330bb21e34ad5910b07420c9c37a86f3190109e65188279244928c6518817524f928c6aed90dc8de31bf43788b42837f2544aa182c503d250acb6081bf03c628c45748b5dafe2576c80c4b4780c2600a0dfc951037e550a2b5c56b0d252bce9fe91ed23ea5edc69090ca95d35fc480e4a31a01e412c828883f8cce609a376c4450bae093219ad04902f6064c80b41bf858a5b040f481bf0102205c957833528c25fc48704335a8c246aa0dfd6a102ea42d20afc1bf02bd0c2eb8b948482bf057c18582c514025b04c5141bf993e057c18582db05b2027c5008475052e5c5c3808133037e0cd46b78d7306b10cd60af8a012d825ddc6cb83351b261dc20dfccd519b20d620dec811117601ec22e845b02d636d20afc6ed0076132c05181fd0d92057c185809f08ea327c0de82b315d206fa0dec079261206f417d8a308ddb20fc15986c902be0c2c16d82d9058a027cb608475193e1b2c2ef86ed15e60554536483f8d92057c18582c5013e5b0423a8c9f313201f440888db2db24b3c66441bf80f220fc0df8a3095e76274c4b415f813e057c0318af68ddb11d42ef8b4682bf0c2c162803b2d82057c26580a303fa1bb457486c919262bcc41f93e495d300ec26580a306160b6404f96c100ea129429b878d2fda168c364847508a611c4b9d84a28ddb057c01d84cb014607f418582d9058a027c03c96c100ea1b246498ae9037a1bb4252853708b613bc2bd85a308ea11c422998390c61057e18582db05b2027cb6086c91926057c15986cb058a11d489b85df168e2bcc3d293b0968f254426384a50f1a2b84bf68209093a0d0c1a59847168e5d020afc03b2d82027c18582db0d92324c5ae80a303920b14574807900ea11d42298b8506021b2c2ef8c750a42057c29e8209037a0d0c1948ad920462bb484b4c75894a128c34297ec970b0bec1854b5d898e11d2579cc8527fa5faa574cda30102205c40992af25ba32149f497ea8ddb230446192af10b2020437697ea8c6b60f4b0243358fba1704911430baa86027c57b86350076028496584cb095a280403c8c930e0204cc5c28b5d061647cc5748af303721e1419a430b85820c2c366844a970b280489c863516bb1b246494af7852e11d231ad543013e11d401d92cb095a132c364863495e761ac3ee4ae9ae321f72376c175031a425a31aca012d062804c4181810102204446d91f32b7e488a307c60122aa5bac88f43f18076028411a830a813f0fc4574809f05fe09c401d938f195200ec05081e928565b045798c752c51027e1f88ae91a0e00ec9c78d1d2d8201bc03580090dda0b6431a860f00763474096813505b24bfca1596c1013e028c2498af515e631da57ac16902c606646a7409fa85600ecb6081e9013e2bcc63a8a368ddb2ba4a1583f11a0e01bc01d806b001604d49c78d1d2d824b2c0508487092607a411a8237045e0c2c57b8af504de183e37692710dd21bec307937895eb58c431786f90dca0cbc282857b16ba18045c28af51706155c8384b5d8c022d7457a80d5170532b633390cd2fd247e257bcaf315ee31de9388c759b7632b46e6989f18ed2bde500804d05d6096c13796310c5e1be4372860f0a0a2bdc2bd97cf05664d3498a4af3995631d46e5989f1b711bb637086ed0e5a) (q (ReplayFast.packedGroup 6 0x186c090860712750a3e01884b9225a35b46b891fd2a3206249919325101e204c30385fb09e22314468849725ba57bc63e805303f75eac29286970236199427a87ed0dbe16f441381cd0b35067e01c8e451bca3a0c0c481fb0972199c0408817101e4abc44997090a4214a41c1819f1c6107ee01c8de51c8a3a0c0c491a10102205c40792af09721a545dc86671a425c244498e3107061484ba340b781625cc42308039016e02d40fd86c908f231ec7a2912b0f1a0acc018984f037a2014029821d30e507ee0188f4703f312e403e8667102e203c95787ed11265c240a58383213e434a05ac54b018e46840fc84a5016a3c14690909b0a7a427c0d0838318e64afcb8440b5a342152c0638f3f006212e40498187264a01ec991880f1026181c2fd926f118a125caf78c7d00a61ca405a41f9a34200c48968d6d1ae23d1cb178081101e204c992932324de231424b86070bf631f402980b589b213ec08d88e928b21fb405a8826816f02c4b9884610d2a00e47228e891bca02dc8d082b30d9211e474386010c322d34b188b4e816f00e40c38081102e4abc69092312e1102c605880b703f2409c78293fd224d07e60fc8ed925de3d020fcd4ed20c502de01c980d1bc902c6b988461007232b40188cb1016202dc78294110d925f5a05bc2b31e7e1e3401881bd100a5eb2058c0310972118401c91a10162409c6618cc1198a3c140c6941101025f5c40b880f10264abc46292dd2bde117422d861b0c0e199c9f38d211126032c84d8521015902c605b8f3e815b0c7cb84946107060e141c582d10159000e0018278815b00e405580b1015a05a41cd81f903f620a4147835b05020ca409b8ac0816f4684018900b01264f9c9bf8d2126464c94a7684dd102e203c30385fb18c24abc462970918fa0e2c08080b6996344b47a3946320d532b601c8e451d1238646f289a310264b749d886c91d0d327e0fe94829927118409c8c8588ee28a20cfc0bb033d31ee142929498f3129c03a94ab0a7a0694a374c778c320a142ff952f2c6931d60188285274e418262ac52918334f249c94b538c0a5ec25a3c5b3289110862109098967f5384b6c4af583d2028c579c49302d11f4e0b787d300f528de25c8cc892132384499976690f72384b44477182ea432a3a7c8db2a6d183e40888db0ac35b6491043278db6426a17bc6672cad0a964ec825113c109e60c1827885272cfc589825116a509e618f80d684af14bc0bb83890cce589c99e4133863e095a031c2b12eb5018643d92b080735d5c0318061026600e457a4133804633440d492e105ee021a01cd7310266018c64f96c119260a941498039028201845778023007601d43a782791ae647f4905877127620c9c902427980ea00ec01c8063193e008c09981412d82324c152874f04e2018457785610c1e371c13c8dac8e9f37146a193190c02186450b460f85261dc40318aef00722bcc33382930ee212cc138806315de00e401d96c10b825bec91e98950a46217445c880708b6212c277860f12a628dc16d848725c25bd40b5819d236a4b5c877460f8e9e0c7412945618c1e453a099c03923e6018401c8d931b2e018c14b870102661dc40318aef0072488c89c96d911b22e9490d41bf92120532031c0392d8201840df942b12c2558c031975724224244921924b2eea43c2031d73100c50a3605794c880c7158401d81bf1a3a01840108075051a0b6460c84531d16018c6838b4700cd3066010803b05fe323a146c061037e558c4b0803b1a3a008401c807525c24b2caa180a102d608c42488c8f03de4c64149828d2c522d746d680d91961158603081bf0042258401d8d1d00720a5c0338135025a593c16282d90ac22d7663d8c7906b12bdeb8988c0837f5d5c0df8af580725b0491741bfae6206fa021c4cb00852bce9228279246d2ba68a49141146316e427b86f18a46557a0dfc061004206fc37882c50072576c91446f18076550c0508475273506feb988039037e0b148f98061004200ec14b8067022e00e437884cb0db64e040e4907721be44e40b680af19ea486c5d691a9063e4fd4a3046f1807241dc030802100721bc425385608de312cc044852b034a1586c14976a8a57488c33392c907e314bc86f41bf80c2008401d829700ce045c01c92e1259602840b584870996041cb10808b067e0ac410481a520ee621c22d88bf25da493406e4061837e5b040308f54837f5cc401c80611ea503369e092b0807300ec3788039193e28c49c74039aada0184b60803904e20a5c0668ca91ed903363788039019a00ec0f482ff0141033601c829700c60184ab686f1285609dc45c80cd0cce04467788c591e9d00e63788039270a07a40e4919b05b200ec68e942b2ada0184b6086c902223b947a48c19182a3d9c7b68efb015e33d412c92710a5e4ec47af88b925ba49bc46e814f303e05ac3768f7282231b243788039270a07a4a15956d00c209dc45c8ef10cce14aa066cf2f1e8a3d0c77786672fb222e49d84039aada0184b608f55098e00ec37886c908ea01bc030956d095a50acb6080cd05b202841f881c903d208dc11782b304ee00e445c86671de2044462c8ede819b131c01d86f10d92323c23a806f025a04d400484931a3a4bfc06681e915e90336030956d0d9209dc460893311721bc4256803b2856033405082c50cce) (ReplayFast.packedGroup 6 0x2140cf8a0103f1067eb988f46816f3d1c6b68d7111da5462059c031010a031c25c80b315de0094a4680b7033e075405691b0833f00c406384b9033e0756a7d88db11b2237446288d1092e5bfc63e81d52bb1067e06384b9015a369c6d5838b21ca0b44b699236816f02cc0428025291a021457791a12e6202da001cd5d000502ce04280b3033e1e7433384b908823c9c5f18be50bf32fc4a7d4441818e12e42fc94fb11b6236446e929f1176231483784972e525bfc39484408bf3031c25c8bff17f60e2c77982d11eb2132c0fe854329060e0c6af97090b624abc43d438b8cce1bc2168c667006212e462f96d90c0e17ec46d88d91176225c3f788c50a5a116c26d8c7d0dbe1434413419f8cce00c425c91a107164a2c9bf9705101e204c4628893092e4b74af787290a4a0b4205acc0d18225eaa059c0b50f3a3c9425c8085016a1d242fc80c70a963bc43338031097205c41c4819f01651d262a580c70e9202b479547498a96199c06384b9015a3034608861d1df21bc61c4970910e24abc96e889508b62fb422e461da13e5f841c18bbd1ec902d60429731016902ceb84887125ba23243f8845b08ba31f4059870f28b117e625280bb03422d3a0cfc52f27921a6a056c66709725c7ca9b86030bf2236c47088d907da4a7c45d949d1266231433f972908b61a7c63e874909b6516a042c4b90072067c30e8bb9010a393c708866709520ad404680ad175a068c7248bcf1c5102b67088e41063e4a9c30086c91c9902165dc861d0062021481794110d9240b2055c5b90de102160cf80ad0c3a2ee4042803908c26082042c031056a0ac488880ab214202148888cad228206445744085856201d426585cf010a51aa656c4a7034a52ac29e800902c6059c2069370992760544604b4f8a7a059c3cb840d120e1604b3a857e8c3b02b40cf8039169e2ee430e8461007211e46498e231c425bec2e586cb1c4d324e01c8a69056a0ac47568e6d18eb1804bd8461d98f6118423c861d211a31ce15a8a688c3b047464941d58e521874090811b0972530c3f78529062607525a7cbb9007231cc5a786c91c452d3e05684b92aee2d3c5dc8c7300721b2474f4c73815a2ee45a78c731282236c46c88dd253e22ec46284972dfe1ca463a84b90cce5ca4bd54c758d9242025f8c8db11b22fc446e4c73806212e4a1d8c63892e54fa630c5c729f131562e3876f3012133a5f8c8bb092e5eaa5f6c6070bf614c25a7cbb9169e00e43648e94977303340564b4f833e129c0568b4f019a2ee4a55853d034a173c004808d02ce0ad41c19089177b5c24ba696d89773067c0568b4f019a2eb45de88db253e1b245dc4bbd928202b25dcd04f2f42406a5a7c11d0072324a056c0ad18c6000a056cac1169a0474056800318ea35aa5a6ccc700052b8615895f6958300e45de8002815b5cc4364819f1ae602b249dd81708b502a60fe80a891db203c40988c51126125c96e85248feb1e340de419f8072067c0018bbd198e318ca768bf2833f00e451b87f511da09dc6f388c3101a067a476ca37019a20a63648f528feb28dc783479d8c6a0c9e9fd821e851f1294570419f80625e1206ec9332bc1000eb9880b1000602b401280632342523405bc4b923fa199c05b88e921a502de33384b92da602ec0ce920525c6148c245880702ce21dcc3040ad800602dc34a80ad225a409c89384a9056a13dc9f4808b278e22e400280af064e44ba056c003016e00c40cf84a9056a02340b580dd034602b40189411051e047405787ed100620b445c805701ae094422e40dd82d646840189411051e047418f977d117e4bb436480dd09ee47ea0cfd06b23fa04740c284f725aa4fa4a5490d3117e481497685cf01ba068cc024003816e00c457784a7175a4684001912d204e0ad404681a5213602ae05783890fe221c4b844003975a129c57780b70062504405582b5011a0694001819e8d2f4abcbd04003a342000c147c6c920d1000e08e80af0005067e01880ada8221b2486840ab975a46842538aef1ada35bc6b8906b241604740c1831f00064a9c05580af0c0e17ec869853d034a1e5c0568167081a21c448393490b0213bc06e40b7897200e47228e8909520ad4333808d011600140128e19016e3a0cb808e8509961b6c0518e310392315205bc16b175a06948d08e31063e02bc1c4970910e221cc9a493511a26592a058d731016202dc0cf828f1e8e00c4a0886c91e89075627087f511da20a4287879d0b7a148c0ea438ba3423d0478280c70972199c1c5880311721a5c474c529119b0e2440388772e111a5e5f88bed0883116c278845d0bf6181c33380310972014c02a8121023609d42208871119a5c2429397da8883116c2788667006212e446487f10a4a1fd496482d310510e2e3338f4109724b045d2889320de5c247a185211dde0e0c0fe926110d90e1608084f4851f031c14781fb224e33140498695070a05ac0be909b10da44bcabf43858972199c22088c72bde186c63e803101024f9c407881302022e9444992dd0a4e13d422d41fb812600c406384b9070a54640c4880f10264c8c99288c511a2125c96e86070bf613c4af78c7d00a61ca40fd438581260b466ad803109721a54333958900fa205c4078813255e231444987ed092e4b748dd97092bde31f426d810100a6117416982d10ea2)))) (q (q (ReplayFast.packedGroup 6 0x6941c48ba695870e245814827862e0c6c65088271b41287e015881d103e22ec24b845b00a6032c3f743278cf21bec3748315063e18143098b4080e3502cc2b40039996000c5618cef007201c450f8ae9064e2e6c5008b5d17a12ba618b831b17d2317469e93fd1a7214dcaf18b4c864f2fdca768635064e31b250fc03908a601d418c831b008e009c00f407180062b0c6778317143e427c5748bf70a9600e45a68bcb1a7a01c46524b4d8072152c5008b4d0a6e2d741938c9502de01ec992881109de236c26b84a50b6e172c2bc87811a950c9e2a5832696bb1afc5df4b4d9a862f44657807182de01c410f4ae9862e287c84f8075068e0d2c5fb8a0115d22d3416e8d65041214dc5a788610d8637125a7c4a5286d2d36ba58d9a943f2fdc6c085f9aa322044bd44003958633bc01c831700060b747468f032a8607240028a1f0bf221ec6c345f9a91a1bec3748349068e0cf41a583170bf231746288b5d0cc62d346368bad169e316a5a6c4af169917e6a468aef00c62e7c2fc8c911a1e349c68f84af0cc62d36a8196048bf317e46578da91a8605c41c496052b3e467a2fcc30d0cc62d341c48b97192a328425785f8969b1bec374831716992e7e5d38bb517a22ec45e28529095e57ea50fccef1586287a5c2c317062a2e9c5d88a23863e0e2453d4a1f80720d2c19e80c7026e000c7818005291a3a3416e95430df61ba418b8a1f10f6288c5d38bb517a212bcabb8bc5175a2ec45a7c389169b184c3028a8e944704746424a1f800a0d1c1a58bcb041252ac41b8da0800700e403a8319062e0c6c50f887b1b822f2c0018d3d08a6011c00f802518e220dc4768da0943f00e403a833d06320d2c18d8a1f03922d342298047003e04fc0128c9d1b362d3c63383151782360408e8bad14460c7c68b4b4f896605cc294906f0b8e152c47c8cdb0abd2d3601c833d06960c5c5df8b4d000632543338b4f026e317408e8a250712343c5d688371a712d3e2598aef2a0a34e25a6c349068e0cf41a58cb71a8e12bc5a7802516992d3e5df8d47006200e419e834b062e04dc63f811d287628944028389108634ac9c98bad1771287e01c8349068e0cf41a5831712a22efc50f8cb71a8e370425780310996028c002948d170a198c5a68137173e31fc08e943b144a20140a48896969b52341a3833d06920d2c65b8aef00c636c42948bd4943f254425980031a7a32542659355143e2bbc69c852917c5287e4a88bbf00720cf41a5813718ba047417d8a1e958733bc1a3834b0b0a2b0c1048b4d169e3a344a88bb915de2e7c0e68cb5000632525dccdb1000634e25cfc951177e00e419e834b026e287408e8bb8969f32743e98bf6969b2d3c5cf8d33169a2f96258951c973f12c41a3834b0b0a08242918b4f17c6118429184b12c16547446d88970cc62e7a5f1c0251d1a2544a46806317aa32546a1971d1a1d2f561a48347067a0d2c0018dd31a5657ec65b4bbf80722f540018bb4969f00e45e0834b068e16141048e8d12a2582c46d88dd1086125c5a78bb998fe000c62e4b4fa87652540188c94958717042588cef15863604b0588db11b223744718811092e20cc5a7951915d22ee45ed943b2cca00c40e4895117d12ee65dc948d000a3c0ca548ba518fd2ee62918349068e0cf41a594a9296a2d725a7ccef15863604b0588db102212c401c8b4f17722f44a8c8b9b177b0094a464bb98a4652d25cfcbe9181e000c35f8c14969f33bc5618d81096254745a6960b11b622ec18a845b09de23fc5f4800300623054a6d86c3180d2d3603a83190636114c023801f004a2fda574c03917812b0e01c83170636427c29e874902d206940e48bf718ce05ac2e0807b102a215c113811d17812b0608e8a28946f0c6418d8453269523b60d2874891d3114c18c831b00464d2a43dc543173d209e2a18168834f069c3a4479d856e5afa3a4c53d05ad0c3e0dd878d056e0c3a378c0ef06e603d236fc047098e114c03a97ef08da1454314965a8db35c8cb6c4659852a11c20eac0cd03a918c602384c70db11876142805883cb07949c941fb83f647ba298c113279e1602220c5ef0c610b4690085bd241107ee2de91ec83ab280479f419f8a062b0a05bc1c912a1021605b81d5010a0094a4680630006031c25c81fb2222335c669819f071642820cfc66715de4504b6980bb033a067c8a441fb819a02da0fcc7dd2b12155c99141d583aa28dc05b41d580063c1a05bc003169902d6bbd88d8800702dc0428003016a12e4b988025291a00e43338aef1d3e018c73681d511d238e20eac025291a00e43338aef1d3e5b4c05d819d1d4e067e971954b09164abc32c40b7800600e405a8a371bcd02d60018ac0816759eca7d40b189261602001c0850166000c056c02500c5000e0598667010a12e400180ad056602c405b879d016902de01894fb11b6236446e88bb0fde231424b83132dfe1ca4bd540b5aa661b247ad40b1837212943c6987d11724b7444988dd0a422efc26840ad815a1e7433384b9016253ec46d88d911ba0fb444b84971176199c25c845b0aa219fc05a40b1819a3d72056c79d2782116c22e870f0a96031c25c80ad181a304430e85fb1df214c4a61959a8007199c04284b90162067c500800303f602da0cfc085016602c40dc819f05661e343f9987c81632fcc058419f8062) (q (ReplayFast.packedGroup 6 0xc3588a4c8d0f1a443c18a49062e0c5434383e3082e366c5228817139a5e2c0014687948a204446d86c71282332cb6c8817255e2924001868714a63704528946094a7129403a84cb0a6e128c2298d3f2c76351a528c2c91b81293e2598d9a949b0b246d84a498d7a332c522881111b6476c6cf405f89aa53ec2e58db680b7017c02d801e948b01f41874a378692000c175834705ca0b140b086bb0d7a28dc60d93411b9d28de00182c5146e332a521c27f1a7d28de2e5970b26ca135a348c00305d6058415c8690904f0b1c62646919a2e000c66582eb068e0cf4223842314cd0c3e0b08bf68537171cabb84f708fe557a0b0c29b004201cc00182eb068e0cf418b8315061e058401d93192b2e26144c0844713120e9468b41619996000c1758349068e0b8c187833d146e111c0b082c714e6108c68b416180060bac1a3833d061e0a6c51b8447095200840398319062a0c6c6148423148226244138a93003e1a4402e8161152d2906010808a946f0a6c467c0212b2d13762118988861f0a6c03f830e813b00dc04e430f80060bac18680652a8233545cc8d43189600dc9f082c7103a207c939929f11761fbc46488d90552116c22e84dd2b7a5b6433586690e1e233c080973c8537000c1758a37061e0adc14d8bd100ca2e7416bc2c726e90a6e0018a37061e0adc19e834905d60a6c13e82eb06920d1c032977105c60b5c625430f946e0cf41a4800305d60a6c37d86e90dfa0c545208a4b14c6094453786132b2e0c3c0128bc51742141c27b8a6a94830cf41a4800305d60a6c13e8a4a946f000c51b82eb068e0cf4223834905362904521827d062e0c545278a51074a294a521d5411a4d29060018a3705d60d1c19e844706920a6c5208cbf04fa294c65484291a4a1b1c8d64a41800628dc19e834905d60a6c18b8315148209f452783a514a129060018a3705d60d1c19e844706920a6c13e8a52946f0bac1a3833d088e0d2414d86fb0dd20c545d58bb10846299c0b08827152e1a443094a1f88462b92476c2c72c26214e93594ae904f0c5c18a855f94fa2a241d68a98872309f45da432785c60b5e1638a4c82c3294c1288a7c826f0b1ca9a406394ba18ec52d405387225562001ccef0006332c029806280ff01cc09b40639872622437d86e900c62fdc03982d700fe008451b8161005200dc98c8d430c265a6a0b0c4b524e6025c0e4944b193a0c5c18d882680ff018c5fb807f02c20b5c03984b506320c6c2af819d0346214c014803700562ed45d08bd11762114c00f8083064d214e93983170636025ca2581c9104f05a42908543296e36f22afc063193905860b08ca1174e20dc57442d780fe2fdc031880311b2157c16b96c719422f140ce802b287631b22afc8d9117201fc5fb807300c6008451b8c9d02c206742af88272c0a3172413c4b52aed157e9588da880ff2fdc03188ed1939018e03f8bf7068e0d2c0a18205039612d46c98063015e157cabd935111be53ea2afc073039612d4be1927329124acc5e28d39026f008451b406380e6072c25a86f70dd20c6418b83150636157c0108973148a290c00f8029012e49cc46c96c718da018c3ca81371a3d157e2af8c6d2a162e822afc1cb096a009450f8bc50b8e05cc294882710a623e4113855f022e13bcbea4a1faa1636020a6d27318c104de1d68a4880ff0d1c1a58143040a2fdc5d68a4103960c5c52240539996000c6778053026e2fdc61c816f068e0d2c0a18205096a072c50f82b300fe203c939926f012e00040a68a418712345a50fc1cb1481209e939926f130d04de0298cef1996000c4138bf7143e04da16bcc9d02c30d1c1a5831706360584a6882d6943f4ff46c048e98f060f8a413ccef0006332c0298137062e0c6c64e853d02d2072435f8bf71346203c9398c39096a026c16a8d9a826f0c5c09b8827213e3272413c4a5062e0c6c5ed8c1f18a212d403b87490a7a05ac0b481c900fe203c93992b30136317416a943718fd04de09b8317104e12d4c008b9b17ba2f6c5fe80772d8e23a446c8be924e600dca25809718020724a4148278df61bdc37486fd173a307c6118c3f17b2008c03b8635146e30ba09bc13717b22184c2b4137826e221c5fe4137862e60fca7f8bdd17b607240e994831801014e0018ccb19de0ad4ab68ad7067a0d2c18b8053018e047441b8137104e513c61f830f18520e245124827856a55b456b811d104e23b461195a30d7e32d2413c837023a30fc25a802b143e258ca2581c9104d014e0298b412d7e2b0c59c8c6d11da314259cc983033a3282561c05316825afc1a3834b062e050c1028ac3130606d461f8b391a3d2b0e0298317183e31b40e5830f1586316a5a0c34706960c5c0128c1f18da0c3c62d88ed040a314459cc1cb1585014e18b831b00a65afc0128c1f29fe542c0e4816115d1014e2e384a900e605ac59c8ae90a52557c277950b183e00940da97d51852045c0298b4111b623744218497292e4eea5a0c5c70df61bdc37486fd2c0a134461784b3286e3132029c499263200a4029849711ba1ac259cc3170636067460f94ff0392074c0b4854318e12ba62e38c2318a25b1caee802511b6045c45d93bd2fa92b5e5ce84b515ae2f14abb96c71742236c46c8025108649ccb5f8987033a2e9a56bc317062a0c3c4c18bb11742060c18f8ad71672) (ReplayFast.packedGroup 6 0x52542e0816d023a515a4c3c8db130e23625edc7e509a52f66300975c97ab17148d64bd184fa56125e6c4d329e650f25e5c4af2a2d2f1626094b09783543c8d24bbf896a57f25dcc009269d2ed609781ab04852ec630297de975713dc83a4ba78f721efc5bb4ba1a43e13dc83d4b9fa2ea13dc81c44318c0210c25cec4bb29ad2e6e17f8c02973312a45264b97a60250f235ac6b504da11025c2c781284d2d7616396b0969b24543d74b418a8601dc22996e6855f49ac1574b39856e534a4c3c84324e6261a593c03b0db5173e0d185ce88171b6c0fe887b008a102c9aa4af583da55a2576c2c7268e55bcb854915894a53aa377c3892b8222841dc45e58e52179448a46e18dc21bba084c1070212028a574cf271daa05e47754ae595ca487c2dc91f695cb16ec2df91ec89cb489c8f785c5242d055e33785f4821b0d4cc3f40e1821a055c07084e495af2bac9d84ac38a6e4e5499488ac955b4b2c20880a2953306a4a1c4a87898e3e92274c4e9021e0312535c7170e7d294e43b82ac94974a7cbac889691df23bcb7f4a3792424b04aac48e9aa8e12046644827808e131c23647499086053a1f0c02515de06a41f0468da4d651821f0c6e90dfa0c5418d850101e90e46a9b8319a7da236a0b0c0232555048e6c9812302c2622409180031b2605841f0831900fa0f8c40888db2c160e4469194dd1a550e4603e880f0006064c6c3839109965374b358cb487c712cc03e95890fba203c2a6941687c3364c09186c907c2364c091831902c20f8c34688611a491a361f08d93024605841f1868d10c23692346c16100060c5c3a4942530ae32ac1c497f115160b14aa1847887c70d241a3833d069650945e643e19b26048c0b080390d1a1804c2b431982c2000c1f0816b00f6204446d81ab05660c5c18a843d07c61d9c18c88e9104e54dc35f8db0904f01ec40888db102a4adc9fe83370b8a320a346cd9302464aa40b043e1862e0c541f041618df61ba49e6816087c310f415983e086330acc3464161863205821c8c543062e0c6c4134319856a2fda0b0c161062a0b8e525987b14dd0586001816117ee50d40d481af032e1afc63f8d2b05c632d20b0c00302c20c645cd82972c76301a18cd4352ada06a40d78197146d05861a4833d009a1b24150412382c2364c0918a53150e000c18c8cc929c6600403e8481096612c440b92af05520b141c88ac3188e2a646dc4391800629ac69e8391176a2ab4014874295871aec6268dc1153307d46b2431997362f84603827d06320b2435d8c14950f290c0014a7d8df61ba43084a538c721bec374861106920cf431c82a30c022c9c528c28504fe2eba521c4a925c9048e0b086fb0dd20d2419e81230c720a8c308838b175e18041428a58871709fc654431985e221fc4e6929f11c20c3693b84d28247058418c8a7d02c20c6454c812314862942091c34906320d1c17281611b262a6400186f7062a558cba487b5116e134c46d88d911ba22ec462849708b629e451b8a5302465bfcaec8729061a034c543430d861a31441c58c5a95330d24a3f8a7d978229f462696cb1a1129f6259953711b249cc6bd8c3886330c646c94a79835e57d2535cbb5072258b46164123895e134c46d88bb08b6117446e849711b223140018211006258acb7f95572bb20da499389230a1a246c3fe9789024529465cd8be12da22fa2521d4e31a650c6635d8d8c846f01d418c831b08a659c20b0cd93046e00140118161148630e23a4c19b0e91288e33684a52a7105865118bf718ce000c0b08c9d00fa205c9578a51270a4b2c0e482c515da120c1544a5180fa204446d9537099a366a11bc00314a230e437486fd062a0c6c03a803b263208dc4c88a6b0a0a14040d680ec94d71ba437e812f0a0908de03a803b263212449c28499263e13bc5358a79045e08dc2bd8cda94f30c544c0896b01a6319a535c12f2fa929466c98a43944660045fb4a2380061ba437e8961004212a403f959725ca0224283819714a629ac5218a2314a2328468f82e318d9288e2548021144529ae010896100e600ec98c8cdb1321298614e806694a7343c62e82e319292946528881d27c1294694f88bb27d2316c62882c707120a9a527c03900c9223618b831505622232526c1972871292601582850e8523a618b8315056623a2522ca8b14fe0e945494a23a872565c97281971445290e6148c1f05c6308a1c8c39119c528de5c28ba09447337c62b82e31911223621e83e0904f07b40b4469184fe2f32346c317062a1e340d983e88d0f4a4c164830fa7060bc2171c317062a288a0b0c31706362bd202fc5b92de5000e00182eb00be01940b041a7923222320b0cc3900060b1c0b0800305d6017c1a4834705c60af4530405f80060c5451b8a49148a205c4e6805f034e0bc45308a710d1a094453c41a78592209a02fca451022236c524830f146e1a44665800305d60d1c19e8317062a1a1c2278a43149a0f9402f81a70372293c26a85cb0592375a527c47f096612bc83c8d47196a5014576405f8d0e291440888db1492332c527805e949b290c522881111b6205495b8a49061e1a4466580030ece1e3402f8dc91499290e0018a45102e4abc4e68a4919965c2ca308dd68d0f291440888db102e273451b80030d8e250434382f12a86290a343c687148a204446d8a491996))) (q (ReplayFast.packedGroup 6 0x4a7404d82f306c60fd4abe85932d3a1d344ae4161902e4abc94940638966197434f9273059e259c94e809b05e60d8c3a383f52afa164cb4e895c80bb0c5418d816080071bec3748349067a33bc02e80030cf21afc35e81230d220a8c674873d1ad20d2c15086331a5e50fc402885f00c660ea150ccef14fa131400186790246017435f8cef19d20d2c6b486bd067a1ba439e834905461a44150804725961abc1f042a199d25b346194003982a33bc15080032bfe35a2150ccef067a1ba419386c50e7a017417186fb0dee0d24446878f0542183421985ff062e0c545418a8f14de2acc5588307075a219454b4433862a373c692876b14be10cc542432780ba33bc193833d06920a8c37d86e90c1a29442b848658f8e46b22b8c5ff14b10c9e19e834900ba33bc15186fb0dd233fc1a5860d0c0a296202ec05d0ae234e202ec2e300fe33bc02e8091064e19e40918d691a5e34cc13f803717390c9e60a832704fe55046b4432785d60cf41a4829d01220d1c193405d85c633bc02e8864941726a43e089a090cb0bac010807306920cf46198d6900764c6413f829d12ed017600181230cf2293c02e42e385c630e44328cef17ee282c5ae812294171ec46b448658ae230545008bf68f630b1c9a042e385c615c452782e30ae230546778a0b0f622ebc4328cfe8f63000c2668cef0df61bdc1a483470d8a0b74a6e8e8d2a861ec40f486330d72196c52e8be918022f74b9b894094bb538c69e8a5b89623322505c2e30ae230546778d6927522fba2b8c6790d7e048c67442e3899a33bc1718679024635a45f78a0b0d22296c0238d2f0ae24fec4024a5b8cf2048c5f784cd28ea4a42505c03b00fa205c4e6827f28ea0bc237ed36d19a10b8e3748cef0df6182c1758349067a0c5414e82bd05c50f8652e8a5b0c76296202ec961004201cc37d86e90dfa311c61f860b07c2307c28385fd09ee282c5c1931900ba09fc598469182462eea1a5c27d06920d1c19e834b0d2133be6a986c31a8633bc61c86bb182a351e25a96e509a5350e35d86c300c934fe0d782ba95232a141d28a9090a74e5c26a4683858e214c9f04623902e117c2d984ef0c461a0a69cd757182934ce1638c329a570ff407d888e972f00ac25a807d110e2e5c3a14d27a53e52d43f7814b8296556266fc02b2b291fce87f8cdf21f9117e3f9845e99c71154244857f0a0d1d963b293c2869b0d3414e444fa79a184a202c4050602113a576c66315d92f363028f5c966b0084043409f813e614a599c407080a338a597cc8905e92b5625a8bcc95a32b5459785590aaa2b4256acb33166a155c56a4b2f965e2b4a250c4a12c85127e24f8499003d348e0ed82989a3f12c45ed4d1d9bbe0a1478e4d1389ee4052687c48909361a4a022c0450145342612087e9089d0e4e1fc8392937b163c20093ea937726ec4de801e9a0f1244b344ce38076028266fc5bd0b7243e266dc53d0af11ece12087b2882b10541fd40b1890e02c2665cccb2352062c0bf90a099ab30bc8994ccba35245040b890e4998f0b1caae4cc59c6a37a40bd8e68965f2cbc2ad8b3495cb121c24585b084d7101413597ca89cb2b942724cc397624a9a659c04b098a5e5a072c0e52cbd2ba624484990af50cd60b98f8c817f32cc5748335031e02fa574ccb315d133060428e42997f1234c2f45958b2a579a65bc12f08f932d639784092f9532ce6598cb51da205fc76e4cb582ee4c4a659c18d066918f67e291930c7a399a658c55723452bee3b7819109ee2bea5f6c4bf27fe4ff403d8b979026125c4079273172d2ee629185b91939249e0378bb9124e2fb2657d6ad27d132b61428ca88e1300dc38490609957508ca254ca5812e49cc46c96c69943074c5e2458d896a22e496e9273118a237495995bd0b1a13423adc75b0f591c9e25285370f021c9c48a4c9d89ee4ae264ac075099a4ab206cc17901b1324624695269913619443f4c85990a460c13e8e9c990b09fc1428e5a813b12ec04e4b77a4d60a9a04ec66701392d965b283a516ed320e37c86f30a911a063318c710d0131fe3028601229d17ce00e824f0df21bcc2f9982a8dcb1be4372850098fb074c0e590e8813b0b5404e443384a22aca0dac1b5086531c6529892a98db294c4804987896a261cb634c67805612d4630c4d303af075ca9e4c5da566541cc3c46858ef21a143c396d498b722eca964bcb83d24e12384d4e92b2119160188bca82af18940ab443389520adcb62422582fe4fa427b822486e30dc4b55442f8c8a4f8a199c433066610ba1a9c709260e529a09fc34106a604fa441c0312e5518f6441849717a218f262bc8db128118f646496ff25ba125c8ad958508ba18f48d386c9256246a2628d44b2a0e5b62626c27d04fe39aa5f0c1cd17c12e9e3e08ba6970b12945c24c4b80ee4dba617c2112e312a1e2e38cb292933a2c5434237846e25224b3c4c112cd2ffe2e98bfe911b06bc4464c2d81765242496c1f7125930a601e973298470014a554c1b8996465a087c10f28ed30560918d6e8c07180c92d4c1180ee51b21c7c311071d303e25e960c981b060cb26421f8c6a087a465c49d2931037655c861901ba232a603c1e912a1300e93992b497ff14dcaa44bfda4e62314c214bf3817606742a181c902c52fc62c691a497db2ee4a0f4be3899a029417093d297c3) (q (ReplayFast.packedGroup 6 0x30e63e882e8986745e460fcfef00723a4a447d17b0e773fc401c8e948c2b1c1c39d43f381f60fcc44743cb8aea18520acc159081a0f2a1e3c3c70f1d249e0118926888f08ec9db430386ee0c0c2234c158a6e15fa600d01700c63bca428c14510a12fde1af96ae97df156c80b4be981aa03444d74bdd8e52098469543cd86de0f342244bd58c9e11d20bac7690b8a05d220fc4fd09fe107a5ddc4252f652e560e994d890a71714429935c920b5a8cb05486d920a21b25c9c49d197d2a6e29d87550b011dc625a87dc82eb4cec3ee4063972605d40318e32831f175cb4f40638ee2018c0c08175213a063c0c6816b172a42d43c6972f087a1b2415986bf07d656ac365840f0e82438c86d8a9b21c1018e0ba8bbb17aa01940318bdd27522d747cc4bdd82ea2eec03298011f35018e5ee90df0f6e01f4a718817101e16cc4e6893319363e4c85e895521c2018c33f4bdda1be01f4a7188170b6624cc8718f93217a12d44aa87dd21c219fc3dd89668f6b1ed43f54bbb831a05d40c0909d1776063a5eac175214d2eee5dd90b4864309fc1904b9397261dc25e0c2c7258d2e4e0c7818d032a06040ba909d17262eeeb97878d17765a54be84bbb8b6e436c25887dc97272e4c0ba806530023e4a5c9c18102ea42745c98b959402437a5c9c2b30f1a5cbc36586bf177654dc0de88da96f32e4c5ca87c716f12eee8768d29037a12c4b45418f82ea063c86c4baf86860cfc1064b9d81aa0c8a1a9c36106a50cb638f832c8d5709f43554b3183766112560c4a92cdd2ac63aa938c811f129c047489f8b4e57b234ec2610d3a243a428c3f9265e0784428889e954f5edc0f4801101412a5e21282f2951f0e841f24a858a6e5a9a541c4b5194929f615a96be91bf13bc5ff48c785f64b2a04bc0af012d21b646f960a8c6b21b48d591a1032a399c31a8f252ada03348d4486da342065473386351e4a1b0c8d3956d235200e45df8fc48c6b46840ca8e67007260047e24627858e50c2036c04108e601b210fc497287d070e15d8982832b2a0c7e28a7d1e4a61240e19109043e468c31a862727fa131c02390b5208e501c0f4819524b251f4b5e421f94fa3c9410f8a5b23491a1623e9602843f2a0c7e28a7d1e4a612425281c3221201d44e585d30a6e142c49888c711b654dc8d58b4f2baa464a0e1c21114fa3c945418fc500ea01340e18685208e04e441b89a3023a06044d591a310222a3c46d886c8387084453e8f2515063f1403a816b00f6204446d821f2db2464c8d28453008e21b436d81c290db288ca9b91aa8d0b29f47928a831f8a01d468d8d17150a468c2528a8f099621b429b90b502de4c9427786850b012a3e53e8f25167e4692542ca7d1e4a2a0c7e286272a3a42d4258886d234929f65418fc514fa01948ad838b234e1aec1c891aa94fb2a0c7e28a7d2212558c85a86272346276ca8a800523523c0cb9891aa94fb01341088a7d08ee18d48d18aef208e04e45604a7d95063f1402395431e060b148d593752c7629f2346c2d50d1a5692541d6cd22b612d426988db1176117430293b114fb46a436491a694bb49ccb09492b8b6e27fa313cd191a2a189c7e2950b12563c94528d55327fa577a495c6271f8a24acb66915a9257189c7e2950b221224ac8d484a925ca411c06c8841088a2f52495c6271f8a346468a8c668c4f18d431391a90c7b51ccaa14635809a464c31e84af0c6a42d42948627235223ae33197be8c6b464c4758f2527fa18d4c3a9047221216e45e048eba32600c4026863d2ac6442441b9605208e236c46e88b3817606740128c5a8e9b49640f481950926495a313c8eb0c4e22cc8ad919300625234012874d208d23ae79295531022236c4a091931256456caa19537058a46ac94888ea92573c94aa9881111b625048c9960b234a011caf48f0322125d848d548b38c4e456ca468951004a072467a90468c4f189c459866723560e2c475c6bb234d189e02684a900e612b425884b3095e46948d59193286e011c31388d38b4e2542459c529179e224c82388d9148653ec884488da566206ea83894085130a24b164749ab72076c29780af0e9220723a6c0af27464fa2393c8b925ba559c46e85b730f1127624e9447284118b62e887268b0f2ab410445358056502226dc2c727590c3e98b95848097012c316846c85ef0c3c94942c189660b24949866705ee5f1c1608871255e4a7c30d860725ba2384497845b099e1a8c26d854d0b0e1d3429a46ab8056561440d929c85430b3c490892b0b660a8446986ab11c2259c17987c32c0104ee3b79772820b041409d48098cc6202239cc47d2b89087610e88b28b2b1c1c2ca88eb0e711cf61bd873c90d71c5cb764865879e5cd23c7c15907311bde38b92ea8887138c59d43cb8796110a34fc2972ca91a460dd95f48c6718cc01f803d2f8118ce034806b052249c2306c4b509663b322ffd3b130ad15b62b685008973199c25c88068ae3197426088068867181433192b130464a9c46083ad2bf10f863028aa680ff2fbc03f8d2e812f4cb469387f1103a21c404b81492ab10d2e11c80a28693011c2639724867b132c2e981f527390c9e26380472b8a192423840038006354a18dd26924d64f7a001c1232e62000c6cd42e390d62534b5b42a38cf20192150c4b30cba2484469869f12561aac93982cf12ce) (ReplayFast.packedGroup 6 0x61414d40f3897a14b206ac9a5017f04ac32680bf003a0034009801b13421f144ca40bf872602fc06a83790bbe03cc183842b1a12101c3c740f3872602fc06a8379080a2634229847b0026007423a864904de11dc2ef8bd508aa570c001876513521cbc204842b0b4a0d643618c290f5e1b8c19780ce81ab26341c980bf001a004c22980fb0e16352a067c2a513a102fe1c98201093212241bd80d506ea08fc2c080bf01f603cc06740fb8eca26a2067c435074608fc00d83750482126411c816306f61cb40098519022a0d6412d930d130a503400d800d01de12640b180cf138a26bc4db89ef028a03445f740cf8622006c00680ef0912022424c8163042e033c11a855b1362271c504835f01f62fdc1fc8214846b30040a28972842f0c444df89b3135627041fc835f01f6263c10ac72b111102fe11f801b001a090407784890112126411c81630b6e02fc3e340d584021d9424c84550922114c06a834f068e10242038403093610d450a89f5139e16c438c851f13e228341d68bf081e71ba439f40d581e608041bd8449079e003400d821707a60f344238d2f07a60804671801b078612640b383cf003a00340098ba101aa08544dd40d588a61564600821509ba033c11a80d5028a27ca26ed0571dba538c83243cf893212240d9857e842f080426e82171a1e004c248856f02d608ec11883cf0356028c4ef89d913c226b44e1870d01f61acc4ee80d30aaa114c5e68081101e2314ad48f812b7a415a359c4550e2e141a2b7c765040215bca0683e88adf006c4f38a110f7103ce21e820106f61d9424c8489001a006c18384dd25021acc2b7823113ce357c0b48a6b01e615e40e2456f89321224006801b0afe507c2b78d5f13cd15be24c801b02ce15ba359c201087a0c1c94084dd046a08ec10084990912003400d8163048a15fc43580f50adf02fc4da43938ade2622100c56f131204ac4d087c50eca007400680130036265409587c50f8e05ac1088499003608e4120816312e626a44b582010f722612100c0fb08120c443a583af07f20e4c428889d0b0a2b6c1008b8b0d662674130897c8f8f2e8411f896e8f73102498647658c9a26943dc812a8937126c24c835108061d92326c2170c9a35b4503464d8c9a08543268a190caa2754a06825113d919362b78d6d13ed15be3e389a486eb003422a801b10d61c5c535856f06ea356a10bc64d042d1f1e3e38be99ada26322b7c4550ade35aa067cbe913de033c4d8484781ea21ac07647c18f82211a50dc72f0ea6000c9e145018e3a11542804a11adf225fa06ac9c501aa271a3e0ca1b142a1f045084a1b8f961f0c50d4d6f8ca205026b6c4530ca611d23e3c7c70255146622a84530a3135ae38b850099c7126438b8ce2857f022415f4d5d92b626726adc0ed0a09323e647914c8697004c248834a95fb115c22986af15f9354e12f88688adb1c742b647c78f8e26826a5c06708ed16861a092da8a33168428c4d458e5e1d4c9e14d4393ca18ec4f04d3d893612443858377080a1ae23dcc7b9134134962298d2492b7256c4bb421788ae085a68ac03129b504ae68a812a9a674a7cc184d2b8712624a62dc519132508666a2944d04324e4a4adc63f13411e3e24c84912d0a16d238ac2d52bb5085e38a861082573d5c10b812b24261224006808b0f1e0ac4432c43323591e3e10b812b2426114c8e1917f00ca1a0c7f4412b842e04ac898800d291a565c3c78d2b22fd202e45c927329491e3e244800d01160224a46967c80af00c413e831f04a6217443187ed1016230402b80cb08b51376244800d0115112e40e8c5b103d0be63918330842f003426e917f291a13748bf82f902561224006808b01120ac48d682170f1e256c4c2898910ca112c4c094ab075a1e4c4d2421792e604ac26e917f1a661224006808b056246b40448d431312085c69e896b01ca26026a1c489001a0c1c0454d3d92e6007400680130036086c1d989952d5226924adc489001a02243c7898507520e944d289810f265aac0d2895a85f3122400680130922028c965808b01120be41e382b1131226148d683a9074a26944c087930e3e06dc1984d338256455c09584532ea6448a26ec12b05d61374699812b09ba114c89184af05d61224006849109a6236c46c88bb24e634f48d6844d27c23ec46a18e5314824e0404489890d1e1e3c4d283a91309350e095845309ba5b448914d3d967206d48a293e920650d56398835106aa1cbc9a14d2f8912003404583d30111137669782eb0dae13748d68489001a022c044898d07b2591c32b8d399302266c128897689bb0bac09583a309b934be09582eb1a5e0034acb4d33a2ae01946a38fa689bb113426e4d2f889a34ae26e91ac9a5314a4be24d2588ea2632095c489001a34944ed92e50255349668a8f569a3713dcac54d1984fa220a68bc45308ee263268ad1f708a6538c8e74ba1803a0034009801b132904ae2818ba113210126095804883f730bc0fd4cff8082612a677c2d516d133a603b853d169d32962e992f28eaf06640f687568acb17142b24c9b986a319ea8395369683146c5a093ae8fbf12c4c0f473da10a16fc83e45738fbe1cf22b3c5670ae652b2623c4bf11d9112e4ad844a987f1a3c3ed8792931f034c5fb470b86ee0c2421543d18f721d1c385430187a21f8c1b78301131d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264422b845502561df43ba80e513020d7407383a5130a0c5c0ac92fd0dfe25cc4d487330e5a264c2ca89a081cf01ac06787750efa1e1407340eb819e01ac24c848912de15ec38e821b02561e143ba80e513020ec4073c0030469039603580cf0eea1df43c280bf08ae115418a86ff068a0cb4072822301ce15d41268ccc81cf2ba40d68ccc81cb12642448969141d033e035800d0912033c045808907be126400e84550026124400d8453132a1a3c61f82bf13421edc3e880e713020394af2875902b2250c1e589730b624bd44c896bb18b5039e067806b09120034044808b057e1f444d480bf13120f7c61f89a10f6e1a3c00e801b0026265438f896901d61e544b589910e8a0c04b5a40cf80d6033c073871304361f6c09540e7803a006c0068013132a02fc4c482eb00d6115c4d087cb0256039c4c0871f0d961b34305899b060a1c141b640e7817e26244d083670f9601acaf2894d0ffe49741f78973130a05644b7822107620cca067c29b0256071c100806b0fb61f4417e80cf034e02fc035849908aa12440728159049616c40738295134226a44b98991060e264a072c01d001a004c00d8995134226a44c280e513021054af241a780d60f741b840cf834e0bf414d806b0402033c1ee806b0e3e04ac3e887db0006115c22a92fb043a0d1437f874513ca27444f389df13c20c04b5c40cf834e01ac22b823f019d0c1e1b38594843b115c10e41a780d608041ef930a81d703ac0d3430187ea250c99f80e50f450a6e05f830113120a6c4cb430180d61c4c10d42bf87be284a0e3c301038e086e1718996838f04ac0e3806b0fb626820e3c301040201ac10d812b038e000c1bc816b0ece115c22a87830eee2f7c9908cd884371cd415f41c780d6080405f822301ce25a44cb89890f6e01ac1b3821b13222604ad789730e0e25140ac888b130a0e9419180c7038e0f7c4bd430180d61c4c18089a1132e04ac05f87cb13110c06035877b0efe0b0c4bd42fd817e262215fc0bf00d6286c3e042018402000c00e801b001a004c4ca82bf05c604ac035849908ae115424887771a8a4d7c4d480e51b110b8e05f898900d61f0c50d89a8857f02fc4c4806b0efe1c4c095829b8f962682100c06b0932006ca568200846b007400d800d00262654035849908ae11542488d450dfe26a49af80e52349080610080bf00d600740068013003609241ce8985131225bc4ca83a70a0232c44c84201891e25ba05fc06b0fc601ac00180bf0e3a35144d48201046a265a132c06b08aa15b211ac06b08aa15b405f40e781ce08d205fc0bf132108d638e81a788aa15d428340bf817e01ac0d3826504690a2e38989a084cb1a5403587530e5e09c422b845500061ab437f899d0e361c4c38f895b133626844c0892312962ada0d3c9a900d6115c0d3823f8e3608763458612834f069c100899717d2268405f845313362634320821d12fa08fc34e829b133908fe5f489a1017e266c320806b1226250c137897b12d60c1c1ea87b2843b02fc138806b060234e2100c12b00d61efc4d0823f0ca626320d3c7e300d503961bd83ce817f25dc05f806b06121f8c4c686570da902fe4bb806b08ae114c00182650fc60dfc69e812b1342039405f8d4481cb26a468387bf05fa0d2c4cb40bf80d61c7c38d837f08ae114c132823513fa2e3434a83a307ae0f544f189d913ae26d44f08d4306c209841a381a7121d01ae05f8375001a004c68b806b1a4a194c4d040d58c0a45ea05fc375001a004c68b806b01aa0afc10089a50f6e013405f870301ca0f4c145917b043a193c3028a16857f114c14dc64908e90a2e1b5825f0c7e0b8c14540e586ea00340098d1700d6035410080e512ed080622986c708e9039614d80e50e6a035420b87eb01720dd4176897d15fa345c00e801b001a004c4ca89a500ce5a144c9899d0e4a01ac24c848908aa591c4cd8d39122226442bc820085371cd406a89891a4a18e4363829b01a9087622984748403155426c921b1afe080496840e586ea00340098d1701aa01ac22987e917aa11d431c83d3131203544d2836b06ea00340098d1700ce266c4bd821d04a225bc4c083d901c908761da87b70e061cdc4a687ff128a23dc22a87d713521d1c1fa83d1085a1dcc10e8991030a25ac1a9891113010a6e3db89a1134a1c0c1ba897706d61cdc4a1933f017e0074006801300361f643f489a9132a0a6c4b9837b07f626144bd8489001a0f0c1e382be87f31804302918e86f716142c5837b13250f4e1ba8976879f163c4b943cd9c9e3a7c75394a91c450e4e16482d51f690dee22a84530226147a1bcc2b912f50dd61ba8d24844700740068013003626244ca822312d50dd632b898c817f0dd44d280bf060b1224006801309221b3436582ff060a4b2c0458d6f133662242184375801a004c22989a5017e1b34647436d8e6a25dc175845708a61b14317914d133a35740268d528173115c229825d04be25f435b899c80bb01744fd4049817201220c7c1b3031d0d3e15b8b30868f1c445ce432f8ba22a12188c0391ccd0a961b696b285371eec4de426f86da185212dc0252aa1090631a915a847f1c4c2b9423989ce227a025c4c5009508d620487d4817f1d9c05f421788fe1492064d265019104c609894c4842b12f4bb642018cba180a0a2c48d119504562e88ac281f7) (ReplayFast.packedGroup 6 0x48fc1c89182824b0f2c10a8125119e085cb0288db253e3d549498f16842f233c2154125842a01341e58217155e171cb0288e111c62734419848f1eaa3c9478b8bf917ea0492247d60511b22abc25783b5207245f4254966f20de429a1dad60511b64a7c42188d9155e0ed4247929320f10ed6b0288db1176117422d929f25260ed47f9448f895259bc94991ab21c25e04af584cb244910ae7af83911e31085e8ba848f11b64a7c949921c842b0f2c10b842b036a0852215c47707963d342e38a9f0d8e178210bc217155e581446e84971c364a5c81c4217891e237424b842b1d1d08561e584912c0a236c46c88dd1176231424b84a322b6062c72c917d19da33c410b82150d8e45fa251c3cb08ee12442e386c7093717842268b6d0933108c43a4491a2ea123c46d88dd253e125c94b92931d41123ea9b921c891306140c5904c88f709a400f44678632580222bd7b92c09115618c84d488a70c7c3b683c0866b062c19a4449853e321452a442d831605cc71643b5ac0a23644629273006e314454187e70b060ed4ade442b80624a5ca1d903a87970f2c88b400d801a2a6a20bc00d15611056006937a820b0034082405b801a016a205c00d192910260069444880b003451143f7801a4c421fac00d19010fce006875487df0034a9c43df801a30421ecc00d25450f5e006929887ab003425140df801a037a00fc00d003d0f4e1c18389213e42721e8ca8722890f2ea7183ca803312bc94997c710e24abc29092dd11c2116c00c84ce879f20f406b415fac3a057a1e5c0531e0d0ee6ac093f886cf0b1c1dc405380a6445a04bc037096a025a029c36700a65d4c010948d227102d605a953680a7445c87d813700a50f0e63394a487730e245bb942e83b3199c167954d255e4b0494f8823112a21f44978bc5253a50bc29982f306c61a8c0ec969d084a25721b8c4af06e10ed6af382cb260a243a029c0531f4d0dee3b685c52c9256ea184c1db04350c0629492c885fb0b1c5bb93e0842b56843b685c52c91014e180821500720bf478180050052523472783091c922bbc5d694ab1c22390484e8389015e014a184c301042a00e417e8f03000a52347278e8d0392390c1bd8e41056202b40438e1103460c221bdc663095e5c7484e81fd1c965b3c490880886eb06fcaac4109801a587c26694b3007600849f980a500e6288c104834302121aec530421586ce008410a959700c90bb600693f3095232540ad9438842b08541b382ed042a0d9caa78021007611d494442ed85da0d76254806485db290435d82ba85471d8c1cf4215854632ec180835d094e2bbc10a8e4321ee448488f90250042587ca1c9597213a05ac883831f05da54da10ac375094e50e40dd816b2c3e427401d8aef06f60dc4810915b015e0e2410a970921fe0dfe439961126a260421bdd09d15de4414818911306f30c7c4a082ed8712236c46c885f1146570412982ed07710d7665d830106ba390c87b912122325f1c2948523213a2c9c88d435da2760de41c8910306ba1fcc87f823330f10de61b890fc86eb38fc72883718632134a1b3c3011c8d0d7688284cb06ba565c8ad8365081642721b2c6670a520e2452984b886bb001401296110db64252180d11729ee0c0489b435380622364171834b91b20d4c46287292dfd0c061a586c306010c5615894d286030c04b98913a8603445c1b38315222e0c04257836509a50c061a586bf0696445c1ae830129ee45421b3c36722710db646d88d911ba22ec24b978908b50dae0bb874886cf1b241a54365806212bc46d88d911ba22ec93988c505c6125c3f392b32dfe555c02a826107fa040c394828106762264479891d06ca1a6444984df0b22143a1b2c92308b90c568a78c7f062a11721b0c4af11b6236446e88bb24e6231424b87e72dfe085c34c889286bb3eac63d8fae86a700c425788db11b2237493988c5092e1f9c95996ff2aae015413083fd02060a044158899109e247430f85e9112e55d429481e086970d2c87d434d8a6e54921a5d6d1222d0d1ebc480f32f1d0d1621282f486671af48bf432d8cc60fdca5742d3a53e0fb4a30970929862024169875111350caeb648ba8862f4ec418acaeb287d0c2667a909c860f1b9c2a44305af7a10949b34301810a445a17ec0391982394217bc2c904fa0bda171c3130fd90a861d1839f15b10a6e0ca8e66852b06dc4c1853d020d052e33192b1118222e4957889302961fb2106c0651f75041e05d802528e2058c616820d175e041ca16832b01d90a2ea838ca084cb255c8ed423f8a7a5b6a11ac36507e624e2031c0630101088e111816f2671088e46b909c844309f41429188843b1974150867c843716e462e4201949e3fc20e3c4af30f253a423341a791b225020acc2332c1504aec43907681d744e408e907681cf38e474f8e4f130e3822072d00d22b605fc81d40cf88ba4fa45e640bf917a468205cc1a30f3901ae1bb834d06050076167943080370b3c4824013a9764b7c9a9400d97d20034009898c801b0994006401388a611d423b804d0cae18e417e89a11322004c4bb8707003602e41768868803701ac0018d450e3e2e3422984750cae2f544f489eb04a2274a009c2fd0026282c0954013801a1f84035400d817e262400e800d0026006c4ca80cf00d60b8c3e5828a819f033c03580eb0aea)) (q (ReplayFast.packedGroup 6 0x14dc393845b09de01cc202869515de14649be85b7038d146686f85f120ed0856ba982148783132429b935f094e01cc1f78675036e107c64842158d2a152c1e585190ada15cc60f854b0d2a15b42b983c115de08522b9c4a30b8248822b6c56d0ae61aec39d45738ade1aec7f8456f8d7601922b6c6950a96128c2e0855b8d76488a28cc3cb0ab601cc20285190e75156e03984050ab301947f8453398463c0a296c4332349149e18f893a89f70e2454544dd87124eca1e0c065200908562538073080a08540108b3902123ff47de8f851f925b64211831f0306236c42188a3117652541e0845b1f321d9c2779666842b38847038ea508165b6429e88db1c6e210ca4a4019aa82049400c8215078648ba137c4af2b162504b888bfd11b10856092801907860f2c092803718a208543c084a7244a2454a6a84ef034a116c8708c03117108561e581c7039f172c91941c7806e314462e9879038e073c46d88d9117649cc462845b08ba1f9cade85fb04c2038c982861e8033006410a8ff104de00e426e426f84de129c15d81bb28723a52137c4a714823a5210acff1245e021417b917a8033085427d82b7056a0f2c1378781094e0064293953711b64a7c36392931865149e7f991ab22fa587c08290e1244a0e362e0838c84df1e04253854b009a09bc0db829b29aa149ca9b88e1139a2edc36391788a4f128c28fc5c1244913ee2538a410d96129c27d878100333a5c00c8e5889f70f2c4c1826fa9ea00c494b943b2071085610a826f0a3d0d1e24c917f084e456a137c2b5056e11341e5826f068e177c27d837122fe456c2e58427152913ee22684e730f2236c42184fb09322a521a3c2b7056a04147f98fb7187630dc1a381430581041601080730406132c577803b23360b94864834104ce0414033426f856e0ad4137451f842a149428f956d1d2e02147004525af4e126a28fc4a7148209ba1a3cfb71f263fccbcc8fc484df3a5c74c829b1776396210ac3cb0a960d1c15a821504dd0d1e2a589830a320d1c13745198a9608562c282151281143e25380730a6e132c1ea45018d122e4a181cb3306050d1e2808085068e172c2e09002868f00c425798790c8a071c46d88d911ba085408e87290c3622ec462849718be307422d95570c0e0d1a283c7672ccd13ee8c6915b1cc6587cbc090b084df152c28084fb30f209bc46d88bb093513ee25785c1042a134a137c4af0c8a61e408e88db11c2236446e821511762354462849718be116caab92970c0e13ec8ad917f11ca109c3cd894504dd140625184e78b96170492744a3806212bc32281c730f2047446d88d911ba085445d88c5092e317c22d955700aa181c473449b8f1a0adc0dd987c8837129c3c681bb1829074694f954c824b0f2c24d841b024a07447a6449b824a07447a942d386de0ca20b4c7a7054e16d41c1810f02d109be13787ce83a307441e5841b05a5115e22b848b2cdd115e0ce80bb295a28fa1dac2c7254107461e582d3076a0742215c2b103462cd21dac4af29f62364939963f0fce231401b8c510b8e10ac0e397652b7a17ec171872904c2038c27a88f10a4e246424d950083a308040e842d3aea6486a0e8c3cb076a128c16981d108ad0b4e1e582d308af3ab420dc60508550b4e1e585c7095e00c4b02845711b6236446e88e30c8a231424b8833023a048408d96ff2aae015439482750836139cb4c82e305a5139e394929f09c30b8c196441ba00a463c6e1908d010a494405684cd1d1a46a40e4818b2bd61fbc11484e1083653ba251c3b524311246302814108f22a82109d51f0a4252d20e8d60511b249cc3f388c52dfe098439484af2aae237424b88db11f653fc0e781d1006e31442e39585287a0b8c140821311e9123e3b7938a87bf067405d8c2d07bd0ed625783cb076a171c557960511b6236445d9273118a123c048803718a22a0c3f3963f0b0656f40e481d104c21ca425192b11c46039ca908ea6891f0f2c1da848f0d86581446d88bb2562124426fce0909bb02147594491ac0a236c45d845b09e212bc21585fb0c0e4ac446e849711b2231455785c700621914b7f955700aa045c08d82750922148c26e8ba5201113760428dd10bca19ac44b44918e5213bc07188f11232187c0428c491f0e13d412d866529be3e6a1dac3cb091e0ed41e586c305d6124430280cd256236cc6d78ea11182230c01892af101a565402a8121023609d41964491a48602147fc448f8922123a251c64508b60b8ca2a95e68923581446c88c524e6236c45d8065095e10ac95885fb08b6124401b8c510fce58fc2c195bd05c6038c394826109ea23c42938919112e126e332861e8923382422b8fbe891f085c1dac03718a2250446d821511764ac474f421780ca55047fc4125824a085cab686c91ea1085e1e58217024a0ed424784910d7e3db2248d60511b249cc04294a51d91123e3648124876b1afc1e586c9095e53ec55783b51fde48ac7498d8b1b1e0d82215d7212c090ed60428bbd211d085e09286c92431085601884af11b6236446e88bb118a125c22d845d2aae5764a1d8607306d04960928215042e1aec7a842178796171c55782170d7a06d446785e10a0611dc5c08b9f08ae386a10bc3cb0b8e1aec23a91790d7a126a10ac1250d764862092c3cb024a08545578f5122f241d40da83b4842b) (q (ReplayFast.packedGroup 6 0xbf6052804d01fa118417e850308ee0ee427b8179044a2bc40d7829a8773013407e907729ee040483a42fd895e346c17e43b584fa42b217ec04d01fa12bc80d94f702021902170c0fd020240fa052c0fd08c202941708e8f2ada486a170c50305c20084ab696232352437c112907685c311dc54e84f71c35086e01b83b881cb4204ab68e1c814b02942da90a701fa2e7c10d942b01ca3ee481d8037015e4f1210dd175207221042dc9176814b03f425785e5014a086ca1582e1202e3e54b46845b006e297445c42e181fa086ca1583b51f25086e86c901527d24b74b9f90da814b0294a15821b05c202bc31f8fea85c303f42a78f80843712bc68d942b01fa3dfc07e907701fa29e417e9046814b048c10d8645015e18fc7f5803b004212bc6c18bdb06e2486490e8be305c202941a189168c8b03f4838421b8436210411280d90b72139421f91a4843703f43228f7f00ca29e483990472c160dc446c821b20f1191618490728bcb179474740e581ca0cce420822501b217148ad843f22fd039629480fd20823ddc53c915b01ca0d941bd8333208516d607e8e611cb629e42da464197b640622f2c0fd0bc90ed607e84af076a346c80d43b5993603f42548a79287205ac1da93e927ee22e21dad01d201e0ed435e848306f6407a31fc0370c7d153e07e8c6b18de153a17ec38905f918fe5e493e081fb2bbc07e462f903656e230ac1710c17072c95a83890ada2072301c1cb071205c4c4944f58ba60f02171c8d90fbd040603c8461024a03f418980fd0bca01e4230812514f2558c080915b05c6089485342e381fa40e2080c031095e4a5c13e88051006125c3f794cb1176231417188dd0bf6116caab98792c161cac080854d312213d22f2c4af070916d6709915b044a38aa1c2cd1b1c350c4e18983851c0115060cb941c870b3edc94b880511764fa47bf431384220c4a1b0c35309a50c4e1b083131c260e1440593e8870b1aec7314313806e4f841da881d103e49cc334866b11761fbc46488d927d2116c18995bd2c162e8c1c24449853e09fc52a421b899a57aa0d3c9cd2be503f60d380fd0436112452785411ff23fdc2d2c94111b60fb493145418a825d5405684490436069c91e8433235d1506baa84490436069c2f2923c889303f403c846109522a6414bd7550249086ebaa821b034e5504914421b81fa01e423084a91532049423084a915320a5c02940fd80f212bc23080fd024a57f410d807908c203f4092844929ee3a7a10dc0fd00f211842a040fd8892069c2308479043603f422481a708c2124491e40fd8892069c230847901fa086e0a08601154103f60d48449034e118423c802501fa02b42488a39235205fc87780bb2ac6543c5a49005248a072410d40fd842211240d380650b4a40147038fbd019a03f22d2c2110892069c2d28361928223bc3fd872906c20d4a2d2ce5f1a8e3ab2224c1a7004a1694a46846108f211222d2c07908c2290c2a0c12507960a5e25782438fca53ea100c38b1cb5069e03c84610c7204942a08a99095212342439753052e06a401282010486069a2a0c5410d860a5a2a7d3e1076a207440f86690cd65c4445d88c90c0e116cbc795bc8a830a5c35d85412ea63a54ba996cd22f51506ba9807908c218e409281a92ab615621e1cfbf252e3822121c12f24e6231495987e70b0659dc0e482c50c2e004401e803f04861ae465a80ec83ef122c24387ab03ee16d21b4c4331f8d0cae0328df8850f01947db40fd895e134c46c88c52aae23bc46e849711b622ecaec962b01fa0a1c195435d89921692187c54107a90a5e03c84610c720494aa08297061e2a64254922e861f0a5caa0830f0c063aca14bd541061e01e42308639024a06a4257835d286a02b48d48369052e5fcc4b843699d3e0d9471c9563078638221aec07908c218e4092860b153206a41b4954106ba185417394a505aa20749398a33298623642a798788c2b2a6425482008c17550418786031cc2019464d8e0886d3550403c84610c7204941b48a99095246140328c9b1ff10da6aa0830f0c063a7a1a5c4331cdd0c3e03c84610c72049425780310c160c3c17580ad019a18541a580910c0a4ac4aca94cb118222e41b48275255e2314aab872b01fa13821a5c1a9015a08442578d990c364ac41a588bb125661e230dc4331f95185621991b2861f180c03286390c160334018807908c2049410880c7095e3664b688fc10c0a4ac4aca830f11720da493988c50fce4accaab96ff02062f7449c460b8c0601e42308639024a06a430586152ac6019405691a9009a118423b8a39243605fc86f461580621a347f8460ba45e180e03c84610c72290c09245f1ad9a3fca054c4cb015117966a391828b4b150433a83d48b2b42c40ce904286af5f8c47043518cce537a102c0391d41071e1ab8351040a4d8a092c3cb024a00640e3855a894716942ca41c7aea63d440e385cb1ea61af47ab41c78d2a152c0e384a30b2a3b0c2d2c6bb149d165635d8dee8b1f03347aa455b8ab600642c745919dd24e24769458f87863d522adc0190ab5162e01c8f168aeb172c2e08f688ab73d54761808506e23c5a00cc125042a006228cc11d1efd0ed61da93e0842b0f2c10a803718a21464ba9855b244115ce0dd8ae08ab700dc628855a8adb210c94f98928a3308541e597530992) (ReplayFast.packedGroup 6 0x786aa08ff08203006403c8461024a558c06580fd2ea607840808fbd1f0a381c9f48aeb252d07861e194931f0d032e03c8461052e5d540654137832246a2065c019032e032ca1a803703c204dc10f868d2485087e00c8197286a03f42578d1b20ed04de0f08019032e032ca1a921b0d2a078400c8197019650d4108814301fa41dc09b93e883c300641088143019a4ac409bc8b90b1a0782065d753043e54a410f80cb006e006407e813704de54c473141e1a4e623140f0421f843e03f4257831305c2410468d918485c30b8407e903b006e16d2170c04d095e346c1704313ad9a087a137ca4d1732121c245826e81975d5410f96cd043e1a5410884af01960d848c240cb843e1a5401b801901fa12bc25484090626460481d836d0b1a134422d845d0196153a189c04d0422024407e831306a6582c8c4421f81fa087c243848b095204dc137d041230a4fa42c687272315087e00c8a4d026e397c72d81011cc1029621990b8812f2eb44ed80051e0610cc7c64019aea6087c00c8097014a03f4230831706f2545435f826f07950de680d8285287e20145d6885f26690c5e10f8097014a01e423081252a2a437a137c3fd18f64072065cbfd0196200caec4019812e0de4052821b043e0064137956d00723e6a137ce391bea1afc0428e3a8033087c00c956d012e437a00cc0a506f2025c10d846100f2006410f8e390d7e1c2471d421f86f2025c853421b92c206c471594351c7105b6108807908c253dc00c4097812e05b4108807908c2169400c40978436025c052846107962eb40d889610c6a05dc25c4097812e029423083cb06f205b433c821f041a59847db421f8436025c0528461079625841bc816d0cf20cac01880af0a5e12bc996409782da025c10dc4610796087c052896102da19e41bc80fd095e09bc5d6821b0062052a137c0651eed087e0528461079606c44b0816d01fa12bc1dc8bad043618bc29685d317fe533c4ff421b886638520b6c379014a09bc18b869902da0134010831523521854447416d843e1a6418b852504de0844052821b02da0ff426f416d814a09bc2928699043e086c0b6831707fa02bc7048f031d1a2eb401481c909ba46a210dc16d015e4ad4a27821b103e49cc75388c911b25944ade91db1d66142c1a68eb4843f1a6418b852504de029425380fd043e388c010803928720c547c3816b0c1646a210fc21101fa087c7c38085175a4244a1f91a91d1a20140b88389039215b210fd2b5043e207a34cc317056a55b4292863908c211e453446659be654cc7c4431784de0de418b86ad0c990c5e1378379062e029429280fd00e617941bc8021014a2ce48ad8c750a49193eb1d8fc08c33180462f45e5ac7618048218c5f0bc90c5e13783170a491796202903c862f0de407e83170bca0ff473045e581fa0de418b80a500e615be1fe963b0c02398c62f84051cb90c5e18b8e128a4b09bc108856e87730de42f2426f814a11841e581b112c209bc31c84790772149430c863e8a4b0de4327915b077202bc052896106f2149434c8e608a4b1494052464f877202944b084610c7211e40d8861982ee28e21dcc379014a03f418b861884df11841e58379014a09bc31f915b0c9e0ee453c864c877302bc052896106f2199473083b9278e237c8c54665806e02bc05281b10f1a0adc9d1987c8c9f0de4052863f22b603f453c90408c7f2eb4a8a91a884df11841e5863f04dd19360328fbe8c7f05dc05281b112c2118425cc477147109be23083cb06f2029407e826f097218fcb308f772a2a3e1a25cc0fd014a0de4297903913b654540028f871e064244bd08877097109be07e80a506f211841e58619074606c44b084a7071211dc137863f115e4ba4545426f806e076ca9d95090cce09ba31fd03d2a2a422230cc9611c265454711456f88c201e409244498c72112227dc61927dd0de61bc8079095e11845ed801886f312bc1bc80a50362129c26988db11760fb433292f70a421d9c9de858086f30de486f97552da202941bc89611c6e0dc435d8e3a86f30de405289610c721184224c47905d618e4224437985d60de4032863e86f313ec05281b112c2118431f8a790c9a29e44b082eb0ade02bc68c83711cde05dc1bc464d85d611e414f8a3914aa05dc13e8e6a8c7f13ec052863f015e258468c8e0089f70bac3268065014a19344b080fd08c213ecb68870289f729e44b086bb25ce413423c839909f51936052896101fa12bc3268c630c9d1936052896101fa1adc32696cd0e070dc471246b7ad9a388a326c0a512c203f4039840527c2207c939849711b21934c3c85bf252e38843638e268d6757cc18f8389181a21fa356c81b2569046608c832c8d531fdc24196248d3b0c446fd4699850a220a345c5c7079519a60d7879c8c7f02bc31f4665af46134a327d2971be5193694b8e1e8c8b620480d45e581fa40e21fec6012f4902260108088814b01e423080a5052d02262549597038202221b4c3691fee00e474e436987fa008401c962306d10ff63618ea0814b5d4c05242fd87122a320f0d2b30fce160cade83fd04c2040c0f086a9109d029605282fd0bc919060bb80af07121fc4422933c8bcb191401885b586da25022a7c0310fde315a1dcc0af043616340ed845b01a2572a17ec0a5095e0bf468d804d01fa118423b8c7320ed)))) (q (q (ReplayFast.packedGroup 6 0x153417e83451f9e19b425483d7089247241e584490ab7457c8e3827f058e2e52279c345057211d45344453a55e49bc3014345aada11242ad8f3085fb16342548021287205ac3348a9912c22e64ab685e512aa1af417e91a123da45ac2299063068a47da229d06921a2483c18f84250dde0b1c7f142fd80e6140c2b282fd0b6a3faa17ec45306ba0e7c17e8fc509e63e4a17ec4b517b6469c83a90dd09ee0bf2229c4e50bb217cc7f68ff51efe114c7e245f3896a2f6c5d58aa48acb456c5cf917f08b622fc97692b70aca42a447e903a8bcb11248db86bb089247242b78fce8b1b0d4c7ee83530b1a1afc79f895523e21ec48b545998c025c843ef43538b3216344aa85e506a516662c68955300216622f2d4251fdd16d62b7921883f318040fc45a5a84a48621a9c6bf0b1a25542cc83528b2305fc2c84599896a2f6c7a8458d8d7616322c8c4b50b7e269ca7c458d8892163422485830892156a2c6cf2f284a46f22c1cebf1e6e15be25a8bda8ab701f440992dd276247222a7c449236d153625884b51fa5152665491708a4b0e2c77044ff82f65bc20a3c27f063e051a27cc4a50a7a102a279c2251efd13ae7c58fb91eee08948ad44df8712190405786a888a70644212876d276a22ac22944dd8712128e23c8b1c82132584084439b8c4e128a028c27d2c265b0c028881e819313cc27c839a80a3032402844498d761122062c2ed0112008433484a9018a102a26cd5532a32427225cc1af2869112622486bf094700648b54449803210a61c591f087fb0624a8c8817102a273442b83f388520bcca34822887875d0c64185490dce184205ec0bd017615221dcc0770176007a1a2c27f03220d1421293b908a50c1e1f983070f210e3e626915a86e30dc48d0437988f229521b8c34728ba43e21b0c29f22e247ec743920f04fa1db452f41ef86c23a1c1c58e56818b133403a803b2a9e4e04010943905be056c0e0942b03de17cc00f84eb01890da67a684f71db50d8613e828522e10d6e13e8d1c86a73b241c58eba86573f8c1c58fb4862f40dc97790f8862741a4977912a861f0b7455343099c2a064c70e42e1adb23a9a165ce3302fa331214bc475067109be0e48590848b1294b7e424389fe508210fc54d112d085e338830e80335d5400c421583d25592102c2051ff50496297969682035a3c7a640558d863dca00cd4e30202538c02a9753003220a202ec1ad00ba3292081c2792351038e2df9224819f0ecc53f4055819e538c02a40cfa9c60064b688de71282236493993e1019e085c4a088e1139a12bcac5837108c2538c092801901c63db47648f5b099a00ec27b92cb1dc20b1437e40e380321aec7aa40cf842e250446c88c524e6236c45d84af2b1613bcb8885fb06e2550423094e3024a00645e68215019e1f9c95985832b7a3b8c165861f0206358c48d8ef911e60c2407142179282236493993e11282236446888e1139a236c94f8843095e562c27797110c0e17ec1b895412da2048c23094e3024a006410a84a5043e3db46058c091d9250a401d942b099a102c10b835b1ec64e145e592cb0a423dbc2df81c91dee0b142cc82f1054e13642868273071d087e00c9541043e128c7aa421f8032550410a86bb1d99085e25287810bae336cbee857d0af23bdc770816b0926148405794a1270908560328eca82db48742dc922480b7093c02d411f83924e12080c0191ea103f635e922c80af17143b840559e2e006602b8055094e05b4a1c811f2ea6085408080192866137a00cc101042a118403c816d023e049400c83cb00aa129ca1c80fd095e0ff4a998d150cca5b6461186db21150856230807902da047c092801907965d4c02b8055094e50e407e8533042a1afc70483fd1f0d085602a846100f205b408f8125003214f41e5975300ae129ca1c803718a21afca0593b11d4e1324393416d80aa069400c411f80ae015407e80190233276c00484a7175a14f49bb405780aa0064b0f811f00ae015400c80fd00e601e4230811902da558c1e5855b0ade17920b6c11f00ae040407e8df91eee3f04018836d2a6d047e00c80552c3e015c0808055003214f4253811f0233015c0808461065604640b683ca8233040402b81190031047e2058fb68233558c7db405780aa0064b0f811f0202006403c84610232015cbaa855a80af03f4ab18a7900ae37ccbe68f88826f069429e84a7051e15fc34480152959046608f801900f2118408c95630892156a08fc0550032587c02a801908c2047cab184490429047e08096d11c01046608081e080af380402b829a8203015400c81a50a7a22340e48163001252aa065c5230b725924b054055aeaa0404065801901fa01e423081252ac6065c7c08c3d188204dc17594351ff24ac406688c11172230c1b492af118a203401896ff2bb2015412f811f023104de00c807908c20494ab18101019604dc7018b99042d04de065801900f21184092956302025b447dc4101895e1184122821f048a18e408080cb003203f4ab18197048650d421581412b5a169451e81371f0d091608080cb003201e423081252ac6065ca1a97531fe1090e00c8197286a558c07e97531c123e1c9f488c325ba203446e95d930f2582c08b85b70b8a091412681ed088a400a080d7550201087e12183ca8203032c00c807908c20494ab181011732) (q (ReplayFast.packedGroup 6 0xbb4b209543058a4d0472c42ed90c2088a16fc17d0a524d620efc2c500fa1f740ef88168447042435f822304fa3c5a111c0530446295435d847c8447014c35d829e842b142c2cb41df89024e82084c0531bcd031606284492389031610a805308921afc084809327fa03142e3915f04fa01f495496dd0e86205cac486070bf600b443188a909e2155c2aa825306be2cac41c883b11160c8c69a95d7100210641c383bc818b014c10a80c50d7e042426684f304fa01f43a188170fba00a49578481233a4b2a0d3c07d0f92135a062c449018a3cc403e8813092e014c2248e7317a23f3a062c449238a014c2248f31018a069c04998571caa3ecc67290a30aca29420eed5df2aa5069e084844914923f3a0aec02b0e8504262248e72818b112406281091f6645848b1983f27fa0f2ca87903482131124084844930ae4ec430092dd264623740c497bd07960574a058fd3127a3f6a0aece77127a39fa062c093028611240628e551f664584672806a818b112406281099cea01c47e840c58b6a615a03fc1db0b725422035c02b0b72582ca8488db11ba0db40ee81df1176125c22d958509e20a0413a94f080a71124035803900a6057408480c50d761334a59954f05be10a403c807f007233ac18582710a9105761b3806b00a605740d3807d102e218c4aa928f23e1069e01c916a82bb153c029c679024601ac01d8039099a11240ae84a905da0424a1c8a4127e6553ca59840b018a05ac15b81c9058a0b7c1e392e50d76088c0298e8b061608e413884710c2e069c89b90dd2432469c49485c70c05069e300891e80a7014c1c581a6844700e48ad917900724ec446088b910c649bc1118e8b061609c49464223a2c25fec85141a7807235048cc90c30616108c1c4829d06ee2a220aec06b02ba05a41b382fd12aa00e403a822300fa204c40892dd11b64ec42b08405243201f440992dd276200ec26681a701f9088e111860122f1088e108932318be088c0b7840521550bf61b3816912aa01ac1a2942b05f90d161b3806b02d201f4409881125ba236c9d88344873f161c051434592aa00ec2668075270a4b2c1a292192c1648821a2cb4f04720d121b3c16900d625542c5838b1ea10d16aa2886708e105a610a807d10264b749d886bb02d1069e2e383fc82d311248e4415d80d600e422484f902ba0d140fe8d7d058a05a44aa81a70b4a171ca8c881710264abc96e93b105520a9c2418383193a327c83a41a789f2069c7ad838b1e31069e2e38bd91ea105a616281a71e6201f440b89cd255e5c2c16281fd099a150c0b491ce868b057403584f9068a0d9c4aa839f0c1e01f21cfc9551ea10d9e30093b125ba2374a128c5f0d623d621a2c15d042a112403e881111b65b648e3421588923cc20d3c03922bd057603584f9042a00e41e58955034e07f46be82c521f644dc9a0815c834f08541e58955034e0bf6a129136834f1794784415d87163bfa035c15d0b1a008423d8b392342069c1a28ce912aa186417e817100d50bf6039840500422ce48d0956d1fc6480c1b3917080d70d144aa815d08f633a40d3858d00e6101430c802116724684ab6860100d63f847da827f04aa4a94bc0406b85fa0d144aa815d08f633a40d3858d00e6101430c8207169e14ec0108b3900e61014ab681cb23420e7c30f916f084609fc1c48b07160201ac581461f934e2174947916a8c33008459c91a12ada3e4485290d10846180413f82c704aa22041774615af025f24422447b868a05744aa91f108f655b40ae838b22d5182e0c496f088f705748f6815d068a25548f881a702ba11ec0c48f3e88f71804991815d1e7d0d4e372824e834f0bf4892815d868a255417e835300e655b4010815d0c1633a459c84050c2a069c7de8f991f920e347fe41a788f618049d8827f18be23040d391a48c2b3eac68f8fa88c1705741a289551fde0bf40ae8fa717b2156e2e38fea88f718647dd415d868a0d4c03980212ada255417e815d19d22ce4202820708f615bc63e855b00e610144aa92208c075744b8a455b880a170435e8347089a177c584415d868a255423d856f02ba48644c390dc82bb0d144aa856f08f60d4c25484090c0648d42e095bb08f60d4c2548409068a25542b78603246a17042ad866d00e62b7c010956d098a010417e88d924e623440ae4603868a0d4c254856f12aa1024910847b2d8e236423d85c711a249cc1a984a90812156c1a2866d00e62b7c010956d098a010417e815d8bb6057223dc34512aa0bf42b7913682bb12d429080730cda074c5b4859b058a1e6435e86b9068e1134584815d08f509de46d88bb04ed17ce13484708bcb3c2c78685b5ad5a4ec21ebc5cb0b8247821a2c6bb089246dc2248fcf0892472417e834507ae13cc1e5844904fe16d401082b70d7a2ce4c3685e116264c741638b368b6b09fc5e08f308ab7008405c44f38892457a1ebc34505fa11241eb8fcd234245748de9115084609fc16382ef10fe21f4408884310be4a7c9398603054e0aa485d83830902094c03e809b063e3cbc0e4940120a50f5e2248fcf08920d141eb82fd079613cc8e48073096a16d4202855a8b6b457c13f85b5232a261c85945b5896a57cc43f89cd10864a7c47094fb0c0642fa2b2d161130e428a279c34505fa0f2c15c86bd089a0d1c53343d7889219b427984a907ae) (ReplayFast.packedGroup 6 0xe2c72c41699cd63a9471b8e5f07120e347268a43036228d40bb8e20818b001c02c8691018905769438168818b32b40038059018a057413e80530d7e0a7c3368c4b00e612a4a1b840505461af410081b1052611f413e8acf163a0eac1d38b2e85275b347e4415d8d7e45e2062c0530d7e0a7c0ae82850189057635e800700e619b402c8c4b00a61afc14f840502ba09f40624201889a080417e8293221e42748a9838905d90bf68d290e9228e1acc8434201889a06dc1008293221e454c1e982ed884a2c6a149c5c1068e4da2100d1a521d2287c8a3415da2b645fc8569189096216fc1c484d111b64a7cb8182a6817b1d8c6a74059800e12a4029844900b206d435e80bd081205741008e751c2e39fc71785c5108108060ae800700b21aec35e8449052647648e98bd90b960802149c1b504020c3441b905a82bb05740298e8f00a6001c02c86bb02ba1af40da829305da18045d4975d096a171470642ed9c423ac427b85c52ec90a4e029800700b202f433c812302ba1afc15b86bb095219b403984c907aa14fc290835d0d7a06d47458a7906920a4c30b862b063a1bfc3c497630bee135c46d88e111f622ec3fc834504fe190a149c5c71979057635d815d24320a4ca058fea8527001c2548059056e02f40ae86bf00a6321490c866d00e613241ea853f06ba19e40918e8b0692185c31586ff0f125d8c2fb891e82bb001c02c86bd036a014c35f815d05260a14b1686012eba17147fa429385264fa496e88dd309a5ef480342939f0a40fcacc962c82bb014c00380bd095219b403984c907aa011c1a486af1aca169c0ae40bd80a61af405e8cdd0d760a4c5ec8e9c8527014c00380590d7e02f435e86bb19ba06d4149830505fa0c8c53c82ec868b388488e84f70bee531c2ae4323ac16236c47d8323277e3882191d60b11c2273413f93d885fb2f64752420194f20f2a0b4d189207e4404b7490ac817b001c02c86bd0d761afc0da8053017a321453c820109622f6c269907f02d244fa100d23b246a44f42e58bd8817b001c02c8a79000e016435e86bb00a6177435f829f017905a608e95c6817b1af454386bf056e06d405e827d162502f6bae97650c0213dc81f4059817a05a402c406b80fe01aa0b4c16904fa02f435f80530d760a7c1bc4169889202f435f915e817b014c35f800702d20c8c35d80bd05fa12a42048073286e14841008e590d7a0e2c7038e371d6205fc1bd432380a6001c0b48073095250dc35d847d11a6571218ed5e900a6397c71f830d8c020c2e2e3975c82d31aec0b480bd0d7e014c17e805308fa080435e8cdd0bb20c145a5876d0d1e2e1a149c2931cb50c1675885b51d5508061008e9c85fb37ec2b78e6a85f311f454f42ed9c9239342da8e4a8527397c2da8e5c84d345fc2e29174817b001c25480730d7e02f40b494370a42014c35e86bb053e09a4062428987122c72134c27d190a0a141da838f22fe05fc1bd8fbc84a3218c9a4987683f34c3c2dc8cd482d3014c35d95430d5e0d2205ec6bb0d7a001c03984a9286e150c35f8053017a050c128860102d207e413e962d200e0c147e441df884a4da20d3c025033a5afa0b4cc8505f902f602986bf0d761af40038073095250dc2a385430cf2048cab181a702d602f413485dd053e05a434788b503be2a1c149416982d611340b48601051209f418582ed05f22b42185d1af20fe060c89f40bd9d16011c26280bd061509a62fb975d1752055454384b12279069e0038073095250dc2a186bd2ac6177435f80530d7613140d3830c83bf32142ee82931616443418f873c834f558c023829f0a8614840d381690c02077c05ec5450a8e150c05e8025285a127c1348658861b001c03984a9286e3a2c02986bb0cf2048c18541df83be321492092350b7e2b4a185c68507750bf6b168ff685db1224543910f16320ec45914289a306456c0c8903e84a3532c14294cb04fa07e464242239502295c1288aaa83f3340467e8fbd00d646220efca871aea2b4c13e903e834f056c4a84169a99609f4142822118be4402084c5c72f25001e0b486bb000d034e5318a65074a299a062c47d14a9001e00380c51e8a034c1c58f1481a7001c02980c51bca3d14b20940b1d810316003942523e1016622480531ce5001e02c80070211016635d80c5000e014c52d81df284a3a92003c6bb034e12c400380c500a61afc1ad8bdb1e3a12c435e8f6f0fbe562c46d88e111ba13bc42f89cd092e094c17a8059063a034c21281171dc256c479441a7834e001c06280530d7e0a7c1ad8975080a3c6c76382891ec5069e00380c500ea10147a7400794b61aec06286bf00a6069c14f8007050a25d420293031991001e0fc897504fa0884003910112f25cbc15c41f9880a48820efc40508fa262a0d3ca5b018a1afc35d8075080a088403a840510c2462403e96dd102e562408b89cd10c613bc12986bd063a034c92490872b620bd421291a482bb11f476b40fd8412044c39c40c580a603f4747822301fa0314a94802b28060244c2b9174818b03f47f58223018a550c162807d102e204495788db061903f607e822302ba12d40fc415d82ba077c0298e0082bb077c11180fd050a05740d385c50d7a3fd207ec0fd03be088c35d87711fdd077e17681df01fb171435d80fc83bf031411181df2a850bb611180c500a6))) (q (ReplayFast.packedGroup 6 0x648eb44f3a3ea47b483190cb09e302bcb3f44dd80323cea251c0192399127e7a68edb0b725c9a0f9c03b08e63a2c0f9449da2ee2e7c22d92dd11ba45d48be85b92c01122683c8ff32836438223dc4b530b911be003917d2fea3eda22fc019238e3fb4912806d059e5962224d7f51fd5111e7f9856f2455006e7ad8ec900363bda214c8910bd22464310442181024b1417743ff9cc245cc6818d0500d61932114c4bf0b7a148c4a3822911f21974c0d422983a6148c4a3818b11f2240493988d1303620cca25963f0136166c3308229006a1e841ff842088233edc81c836b214d103e6df9174881706a4097892688130e4c94d44058b8243ea201c1ab049910062438493031d0ff687d8e59023a40e21f4c73108dd0f9e00c915e87cb05dc05792bd25a64cda1e9c01922be45e44aa94e522f90f46311807c878f148c2dc92ba878721bc46d425f939a24cc939825e8517170414543bf80323ce4a1291e2877b019470043bba90e3fca1dbc0191d7d036e06d88a5077d004e32e801285170a2cb0043b5898a5e421d8c01923950ebe2e091388757006479843958b723a3a0f5c40f07c905960f5839502c90e961d28f4087532ccc22343a783062af21d2cb5d1fbd0e86bd78e80871f35446aa8fdd04be47d21c6c01911d23cd210ec605043908de0108473046d097e32e82cf09825c7cb77929d12ce30d45e283630d42097cab5803308024f72030c27f00c10e1e2aa845e808b01149e9437b800e48aa1bcc18704c90dde0d284a501190dc67458d4886cf1d6c3d6875d07a90d8624e83d486bf131c023879b096216fc46c8215181e234416286171aca1674238435b8f360b241834215898e011c2df84bd0f36238446c8c0f1266234430b8a0508e2120c10a4251863e14bc320838902ee4cf4424825110890d16003917c81930c7c05780c901b50cfe03e92c5152d0cae3cd82cf060f199c183929286470c6436e431d800e3fca0b0c16100f90c5e3cf807c862748e4845822521d90c36015868c861300ac1b64307926a1a8a182c02b05aa569217ecf4b242a5fd47f4416583320592176cf3d1fb65fd48f542d1a3823d243138fe6817b02f4966807707a90b2e07d9054856f01e4165429f914e0c2208cc19702310a4e2738cb8851314fca33424f895e1532060c53f018108ae395978e818303042894221a2ba16fc8b1420f82f60634808420189ca05520f7c5dd153e007e00f81ef04021724894401f803e0b4489842018b8616ec89341ef8b962a1c2df913c82d305a42dd85c522dd05a68c085bf22d9014e3f985c10455012e025805282bb05741db8b57075e2d7a0aecaf915ce0eb4571415596f22e9c5c887bd16e904a63998c96817f02fc5b28b6a817f02fc1d983ad16cd02fe5ac83a916b5020e2af8a9107520ecc53d4059996e012c0944053ae72514476b401f82aa0f42003c0590a9e1aec00380bf00e612a4a1b853b0cda312c00f81b5056e06ec3c6984700a60e84029833f08061c841f5405387d20f9c1b78720803f01640298007017e1afc0f7829f0cda312c0398405095250dc8d080831c623a1472b801f1bfe076c151890d16020b1c58b931b0822083c659408380b2014c00380bf0d7e19b46258073095250dc00f82a3234207bc14f847d05124294b668f90803f001c03984a9286e19b405f8c4b054601648d080530d7e07bc14f801f0d7a2c3404183a707560ebc5878b0b12da2c52041cacb03620dc42268b0e803f001c03984a9286e19b405f8c4b054601648d080530d7e07bc14f801f0dd21bec6b48c990c2218041c48b1e803f05740038073095250dc33680bf18960a8c02c91a100a61afc0f7829f02d2001c05f866d1896016402986bf03de0a7c23e804700e6012cb0195c5159e093c2748083003d057605f8007036e01cc25494370cda312c15180592342014c35f81ef053e05740b4c47d1d16131425480730cda580c58e8885075e2cb20aec47d159d02fe35d805300b23a0400380590d7e02fc53c81b502ba0c5c8b640bf80b21afc05f805303de0cacb668548817f08040038073095250dc0b480592342014c35f81ef053e131405f95e90786296435e8601060e0d8205fc0590d7e05a402981ef053e070405f86bd06e211345664201800e016435f805303de0a7c52186bd06e2113423e8b2082d301640b486bf00a607bc100832b2b0a201442f88bb04424a348fd4221a7d2502c83442019582001a0b4c0070952016402986bf2ac607bcb37854902bb0e2c18991fa818b0014a4640598d760314003807300b2101402984490cda05a415b86bf308e0a7c2fb847902ba333c5d4415d8cda0adcc2385f700e610140ae854d1751057633682b7308e17dc35f81b500e6101427c8a7902ba0a145884169818a001c0398059080a014c2248169199e2f6c73c416988920314003807300b210140b4854d0d7e2f6c7ea916500562bbc028905a82d31afc0b484b117b6001c254840b00b213e415180530892031435f829f2332430c8b2838904fa128a0b4c0070952102c02c84f90546014c14f80c500e6101422491a52182088426e40c58d76014c0038059018a05a433681b50d7e01cc625840514f208041c58ea51c6e3884b748e4c840339747158e132dd238fa0b4c00700b2014c06286bf00e612a4a1b866d1896101415181690d7e) (q (ReplayFast.packedGroup 6 0xfc009843b1ea5015e83b8c6918ca41e412f807c807f004c00d980127fa3dfa00dc01b01da06ac0098019007e3ccc02b8ec5096a2f6c7ad403f8026006400d80ed035600fc8e28057825e008c0208056807f006c009803f000e60047fd963b1fed00fe500921a803703b40d5812f0046004c01f83ab0082006c02bc06d08e6192c085401b802600fc0768057000e183476181ab0c0e582426995070c1a04bc17881650392091c2ea8bdb003505965e2844680af00fc07681ab025e008c009816d00ae0594020806d08e65eec085d6333026130c0858515088603ba0b6c431175212d4aa08eca82cb006479c8be71d7e087479d4057803225543608f391d7e3cf425a860510a500fe0098019007e001c14e86c702ca015c7e74165825e008c03684730c9605b202bc057239d00fe009803f0da204bc011816500da11ccbdd816dac66130c117416594020ec201fc01302ca00fc7f793a91fe1059600c804d0c722554360981902ea0ec201fc4b5007e170a076c0ed1e9a03b47f59801002503b6076800700260a9419286c70c1a0bc41d5806d08e609c43259633098605b447089cd02c90c9607682a50d8e001c00983251fe616f47fa43258d8e001c09780232ebe117c02b8586854b03b40038013054a183426983191ea90bc6bf98d62854b004c076829d800e07deba5844682cb0bc417a81651d7a10947674165859e0594796416d8dba582c7b441659df63d9c2c88f7280373d8c00d8f6c81db004c00c816501da47144aa847300da192c90d9633095a130c0fb807d0fba205c0b68605168d07de2dd8ec481db05940978023002607dc020895508e601b449f864b2c66604c2618515283e05ac1178f2501da3d4a117d75f08bd03b63b780ed01963d3a0fbc0130032464c1d883ab01db064c3b780ec82cb004caa0856107163daa076d33b12b100fe1c387dc80270e940108013007e46843348a4e807f0e94009803f2ac6019400384f280df08bcaa1403f9486293a009c3a50042004c00384a91732565c54c84f3234100f63f09662802747b403780130f6e1b4c1d280ed035e586ca1c8487091a0d5401e91f30ed2140cbfc89550f6e00fc0b2855f147505963ab83c9155100fe27285d9154900f60d794390042000c0979677002200fc01e8325285a03bc21a83591ace09340fb85d881db004c8d0876d084a1edc3c9806f0da6255434a83a501da5fe42818b7102ca41ac18f82d316c505968d0906315f6065c2aa40ed80420844063812f0352102cb3b86572c8e19243298011007a25c4a0f80ed218e0dbc5928b7b16fa2dcc5628b7f12464be41524013853a01bc1d286c1078a5fe400983a500de00840b283e1808211ccb2a864b08da121ca1c8d3f011505968f983a500de0f1420181af087e05942ea81990492432cbbc855c82cb0e9403786c1078a100c0d794390916008428197f90a3a0594301964707c1180e17380030c662d541c98d78878b1b040108003025e06a4b3b8011008200fc01e80ef09de1b8421c824d0baa0f14009d1fd002647fa1e2c903004206a404392e5091604bc20183c5109a1474be392108a3b213448188ea8807468409d91f2853b3fa416b921280df0e940a080692ff2140c1f091f280d31b44303802125ca04bc0d484870916123404382bb078a10fc2a78bb5080622c43eb806908ea010428e8b9b29720a72034c06900de00fc14e43a58c061edc30383a50c1e1edca1585d909ca140cbfc8aa48c1f00ec011812f2ced0e9679f83a5000e01f440b92af0c1e18441d2406d804604bc0364611800e5fd48fa460fa5263f9a1d2c3a523e6607430146078dae001c36a425f902e097c40746038c06181c30780648c0f3cfc3018607071e183e36391f6871f01f44079273102e24cc4e6838f23e5181e36091f68c07180c79f86072ff25622303c065000e0ce466884752f06550a301cf3f0c0647d4bfa8fdc8c07001c50085fa803b00747f38fcd06423f8a1c3c605070e499a2fdd425241517a67aa85e9235510a616784b5003225842148f23152e2734a734429859e12d400c94e109aa01f440b880f139a218c499927305e60d8c94e8425083a1f0c01a80331a1a344435286a3251e10a22f4c425058e0c5a2dec5c50b790076a1291bd003a48322f2cb5d1fc517762df8fb7285645da2e4c7b704d25dba2e1c56f245116f625987dc8b773d7c5fd821c8b0700642c145a5ab223f5214cc5b703920a621e2d855078a51c22cec59d23061c548c3459da07208948be87152159166e00c8fd081b33e4c7bf822501b210fc7e24333866645ec85390390cba2f3a2cbcf9d1f1208947e54333a0860ccc858458da2c2428c81a822501b210fc8ad45879eae001ca158ff52fea48ca21dcec3096a0eac5fa95fd1ea2255410e8f54886b10ec21a83588a9f17542a74565896a49d22b0d8011fe1157e2ae81792195157682990131efa12ec2abc52911d515568d082252195153e21f8402833307b40cc8248880704bc20143a5a3fa0e948b64263a2fe484c7a58b5d1fd108be02082e712a251fc117826300cd0c060f19079202a199c16483008a9b0e2c83a4549a2b645f48af854786ca429a2a2c01923890b0616091a50a27148cbe342c18a8a0d9416085128a8b5f1c29fc5290a464302160ca31194e328c160451386ca313c62982c089f3) (ReplayFast.packedGroup 6 0x1842b7864e80c33ef4bfa919080bf004c02d800722f2017c500864c80bf2efc8bd405b802645aa01fd2af2eb100762589224803712c423d40138036004c01f801d12c200fc02d805f00c211cc306806d1d9a199c164945f25264fbc765929f0c2e1b1c49796331d9e28142618ec680db00fc4b0805b00be0184239860d058e01b436380c925264fbc18397c70632514c96086172c02162443e963305e6130c3e18f68819325847aa406d92c20b5c7a940618c0e1b442eb8781094a5c3c306806107163b22030c56f1eda30246028ef72f8e0764290818f1e51017e003895502d9016e76082d71e8e001c7a484c124d24fbc438861724ca4a3c7a284730d8e58cc261806c807f0104001942b00ca550c0f984c712a2001c25294a30c0e594c2eb878108e2146c11c84e30af1007602d807d102e4abc9498ff3003a01f440b92af2526018401f86c700b6004c4b0877100be5cbc2f48586807f018402d801d0036004c4b082bd0da600fc2eb847303661004a91843f0f0a33fcb1984e32b560fac32386250e464bf43f5406180b607dc00e405b803a001c5008560803b006c02080130006007403281f3098e254400384a50c0e594c2eb878108e208e4bf6401d8036004c4b0801d071e016c36382fd02c2024c7f38d77178201f4163827b102e203c19f89cd255e49cc8d082f305520a9c93c972f083a19acb4e9207113a50bc997405b80b65fd494996e11fc5016e7f387b124190076003895500c1006e00e801312c2006c02d942b00ca001c363890300da3d5c7aa866705923d3c502972d0fbd01b67a18f4906b63d2a02dc01b003a004c4b0805b0192001c363860d00da5cbc00c8ebf1e7a3cec1958f3480db258403640c980323afc16b8f3880b7006c00989611d823cbc01b82d709763d1c00384091e91006e00e801b285601940038903199250ac032800712061b1c8f791f505920c1c3cd91f680370074009896100b60324071801b0d8e5cbc127801900fa1f7417688170b7e4abc94991de8037038c0098961003a016c00d80c881c7004c4b0801d00b6032400380d9aa820ec2064c0c9000e1b1cb9782d105fa240c1c997f5060e1e6c7f040c994023f9431391be80b7016c064401b80361b4a064c01d002625848d080c905a20e4c1c786c7067e0bf2064c0070d82098c03e88170b66273454b970d058e3f9202bc6070f0a10fca9181b30bae000ca1592f3049a2e2409a968101d250a40f587ea803b004c064860712c2015c00e85831d823cbc7a282d7097613ec07640578f0a10fca9184010366175c01d806517962ab41268b8501d214ec547401d80ae0072064c01312c2038c0938065000e3cfc06c80c90a4a008c09793ca8193051c06441278b063cbc7a291a108660c84076cf47000e3d22071c01312c20ae430385d701c650ac0328007094a1e04481970f1992468423a833902be2d44bf68b3d05460eb45a240e3803a006403e881325ba4ec47ea97f516ba0efc00391e4803b007400380618bf6181403085e481b33ca479183211e59032600c8f36814f0cc4940832906de1b8c3da406d876e258400c8f3b08523cf202fc0e32465016e00c98011f9d015e00c807d1026204496e88db2762169201fc07d102e16cc2eb87b7007e0eec7f8403f80fa204c9a4880f24de49cc40b89cd0b6601343b8803f29ca0b3cb778bc5253a46a46c88d95062e0d8c1388273000200cc20c806d0676015c3fe831f031a049c06b403f8a9608446cc922f23563674302935307a2197c330816b033606b4870848900ae032448585cc803701f440992dd00364ef4a91401b814e3322009c01b007e00840098065000e12a4acb8a43287205ac03785452ac650ac45b82c1094500fe009801b00be016c0038b990042565c2548a99007e3fac009801b00be016c0038b990042565c2548a992872022c01f868f0082036423996552cee1b1c3258655047608f4b199813098614241008ff481b30364303403f85ce12d428180ed058e29dc2698a7511b611cc94f803f2d1a4874bd091a281db0c0427b82c714ed016e00d805f0082008403980ed08e65954b3b82910c9604b4b19981309862cec28a86f900b503b6076975707164012076c01b00be00841f08013003612d403480ed1a361532076c4b51752181490d405f80360084009805f000e12a45cc959705ce2a64076887909f2166c00c8d371a7642fc0ec919481db03b400c8fc31fb23e3c2788f7a81db0b1c281830109ee29da02fc01300be0064bab8fd680bf004c16b83b0807f3e042b7907e8037006ca15801300ca001c01f8ce719923d3201fc01b00ca001ca158013007e0964076805f021700ec2638aad2a86432466840ed803650ac0328007002600fc12c80ed0c1e1b1c085849f1ed2581c76f410b9ece32bc77240ed803650ac0328007002600fc12c84750672017e24f8f4e807f006ca158013000600fc0f9975f284a488201fc0130032006c0328007285622dc01f860f0d8e415400c84f72c1e017c2e291e0807f006c009829700ca001c1c8801927fa417a00dc01b1e9a00fc00d80ec807f00fc00980190036001c4aa8fd116ba475201fc01b007e03b6224921c807f006c00392192752486a00dc03f002603b4003801b02161b1c3068f5706463d52085c16502163ae20b2c60d1a35042e2b78ee081db))))) (q (q (q (ReplayFast.packedGroup 6 0x2f94911409f80e2001c0a180191402472c038814304e2001cc4480790d860b745008d6503fa027c99185f918fd09c65008270828701c40a182a7057a3d32160cf0d059a3c2a15ed6410032001c79a84b10a46582c46d94b51e710a9e0038f53054e1b0ca6e8f511e0e17f418542a7a9ba001c7ae8f090d863d6c2fe975d0b961b147b04143828601c47a680071ea63b0c78397232d8d050e03881431e9a001c7a98f4f1d86087e291960b0cc6606c46c41439e9a01c40038f53043e3b0c0a184b51a360a9a10fcec31de212d42ab41898cce4e7a038c071053a000c10f82c105da1b241f182bd06060c04182818910c24542182c07b2646204446d960b0c02491a181c0190796182c8f243018c621364409881125ba236c35893b122a10bf61c49758857b0f8c00c82bd23990bc6162866727b50bb6160922f0966547489c8019239657a460382d111b62044aa990de85a3582c91142c1ae96487215fc6c92c76474a15ed5e904b31b2412f421f853a3d4c7aa80a18d9258ec7a8408988fa3cc4af4825880e3022405080711fe5034610884b52b1658b456a963d260216dc06895cc81433d54044c4b3011254dc46d958b102201ec050855328290286c2b95291fd502267a680a109663b0c0448f06814312cc76180a10cce22ec22d8bf517f201ac7a7802b057a087cadd42bd91b60db4a6f82a68573072408b95ca8553301c78342a79db6543c77842a58032033479d429d9402163a14bc4a700e60fbc33984c503622ffc2e988af028a105c288834c845b05ac0dd834704590a4609c8a24804f0d2423e8451004e5712142c0191bc65fd46fe40119cd2348471a81e90e9a0a7c008427ba55e49bc695417582ea37c2139c3951d3509c6003921a84cf53f4699881c84c74314114d3d70d2e20d2070c2850451009e25284c7008e01d429b851107aa19bc35a8d650b46091c1ec80e10486009c250425f88fa09664a488272b8a0d0c1a09412849f12ccb7142478a6e14442d183f50f0e15e211ec281065908ee0f694c0845f1ccc1f44229815e05dc18f936a843b0ebc9114203890201a6294806884030d7c8ed41f79e420d7c78d41c190b207020f9d60b22ed05fe0c5817f213907aea4d9038838301ec78b41b381d23e2a030c4b500c106666f08ddb2e3a37ba008c0110101032e0c580cb045101be939806e831f006473e418d803239ca0bac1d51bdd05b60038e9482cb001c74b41479c2a387c70889471c4501be0e9814700dd057e2e38e4682ab0624723414d8b723a420a3c5a916d102f66a78761017904fe07490de81df03bc378813f129d04ee8d480e91f35028640e83048023205c957866705525c24162838301424d540088af2826b047482a40cb8ed2032a085d6410032042a096c4b10b72361203cc6c329ba5904096801900f201f440888db2392582c1c6412d80323a340f494dd2c82001c8ee90c51a16554a093c0071ea501a6034848e823f3e740038f9a8217001c8e540ed8a860f7a074c52901c7199c46640df856a12a4a46808d004a070205fc4b318a9027629484b30cce5334182408b896602260a6830480df148cc0d4069871231b2033d71d0c69018e55c94e92c01017e01d83030752019a02dc76f0c0a52ec02d88c10906585202dc5632975015e265803b00ea12a4a478203233650e404482e521921c0413380de802701a4003805f0026015c010896109522e6453c8a432872456c0b5806f27962e7c2a481170a4e40ea02bc069000e017ca1580130006016c045806303e6015c085849c80c7022c02d806900be50ac048801312ca027430786c722fe177426788db102222ec81c845b09de2e7c78b824500c50276045805b00d2001c02f942b002611d419c849d00ae017a045c0131e2e017c0348007017e000c0f98607021650ac2638bcb0026456c02d849d013a022a05fc05b002602fc78b801300d21b1c8bf805f0c1e50ac4b2915b0122177426788db102256dc81c40bf80263c5c034800700b6017ca15801308ea0ce481c860722b6127404ec4a50f02175c0c6942b013a5bc48c4409d831a5c3cb7897ed215a124c08f8f00811740fc27f900c80d3293c02fc05f002601a4010896100b6027436384a92b2e45fc13494391532022c8ad82bf01c6010423996552cee057c3258655047a08ecb198155017e130c4bf40e3973e03a46a6409d80d2008402f80e3035e50e4243809d08e659543259632813b01a407181af00b6258402f801301d245ec2e4840f22fe1b0421f91770baa06642a782490b1a07241998fb9013a461a074c4af2b0d038e03489610042017c009800322b6038c020895508e65954abc938f0da6057c148864b0ca204b45cf850330261ccc59d84390dce1bd48bd87950c0a2d845c783b316dd038e00983e700b501a60098f1700d2004c23740c9b0023eda034c05b0026017c31c8f1707a645ea02fc05f002601a44b08f1680d301a40038013019200842548b992b2e2a64275859d22b50326009805f1e2d01a602d805f0c0e004c064806912c2548c75d8f1d1e3e13bc25a85fd2b1901a602f80131e2e01a45cf917b0c0a2bdc22c40c980b6017c00980c912c23aec78e8bbf1e3d032602d801322b603249d892dd11ba134c25a864d02763ee2064d15b231e04ec8c1406db0023324030c4b31f81017e009805b00be) (q (ReplayFast.packedGroup 6 0x174c97288af09de04643b3845b118222ec2d992af0256045409f867f0c7e5e847cd4115894e06c44578bff0ba614dc03984c926be105c14b8114827f186c804412b896a27fa093c47d0bbe2a7a085c76b2d2502d629782aa80e362247618071061a02d2062c0071ea902d60938f5480e328040a18ec2805b181495893752b2a2304a65825d005a4abc11e4045a1da33d4845401f803e02d408580b5003201c400f8003008a031409582230796240c07d94fb11b204fca46802506022e9482c413f803204fc8f34223818a0114111948d004a096425984b10609096615a84a9011a05aca46802512a2550c16c84c700e60a3402384c7155a2544104811308d611c42ed81f90a0610bc55282a71a25088e0628045049e0964111831684b301140a9422385da03eca7d82332111054eaa182d9098e011c7458073004a04c418181528257000c038801f016a031402295630256240c12c80190a7e240c8f391df09520ad4521943502d6088a12cc0190a7e04fc25482b5148650d425c816b0446430407491a4844700642dc96f71aea17dc1539010827f00640ac91dc8257007c0018071016a01140958259245d04ae038801f000602d40228259000601c400f80b5018a011409580ad04be25440e482d1064e236c46c850b117623449f4812d211104ae2599563027e46a2062c0450032031409591d50796474462f8601050504ae062804512a207240959243228648e425482b5291a1704b6c808d004a238c0b59083106649fa095c0c5008a04ac15885db03f229b2095d54305b20b142638951018a0114039812b044612a415a808d051b056c1ea86c908820d22111d23722825b6433383c2825701cc09880df004a04aa062c04519ce0064ab180c523aa475c8e890bf148650d425c852f20ae05ac1469194818b558c0228ce7018a12e491b924321ca14bc33388970e9d0316ab18045018a490c87391b32472290c1289082818b550c1629563008a339c0628259025748dc87291a904ae4202062d563148648dc41f90e4808b0064062804502560f2c11182cb01be479cbbb80b32189088e1e580fb003202b42e7830103c602cc808412b92a20724aa182d9008e1b6c0628045099601cc09582b1015a0afc15e834927c6110418b84a92bea1a4c1ea83dd05fe167c18c85c704450c6684e8cf520610c5e848883722a90afe0628045025602b4aa182c509660af41a48617121254da15ec6c9057904ae4a881c92a860b1402386db0996037c66591a9025643c48aa95eb0b8e24a4a7c412ba35212cc09f4045abd2543402284770a06001454e948d0255031600c80c523aa0afc8eb42838d92474a062c019018a0c5c05682832486450c84186c9023a48fc56b861c8507550c16c82c5099601cc259921b09521b241a486670c2e110414183d4862f011c36d8019018a037c90d40c5abd2543406291d4816b007c05a96410d860c2e33c8490860b452c07d908a8607011c012819d01761bc41a983b8829300641e586d923bd04c602384c712a20e7c08985f3082902d605a8071003e04c40a480ad019a18f4180c019079603ec82f40698cc601a2165c0192da607f44a882cb0795052621981948263033490e40b5800601c400f81310292558c6df80b5019a43b205ac0b52449052667397508263558c00c95e92e9207d4a86847705b6291c0029623259a2a2c0a48045239a140c05a8d1315390116a8680052e920b6c0fa84cb25ca06a42458131183601120a4c01923ae42fc0a49696859b11f42818b82823f10cc7bc401f803e0b3436180072b5a047a166c01f02860b32176d02f195e4522166c0070d86502c914411f828211f4550409f896a54840e495cb1dce045c40e94cf04b5022e25a86052562337c45c92dd24e62374c1a4079896a4b7445d88dd301e27fa00fc07900e2022c04f801b003e40042dc96f72c1617dc46d88bb27d23e24ba7900909520ad416681b515823ebc08f8335054d007e00d82ed003e0c0418188db11b222ec9f48ba51f050c0615a84a9286a12e40b58197060216e429196f71aea17dc1538f74860346947c182251f2d007e15a84a9004a290c5608a7d02d60c0c46d88d911761b2c22e801f0bee0a9c1804303ac1653ec7d44301974a3e5a176c0cd02b23ffa04fc09f1fe50a9e26882a711b50b36a1a84b91486065c2cb409f813e0b347d380fb1efd0b3613882b50952027c2598025158229f40b582cd0b8e53ec46d88bb08ba17dc1538f92859b12cc84e967b2a6d0a9e47d85291392537a138c0cd1fe104eeb1d8f84813f027c25988312b15027e2598a432a1e02b4b98813a811701e4038802b04e20a9c045809f229601fcb05909d11b6237445d849727d20bb4818409f805603ec4c396c718a243b446d88dd1166422a045c09f01160b3481484b51a350b36560809d2139027e04f802b059a261cb638c5121d6236c46e88bb092e0bb407d908885db00949e842cd813e334c66b806b22910a9e038807904e20c34153913b01f641e2153c07100f209c4153830d059a2b0489d898721c10b368aa80fb130e53fc8488bf321e10af689c80fb20ed0a9e04f92b125ba2374b63913a84e30c340a1922f148661349f4907882876134958409f896a54dcb4b958b11b61544c0340799fd60c3490e407180e2050c500988904e201e404f80072272) (ReplayFast.packedGroup 6 0x1437697fd1e06231c2498ac90afe1c743b38477021a04f4282837d07021be431b86130d9a2ca4bb9922882370294577966102230f2c00c80f481fb006406691a904c6417207ac477027204d451440a5975a129c03a9641008e131caa18951155a31e416c80a5056a545404680eb0412044c57f95c5085e1b2435a856b07a903aeaa1850f0d920152052cbad098e31e4b208aef014a084409c80eb0c7a48ba075c211098e011c55692cd019a46a407595d314490296b209543058a029407a9543058a2eb42638c792c822bbc07e8103245e043e95892dd11ba1f7c296410390ca494a07ec103021e03f2081c103021f013cb989222820746b4b98922304ae424a07ed73121e503d6b3080f52e6244e207ad37522a902965d684c718f2011c55689512c82018c366825f01f9018eaa1850f0d9a015635a8348805b01c400f8003005a001c252805500c6006405289030d960f5c26888db11c2236440888bb12662354468845b08ba13bc2fb80f500f657244d1816b030e61bc8229441216503d600c83d7000e240c79a8f3b1e7a1e6cbcf86c91dda3cdc1228f23084e1f3c31d95e0814b018c02a8007014a1b2c36480f509ce1f742588861248d03d607a820106f2476c8d288db05661fd207ac74f102222ec03d845b08ba05ac0c384ef0bee61bc8d640a580c6084402a86c90d9615d40934089add208acac9406380aa0294031800712063322031c007014a13740038055014a0f2c36486cb1eae3d3c2df8f5100c60222078c1ad2ac22b2481540a580aa001c05286c904be03c452d914a81e3001c02a80a50d921b2c12f85df08fa5714252953712a2236c11c8930814b01543648f07000e097a045cf112c763c3202ac08b014a18b402a8019000e61b43ee80191569029600c80551e61022e29b84a5000e01541e589cb067a174cba48043218e15e416d891505d1015600380279d161b24013402d80e2007c001802d00aa006404580a523ba2cfc79c40a58032280436c8f348117000c00f8071005a01540458f53167e488a045d64103aa280436c8f6680ab01541d8805507960294500808b061e3d4495e88b90cc60442052c6c314020a92045cf551e6231dc7a840558116015405280f11e1d022e02a808b01e2131c61896412a86093c162852b245d022eb20808b1ee103c68a484b1043a1f7202aca0100aa0b04052d64104bd015650082a9008e022c78186631df63d9c3668c5905c60152045d543058a1b347ab8f4f009f08543ef402d81160064038804f239600640488a0103aa2fac5f3802c809f01c40278f532e965904917404f80e2022c0488a0103aa029460b8c13005b4ac40169771118222e408d8121009e09d495784e0814b1b0caff8f50811701c404580a52271022e00c94dd2bd2022c8e540a58796280404586c306924d6c78640978a6e272c0fa95e90ba6306c0d69749008654340878249218e001413580f48117280415295e9019a3c42038c01f00e20294045809701e20ad44c18fed2db2236c46e882f1176125c22d849b09de040c08e8be12876000408f81a5047e00542b3987c823f09e47c64103800e3e24364813a81e354547d3409781160294038801f012e03c4158812b18be5b6446d88dd105e125c577811f023a50ec000810281e3007c03880a50116260c04b80f1023a04fc62f86051fe104fe6218c451ffe033401641038c0a040a078cf870db23e0a04bc4a701e20ac40e392e50232047c09580970c7e09447cd4097894e4b9425881192e6204fcaaa8096825714b47ff411f823e3e1a078d5b31f4d022e0528071003e00ac04582b5130603c46289073023a2b52078c2b513065454078814b0256126c14792dd0b6e2374add414baa2a12d40a5958f0935052e84e913506d64422078c007061a40c2045c0a500e2007c0788aef005631440a5811d311e513caee88050b6e22ec22d84ef26fa022c875414b80563144045908881e3029403880f1003d04ae253853d034a59e40048163295a07242bf85b72a1103c607882b1025644e421991088257129c0d892e500f2046422e814b032a18140959222829700ac25a814b1dce207483b8d272029052e958864481e30c3401584b5094e56cc078913b079657f489a91370cc654ec84e853d034a59e4004800502c6059c1da95f7081a241c298412b86d6437a078d5b32271029600f8071000604ac05280f11f4e0ad44c1800702723fcc259823d056a088c0a5423d8836126c2db95a68447260c28c81950452060c11e8f9282970ad44c18f7e81e3029400f807102960ac4001812b038e09c4577851901e23fc45a98c27185600b20e3cfad08663e820a5c003003e01c4052827102563e9c4c185191fe230ec61b802c81e33e1c6108c1d00590296001801f00e204ac0528007056a260c1868222814b000c00f8071061a0964158812b014a03c40a180eb15a903c6253807306ba132429b81b70782027c2db85d1038e577420f81172f1a5a9407840a58446027c917802b096a052c0524259803e01c418680030256007c4c184b50a6e129c111814301d65774a1e89630b6e20140e488bb08b613bc2bd8579037624dc89c85cb2b6908f60d28aba8447088c22d84ef227641e408e944f2bba5ed48704223896a22e446192dd24e6203446e8ee7287a60cc89d412b894e54545d681b117fe))) (q (ReplayFast.packedGroup 6 0x184068802d094a00642a5809d22fe1b54269958b1752238446c84ef0bee23541a7809f001a458c6709169079608843cd834701121f3428390a2801b027400f800700c20344ac584ef005a01ac5d485f7069e1b5404f844d22b601cc25284c7016202ccaf8800d07aa14f405a87870d1e0cc415040b58bbe15f2059c0b1013a00b42528061000e01ac03984c706ce007c068917f0daa562c277809f09a6238c41983fd0272177c8bb8405158e1e6c11691048163007c003809d00c21b54193802d00d60344ac584ef013e00944fc409f894a06c4ad9868f0b0202c49c883e704720c9a04ec01f013a027c05a40a7880a45da04fc06b15de00b204ec02d0f0201ac00f800700c206c49b99563148629e42eb8b85000a456c2498aad0546029c059815c80d7007c030802d00d6001c068809f09a6027476983091d75027e00380d1018e134c46c9273013a3c6c75d95b904de3b9a04ec00700d901ae00f83e7003e0184016806b013e027400f80b587fa04e451480b38d8e11f204fd543058a001c068917f013e3c8414987dc813f001c0689537009e562c46d81f721fe13bc40895c906f242ac122915a813b550c02384c71d1601d40308007005a007c0018781013a528c1cf409d894a14f40d0836101fd01ae00f800722fa007c0038061005a01ac04e800701a25fcc00380d12a46456c81c8f172b3a56da035c01f000e0184068802d00d602768bf953711b64fec0fb406b8bae1e04bf997dc80c301ac00f802d00c2027c3488aef000e0ff409c809d220a0c347cf409d813a11341a38a26813f007c003917d003e006404f915e813b12943c0891529aa13bc0b5845b117e230c976880d03d501e60db8501130501860038bff2cc213bc030958a80d7007c1a2806b005a007c03c80b3013a3c5c316982f23b645fa059c31b1f3d01e6259801f00d600640168079013e3c4c1e590350c5a0604ae685cb22fd027e00f802d0a6e1294265807507aa19bc259800700063a2c4a880472ca611c4bf9824680f3001c00c80032fc201e478983cb214618b40b7826522fd01e629b84a5099601d41ea866f1d16254402396530486091c238406b800e007c8be801f00d601e204ec00700ff01b475d406b8966007c0168019067a014c6648f1280a712942658075042e001caa184130f5e0b9413686c7069100b603f802d003e02748ba8065013e014c05284d111b6236445d927327d201ac043903d021e5b5c810406b91761174052806500d63e7c05a8f8a810f00940ce966f010e122c083409f8166019487d80f3013e3eda079c065020653ec46d88bb08ba429c05ac8fb0b8e14a44c3817329be19ec32640898e1e2344259948101e6179c044409d803e45d403f802d003e0274029800701a2134446d88bb27d2236407e903d174a02d207ec4a9036a456cb37800701a2134446d88d902fe03f408690aa81fb210c00380d129be199c1c4918d0d36441204ec07f003e027405940b5a20a03ec82140b3a1f603ec81c409d800e01fc016801f036a456c0598061158202d404e830d216102764c3809d220902d60d98fc08167001ca8d979d000e45f405990fa80ff01fc00f917480ff02d400f80fd014a5d441ff918a80d701fc8558c87191601aa03fc02b014a01fc67b8cf918c2462a07ec0b5003e03f2087cfbb195e3dda086cba5216103f6003917702b245f205ac02d003e02d407e8065020712d47db40fd80ca3edc8bd80fd173e562a07ec02b19e233b4a8790a72e3a456c07e917f03ae5ef207ec1a90baa10fc03840d5a2fa03348bd40b58032007c05a8fb7000e0c348be40b5abd2457a016c01f005a3c5c8ba80b500ca43ecc1f8fb6816b001c87d979d2a39029625a84b1041900b600f8f17003e45d4052801f005a07cc46d88bb01aa1172016c01f014a00b48bf8169000e03443ee40a5803e3c5c00f802d04d245d405284b52f3a001c14340a5a7fa134446d90391022543caa990a6805b00b400f80a5016a45d2068c4b30962463205ad1770d8e16d48bc40a5803e3c5c01680a50032001c00f80b522c2461c1789542816b02940168007003e4ff4bce83e72a860b14003917d2072543c69490a6814b00b400f800722fa01e67db97f51e2d00b600f802d042201e421f80a5230a3c7c3268d051a06462cb05950701a102960328fb7096a0334afe80a480f301948ad8079230a3c7c3268d051a06462c0c98bec80f3050c03c40a5a2fa1b048bc4079a2b63ee475d83c71f7500b600f80650baa00b421f8fb700e205ac0d58b9f08b60704461407184920ae4126402d803e01940168071230a5f4c78f4071819a45f45cf893d08b613ac0e28078805b007c10880c72a1e00b48c28f1f0c9a341468181dd215d00b600f829d0d820b0c0a0860514dd007e001801f00e200b457780a5016a545408840b58006007c038802d014a2bbc5d6811b021a02d41e5801907ae03f48d491e923ba41740c1842710b65b6207ec3cb175a0c2c07e86c3029103f657784a7096603f4ac5853d034a52ac27780092a5502d608d80a515de2eb44ed81b12ac6001478181031206488c91780b50cce0b149658b430b6e0fc4a8040b5a352199c05a90de8207046c4ed80051e062eb4b98810f02050436001801f00e200b40528aef0222000c00f8071005a029457784a713b606c4ad985d7088a) (q (ReplayFast.packedGroup 6 0x12ccb3d84d0807b37747288e411a42427201aca0100f63a7c6858ea6806700cc7348e4902e238d2019c17f085a3902008d7071d42382cc1f8e50801f007c0058011001e00cc57781188067206402940179bd62804753400f801e004400f800b002e2bbc0198e2d234a18fc34e8e150a5e12c401e40338016007c008800f002e012c57795150422020401984331c7100ce29784330016388c70483890c8205dc057831f267a00d401992a710922114300886326920f3c129408188663a9a025c9db000a2bbca8a8f030087010c71c97311c75010e02197310695010e7538e2304ae3aca00bc00f0022007c0058003002e38b48d2806d1bc212c429780071cde199c4038825008637ec16a942e8087001c73791a51c5a199ca4088d91172203c2588bb308b613bc0408d592d1203c200bc01f0016379cc348a012de2005c71c8ead1a421b0c7594017800e1b247578d211c6d003e00885370ba60904007819b03da08ec57a81e70186357c57285b10b5e12545a0400f8022002c001800f0cf2005c25381b117fe045445784ef0ece0d2c649845a802f003c0058a011bcd003e008801f0016003ca8a84a703622ffc10d8aef115e13bc711876702ee02bc18f838901b5003e008801f0016000c0078e391bde5fc416297493111003e0038017001e027c6f396f130ad005e25280752bd2272c19e97490996010c2098217218e2d32007c4a50ba614dc04b81ad27aa511c4578779000e003c142818e801f13f4252853709864d7c12186ff002e0f5430485ed001e5c9200bc4c326be0f5437f80171332055c300804a813f35646ed81771bb100460088240813b198ca5b932a811f12c4bbf40118022002c044c4331d2901c62918def2f461342036d8491bc101866f48a011d3d014ec448de68023007c0058011286a290c0cb806100a61a748d28e691c5a38542dc8d2280a750d40cb8a43000e19e40298ea11d3638d412b80e480c3004414d801f291a0014a869435032e05ac52180070cf2084400580531d4238d470180e5015e0c7c16a84df2fca00d4019882d10ba22e406b8253276220f202cc4b301d1014ea1a8197148638cc1128e1a8023007c0058053002201640308de88023014c036874d002237a46f08deb1bb206445184011800e01c40088ea080e31d3414f8007011201c48d28bb91c29022675496170155014e036800700a501fe29780e280e31d7c748406d9bce0adc00397071d2d01ae74b97f51c0101866f5800702b237c202cc00700363322029d50f1bce0a7c99297072c2d012ec2b8dec807b076c9c3402d895201cc265821703fa173c43d947b26a9007e0058e58801b014c19e400b803e003400580a52ea245ea005c01f001a00f4016806500162bbc1fe8ad51f6d002e01e801f001645fc006804b00ca050c7db404b9e3e193488184b5305e17aa01ec02d0a6e007c00680650006174c01e84c926be012c03984a703622ffc08a88af07aa13bc3c58e7108b6138c45c89b924e60724ab88fb68097003400f806501923c5a01ec01f001a0352005c01f001a012c05284d311ba125c005802d00ca00f457783fd287a3eda025c02d003e0034032800b007a2bbc2538073000614dc2e8805900961324456834d0f4e0fbc9af811309c61bdc339966d0fd60514203846280970164277845b25ba2374461880d005a007c0068065001600f457783fd287a012a02cc02d0ba214dc005803d15de129c0398019000615e43be805909920d341f7935f1ce2144407a83ca80b300b429b803d094e17442bc87750efa15ec0dd937d0b0a007c006806500162bbc03987b70032000c03584c300b24d7c1ea83fd02721bfc17392e9052228a42f185ef144211f4516863904c2188448c895f07f628bc3d48c38807b00f400f800d00ca1b0478b917b3002560a01ec01f001a0184032800b007a01fa02cc4c30a6e144427680c10b56082c2d6403d910e43ea005c01f001a019401680030bae00f40d88059014a562c2698ba909de23642fb952326fa5524648857d24e61df4036853900161b041fc400b80d61b4431282bb0bea002c047406d984a33ecadc8c8c80b306c42538073000614dc5ff832f115e04543be877500d6130c1ea81c30cee141201ec02d0bae007c0068065007a0294ac584d309de236ca91881122b601b436080890fc6027402c807119923aea02cc06500b1027600f800d00ca00b40d680711f6d022603297dd0afa01660b5819b00f63c6c78f8ebb1da63ba41f28f1c807b003400f8065007a13bcac584b52b123aea025d5371f8100f60168537001a007c2eb80650032000ca91915b00da132449688ad069a24f4360935f039202743be87e3073a01642748089051239c423e898b009629141f783730aee00f202cc7e30d82175c00181ad007a01c402c8fb2813b00b400f800d2a4601b445686c10f4e456c2eb857d04621fac23e87411546033c549406d80ca01b4030408980323c4c7d9820f00561592035c01922ce03348b440619e42033478f400d805a007c00384a500c20344035958b09de00341bb868f2ccd0036016806b001a007c0308089000e0344ac584ef175217dc577809d0d1e56ca04ec34f22b612940039667082246341868fba811300340308207005a01ac00f8aef07fa04e48bb80a72bba28747c581cd1f3d0036035801f000e) (ReplayFast.packedGroup 6 0x2a019d13b0b8e34b2016c81111b64894b05921c804f48749fe907880375f948704011802a003c00f800b003600446f38027007e280459f8ea6804f379c3c682b31c8e001c0de88db2db254dc75440118016379c005801f002a006c008803f1d1e006c00595191a163a42008c007004e00b40088de8805b176c0fc9857153e18e423e40279bce001c723803d1d363a8410086cb1d45006e00a800f003e002c00d802730b6379a013cde70f1a0acc00381bd0c5a236ca9b8e5123b63ada00dc00b002a007c00d84ab005a014c261801f00ea011c16e8b050d8611f41a495c50b4e1a9c1ea401b800e006a008cde702aa004200dce9709663a3c723951d1bcd005600580150319005e0a68272802b003c00f800b002a0ac40d784b92bee3a5200ac01f001600546038052802b000c005801f00a657a4b20825f0d921b34af480172a860b14b2080151402376c0928df0802b3acc0278eb4801f002c0078e67086605b2007c01b001e007c013800b00661a74737801505aa4dd48d440338112005625381a50a7a0ad400a8163295a544c2068d4f017a1b8c379844f2e89003e00c800b0066001c01a8033004e003c00f800b0482379cc44804705ba02a40408de7000e061c03d881111b6280417040338032002c73982410016003c00d80270086391c019817500962804759404b830e01ec40888db03aa0b82019c0591bce391c25284c707ee00cc03d881111b65b647484043804e002c31880588067061c0c18dd8804f006c007801f0016009c021800700aa00cc7208e2d0d3a46948d484b515de38543319572806738cc019806302e201ac25a816d0712198c025406b800e38240478e0480c7001c6fb8e4b1c9e12d4bbf40558086002c00f800f0036009c7338073094e0fbc32d80070066015484e8df51c721b1425a8e3d021617aa02ac03300aa391a030c389009501560b88073094e0fbc32d8e01071212d4025c1cb0ada2074a7e8001037e0ab2021c00b003e003c00d80271c66399c0198e47071238040e580611d2d00ce00c831115de00ccb208f031c5e385c01484de80672bbc18880190066010c7178e7d1cee095c70b404395de0c44263804712a20e7c1cc83430652010c15a86cb2b9e034a019caef0622006401983cb1c5e39f470b81710712137cbd080af00520dfa019c31101d6018caa182c51d2a3a643b59768804f009c007800b0482379cc348e3300f6205c4078e4708a63802013c01f0016009c0038019006600d66f18a011cf500ce16e80071aca1b0c0e4806d0066376c6f68def0712198c2fe8a370cf900cec34807b1402205c407827b1c71009e007800b004e00cc6f38e910fa638ca019ce511c82427472584b300fd009e00c801b003e002c0018e73004e00b6c2d81748037002c74780350066003c00f800b0032006c016804b02120154035807100aa001c037810901f656ec9cc814680e3001c1e6406b82da0a6c03784b5031601acadd81c90426236a037cdbf1c0901560038df71c9e087c725404b8016003c01980350036391c025829b0176150c0ce94ad031605b43b78a3e805b001c18896411d1a0f2c73d81fd0cc6333ca458e76803700d4019800f003e002c001802d1c8e015403b801b00de3acc7378bd717a63aa40658e0a80df53ec46c80710d3a01bc8d2407180e201bc05f8ea680ef0154005800f006600d472380771d6639bc3b7818b08ae03ec712407780aa000c005800f006600d47238077048203ec05f8e2280ef150ca90947103fe353ca90819d0176009437592d901dd01c605f8e0880d7171ca7d88db11c622ec4198227022e4ef412d4055806600d4005801f001e391c15a81a7009703ec70d402d80320c44025802d00aa39f405f8e7a80ab012c2e380470db601540358eb32c2e3aa4331876f09625442035c0bf0799015602386db02a500b60258019056a12a40d3802d011a015473e8e171cee2e94961405580ee131c4a8954302b61b2402a83d4809739441e580470db60564725403580163a3c019800f003e002c025803500d662246f0406b9c8e379c0c585c7000e546440a8811256e236c0358e94806b006416e80351c8237847329519008e342c05491a4806b0b7400380190102171c01a8de3008e02a46f584b100e100d60c585c705ba001ca8c881510224adc46d8035000e00640fe8d651cf601ae3b7833680b301ac6f3404b801e002c7238de7007b012c74b4033801e007c005803d1c6a39a41c48e490066016470184b50396018475080071d3e099c000837480c3199c16a82af19dd016600c8e751c6a39a41c489512a860e6417d8a64807b00f4005800f003e018402c8007012e039c1208e330b8e01a204bcdf71c82427472784b52e3901660058e330016007c007803d00c2090404b8059130e382a04bcdf71ca2390484e84b50a520b54333927b0311018600c831101be0184b2083cb0d1639ec0348e2e80c3018404b8e3b017e38e204bc5c700b201a475940619c9e394484e84b32e3900f6007800b007a001c030800b001e00f404080070066025c6ed8a011c71025e2e380971bc206641018dee812f01ec500951d102e46a495782fc8103001c6ee803f9402393a01ec033007a39a471a8de91a423a8201ec03d007e376c71d804b8966547201fc5c7009637c4737807b0712547401f88168097)))) (q (q (ReplayFast.packedGroup 6 0x2c00d956d014100be01f801a801f003c017801b000e5fd489d402f8016004c00780118122564446d88bb0bfd003e0078011005e006c0039135227643ec25a8032805f003c008800b003655b478340118016006c00986c90016006c009956d000e00447b38f6d0b3200bc7b940118016006c009956d096a00440178f570f361f7c470866705aa58da017c01b00161b2c00940118016006c009956d1e9d003e00d80070016010c02084c3001e11cc23680471e0e44ec005801b2ada185c25a93ef005d003e02180110016006c00380352ada003c2b79150801f43ec0079136806b006c003808a802312d4005801b002655b40088041098604a433c812300a6008c097803503e201244a98437049616dc13b84ce80a7002c00d80132ada12d41b4845b25ba237426786cb02010046005801b002655b402084c30252001c02e8f550016006c009956d00221c54770401180365cbc00580132ada3d4479286010021010e02183ca809f031400d404b8d92006a021c043008f002c00d86c90025010e005801b002655b40038f311ea262147aa401f858e03e200dc01b0016293c0f0401b81b25504005801b0ade48a44aa8391245d006eaa0917b0016293cc44954122f6010c0058a4f2a82006c8d48047003e012c4c390df08563d4a025cecb015a3e1a023c0fb003f002caa08f53003e486a00dc04304225504005804d008e3d4c447907700422bbc1d8921b00361a7c0c5819d02822ec451e4047aa82002c7a98021063e00648e5869f1985010e021800b149e622400580432f0e008400c9541009a223c8e584b50d3e2ec45d440458042588a021d5410016004c881403d89ee064402d4035affe002a017c00b002643ea013c0ad0c69007e0108314802f40e48bb8257214d00562e091c6802349a4b6f8132801f09fc343400d85923fca005c00b002e0b5c006400b8016003400c8011002e003c00f8015012262242b98de28023005c00f800f002a15cc008401580163a3c00b800d096a0054005815f2edd005600680151a8e005e00b800b02d9005e00580271d2d0036006800b002e007c007802f175a00d4005801f002a00f470096410d8611e436281ee807b00d40178015001e007c0058027001a3aa47288eb3096202b45d68e25040a198c2424035801e007c0178bad0016007c007802f0032005401a8dfd1cea173c34580ad1c5e210470b40358016007c013800f005e006401a96410016380201ace7d1c16011c2e79611015a2eb471d81c91c4a33d4102402f8032002c008800d0069006e89c921b130e437a005c00b2d965504006801b0015009e066800d007a3a5200dc2eb0ab1005e17583bc801b005c006818c802f009c00d80170d2200ba019c2c92f8e0c1c2c99452805f0e440074017805e00cc006801708cd00be0068e8f005e006c0da800d008900be0218033001a3a3c006815f005e580447089cd2f36399a021d5e9006600340218e8f008b12cc1c2404389660034a87804317862f1c7018e6903b238d2021c4b309a6236c71984b306a100ce00680150066007c36585e10d920be2019c15f1d1d00be0068e468037001c006801b1d2d009e006816480370e44008400d801a009c005400d806600f400d800b000e010c006802f036a29e424d88c325ba203446e84d30962078cb2e914a801b006c021878d098e01d401e84a5001a14dc1ea80c5083606ec2db8cbf09de5d92021c02f007a006c00580070086011402591ab05d6001c027829309ae23844e6827d2be6077c8ac404f898e558cad9939128fe0e641a085a106521a3c041404b800e290c0db82932eca135c27780f6808b010c0178e8b007a006c00586790246001caf4850f00f20a6c13e804503c60c7c64495f305ea10948ac404589a623844e6827d2be644ea021c00b05d6001c3639653069100be01e802e8037006c019c03d0016001c2f8402f801a031200dc007007a4874017801b007a003400380331eaa06d40f18837227500ce01e801b001a001cac584f7018a06d483c402f803600f40068a790189006e01e801b005b001c90e401b805a00f4006800b000e3d5400d84b1244a001c240847f227603ec0f18007001a3d540ca96d30016062c211800721c20e24525885510fe09f4019925505dd006e003801b005e238c419803f032a171c05b9618807f001c89d402fac1653ec8a5401ba276171ca7d88d911c620cc07d802f00360652017d6d320f1006e89d817f1a5a07246b282c5003500b601e800d001600bc175802c805f00340038f5f2366290caf495630626420c12890e6805b011c2638007018a290caf495632ca611c44a8850b03920114436812c801b002c00680278722006400ec00723990036005800d30020e4418e400d801601f440888db2b1213bcba58047098e009c25282eb000e0034aa184d70b6e00743c682452fda528c29b839e803b33242589543058a01f440b89cd05e6001c00e84252355007600392252a860b14023862d0db646b4bf890f4801b002cba5802705d6001c006801d1991009e00580270722024c003921d27fa36745cb8ff2804f00f40138007005a01f2013c00b000e009c1c8921d072217e489d4027807a002caa182c5000e48749fe82110126001c03e880f004e3674937950f21c205f4294827d2dba500cb39842105be00bc11a403d8722) (q (ReplayFast.packedGroup 6 0x4404d805e80d300440038071007a024457780ad010e005c0fd863500d2022a05bc02b08964aca026c3890d0100f6003807100b22804062803d0056013400780330a6a4af42fe801511862034c478011015202da062c6c3007a4fc400a40b780160504166403d803a00f405b80c5002a189c00f40c5808a00f605b803d0189032e29481cb1831031603880150d06007a01ec0c5001e01c402c80170c0a00f2060c6630181031602c80b7001e007cb0f8bad006e031404540b7803a01c44aa95ff006501160489888807b447401e88b9117e18d493792ed256e01142158011016e022a064c17915b9031e03984a707dd016e005805a80db1dac3b7806c818b137c04b409b858e074c25f809b268a207204ac2c7012a358205fc4a700e6427c14a9443017e150c1cb841e8187018404b40c18ed65192010c0ad004202ec0ce80870a8630b40b38d4f0dc64b6497888fe817f132407640bda9be2074a7e4057aada015a05cd2c109c102de27b82188157074440e40a189821974b4394ba801b003400780a10172022c57781a5003a084409c80a700b202dc00a80b3062a002405587968167069404b80b3074d02e60e594528143587c05040ab8392514a050c02101560c5459c80a1297e01c2055c0ab012d02de015827d281d02d6260866705aa0abc04d40b3894e0cc438f87232ccd02c6a05803281571304045866700c305c4030400d802e003400840a9894e2eb49728119012e016426f808a801b00340078019003a02a4a8a86ab002902a6b9880708017002cbfc40a780160e82052c00b109902860058392813f002c908409780164682049c00b1e91023e0058f468117002c8654089801634c2041c00b1e9502060058d5680ff002c905407d801646fa03dc00b240901e6005921280ef002c8964075801641aa038c00b23e501be00591fc80db002c900406b801647e2031c00b1e85017e00591ee80bb002c83340598016418a02ac00b23e9014e0059206809f002c8ff404b801647da024c00b2025011e00590d28087002c86a40418016433a01fc00b219900ee00590ba8067002c8f8402f8016480a016c00b1e5d008e00591b8803f002c8db401d80163a0200dc00b1e8900660058fdc802f002c8f64015801645aa008c00b2249003e0058f3e801b002c79f89612249002e016802f0bf2002c00680108017005c005801f003a11cc4138625001e005401186de802b003c017800d008e00b400d800720f248940c084b12b99003e00f801d001611cc00b88270c521894ae284c7005a003400d8007001e00641b8803b00ea00bc33c81230a6e14441fa8015006624fca23947902d606e46b2807b09320b143cf40338036001c006802f003a00540e780170016131c016803b001e41e403e8181102e20544e6885707e648ca017c00f00160bac009800d005d00b600680170036001c005801f003a08dc7aa401d801a007200bc00d0091003e00d800d000e003c8be400dae96003200ac01b0d8e007a007c04b003d003600f801b000e002c00680390026003c016802109522904a1c823700ae565c02f83cb185e176c00a8a950d8e126200ac01b0952002ca1c816b0042565c01c8013000e015c00f823722b6457c8ba91770a8e28c4b379038801f002c0068039002612cc00f801b000e003c0168021046e2ce4577961f020a005c00c801508a900b600683910b16002a007c00b001a00e4009801f079608dc783400d801e0034027855b005a3fac7f682332c0100b6007800d009e156c259801f0016010c7db80192c023f3c470804108e6130c4999418801b003c00d800b009e0034021803300422ce47db8fc51fda0d5cb6c400d8016007c02984730082130c23686170036013c021803f0a6e1294259800f000e00cc039802116720f5432d800d005a3f12029c019001e3f3a027c00f0016010c0098fa68087006c007800b2ada3b0a016d3612f35007e021801f284a010c02780530716002c01c80130036001c0168f21230e0084254943900ae565c8c6915b0c2a52a42ca40538086013c029801b000e3d540058039002601d400d80070042587c082813080a7010c00e404f80860126007831d0035010e1c8800f00160134b1d8c32802f005c8ad403f801e3eda019c00f1d8500b600d80070016004c882401f86f6006a008c02d0035003ec0080430066004400784b50036001c005803f009e008402484d511c2273490e898721c202e400f91aa8093006c0038a02808701240218033001e12d402387dc8093010c0198011001e12d400d8007001600fc02780211672011c26a88e3106648948d581d314562bbc83c40478036001c28f4043b002003c0088033007e14dc00d84a5096a0074261804f00e60f5432d804309aa236c94f93328087006c00580211672001c2db81372356331c870401d8032007400d403f868a006a019c0330022003c1c884b519e6135446d8035a53e49a2019d7f5001e006c0058033006a008459c8043059e0a2c01f91a48087003c00880332e3645da01ac033001e004478b828b1e9d00ce00d84a50022003c10886790246002c29b8033006a01cc01080430082130c239822f19fe0f5428b8079133d010e00d800b00422ce400c83e7059e464c01fd269270603e201ac01107223c5a019d63b072245e2008c0110016006cab6804f2fea) (ReplayFast.packedGroup 6 0x1814b2094bd097a010a001c00b0022025cb1180051e060032000c003000100860058013175a00849b940018cc6004c00080530d864cc401740018c0a4a0c490980b001612dc01c801d006211841758921124a2314932804b2bde119412a82610a1a0a0400040258016006c01c801d008e01dc96a8074803f002c009801b00720074023807b00de007c361809f097a03a2010c00b000a3c0c012801b012e008404f804700f6095c03a40218866025a00cc00b003600e400e8019013e011c03b895102e208a40e48075007a2bbc037401b80160114010802d0036001c01a80368037011401080330036009c041802b012e023c2fe80c0805b00b40054045801200ac04b8033004e0124022800b0066002401385330d9d01260058009006600e400f801c808b1e4c03681410c0a2aca015c00b001a00ac78181a3056258e201bc037001500b6019802700720074009956303d2301c0318083003600b474680dd012500d6b20800c80671b0c006402b801a001c0348070804f1b1400640219402005200fccad00fd0066022800a802f1db43b491a8802b0084006401380160034a6e800700c900461c4866318e22022000c00101710036000801e8017000400c40098002001c00f400380021a5400f40018002005c00180550002024402b800c8003000402b800e8003012426080130002002453c9435012e065c074808a801301c400480130022025c05680490016148c02e84f700c1002e024857110ee49a2004c0010026004404b9623001202b4024854b0a82002c0458529014100463b79691009100060088027002a000402484c1006600ac01a8529015e072c0a7935110423b9c00e4035802a022a015c015004e004c02484c12ada01c432e80cb0115009e0008058802b005404b80110316000400980490982152c16a8667004e0074ab6805b00e1005600a8010804f00ac9508098802b00040d180130856152c02c8139014e140c0c284f7157d000600980270002062c0084001802200543b783a308ae0124000808a802b01c40128013036a0ad4ab68a7d012e069c0b5801d002200ac02484c105aa026440e884330c6022a009c015009200d40099269003a4abc411925e806b02440288035010e067405d80490a8654840b381c90099014601a8049098201440338071011600440da86670185019e00a80350092004c038808b003a06d492f80ab012d014616b8014800314a432e84c1017a15c4000884b30a100d600a8049059e00d4028809700060244008842300b20c7c1738a7305a629c201ac013006a00ac00e4035802a012494e8035103901460338011002a004c02484c100b20074015805080cf012400a82cf0006024402c818500ce022c05781cb30a249b45e2406783464a12030d4bb0f4a49a202fc179015e06bc21e8249049a072408b81e480af5fd4024404d870602d2025c7290e5611a4044404980060152022c09f010a01f201ec09f008e14a41c48fa32f4100de0498085005900ce0c28036803f006402a804500720074024803300e2007c00881d5175a2bbc04b803d0095007e00f8097175a01a200fc039003a013400f8031140202a4007404dabd2301c4a8805f011607241c497a104ae14bc439805926a22bbc0a8817b001d012e045822900b101260228055009a012c0388049010a18f400f4049802e558c0458049012e06bc15880ad00b2140c00580c88093558c045971d06ca12f4024404b8072523415a8005004a016402b804b0021015e53c95632a1a0182026c05500660754038403380660112024c01f2bd2017a019c039003a32b43648032808b01940248045001e005402a805705ee00745778105119e587c026406180be025c12b808a80af598453c95631486013602f80970116095c02c404b8272029c005819e80930154022800f0092005c00a804b00ae017c25e85128097005417b801c8093005c00a8a792ac6290c04b808b09e20162022c05502c2005201ec01115de016409c80a7016500de0b980488007000c010c00700e1000e5008021006e0bac009801d0a6a00cc015803d001e000c02584f5002e011416393a48097311c02f40378042003c0088037003a14d4019803d15de005c57680458d82012a01bc03712aa136c0194021807a00840078015004a588c97289db012e122c00b876f0c0a0134340808b0706619a010c00f002a008400e86c30161008601b803d012225540198aef0bfa00845778017015a025c3b7804d011500de003807100d200f402280612a1e022c00f80370976001c0388003004a13d400b806711da0052033c00700e2588c0334061800e01c403080699402003a030c05f008a007c01b84bb000e01c401e8061188e0052030c025000e01c4b1180a90c6a005c3b786050a460272022c01f00c2003c1cd8045001d01860348011003e00dc25d800700e200f4030809501164ad440e83ed00e602dc00b407380e613240018081000e01c406384a70a6e196c33a841f07b5025600a803d006e001c03895210a860724a38838301290186034801f002200dc25d800700e200f403080170136022c05bc6630179026e01280910042067405d9521003a072405b4061807a009426480110006020404880c7062a02fc32d863500c2022a034c011003e00dc02f80691956003a034c00700e2026c03480148137))) (q (ReplayFast.packedGroup 2 0xc056809700320e2426686c50ad201e445080173119000e012806e8003002c007800900360084000804700de007c04b80ad056206bcb118075011a001427b848701460a6402f40018012003c000800b0042004c00d800300d600fc011852f0c0a5904a5e84bd009d000e005801300360294001803b0082) (q (ReplayFast.packedGroup 1 0x545008009001e0004bab800b003600e400e804700ee000c5d68aef012e01d400c811d0d863c0c03f802901c1000e00580770036011c03781730a52) (ReplayFast.packedGroup 0 0x34003800b00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38538 : (runProg 6 (evenMask 217) (s38538,get4 s38538 0) p38538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h72 h82 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38538 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7165,(R u1 Z9 1)⟩,⟨Z768,Z4548,(R Z7807 u104 104),Z768⟩,⟨(R u27 Z1572 27),Z6082,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 (R u18 Z2557 18) 34),(R (R Z6741 u44 44) u108 108),(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3547,Z7280,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u18 Z1003 18),(R (R Z4831 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1880 37),Z6229,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u27 Z528 27),Z3749,Z7430,(R u27 Z528 27)⟩,⟨(R u120 Z1236 120),Z5196,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6479,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2946,Z6935,Z2946,Z2946⟩⟩,⟨⟨Z682,(R (R Z4000 u8 8) u72 72),Z7673,Z682⟩,⟨(R u91 Z1430 91),(R Z5754 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,(R (R Z6630 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3198,Z7047,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,Z7190,(R u65 Z62 65)⟩,⟨Z793,(R (R Z4737 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),Z793⟩,⟨Z1618,Z6103,Z1618,Z1618⟩,⟨Z2618,Z6760,Z2618,Z2618⟩⟩,⟨⟨(R Z347 u72 72),Z3598,Z7304,(R Z347 u72 72)⟩,⟨(R Z1039 u82 82),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1903 101),Z6270,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),Z6872,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z582,Z3810,Z7459,Z582⟩,⟨(R u18 Z1327 18),(R Z5363 u36 36),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2276,Z6513,Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z6980,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z704,(R (R Z4040 u8 8) u72 72),(R (R (R Z7705 u44 44) u104 104) u108 108),Z704⟩,⟨(R Z1499 u85 85),Z5962,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z6654,Z2414,Z2414⟩,⟨Z3233,Z7071,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,Z7235,(R u65 Z118 65)⟩,⟨Z822,(R (R (R Z4769 u8 8) u22 22) u72 72),Z7839,Z822⟩,⟨Z1649,Z6147,Z1649,Z1649⟩,⟨Z2662,Z6782,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z447 65),Z3639,Z7365,(R u65 Z447 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4939,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1974 37),(R Z6317 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2890 120),(R Z6893 u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3854,Z7476,(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),(R Z5437 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6588,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),(R Z7010 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z720,Z4160,(R Z7774 u104 104),Z720⟩,⟨(R Z1526 u22 22),(R (R Z6002 u44 44) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2444,Z6682,Z2444,Z2444⟩,⟨Z3271,Z7116,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z182,Z3491,Z7264,Z182⟩,⟨(R u27 Z954 27),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,(R Z6203 u104 104),Z1765,Z1765⟩,⟨(R u37 Z2708 37),Z6826,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z492,Z3694,(R (R Z7381 u44 44) u108 108),Z492⟩,⟨Z1194,(R Z5105 u36 36),Z1194,Z1194⟩,⟨(R u57 Z2080 57),Z6457,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2930 121),Z6913,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z665,Z3885,Z7654,Z665⟩,⟨(R u27 Z1398 27),Z5619,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R Z6610 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3149 121),Z7026,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z747,(R Z4348 u22 22),Z7790,Z747⟩,⟨Z1547,Z6054,Z1547,Z1547⟩,⟨(R (R Z2487 u104 104) u108 108),Z6720,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3304 120),(R Z7147 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7170,(R u65 Z21 65)⟩,⟨Z773,Z4592,(R Z7811 u104 104),Z773⟩,⟨(R u91 Z1586 91),Z6087,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,Z6745,Z2568,Z2568⟩⟩,⟨⟨(R Z295 u72 72),Z3563,Z7284,(R Z295 u72 72)⟩,⟨Z1008,(R (R Z4838 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1890 101),Z6246,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,(R Z6860 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z546 91),Z3758,(R (R Z7437 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u120 Z1245 120),Z5261,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6486,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),Z6940,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z686,(R (R Z4008 u8 8) u72 72),Z7678,Z686⟩,⟨(R u21 Z1455 21),(R Z5774 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2386,(R (R Z6636 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3202,Z7051,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3408,(R (R Z7195 u44 44) u108 108),Z88⟩,⟨(R Z801 u8 8),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7827 u44 44) u108 108),(R Z801 u8 8)⟩,⟨Z1626,Z6126,Z1626,Z1626⟩,⟨Z2630,Z6764,Z2630,Z2630⟩⟩,⟨⟨Z352,Z3603,Z7337,Z352⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4874 u8 8) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6277,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2834 120),Z6876,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z592,Z3816,(R Z7463 u104 104),Z592⟩,⟨(R Z1354 u82 82),(R Z5377 u36 36),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u37 Z2285 37),Z6525,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6988,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z708,(R (R Z4048 u8 8) u72 72),(R (R Z7715 u44 44) u108 108),Z708⟩,⟨Z1504,Z5969,Z1504,Z1504⟩,⟨Z2427,Z6662,Z2427,Z2427⟩,⟨Z3247,Z7077,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,Z7242,(R u65 Z129 65)⟩,⟨(R Z827 u72 72),(R (R Z4782 u8 8) u72 72),Z7845,(R Z827 u72 72)⟩,⟨Z1654,Z6157,Z1654,Z1654⟩,⟨(R u120 Z2679 120),Z6787,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z462,Z3645,Z7369,Z462⟩,⟨(R u21 Z1152 21),(R Z5058 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),(R (R Z6321 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2898 120),Z6897,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z634,Z3861,Z7480,Z634⟩,⟨(R u91 Z1384 91),(R Z5463 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6596,Z2325,Z2325⟩,⟨(R u57 Z3111 57),(R Z7014 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z724,Z4242,(R (R Z7778 u44 44) u108 108),Z724⟩,⟨Z1535,Z6009,Z1535,Z1535⟩,⟨Z2451,Z6693,Z2451,Z2451⟩,⟨Z3280,Z7124,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3512,(R Z7268 u104 104),(R Z189 u72 72)⟩,⟨(R u91 Z977 91),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1791 u33 33),(R (R Z6207 u44 44) u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6833,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z501,Z3715,Z7388,Z501⟩,⟨(R Z1198 u85 85),(R Z5138 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),(R Z6462 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z6920,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,(R (R Z3974 u8 8) u72 72),Z7658,Z670⟩,⟨(R u27 Z1402 27),(R Z5670 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R Z6614 u104 104),Z2361,Z2361⟩,⟨Z3172,Z7030,Z3172,Z3172⟩⟩,⟨⟨Z752,Z4372,Z7795,Z752⟩,⟨Z1551,Z6066,Z1551,Z1551⟩,⟨(R u57 Z2499 57),Z6725,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3310 120),(R Z7151 u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7179,(R u65 Z25 65)⟩,⟨Z777,Z4664,(R Z7815 u104 104),Z777⟩,⟨(R u91 Z1596 91),Z6091,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6749,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩⟩,⟨⟨Z300,Z3574,Z7290,Z300⟩,⟨Z1025,(R (R Z4847 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1894 101),Z6250,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z6864 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),Z3773,Z7441,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5317 u22 22) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,Z6499,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6944,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z690,(R (R Z4016 u8 8) u72 72),Z7683,Z690⟩,⟨(R u21 Z1467 21),Z5850,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2395,(R (R Z6641 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3207,(R Z7060 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,Z7200,(R u1 Z92 1)⟩,⟨Z806,(R (R (R Z4753 u8 8) u22 22) u72 72),(R (R Z7831 u44 44) u108 108),Z806⟩,⟨Z1631,(R Z6137 u104 104),Z1631,Z1631⟩,⟨Z2642,(R Z6771 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u1 Z415 1),Z3615,Z7341,(R u1 Z415 1)⟩,⟨Z1135,(R (R Z4891 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z6284,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2840 120),Z6880,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z603,Z3823,(R Z7467 u104 104),Z603⟩,⟨(R Z1358 u82 82),Z5384,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u37 Z2294 37),(R Z6571 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7002 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z712,Z4088,Z7720,Z712⟩,⟨Z1512,Z5986,Z1512,Z1512⟩,⟨Z2432,Z6666,Z2432,Z2432⟩,⟨Z3260,Z7081,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3465,Z7246,(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z898 18),(R (R Z4787 u8 8) u72 72),Z7849,(R u18 Z898 18)⟩,⟨Z1658,Z6170,Z1658,Z1658⟩,⟨(R u120 Z2686 120),Z6791,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z472,Z3665,(R Z7373 u104 104),Z472⟩,⟨(R u21 Z1161 21),Z5079,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6329,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6901,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3868,Z7484,(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),(R (R Z5471 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2335,Z2335⟩,⟨(R u57 Z3124 57),(R (R Z7018 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z732,(R Z4256 u22 22),Z7782,Z732⟩,⟨Z1539,Z6018,Z1539,Z1539⟩,⟨Z2464,Z6701,Z2464,Z2464⟩,⟨(R u120 Z3292 120),Z7139,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3521,(R (R Z7272 u44 44) u108 108),(R Z193 u72 72)⟩,⟨Z989,(R (R Z4813 u8 8) u72 72),Z989,Z989⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨(R u101 Z2734 101),(R Z6848 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z508,Z3721,Z7395,Z508⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5148 u36 36),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u34 Z2122 34),(R (R Z6467 u44 44) u108 108),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2938 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,(R (R Z3982 u8 8) u72 72),(R Z7663 u104 104),Z674⟩,⟨(R u91 Z1422 91),Z5723,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2370,(R Z6619 u104 104),Z2370,Z2370⟩,⟨Z3179,Z7034,Z3179,Z3179⟩⟩,⟨⟨Z757,Z4468,(R (R (R Z7799 u44 44) u104 104) u108 108),Z757⟩,⟨(R u27 Z1558 27),(R Z6071 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6729,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,(R (R Z7155 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3380,Z7184,(R u65 Z30 65)⟩,⟨Z784,Z4726,(R (R Z7819 u44 44) u108 108),Z784⟩,⟨Z1608,Z6096,Z1608,Z1608⟩,⟨Z2600,(R Z6756 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3579,Z7298,(R (R Z323 u5 5) u8 8)⟩,⟨Z1035,(R (R Z4857 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1898 101),(R Z6262 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,(R (R Z6868 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z567,Z3789,Z7455,Z567⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5345,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z6507 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),Z6976,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z700,(R (R Z4026 u8 8) u72 72),Z7701,Z700⟩,⟨(R Z1494 u85 85),Z5943,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,(R (R Z6645 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3211,Z7064,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R (R Z7231 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z813,(R (R (R Z4758 u8 8) u36 36) u72 72),Z7835,Z813⟩,⟨Z1642,(R (R Z6142 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2647,Z6776,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3632,Z7351,(R u65 Z434 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4903 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1970 37),Z6289,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z6884,Z2858,Z2858⟩⟩,⟨⟨(R Z613 u108 108),Z3833,(R (R Z7471 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1369 27),(R Z5431 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2307 101),Z6578,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3075 u44 44),Z7006,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z716,Z4148,(R Z7770 u104 104),Z716⟩,⟨(R Z1521 u22 22),(R Z5997 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2437,Z6674,Z2437,Z2437⟩,⟨Z3265,Z7112,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3473,Z7260,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R Z4793 u8 8) u72 72),(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6189,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2697,(R (R Z6822 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R Z481 u2 2),Z3689,(R (R Z7377 u44 44) u108 108),(R Z481 u2 2)⟩,⟨Z1180,(R Z5090 u22 22),Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z6340,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2918 57),(R Z6909 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z647,Z3881,Z7488,Z647⟩,⟨(R u91 Z1393 91),Z5591,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z6605 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7022,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z738,(R Z4320 u22 22),Z7786,Z738⟩,⟨Z1543,Z6030,Z1543,Z1543⟩,⟨(R (R Z2482 u104 104) u108 108),Z6714,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u120 Z3299 120),Z7143,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z247,Z3538,(R (R Z7276 u44 44) u108 108),Z247⟩,⟨Z995,(R (R Z4820 u8 8) u72 72),Z995,Z995⟩,⟨(R (R Z1867 u98 98) u104 104),Z6222,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2753,Z6852,Z2753,Z2753⟩⟩,⟨⟨Z512,Z3742,(R Z7426 u104 104),Z512⟩,⟨Z1229,(R Z5155 u36 36),Z1229,Z1229⟩,⟨(R u34 Z2137 34),Z6475,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2942 121),Z6929,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z678,(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z7669 u44 44) u108 108),Z678⟩,⟨(R u91 Z1426 91),Z5737,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,(R Z6624 u104 104),Z2376,Z2376⟩,⟨Z3192,Z7042,Z3192,Z3192⟩⟩,⟨⟨Z761,Z4526,(R Z7803 u104 104),Z761⟩,⟨(R u27 Z1565 27),(R (R Z6075 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2547 34),Z6736,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3351,Z7166,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z770,Z4550,(R Z7808 u104 104),Z770⟩,⟨(R u91 Z1580 91),Z6084,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2558 34),Z6742,(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨Z290,Z3548,Z7281,Z290⟩,⟨(R u18 Z1004 18),(R (R Z4832 u8 8) u72 72),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 Z1885 37),Z6230,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6857 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,Z7431,(R u27 Z531 27)⟩,⟨Z1238,(R Z5210 u22 22),Z1238,Z1238⟩,⟨(R (R Z2165 u98 98) u108 108),Z6481,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z683,(R (R Z4002 u8 8) u72 72),Z7674,Z683⟩,⟨Z1447,(R Z5755 u36 36),Z1447,Z1447⟩,⟨Z2381,(R (R Z6632 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3199,Z7048,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,Z7191,(R u65 Z63 65)⟩,⟨Z796,(R (R Z4738 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),Z796⟩,⟨Z1620,Z6106,Z1620,Z1620⟩,⟨Z2619,Z6761,Z2619,Z2619⟩⟩,⟨⟨(R Z348 u72 72),Z3599,Z7334,(R Z348 u72 72)⟩,⟨Z1040,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1904 101),Z6273,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),Z6873,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3811,Z7460,(R Z588 u44 44)⟩,⟨Z1330,Z5366,Z1330,Z1330⟩,⟨(R u37 Z2278 37),Z6514,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z6983,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z705,(R (R Z4042 u8 8) u72 72),(R (R Z7712 u44 44) u108 108),Z705⟩,⟨Z1500,Z5963,Z1500,Z1500⟩,⟨Z2415,Z6657,Z2415,Z2415⟩,⟨Z3234,Z7073,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,Z7236,(R u65 Z125 65)⟩,⟨(R Z824 u72 72),(R (R Z4771 u8 8) u72 72),Z7840,(R Z824 u72 72)⟩,⟨Z1651,Z6149,Z1651,Z1651⟩,⟨(R (R Z2670 u36 36) u56 56),Z6784,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3641,Z7366,(R u65 Z450 65)⟩,⟨(R Z1147 u82 82),(R Z4957 u22 22),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1995 101),(R Z6318 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2892 120),(R (R Z6894 u44 44) u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z618,Z3858,Z7477,Z618⟩,⟨(R u91 Z1381 91),(R Z5443 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6590,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R Z7011 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z721,(R Z4196 u22 22),(R Z7775 u104 104),Z721⟩,⟨Z1528,Z6005,Z1528,Z1528⟩,⟨Z2445,Z6689,Z2445,Z2445⟩,⟨Z3274,Z7119,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z183,Z3495,(R (R (R Z7265 u44 44) u104 104) u108 108),Z183⟩,⟨(R u91 Z967 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1782,(R Z6204 u104 104),Z1782,Z1782⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6827,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z496,Z3696,(R (R Z7382 u44 44) u108 108),Z496⟩,⟨(R Z1195 u85 85),(R Z5117 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2093 121),Z6458,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),Z6914,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,Z3886,Z7655,Z666⟩,⟨(R u27 Z1399 27),Z5623,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),(R Z6611 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),Z7027,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z749,(R Z4352 u22 22),Z7791,Z749⟩,⟨Z1548,Z6057,Z1548,Z1548⟩,⟨Z2488,Z6722,Z2488,Z2488⟩,⟨(R u120 Z3305 120),(R Z7148 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7173,(R u65 Z22 65)⟩,⟨Z774,Z4600,(R Z7812 u104 104),Z774⟩,⟨(R u91 Z1590 91),Z6088,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),Z6746,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,Z7285,(R Z296 u72 72)⟩,⟨Z1014,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1891 101),Z6247,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2790 120),(R Z6861 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3759,Z7438,(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R Z5314 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2170,Z6489,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z6941,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z687,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7679,Z687⟩,⟨(R u21 Z1456 21),(R Z5776 u36 36),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2388,(R (R Z6637 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3203,Z7056,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3410,Z7196,(R u1 Z89 1)⟩,⟨(R Z802 u8 8),(R (R Z4745 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),(R Z802 u8 8)⟩,⟨Z1628,Z6127,Z1628,Z1628⟩,⟨Z2632,Z6767,Z2632,Z2632⟩⟩,⟨⟨Z406,Z3604,Z7338,Z406⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4883 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6278,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u120 Z2836 120),Z6877,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z593,Z3817,(R Z7464 u104 104),Z593⟩,⟨(R Z1355 u82 82),(R Z5379 u36 36),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2287 37),Z6526,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6989,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z709,Z4052,(R (R Z7716 u44 44) u108 108),Z709⟩,⟨Z1506,Z5970,Z1506,Z1506⟩,⟨Z2429,Z6663,Z2429,Z2429⟩,⟨Z3257,Z7078,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,Z7243,(R u65 Z130 65)⟩,⟨(R Z828 u72 72),(R (R (R Z4784 u8 8) u22 22) u72 72),Z7846,(R Z828 u72 72)⟩,⟨Z1655,Z6158,Z1655,Z1655⟩,⟨(R u120 Z2680 120),Z6788,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z463,Z3649,(R (R (R Z7370 u44 44) u104 104) u108 108),Z463⟩,⟨Z1154,(R Z5073 u22 22),Z1154,Z1154⟩,⟨(R u101 Z1999 101),(R (R Z6322 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2900 120),Z6898,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z637,Z3862,Z7481,Z637⟩,⟨(R u91 Z1385 91),(R (R Z5466 u22 22) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6598,Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R Z7015 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,Z4246,(R (R Z7779 u44 44) u108 108),Z726⟩,⟨Z1536,Z6010,Z1536,Z1536⟩,⟨Z2455,Z6694,Z2455,Z2455⟩,⟨Z3283,Z7126,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3515,(R Z7269 u104 104),(R Z190 u72 72)⟩,⟨(R u91 Z979 91),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1813,Z6209,Z1813,Z1813⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6835,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z504,Z3716,Z7389,Z504⟩,⟨Z1201,Z5140,Z1201,Z1201⟩,⟨(R u121 Z2109 121),(R Z6464 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z6921,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,(R (R Z3976 u8 8) u72 72),(R (R (R Z7660 u44 44) u104 104) u108 108),Z671⟩,⟨(R u27 Z1403 27),Z5691,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,(R Z6616 u104 104),Z2365,Z2365⟩,⟨Z3173,Z7031,Z3173,Z3173⟩⟩,⟨⟨Z753,Z4400,Z7796,Z753⟩,⟨Z1552,Z6067,Z1552,Z1552⟩,⟨(R (R Z2511 u17 17) u33 33),Z6726,(R (R Z2511 u17 17) u33 33),(R (R Z2511 u17 17) u33 33)⟩,⟨Z3313,(R (R Z7152 u44 44) u108 108),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7180 u104 104),(R u65 Z27 65)⟩,⟨Z778,Z4670,(R Z7816 u104 104),Z778⟩,⟨(R u91 Z1597 91),Z6093,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6752,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨Z317,Z3575,Z7291,Z317⟩,⟨Z1032,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1895 101),Z6257,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R (R Z6865 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z557 91),Z3784,Z7442,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5320 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2209,Z6500,Z2209,Z2209⟩,⟨(R u121 Z2973 121),Z6973,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z691,(R (R Z4020 u8 8) u72 72),(R (R Z7698 u44 44) u108 108),Z691⟩,⟨Z1470,Z5851,Z1470,Z1470⟩,⟨Z2398,(R (R Z6642 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3208,(R (R Z7061 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,Z7201,(R u1 Z99 1)⟩,⟨Z807,(R (R Z4754 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),Z807⟩,⟨Z1632,(R Z6138 u104 104),Z1632,Z1632⟩,⟨Z2644,(R (R Z6772 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z417 1),Z3616,Z7344,(R u1 Z417 1)⟩,⟨Z1136,(R (R Z4892 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1961 37),Z6285,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2841 120),Z6881,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z605,Z3824,(R (R Z7468 u44 44) u108 108),Z605⟩,⟨(R u27 Z1363 27),Z5388,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),(R (R Z6574 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7003,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z713,Z4124,Z7721,Z713⟩,⟨Z1513,Z5988,Z1513,Z1513⟩,⟨Z2433,Z6667,Z2433,Z2433⟩,⟨Z3262,Z7109,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3469,(R Z7257 u104 104),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R Z4788 u8 8) u72 72),Z7852,(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6171,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2690 120),Z6792,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z475,Z3666,(R Z7374 u104 104),Z475⟩,⟨(R u21 Z1163 21),Z5081,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6337,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6905,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3874,Z7485,(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5488 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2336,Z2336⟩,⟨(R u121 Z3132 121),(R (R Z7019 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,Z4260,Z7783,Z733⟩,⟨Z1540,Z6021,Z1540,Z1540⟩,⟨Z2465,Z6702,Z2465,Z2465⟩,⟨Z3293,Z7140,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3522,(R (R Z7273 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u18 Z990 18),(R (R Z4815 u8 8) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1854,Z6217,Z1854,Z1854⟩,⟨(R u101 Z2738 101),(R (R Z6849 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z509,Z3722,Z7396,Z509⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5150 u36 36),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u34 Z2126 34),(R (R Z6468 u44 44) u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2939 121),Z6926,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z675,(R (R Z3984 u8 8) u72 72),(R Z7664 u104 104),Z675⟩,⟨(R u91 Z1423 91),Z5730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R Z6620 u104 104),Z2371,Z2371⟩,⟨Z3181,Z7036,Z3181,Z3181⟩⟩,⟨⟨Z758,(R Z4476 u36 36),(R (R (R Z7800 u44 44) u104 104) u108 108),Z758⟩,⟨(R u27 Z1559 27),(R Z6072 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z6731,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3322,(R (R Z7156 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,Z7185,(R u65 Z32 65)⟩,⟨Z787,Z4728,(R (R Z7820 u44 44) u108 108),Z787⟩,⟨Z1609,Z6098,Z1609,Z1609⟩,⟨Z2606,(R (R Z6757 u44 44) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3591,(R Z7299 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1036 u82 82),(R (R Z4858 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1899 101),(R (R Z6265 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z6869,Z2821,Z2821⟩⟩,⟨⟨Z570,Z3791,Z7456,Z570⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5352,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z6508 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),Z6977,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z701,(R (R Z4028 u8 8) u72 72),Z7702,Z701⟩,⟨(R Z1495 u85 85),Z5954,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,(R (R Z6646 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3219,Z7065,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,Z7232,(R u65 Z115 65)⟩,⟨Z815,(R (R Z4759 u8 8) u72 72),Z7836,Z815⟩,⟨Z1644,(R (R Z6143 u44 44) u108 108),Z1644,Z1644⟩,⟨Z2649,Z6777,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z437 65),Z3633,(R Z7362 u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4906 u22 22),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),Z6301,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2886 120),Z6889,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3835,(R (R Z7472 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),(R Z5432 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6579,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3076 u44 44),Z7007,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z717,(R Z4150 u36 36),(R Z7771 u104 104),Z717⟩,⟨(R Z1522 u22 22),(R Z5998 u104 104),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2438,Z6676,Z2438,Z2438⟩,⟨Z3267,Z7113,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z175,Z3475,Z7261,Z175⟩,⟨Z936,(R (R Z4794 u8 8) u72 72),Z936,Z936⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6190,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2700,Z6823,Z2700,Z2700⟩⟩,⟨⟨(R Z484 u2 2),Z3690,(R (R Z7378 u44 44) u108 108),(R Z484 u2 2)⟩,⟨Z1182,(R Z5091 u22 22),Z1182,Z1182⟩,⟨(R u57 Z2070 57),Z6341,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2925 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z648,Z3882,(R (R Z7636 u44 44) u108 108),Z648⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2348,(R Z6607 u104 104),Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7023,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z739,(R Z4328 u22 22),Z7787,Z739⟩,⟨Z1544,Z6034,Z1544,Z1544⟩,⟨(R (R Z2483 u104 104) u108 108),Z6715,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u120 Z3301 120),Z7144,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3539,(R (R Z7277 u44 44) u108 108),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1000 18),(R (R Z4826 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6224,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2758,Z6853,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R (R Z7427 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u120 Z1231 120),Z5163,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2140 u44 44),Z6476,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),Z6930,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7670 u44 44) u108 108),Z679⟩,⟨(R u91 Z1427 91),Z5741,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2377,(R Z6625 u104 104),Z2377,Z2377⟩,⟨Z3195,Z7044,Z3195,Z3195⟩⟩,⟨⟨Z764,Z4528,(R Z7804 u104 104),Z764⟩,⟨(R u27 Z1566 27),Z6077,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6737,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3327,Z7161,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7167,(R u65 Z19 65)⟩,⟨Z771,Z4552,(R Z7809 u104 104),Z771⟩,⟨(R u91 Z1584 91),Z6085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6743,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩⟩,⟨⟨Z293,Z3550,Z7282,Z293⟩,⟨(R u18 Z1005 18),(R (R Z4836 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6233,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u120 Z2781 120),(R Z6858 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3754,Z7432,(R u91 Z541 91)⟩,⟨(R u120 Z1240 120),(R Z5211 u22 22),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6483,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R Z6938 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z684,(R (R Z4004 u8 8) u72 72),Z7675,Z684⟩,⟨(R u21 Z1449 21),(R Z5768 u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2382,(R (R Z6633 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3200,Z7049,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,Z7193,(R u65 Z66 65)⟩,⟨(R Z798 u8 8),(R (R Z4739 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),(R Z798 u8 8)⟩,⟨Z1621,Z6124,Z1621,Z1621⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨(R Z349 u72 72),Z3601,(R Z7335 u104 104),(R Z349 u72 72)⟩,⟨(R Z1041 u82 82),(R (R Z4869 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1939 101),Z6274,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),Z6874,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z589 u44 44),Z3813,(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z589 u44 44)⟩,⟨Z1345,Z5371,Z1345,Z1345⟩,⟨(R u37 Z2281 37),Z6518,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6985 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z706,(R (R Z4044 u8 8) u72 72),(R (R Z7713 u44 44) u108 108),Z706⟩,⟨Z1501,Z5965,Z1501,Z1501⟩,⟨Z2418,Z6658,Z2418,Z2418⟩,⟨Z3236,(R Z7074 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,Z7239,(R u65 Z126 65)⟩,⟨(R Z825 u72 72),(R (R Z4772 u8 8) u72 72),Z7843,(R Z825 u72 72)⟩,⟨Z1652,Z6151,Z1652,Z1652⟩,⟨Z2676,(R Z6785 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z455,Z3642,Z7367,Z455⟩,⟨Z1148,Z5010,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R Z6319 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2894 120),Z6895,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z621,Z3859,Z7478,Z621⟩,⟨(R u91 Z1382 91),(R (R Z5444 u22 22) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6592,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,(R Z7012 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z722,Z4204,(R (R Z7776 u44 44) u108 108),Z722⟩,⟨Z1531,Z6006,Z1531,Z1531⟩,⟨Z2449,Z6690,Z2449,Z2449⟩,⟨Z3276,(R (R Z7121 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z187,Z3496,(R Z7266 u104 104),Z187⟩,⟨(R u91 Z971 91),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6205 u44 44) u108 108),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u37 Z2714 37),Z6830,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z497,Z3708,Z7385,Z497⟩,⟨(R Z1196 u85 85),Z5127,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6459,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z6915,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z668,Z3888,Z7656,Z668⟩,⟨(R u27 Z1400 27),Z5636,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R Z6612 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,Z7028,Z3155,Z3155⟩⟩,⟨⟨Z750,(R Z4360 u22 22),Z7792,Z750⟩,⟨Z1549,Z6059,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z6723 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3306,(R Z7149 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7176,(R u65 Z23 65)⟩,⟨Z775,Z4648,(R Z7813 u104 104),Z775⟩,⟨(R u91 Z1591 91),Z6089,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u82 82),Z6747,(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨(R Z297 u72 72),Z3568,Z7287,(R Z297 u72 72)⟩,⟨Z1021,(R (R Z4840 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1892 101),Z6248,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),(R Z6862 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3760,Z7439,(R u91 Z550 91)⟩,⟨Z1254,(R Z5315 u22 22),Z1254,Z1254⟩,⟨Z2188,Z6497,Z2188,Z2188⟩,⟨(R u57 Z2953 57),Z6942,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z688,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7680,Z688⟩,⟨Z1457,(R Z5780 u36 36),Z1457,Z1457⟩,⟨Z2389,(R (R Z6638 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3204,Z7057,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,Z7198,(R u1 Z90 1)⟩,⟨(R Z803 u8 8),(R (R Z4746 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),(R Z803 u8 8)⟩,⟨Z1629,Z6134,Z1629,Z1629⟩,⟨Z2639,Z6768,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z408 1),Z3613,Z7339,(R u1 Z408 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z4884 u8 8) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z1958,Z6280,Z1958,Z1958⟩,⟨(R u120 Z2837 120),Z6878,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z596,Z3818,(R Z7465 u104 104),Z596⟩,⟨Z1356,(R Z5380 u36 36),Z1356,Z1356⟩,⟨(R u37 Z2290 37),(R Z6569 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6990,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z710,(R Z4064 u22 22),(R (R Z7717 u44 44) u108 108),Z710⟩,⟨Z1507,Z5981,Z1507,Z1507⟩,⟨Z2430,Z6664,Z2430,Z2430⟩,⟨Z3258,Z7079,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3462,Z7244,Z141⟩,⟨(R Z829 u72 72),(R (R Z4785 u8 8) u72 72),Z7847,(R Z829 u72 72)⟩,⟨Z1656,Z6162,Z1656,Z1656⟩,⟨(R u120 Z2684 120),Z6789,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z469,Z3661,(R Z7371 u104 104),Z469⟩,⟨Z1157,Z5077,Z1157,Z1157⟩,⟨(R u101 Z2000 101),(R (R Z6324 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2903 120),Z6899,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z639 u5 5),Z3864,Z7482,(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,Z6599,Z2330,Z2330⟩,⟨(R u57 Z3117 57),(R (R Z7016 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z728,Z4250,(R (R Z7780 u44 44) u108 108),Z728⟩,⟨Z1537,Z6014,Z1537,Z1537⟩,⟨(R Z2458 u44 44),Z6696,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3288 u56 56),(R Z7137 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z191,Z3517,(R Z7270 u104 104),Z191⟩,⟨(R u91 Z980 91),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨(R u101 Z2729 101),Z6836,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z506,Z3718,Z7390,Z506⟩,⟨Z1206,Z5143,Z1206,Z1206⟩,⟨Z2112,(R (R Z6465 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z6923,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,(R (R Z3978 u8 8) u72 72),(R Z7661 u104 104),Z672⟩,⟨(R u27 Z1404 27),(R Z5710 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,(R Z6617 u104 104),Z2367,Z2367⟩,⟨Z3174,Z7032,Z3174,Z3174⟩⟩,⟨⟨Z754,(R Z4432 u36 36),(R (R (R Z7797 u44 44) u104 104) u108 108),Z754⟩,⟨Z1553,(R Z6069 u104 104),Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6727,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,(R (R Z7153 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,(R (R Z7181 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z780,Z4672,(R Z7817 u104 104),Z780⟩,⟨(R u91 Z1598 91),Z6094,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6753,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3577,Z7295,(R (R Z321 u5 5) u8 8)⟩,⟨Z1033,(R (R Z4852 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1896 101),Z6258,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z6866 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z560,Z3786,(R Z7453 u104 104),Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5325 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2211,(R (R Z6505 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2974 121),(R Z6974 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z698,(R (R Z4022 u8 8) u72 72),Z7699,Z698⟩,⟨Z1476,Z5852,Z1476,Z1476⟩,⟨Z2401,(R (R Z6643 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3209,Z7062,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,Z7229,(R u1 Z100 1)⟩,⟨Z809,(R (R Z4756 u8 8) u72 72),Z7833,Z809⟩,⟨Z1635,(R Z6140 u104 104),Z1635,Z1635⟩,⟨Z2645,Z6773,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z424 1),Z3619,(R (R Z7346 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1137,(R (R Z4896 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1962 37),Z6286,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2845,Z6882,Z2845,Z2845⟩⟩,⟨⟨Z608,Z3825,(R (R Z7469 u44 44) u108 108),Z608⟩,⟨(R u27 Z1367 27),Z5401,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2299,(R (R Z6575 u44 44) u108 108),Z2299,Z2299⟩,⟨Z3052,Z7004,Z3052,Z3052⟩⟩,⟨⟨Z714,(R Z4132 u22 22),Z7727,Z714⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨Z2434,Z6669,Z2434,Z2434⟩,⟨Z3263,(R Z7110 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3470,(R (R Z7258 u44 44) u108 108),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6185,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2691 120),Z6820,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z478,Z3668,(R Z7375 u104 104),Z478⟩,⟨(R u21 Z1164 21),Z5086,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6338,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6906,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R Z644 u5 5),Z3875,Z7486,(R Z644 u5 5)⟩,⟨(R u91 Z1391 91),(R Z5542 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2341,Z2341⟩,⟨(R u121 Z3136 121),(R (R Z7020 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z734,(R Z4276 u36 36),Z7784,Z734⟩,⟨Z1541,Z6022,Z1541,Z1541⟩,⟨Z2471,Z6704,Z2471,Z2471⟩,⟨Z3294,Z7141,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3524,(R (R Z7274 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u18 Z992 18),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6218,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2740 101),Z6850,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z510,Z3724,Z7397,Z510⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5151 u36 36),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u34 Z2134 34),Z6469,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2940 121),Z6927,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z676,(R (R Z3986 u8 8) u72 72),(R (R Z7667 u44 44) u108 108),Z676⟩,⟨(R u91 Z1424 91),Z5735,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,(R Z6621 u104 104),Z2374,Z2374⟩,⟨Z3187,Z7037,Z3187,Z3187⟩⟩,⟨⟨Z759,Z4512,(R (R (R Z7801 u44 44) u104 104) u108 108),Z759⟩,⟨(R u27 Z1560 27),(R (R Z6073 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6732,Z2537,Z2537⟩,⟨Z3323,(R (R Z7157 u44 44) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,Z7186,(R u65 Z33 65)⟩,⟨Z789,(R (R Z4734 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z789⟩,⟨Z1615,Z6101,Z1615,Z1615⟩,⟨Z2613,Z6758,Z2613,Z2613⟩⟩,⟨⟨(R Z326 u5 5),Z3593,(R (R Z7300 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R Z1037 u82 82),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1901 101),(R (R Z6266 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6870,Z2824,Z2824⟩⟩,⟨⟨Z576,Z3792,Z7457,Z576⟩,⟨Z1307,(R Z5353 u36 36),Z1307,Z1307⟩,⟨(R Z2220 u108 108),Z6509,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),Z6978,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z702,(R (R Z4032 u8 8) u72 72),Z7703,Z702⟩,⟨Z1496,Z5958,Z1496,Z1496⟩,⟨Z2407,(R (R Z6647 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3231,Z7066,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,Z7233,(R u65 Z116 65)⟩,⟨Z816,(R (R Z4762 u8 8) u72 72),Z7837,Z816⟩,⟨Z1646,Z6145,Z1646,Z1646⟩,⟨Z2651,Z6778,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3635,(R (R Z7363 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4908,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),Z6305,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2887 120),Z6890,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3840,Z7474,(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),(R (R Z5433 u22 22) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6582,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,Z7008,Z3100,Z3100⟩⟩,⟨⟨Z718,(R Z4152 u36 36),(R Z7772 u104 104),Z718⟩,⟨(R Z1524 u22 22),(R Z6000 u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2439,Z6678,Z2439,Z2439⟩,⟨Z3268,Z7114,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z177,Z3488,Z7262,Z177⟩,⟨(R u27 Z941 27),(R (R Z4796 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6198,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z6824,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z485 u2 2),Z3691,(R (R Z7379 u44 44) u108 108),(R Z485 u2 2)⟩,⟨Z1184,(R Z5093 u22 22),Z1184,Z1184⟩,⟨(R u57 Z2074 57),Z6449,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2926 57),Z6911,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z3883,(R Z7652 u104 104),Z657⟩,⟨(R u27 Z1395 27),(R Z5611 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),(R Z6608 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z7024,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,(R Z4336 u22 22),Z7788,Z742⟩,⟨Z1545,Z6038,Z1545,Z1545⟩,⟨(R Z2485 u104 104),Z6716,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3302,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3545,Z7278,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u18 Z1001 18),(R (R Z4827 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6225,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6854,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3746,Z7428,(R u27 Z522 27)⟩,⟨Z1232,Z5191,Z1232,Z1232⟩,⟨Z2150,Z6477,Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z6931,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,(R (R Z3996 u8 8) u72 72),(R (R Z7671 u44 44) u108 108),Z680⟩,⟨(R u91 Z1428 91),Z5745,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2378,(R Z6627 u104 104),Z2378,Z2378⟩,⟨Z3196,(R Z7045 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z765,Z4542,(R Z7805 u104 104),Z765⟩,⟨(R u27 Z1570 27),Z6078,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 Z2553 34),Z6739,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3337,Z7163,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7169,(R u65 Z20 65)⟩,⟨Z772,(R Z4568 u36 36),(R Z7810 u104 104),Z772⟩,⟨(R u91 Z1585 91),Z6086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6744,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩⟩,⟨⟨(R Z294 u72 72),Z3551,Z7283,(R Z294 u72 72)⟩,⟨Z1006,(R (R Z4837 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u101 Z1889 101),Z6245,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2783 120),(R Z6859 u104 104),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3756,Z7435,(R u91 Z544 91)⟩,⟨(R u120 Z1242 120),Z5247,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2168 u98 98),Z6485,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2949 57),(R (R Z6939 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,(R (R Z4006 u8 8) u72 72),Z7676,Z685⟩,⟨Z1451,(R Z5772 u36 36),Z1451,Z1451⟩,⟨Z2385,(R (R Z6634 u44 44) u108 108),Z2385,Z2385⟩,⟨Z3201,Z7050,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3403,(R Z7194 u104 104),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z799 u8 8),(R (R Z4740 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),(R Z799 u8 8)⟩,⟨Z1622,Z6125,Z1622,Z1622⟩,⟨Z2626,Z6763,Z2626,Z2626⟩⟩,⟨⟨(R Z350 u72 72),Z3602,(R (R Z7336 u44 44) u108 108),(R Z350 u72 72)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4870 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1940 101),Z6275,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2833 120),Z6875,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3814,(R Z7462 u104 104),(R Z590 u44 44)⟩,⟨Z1346,(R Z5376 u36 36),Z1346,Z1346⟩,⟨(R u37 Z2284 37),Z6522,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6986,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z707,(R (R Z4046 u8 8) u72 72),(R (R Z7714 u44 44) u108 108),Z707⟩,⟨Z1503,Z5966,Z1503,Z1503⟩,⟨Z2421,Z6661,Z2421,Z2421⟩,⟨Z3245,(R (R Z7075 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,(R (R Z7241 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z826,(R (R (R Z4774 u8 8) u36 36) u72 72),Z7844,Z826⟩,⟨Z1653,Z6154,Z1653,Z1653⟩,⟨(R u120 Z2678 120),(R (R Z6786 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z459,Z3644,Z7368,Z459⟩,⟨(R u21 Z1151 21),Z5041,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1997 101),(R Z6320 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2896 120),Z6896,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z628,Z3860,Z7479,Z628⟩,⟨(R u91 Z1383 91),(R Z5462 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6594,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R Z7013 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z723,Z4220,(R (R Z7777 u44 44) u108 108),Z723⟩,⟨Z1534,Z6007,Z1534,Z1534⟩,⟨Z2450,Z6692,Z2450,Z2450⟩,⟨Z3277,Z7122,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3510,(R Z7267 u104 104),(R Z188 u72 72)⟩,⟨(R u91 Z973 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6206 u44 44) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6832 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z498,Z3713,Z7386,Z498⟩,⟨(R Z1197 u85 85),(R Z5128 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),(R Z6461 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z6917,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,Z3891,Z7657,Z669⟩,⟨(R u27 Z1401 27),Z5656,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R Z6613 u104 104),Z2358,Z2358⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩,⟨⟨Z751,(R Z4368 u22 22),Z7794,Z751⟩,⟨Z1550,Z6065,Z1550,Z1550⟩,⟨(R u57 Z2493 57),(R (R Z6724 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u120 Z3308 120),(R Z7150 u104 104),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7177,(R u65 Z24 65)⟩,⟨Z776,Z4662,(R Z7814 u104 104),Z776⟩,⟨(R u91 Z1592 91),Z6090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6748,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩⟩,⟨⟨Z298,Z3572,Z7288,Z298⟩,⟨Z1022,(R (R Z4843 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1893 101),Z6249,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2794 120),(R (R Z6863 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3763,Z7440,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5316 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z6498,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),Z6943,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z689,(R (R Z4014 u8 8) u72 72),Z7682,Z689⟩,⟨(R u21 Z1461 21),Z5805,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2392,(R (R Z6639 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3206,Z7059,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z7199,(R u1 Z91 1)⟩,⟨Z804,(R (R Z4750 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),Z804⟩,⟨Z1630,Z6136,Z1630,Z1630⟩,⟨Z2641,Z6770,Z2641,Z2641⟩⟩,⟨⟨(R u1 Z411 1),Z3614,Z7340,(R u1 Z411 1)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 Z1959 37),Z6282,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2839 120),Z6879,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z602,Z3820,(R Z7466 u104 104),Z602⟩,⟨(R Z1357 u82 82),Z5383,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2291 37),(R Z6570 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7001 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z711,Z4072,Z7719,Z711⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨Z2431,Z6665,Z2431,Z2431⟩,⟨Z3259,Z7080,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z149,Z3463,Z7245,Z149⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4786 u8 8) u72 72),Z7848,(R (R Z878 u82 82) u85 85)⟩,⟨Z1657,Z6169,Z1657,Z1657⟩,⟨(R u120 Z2685 120),Z6790,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z471,Z3663,(R Z7372 u104 104),Z471⟩,⟨Z1158,(R Z5078 u36 36),Z1158,Z1158⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6325,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6900,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3866,Z7483,(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,Z6600,Z2333,Z2333⟩,⟨(R u57 Z3118 57),(R (R Z7017 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,Z4252,(R (R Z7781 u44 44) u108 108),Z729⟩,⟨Z1538,Z6016,Z1538,Z1538⟩,⟨(R Z2460 u44 44),Z6698,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3289 u56 56),(R (R Z7138 u44 44) u108 108),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3519,(R Z7271 u104 104),(R Z192 u72 72)⟩,⟨Z985,(R (R (R Z4807 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨Z1815,Z6211,Z1815,Z1815⟩,⟨(R u101 Z2732 101),Z6837,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z507,Z3719,Z7392,Z507⟩,⟨(R (R Z1222 u8 8) u22 22),Z5146,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2117,(R (R Z6466 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2937 121),(R Z6924 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R (R Z3980 u8 8) u72 72),(R Z7662 u104 104),Z673⟩,⟨(R u91 Z1421 91),Z5719,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,(R Z6618 u104 104),Z2368,Z2368⟩,⟨Z3178,Z7033,Z3178,Z3178⟩⟩,⟨⟨Z755,Z4436,(R (R (R Z7798 u44 44) u104 104) u108 108),Z755⟩,⟨(R u27 Z1554 27),(R Z6070 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z6728,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3319,(R (R Z7154 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,Z7182,(R u65 Z29 65)⟩,⟨Z783,Z4676,(R (R Z7818 u44 44) u108 108),Z783⟩,⟨Z1606,Z6095,Z1606,Z1606⟩,⟨Z2594,Z6755,Z2594,Z2594⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3578,Z7296,(R (R Z322 u5 5) u8 8)⟩,⟨Z1034,(R (R Z4853 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1897 101),(R Z6261 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2817,(R (R Z6867 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z565,Z3787,(R (R Z7454 u44 44) u108 108),Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5328,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,(R (R Z6506 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2975 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z699,(R (R Z4024 u8 8) u72 72),Z7700,Z699⟩,⟨Z1483,Z5891,Z1483,Z1483⟩,⟨Z2403,(R (R Z6644 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3210,Z7063,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R Z7230 u104 104),(R u1 Z101 1)⟩,⟨Z810,(R (R Z4757 u8 8) u72 72),Z7834,Z810⟩,⟨Z1640,(R (R Z6141 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2646,Z6775,Z2646,Z2646⟩⟩,⟨⟨Z429,Z3620,Z7347,Z429⟩,⟨Z1141,(R (R Z4902 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6288,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z6883,Z2850,Z2850⟩⟩,⟨⟨Z612,Z3830,(R (R Z7470 u44 44) u108 108),Z612⟩,⟨(R u27 Z1368 27),(R Z5424 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2304 101),Z6577,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,Z7005,Z3074,Z3074⟩⟩,⟨⟨Z715,Z4140,(R (R (R Z7769 u44 44) u104 104) u108 108),Z715⟩,⟨Z1519,Z5996,Z1519,Z1519⟩,⟨Z2435,Z6670,Z2435,Z2435⟩,⟨Z3264,(R (R Z7111 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3472,Z7259,(R (R Z165 u2 2) u36 36)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R Z4792 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6186,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2692 120),(R Z6821 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z480 u2 2),Z3670,(R Z7376 u104 104),(R Z480 u2 2)⟩,⟨Z1173,(R Z5089 u22 22),Z1173,Z1173⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6339,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6908,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z645,Z3880,Z7487,Z645⟩,⟨(R u91 Z1392 91),(R Z5588 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2342,Z2342⟩,⟨(R u121 Z3137 121),(R (R Z7021 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z735,(R Z4316 u22 22),Z7785,Z735⟩,⟨Z1542,Z6023,Z1542,Z1542⟩,⟨Z2477,Z6710,Z2477,Z2477⟩,⟨(R u120 Z3298 120),Z7142,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3525,(R (R Z7275 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u18 Z993 18),(R (R Z4817 u8 8) u72 72),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6220,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2748 u85 85),Z6851,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z511,Z3739,Z7425,Z511⟩,⟨Z1228,(R Z5154 u36 36),Z1228,Z1228⟩,⟨(R u34 Z2135 34),Z6473,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2941 121),Z6928,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z677,(R (R Z3988 u8 8) u72 72),(R (R Z7668 u44 44) u108 108),Z677⟩,⟨(R u91 Z1425 91),Z5736,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2375,(R Z6623 u104 104),Z2375,Z2375⟩,⟨Z3188,Z7041,Z3188,Z3188⟩⟩,⟨⟨Z760,(R Z4516 u36 36),(R (R (R Z7802 u44 44) u104 104) u108 108),Z760⟩,⟨(R u27 Z1564 27),(R (R Z6074 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6733,Z2541,Z2541⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3385,Z7187,(R u65 Z34 65)⟩,⟨Z790,(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R Z7822 u44 44) u108 108),Z790⟩,⟨Z1617,Z6102,Z1617,Z1617⟩,⟨Z2616,Z6759,Z2616,Z2616⟩⟩,⟨⟨Z346,Z3595,Z7301,Z346⟩,⟨(R Z1038 u82 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1902 101),Z6269,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),Z6871,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z579,Z3799,Z7458,Z579⟩,⟨(R u18 Z1324 18),Z5357,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2222,Z6510,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z6979,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z703,(R (R Z4038 u8 8) u72 72),Z7704,Z703⟩,⟨(R Z1498 u85 85),Z5961,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2412,(R (R Z6650 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3232,Z7070,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,Z7234,(R u65 Z117 65)⟩,⟨Z819,(R (R Z4766 u8 8) u72 72),Z7838,Z819⟩,⟨Z1648,Z6146,Z1648,Z1648⟩,⟨Z2656,Z6781,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z443 65),Z3637,Z7364,(R u65 Z443 65)⟩,⟨(R Z1145 u85 85),Z4912,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1973 37),Z6306,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2889 120),Z6892,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3841,Z7475,(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),(R Z5436 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6586,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z719,Z4156,(R Z7773 u104 104),Z719⟩,⟨(R Z1525 u22 22),(R (R Z6001 u44 44) u108 108),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2443,Z6680,Z2443,Z2443⟩,⟨Z3270,Z7115,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z181,Z3489,Z7263,Z181⟩,⟨(R u27 Z945 27),(R (R Z4797 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z6201 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u37 Z2706 37),Z6825,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z486,Z3692,(R (R Z7380 u44 44) u108 108),Z486⟩,⟨Z1193,(R Z5095 u22 22),Z1193,Z1193⟩,⟨(R u57 Z2076 57),Z6450,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2929 57),Z6912,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z3884,(R (R Z7653 u44 44) u108 108),Z660⟩,⟨(R u27 Z1397 27),(R Z5615 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R Z6609 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z7025,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R Z4344 u22 22),Z7789,Z744⟩,⟨Z1546,Z6044,Z1546,Z1546⟩,⟨(R (R Z2486 u104 104) u108 108),Z6719,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3303,(R Z7146 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3546,Z7279,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u18 Z1002 18),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1879 37),Z6226,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6855,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3747,Z7429,(R u27 Z524 27)⟩,⟨(R u120 Z1234 120),Z5192,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2162,Z6478,Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6934,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,(R (R Z3998 u8 8) u72 72),(R (R Z7672 u44 44) u108 108),Z681⟩,⟨(R u91 Z1429 91),Z5750,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2379,(R (R Z6629 u44 44) u108 108),Z2379,Z2379⟩,⟨Z3197,(R (R Z7046 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z766,Z4544,(R Z7806 u104 104),Z766⟩,⟨(R u27 Z1571 27),Z6079,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u18 Z2554 18),(R Z6740 u104 104),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3339,Z7164,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38538 ok38538)
